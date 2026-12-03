import Mathlib
import GaloisGroups.Subdirect
import GaloisGroups.CertifySocle
import GaloisGroups.JohnsonTransitive
import GaloisGroups.E2E.CameronGalois.ThreeCycles
import GaloisGroups.E2E.Primitive.LiteratureExt

/-!
# Core algebraic, combinatorial, and group-theoretic foundations for Simple Diagonal (`SD`)

Provides the `noncomputable`-free algebraic core ported from `PhaseADiagonal.lean` together with
the group-theoretic reductions on `DiagSpace T k` (`GaloisGroups.E2E.LiteratureExt`) used by both
`PhaseA_SD` and `PhaseA_TW_HC_CD`:

1. Ported numerical and algebraic cores (`sd_k_gt_two_T`, `sd_k_le_two_T_order`,
   `sd_weight_one_vs_two`, `coordElem`, `sd_grid_rectangle_unique`,
   `sd_grid_rectangle_unique_right`, `sd_mult_table_recovery`, `sd_mult_table_recovery_right`,
   `sd_nonabelian_shapiro`, `sd_generating_pair_stab`, `sd_no_product_decomp`,
   `hs_no_product_decomp_base`, `cd_unlinked_socle`).
2. `DiagSpace T k` cardinality, `sdNormalCore T k` (`T^k : A_k`), `sdTop T k` order bound via
   `Out(T)`, threshold reduction (`sd_threshold_of_card_gt`, Lemma A.1(1)), and automatic
   containment `sdNormalCore T k ≤ G'` (`sd_auto_normal_of_primitive`, Lemma A.4).
3. Weight-1 graph `sdAdj` and coordinate lines `sdLine` on `DiagSpace T k`, weight-1 vs weight-`≥ 2`
   stabilizer orbit-size separation (`sd_weight_one_orbit_iff`, Lemma A.2(1)), coordinate-line
   stabilizer orbit-size separation (`sd_line_orbit_iff`, Lemma A.2(2)), and line-system
   rigidity `Aut(Ω, lines) = sdTop T k` (`sd_aut_lines_eq_sdTop`, Lemma A.3(3)).
4. Generator and invariant-stabilizer characterizations (`sd_socle_eq_closure_coordGens`,
   `sd_alternating_eq_closure_threeCycles`, `sd_stab_O_gen_eq`, `sd_stab_foliation_eq`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open scoped Pointwise

noncomputable section

/-! ## 1. Ported `PhaseADiagonal` numerical and algebraic cores -/

section PhaseADiagonalCore

theorem two_pow_lt_pow_of_ge_three {k t : ℕ} (hk : 3 ≤ k) (ht : 60 ≤ t) :
    2 ^ k < t ^ (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h1 : m + 3 - 2 = m + 1 := by omega
  rw [h1]
  clear hk h1
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one]
    have : (2 : ℕ) ^ 3 = 8 := by norm_num
    omega
  | succ m ih =>
    have hpow2 : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
    have hpowt : t ^ (m + 1 + 1) = t * t ^ (m + 1) := by ring
    rw [hpow2, hpowt]
    have hpos : 0 < t ^ (m + 1) := Nat.pow_pos (by omega)
    nlinarith

/-- If `k ≥ 3`, `t ≥ 60`, and `k! > t^{2(k - 1)}`, then `k > 2t`. -/
theorem sd_k_gt_two_T {k t : ℕ} (hk : 3 ≤ k) (ht : 60 ≤ t)
    (hfac : t ^ (2 * (k - 1)) < Nat.factorial k) :
    2 * t < k := by
  by_contra hle
  push Not at hle
  have h1 : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ (2 * t) ^ k := Nat.pow_le_pow_left hle k
  have h3 : (2 * t) ^ k = 2 ^ k * t ^ k := mul_pow 2 t k
  have h4 : 2 ^ k < t ^ (k - 2) := two_pow_lt_pow_of_ge_three hk ht
  have h5 : 2 ^ k * t ^ k < t ^ (k - 2) * t ^ k :=
    Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega))
  have h6 : t ^ (k - 2) * t ^ k = t ^ (2 * (k - 1)) := by
    rw [← pow_add]
    congr 1
    omega
  omega

/-- If `k ≥ 3`, `t ≥ 60`, and `k ≤ 2t`, then `t^{k+1} * k! < t^{4(k-1)}`. -/
theorem sd_k_le_two_T_order {k t : ℕ} (hk : 3 ≤ k) (ht : 60 ≤ t) (hle : k ≤ 2 * t) :
    t ^ (k + 1) * Nat.factorial k < t ^ (4 * (k - 1)) := by
  have h1 : Nat.factorial k ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ (2 * t) ^ k := Nat.pow_le_pow_left hle k
  have h3 : (2 * t) ^ k = 2 ^ k * t ^ k := mul_pow 2 t k
  have h4 : 2 ^ k < t ^ (k - 2) := two_pow_lt_pow_of_ge_three hk ht
  have h5 : t ^ (k + 1) * (2 ^ k * t ^ k) < t ^ (k + 1) * (t ^ (k - 2) * t ^ k) := by
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.pow_pos (by omega))
    exact Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (by omega))
  have h6 : t ^ (k + 1) * (t ^ (k - 2) * t ^ k) ≤ t ^ (4 * (k - 1)) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h7 : t ^ (k + 1) * Nat.factorial k ≤ t ^ (k + 1) * (2 ^ k * t ^ k) := by
    apply Nat.mul_le_mul_left
    omega
  omega

/-- Weight-1 vs. weight-2 orbit separation and coordinate-line separation for `k > 2t`. -/
theorem sd_weight_one_vs_two {k t : ℕ} (ht : 1 ≤ t) (hgt : 2 * t < k) :
    k * (t - 1) < Nat.choose k 2 ∧ t - 1 < k - 1 := by
  constructor
  · rw [Nat.choose_two_right]
    have hmul : 2 * (k * (t - 1)) < k * (k - 1) := by
      have : 2 * (t - 1) < k - 1 := by omega
      calc 2 * (k * (t - 1)) = k * (2 * (t - 1)) := by ring
        _ < k * (k - 1) := Nat.mul_lt_mul_of_pos_left this (by omega)
    have heven : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
    omega
  · omega

/-- Single-coordinate update `e_i(a)` on `Fin k → T`. -/
def coordElem {k : ℕ} {T : Type*} [One T] (i : Fin k) (a : T) : Fin k → T :=
  fun u => if u = i then a else 1

@[simp] theorem coordElem_one {k : ℕ} {T : Type*} [One T] (i : Fin k) :
    coordElem i (1 : T) = fun _ => 1 := by
  funext u; simp [coordElem]

@[simp] theorem coordElem_mul {k : ℕ} {T : Type*} [Monoid T] (i : Fin k) (a b : T) :
    coordElem i a * coordElem i b = coordElem i (a * b) := by
  funext u; by_cases h : u = i <;> simp [coordElem, h]

@[simp] theorem coordElem_apply_self {k : ℕ} {T : Type*} [One T] (i : Fin k) (a : T) :
    coordElem i a i = a := by
  simp [coordElem]

@[simp] theorem coordElem_apply_ne {k : ℕ} {T : Type*} [One T] {i u : Fin k} (h : u ≠ i) (a : T) :
    coordElem i a u = 1 := by
  simp [coordElem, h]

/-- For `k ≥ 5`, `i ≠ j`, `a ≠ 1`, `b ≠ 1`, a left-diagonal congruence
`e_i(a) * e_r(c) = const(t) * e_j(b) * e_s(d')` in `T^k` forces `t = 1` and gives either the
unique fourth rectangle corner `(r = j, s = i, c = b, d' = a)` or return to basepoint
`(r = i, s = j, a * c = 1, b * d' = 1)`. -/
theorem sd_grid_rectangle_unique {k : ℕ} {T : Type*} [Group T] (hk : 5 ≤ k)
    {i j r s : Fin k} (hij : i ≠ j) {a b c d' t : T} (ha : a ≠ 1) (hb : b ≠ 1)
    (heq : ∀ u : Fin k, coordElem i a u * coordElem r c u =
                        t * (coordElem j b u * coordElem s d' u)) :
    t = 1 ∧ ((r = j ∧ s = i ∧ c = b ∧ d' = a) ∨
             (r = i ∧ s = j ∧ a * c = 1 ∧ b * d' = 1)) := by
  have hex : ∃ u₀ : Fin k, u₀ ≠ i ∧ u₀ ≠ j ∧ u₀ ≠ r ∧ u₀ ≠ s := by
    let S : Finset (Fin k) := {i, j, r, s}
    have hcard : S.card ≤ 4 := by
      calc S.card ≤ ({j, r, s} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({r, s} : Finset (Fin k)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({s} : Finset (Fin k)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨u₀, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact hu₀ (by simp [S, h])
  obtain ⟨u₀, hi₀, hj₀, hr₀, hs₀⟩ := hex
  have ht1 : t = 1 := by
    have h := heq u₀
    simp [coordElem, hi₀, hj₀, hr₀, hs₀] at h
    exact h.symm
  refine ⟨ht1, ?_⟩
  have heq' : ∀ u : Fin k, coordElem i a u * coordElem r c u =
                           coordElem j b u * coordElem s d' u := by
    intro u
    have h := heq u
    rw [ht1, one_mul] at h
    exact h
  have hi_eq := heq' i
  have hj_eq := heq' j
  simp [coordElem, hij, hij.symm] at hi_eq hj_eq
  by_cases hri : r = i
  · subst hri
    have hsj : s = j := by
      by_contra hne
      have hne' : j ≠ s := Ne.symm hne
      simp [hij.symm, hne'] at hj_eq
      exact hb hj_eq.symm
    subst hsj
    simp [hij, hij.symm] at hi_eq hj_eq
    exact Or.inr ⟨rfl, rfl, hi_eq, hj_eq.symm⟩
  · have hir : i ≠ r := Ne.symm hri
    have his : i = s := by
      by_contra hne
      simp [hir, hne] at hi_eq
      exact ha hi_eq
    subst his
    have hjr : j = r := by
      by_contra hne
      simp [hne, hij.symm] at hj_eq
      exact hb hj_eq.symm
    subst hjr
    simp [hij, hij.symm] at hi_eq hj_eq
    exact Or.inl ⟨rfl, rfl, hj_eq, hi_eq.symm⟩

/-- Right-coset adapter matching `DiagSpace T k = (Fin k → T) ⧸ diagSub T k`. -/
theorem sd_grid_rectangle_unique_right {k : ℕ} {T : Type*} [Group T] (hk : 5 ≤ k)
    {i j r s : Fin k} (hij : i ≠ j) {a b c d' t : T} (ha : a ≠ 1) (hb : b ≠ 1)
    (heq : ∀ u : Fin k, coordElem i a u * coordElem r c u =
                        (coordElem j b u * coordElem s d' u) * t) :
    t = 1 ∧ ((r = j ∧ s = i ∧ c = b ∧ d' = a) ∨
             (r = i ∧ s = j ∧ a * c = 1 ∧ b * d' = 1)) := by
  have hex : ∃ u₀ : Fin k, u₀ ≠ i ∧ u₀ ≠ j ∧ u₀ ≠ r ∧ u₀ ≠ s := by
    let S : Finset (Fin k) := {i, j, r, s}
    have hcard : S.card ≤ 4 := by
      calc S.card ≤ ({j, r, s} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({r, s} : Finset (Fin k)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({s} : Finset (Fin k)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨u₀, ?_, ?_, ?_, ?_⟩ <;> intro h <;> exact hu₀ (by simp [S, h])
  obtain ⟨u₀, hi₀, hj₀, hr₀, hs₀⟩ := hex
  have ht1 : t = 1 := by
    have h := heq u₀
    simp [coordElem, hi₀, hj₀, hr₀, hs₀] at h
    exact h.symm
  refine ⟨ht1, ?_⟩
  have heq' : ∀ u : Fin k, coordElem i a u * coordElem r c u =
      1 * (coordElem j b u * coordElem s d' u) := fun u => by
    have h := heq u
    rw [ht1, mul_one] at h
    simpa using h
  exact (sd_grid_rectangle_unique hk hij ha hb heq').2

/-- Multiplication table recovery from `L_1(Φ(b, 1, ..., 1))` in `T^k / D` (`k ≥ 3`). -/
theorem sd_mult_table_recovery {k : ℕ} {T : Type*} [Group T] (hk : 3 ≤ k) (a b : T) :
    let y : Fin k → T := fun u => if u.val = 1 then b else 1
    let z : Fin k → T := fun u => (a⁻¹)⁻¹ * (y u * coordElem ⟨0, by omega⟩ a⁻¹ u)
    z ⟨0, by omega⟩ = 1 ∧ z ⟨1, by omega⟩ = a * b ∧ z ⟨2, by omega⟩ = a := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coordElem]

/-- Right-coset multiplication table recovery: `L_0(⟦y⟧)` (`y u = if u.val = 1 then b else 1`)
contains `⟦z⟧ = ⟦y * coordElem 0 a⁻¹⟧`, whose representative normalized by `z ⟨0, _⟩ = 1`
satisfies `z' ⟨1, _⟩ = b * a` and `z' ⟨2, _⟩ = a`. -/
theorem sd_mult_table_recovery_right {k : ℕ} {T : Type*} [Group T] (hk : 3 ≤ k) (a b : T) :
    let y : Fin k → T := fun u => if u.val = 1 then b else 1
    let z' : Fin k → T := fun u => (y u * coordElem ⟨0, by omega⟩ a⁻¹ u) * a
    z' ⟨0, by omega⟩ = 1 ∧ z' ⟨1, by omega⟩ = b * a ∧ z' ⟨2, by omega⟩ = a := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coordElem]

/-- Nonabelian Shapiro lemma for a transitive right action `act : ι → P → ι`. -/
theorem sd_nonabelian_shapiro {ι P T : Type*} [Group P] [Group T]
    (act : ι → P → ι)
    (hact_one : ∀ i, act i 1 = i)
    (hact_mul : ∀ i g h, act i (g * h) = act (act i g) h)
    (i₀ : ι) (htrans : ∀ i : ι, ∃ τ : P, act i₀ τ = i)
    (c : P → ι → T)
    (hcocycle : ∀ g h i, c (g * h) (act i (g * h)) = c g (act i g) * c h (act i (g * h)))
    (hstab : ∀ s : P, act i₀ s = i₀ → c s i₀ = 1) :
    ∃ b : ι → T, ∀ g : P, ∀ i : ι, c g (act i g) = (b i)⁻¹ * b (act i g) := by
  choose τ hτ using htrans
  refine ⟨fun i => c (τ i) i, ?_⟩
  intro g i
  let s : P := (τ i * g) * (τ (act i g))⁻¹
  have hs_fix : act i₀ s = i₀ := by
    have h1 : act i₀ (τ i * g) = act i g := by rw [hact_mul, hτ]
    have h2 : act i₀ (s * τ (act i g)) = act i g := by
      have : s * τ (act i g) = τ i * g := by simp [s]
      rw [this, h1]
    rw [hact_mul] at h2
    have h3 : act (act i₀ s) (τ (act i g) * (τ (act i g))⁻¹) =
              act (act i g) (τ (act i g))⁻¹ := by
      rw [hact_mul, h2]
    rw [mul_inv_cancel, hact_one] at h3
    have h4 : act (act i₀ (τ (act i g))) (τ (act i g))⁻¹ = i₀ := by
      rw [← hact_mul, mul_inv_cancel, hact_one]
    rw [hτ] at h4
    exact h3.trans h4
  have hEq : τ i * g = s * τ (act i g) := by simp [s]
  have hLHS : c (τ i * g) (act i g) = c (τ i) i * c g (act i g) := by
    have h := hcocycle (τ i) g i₀
    rw [hact_mul, hτ] at h
    exact h
  have hRHS : c (s * τ (act i g)) (act i g) = c s i₀ * c (τ (act i g)) (act i g) := by
    have h := hcocycle s (τ (act i g)) i₀
    rw [hact_mul, hs_fix, hτ] at h
    exact h
  have hcomb : c (τ i) i * c g (act i g) = c (τ (act i g)) (act i g) := by
    rw [← hLHS, hEq, hRHS, hstab s hs_fix, one_mul]
  exact eq_inv_mul_of_mul_eq hcomb

/-- If `t₁, t₂` generate `T`, an automorphism `α ∈ Aut(T)` maps `(t₁, t₂)` into its
`T`-conjugacy orbit if and only if `α` is an inner automorphism. -/
theorem sd_generating_pair_stab {T : Type*} [Group T] {t₁ t₂ : T}
    (hgen : Subgroup.closure ({t₁, t₂} : Set T) = ⊤) (α : MulAut T) :
    (∃ a : T, α t₁ = a⁻¹ * t₁ * a ∧ α t₂ = a⁻¹ * t₂ * a) ↔
    (∃ a : T, ∀ x : T, α x = a⁻¹ * x * a) := by
  constructor
  · rintro ⟨a, h1, h2⟩
    refine ⟨a, ?_⟩
    let φ : T →* T :=
      { toFun := fun x => a⁻¹ * x * a
        map_one' := by simp
        map_mul' := fun x y => by group }
    have hEq : (α : T →* T) = φ := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      intro x hx
      rcases hx with rfl | rfl
      · exact h1
      · exact h2
    intro x
    exact DFunLike.congr_fun hEq x
  · rintro ⟨a, ha⟩
    exact ⟨a, ha t₁, ha t₂⟩

/-- Lemma A.6 core: partition-weight sum `∑ c_i = k - 1` forces `m = 1`. -/
theorem sd_no_product_decomp {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k)
    (B : Fin m → Fin k → ℕ)
    (hpos : ∀ j i, 1 ≤ B j i)
    (hfull : ∀ j i, B j i = k → ∀ i' : Fin k, B j i' = k)
    (hpart : ∀ j, (1 : ℚ) ≤ ∑ i : Fin k, (1 - 1 / (B j i : ℚ)))
    (htot : ∑ j : Fin m, ∑ i : Fin k, (1 - 1 / (B j i : ℚ)) = (k : ℚ) - 1)
    (hsym : ∀ i₁ i₂ : Fin k,
      ∑ j : Fin m, (1 - 1 / (B j i₁ : ℚ)) = ∑ j : Fin m, (1 - 1 / (B j i₂ : ℚ))) :
    m = 1 := by
  let i₀ : Fin k := ⟨0, by omega⟩
  have hswap : ∑ i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i : ℚ)) = (k : ℚ) - 1 := by
    rw [Finset.sum_comm]
    exact htot
  have hconst : ∑ i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i : ℚ)) =
                (k : ℚ) * ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) := by
    calc ∑ i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i : ℚ))
        = ∑ _i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) :=
          Finset.sum_congr rfl (fun i _ => hsym i i₀)
      _ = (k : ℚ) * ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
  have hc_val : ∀ i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i : ℚ)) = 1 - 1 / (k : ℚ) := by
    intro i
    rw [hsym i i₀]
    have hmul : (k : ℚ) * ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) = (k : ℚ) - 1 := by
      rw [← hconst, hswap]
    have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    field_simp [hk_ne]
    linarith
  have hc_lt_one : ∀ i : Fin k, ∑ j : Fin m, (1 - 1 / (B j i : ℚ)) < 1 := by
    intro i
    rw [hc_val i]
    have : (0 : ℚ) < 1 / (k : ℚ) := by positivity
    linarith
  have hterm_nonneg : ∀ j i, (0 : ℚ) ≤ 1 - 1 / (B j i : ℚ) := by
    intro j i
    have hb1 : (1 : ℚ) ≤ (B j i : ℚ) := by exact_mod_cast hpos j i
    have : 1 / (B j i : ℚ) ≤ 1 := div_le_one_of_le₀ hb1 (by linarith)
    linarith
  have hterm_ge_half : ∀ j i, 2 ≤ B j i → (1 / 2 : ℚ) ≤ 1 - 1 / (B j i : ℚ) := by
    intro j i h2
    have hb2 : (2 : ℚ) ≤ (B j i : ℚ) := by exact_mod_cast h2
    have : 1 / (B j i : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
    linarith
  have hatmost1 : ∀ i : Fin k, ∀ j₁ j₂ : Fin m,
      2 ≤ B j₁ i → 2 ≤ B j₂ i → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hpair : (1 - 1 / (B j₁ i : ℚ)) + (1 - 1 / (B j₂ i : ℚ)) ≤
                 ∑ j : Fin m, (1 - 1 / (B j i : ℚ)) := by
      have hsub : ({j₁, j₂} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hterm_nonneg j i)
      rwa [Finset.sum_pair hne] at hsum
    have hge1 := hterm_ge_half j₁ i h1
    have hge2 := hterm_ge_half j₂ i h2
    linarith [hc_lt_one i]
  have hex_j₀ : ∃ j₀ : Fin m, 2 ≤ B j₀ i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have h1 : B j i₀ = 1 := by have := hpos j i₀; have := hall j; omega
      simp [h1]
    have hpos_c : (0 : ℚ) < 1 - 1 / (k : ℚ) := by
      have hk2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have : 1 / (k : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
      linarith
    linarith [hc_val i₀]
  obtain ⟨j₀, hj₀⟩ := hex_j₀
  have hsingle : ∑ j : Fin m, (1 - 1 / (B j i₀ : ℚ)) = 1 - 1 / (B j₀ i₀ : ℚ) := by
    rw [Finset.sum_eq_single j₀]
    · intro j _ hne
      have hle1 : B j i₀ < 2 := by
        by_contra h2
        push Not at h2
        exact hne (hatmost1 i₀ j j₀ h2 hj₀)
      have h1 : B j i₀ = 1 := by have := hpos j i₀; omega
      simp [h1]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  have hBj₀ : B j₀ i₀ = k := by
    have heq : 1 - 1 / (B j₀ i₀ : ℚ) = 1 - 1 / (k : ℚ) := hsingle.symm.trans (hc_val i₀)
    have hinv : (1 : ℚ) / (B j₀ i₀ : ℚ) = 1 / (k : ℚ) := by linarith
    have hb_ne : (B j₀ i₀ : ℚ) ≠ 0 := by positivity
    have hk_ne : (k : ℚ) ≠ 0 := ne_of_gt hk_pos
    have hq : (B j₀ i₀ : ℚ) = (k : ℚ) := by
      field_simp [hb_ne, hk_ne] at hinv
      exact hinv.symm
    exact_mod_cast hq
  have hall_j₀ : ∀ i : Fin k, 2 ≤ B j₀ i := fun i => by rw [hfull j₀ i₀ hBj₀ i]; exact hk
  by_contra hm_ne
  have hm2 : 2 ≤ m := by omega
  have hex_j₁ : ∃ j₁ : Fin m, j₁ ≠ j₀ := by
    by_cases h0 : j₀.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
      omega
  obtain ⟨j₁, hj₁_ne⟩ := hex_j₁
  have hzero_j₁ : ∑ i : Fin k, (1 - 1 / (B j₁ i : ℚ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hlt2 : B j₁ i < 2 := by
      by_contra h2
      push Not at h2
      exact hj₁_ne (hatmost1 i j₁ j₀ h2 (hall_j₀ i))
    have h1 : B j₁ i = 1 := by have := hpos j₁ i; omega
    simp [h1]
  linarith [hpart j₁]

theorem factorial_lt_self_pow : ∀ n : ℕ, Nat.factorial (n + 2) < (n + 2) ^ (n + 2)
  | 0 => by norm_num
  | n + 1 => by
    have ih := factorial_lt_self_pow n
    rw [Nat.factorial_succ]
    have hle : (n + 2) ^ (n + 2) ≤ (n + 3) ^ (n + 2) :=
      Nat.pow_le_pow_left (by omega) _
    have hpow : (n + 3) ^ (n + 3) = (n + 3) * (n + 3) ^ (n + 2) := by
      rw [pow_succ']
    rw [hpow]
    nlinarith

/-- Lemma A.5 core: if `2 ≤ k₀`, `k₀ ≤ a`, and `k₀ ≤ m`, then `k₀! < a ^ m`. -/
theorem hs_no_product_decomp_base {k₀ a m : ℕ} (hk : 2 ≤ k₀) (ha : k₀ ≤ a) (hm : k₀ ≤ m) :
    Nat.factorial k₀ < a ^ m := by
  have h1 : Nat.factorial k₀ < k₀ ^ k₀ := by
    obtain ⟨n, rfl⟩ : ∃ n, k₀ = n + 2 := ⟨k₀ - 2, by omega⟩
    exact factorial_lt_self_pow n
  have h2 : k₀ ^ k₀ ≤ a ^ k₀ := Nat.pow_le_pow_left ha k₀
  have h3 : a ^ k₀ ≤ a ^ m := Nat.pow_le_pow_right (by omega) hm
  omega

/-- CD unlinked socle inequality: for `k ≥ 3`, `l ≥ 1`, `b ≥ 2`, `b ∣ k * l`,
we have `k * l / b < (k - 1) * l`. -/
theorem cd_unlinked_socle {k l b : ℕ} (hk : 3 ≤ k) (hl : 1 ≤ l) (hb : 2 ≤ b)
    (hdvd : b ∣ k * l) :
    k * l / b < (k - 1) * l := by
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : k * l / b = q := by
    rw [hq, Nat.mul_div_cancel_left q (by omega)]
  rw [hdiv]
  have h2q : 2 * q ≤ b * q := Nat.mul_le_mul_right q hb
  rw [← hq] at h2q
  have hlt : k * l < 2 * ((k - 1) * l) := by
    have : k < 2 * (k - 1) := by omega
    calc k * l < (2 * (k - 1)) * l := Nat.mul_lt_mul_of_pos_right this (by omega)
      _ = 2 * ((k - 1) * l) := by ring
  omega

end PhaseADiagonalCore

/-! ## 2. `DiagSpace`, `sdTop`, `sdNormalCore`, and Lemmas A.1 / A.4 -/

section SDGroupStructure

/-- Equivalence `DiagSpace T k ≃ (Fin (k - 1) → T)` normalizing coordinate `0` to `1` (`1 ≤ k`). -/
def diagSpaceEquiv (T : Type*) [Group T] (k : ℕ) (hk : 1 ≤ k) :
    DiagSpace T k ≃ (Fin (k - 1) → T) where
  toFun := Quotient.lift (fun x i => x ⟨i.1 + 1, by omega⟩ * (x ⟨0, by omega⟩)⁻¹) (by
    intro x y hxy
    change (QuotientGroup.leftRel (diagSub T k)) x y at hxy
    rw [QuotientGroup.leftRel_apply] at hxy
    obtain ⟨d, hd⟩ := hxy
    ext i
    have hi : y ⟨i.1 + 1, by omega⟩ = x ⟨i.1 + 1, by omega⟩ * d := by
      have h := congrFun hd ⟨i.1 + 1, by omega⟩
      simp only [Pi.mul_apply, Pi.inv_apply] at h
      have h' := congrArg (x ⟨i.1 + 1, by omega⟩ * ·) h
      simpa [mul_assoc] using h'
    have h0 : y ⟨0, by omega⟩ = x ⟨0, by omega⟩ * d := by
      have h := congrFun hd ⟨0, by omega⟩
      simp only [Pi.mul_apply, Pi.inv_apply] at h
      have h' := congrArg (x ⟨0, by omega⟩ * ·) h
      simpa [mul_assoc] using h'
    rw [hi, h0]
    group)
  invFun v := ⟦fun u => if h : u.1 = 0 then 1 else v ⟨u.1 - 1, by omega⟩⟧
  left_inv q := Quotient.inductionOn q fun x => Quotient.sound (by
    change QuotientGroup.leftRel (diagSub T k) _ _
    rw [QuotientGroup.leftRel_apply]
    refine ⟨x ⟨0, by omega⟩, funext fun u => ?_⟩
    simp only [Pi.mul_apply, Pi.inv_apply]
    by_cases hu : u.1 = 0
    · have hu0 : u = ⟨0, by omega⟩ := Fin.ext hu
      rw [hu0]
      simp
    · have hlt : (u.1 - 1) + 1 < k := by have := u.isLt; omega
      have hu_eq : (⟨(u.1 - 1) + 1, hlt⟩ : Fin k) = u := Fin.ext (by have := u.isLt; simp; omega)
      simp only [hu, ↓reduceDIte]
      change (x ⟨(⟨u.1 - 1, by have := u.isLt; omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ *
        (x ⟨0, by omega⟩)⁻¹)⁻¹ * x u = x ⟨0, by omega⟩
      have hsub : (⟨(⟨u.1 - 1, by have := u.isLt; omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = u := by
        apply Fin.ext; simp; omega
      rw [hsub]
      group)
  right_inv v := by
    ext i
    simp

theorem card_diagSpace (T : Type*) [Group T] [Finite T] (k : ℕ) (hk : 1 ≤ k) :
    Nat.card (DiagSpace T k) = Nat.card T ^ (k - 1) := by
  rw [Nat.card_congr (diagSpaceEquiv T k hk)]
  simp [Nat.card_fun, Nat.card_eq_fintype_card]

theorem diagSpace_mk_eq_mk_iff {T : Type*} [Group T] {k : ℕ} (x y : Fin k → T) :
    (⟦x⟧ : DiagSpace T k) = ⟦y⟧ ↔ ∃ d : T, ∀ i, y i = x i * d := by
  rw [Quotient.eq]
  rw [QuotientGroup.leftRel_apply]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun i => ?_⟩
    have h := congrFun hd i
    simp only [Pi.mul_apply, Pi.inv_apply] at h
    have h' := congrArg (x i * ·) h
    simpa [mul_assoc] using h'
  · rintro ⟨d, hd⟩
    refine ⟨d, funext fun i => ?_⟩
    simp only [Pi.mul_apply, Pi.inv_apply, hd i]
    group

/-- The normal core `N = T^k : A_k` inside `sdTop T k`. -/
def sdNormalCore (T : Type*) [Group T] (k : ℕ) : Subgroup (Perm (DiagSpace T k)) where
  carrier := {π | ∃ (t : Fin k → T) (τ : Perm (Fin k)), τ ∈ alternatingGroup (Fin k) ∧
    π = sdPerm t (MulEquiv.refl T) τ}
  one_mem' := ⟨1, 1, (alternatingGroup (Fin k)).one_mem, Equiv.ext fun q =>
    Quotient.inductionOn q fun x => congrArg Quotient.mk'' (by ext i; simp)⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, τ₁, hτ₁, rfl⟩ ⟨t₂, τ₂, hτ₂, rfl⟩
    refine ⟨fun i => t₁ i * t₂ (τ₁⁻¹ i), τ₁ * τ₂, (alternatingGroup (Fin k)).mul_mem hτ₁ hτ₂,
      Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    simp [Perm.mul_apply, mul_inv_rev, mul_assoc]
  inv_mem' := by
    rintro _ ⟨t, τ, hτ, rfl⟩
    refine ⟨fun i => (t (τ i))⁻¹, τ⁻¹, (alternatingGroup (Fin k)).inv_mem hτ,
      Equiv.ext fun q => Quotient.inductionOn q fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq]
    simp [mul_inv_cancel_left]

theorem sdSocle_le_sdNormalCore (T : Type*) [Group T] (k : ℕ) :
    sdSocle T k ≤ sdNormalCore T k := by
  rintro _ ⟨t, rfl⟩
  exact ⟨t, 1, (alternatingGroup (Fin k)).one_mem, rfl⟩

theorem sdNormalCore_le_sdTop (T : Type*) [Group T] (k : ℕ) :
    sdNormalCore T k ≤ sdTop T k := by
  rintro _ ⟨t, τ, -, rfl⟩
  exact ⟨t, MulEquiv.refl T, τ, rfl⟩

theorem sdPerm_mul {T : Type*} [Group T] {k : ℕ} (t₁ t₂ : Fin k → T) (α₁ α₂ : T ≃* T)
    (τ₁ τ₂ : Perm (Fin k)) :
    sdPerm t₁ α₁ τ₁ * sdPerm t₂ α₂ τ₂ =
      sdPerm (fun i => t₁ i * α₁ (t₂ (τ₁⁻¹ i))) (α₂.trans α₁) (τ₁ * τ₂) := by
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [Perm.mul_apply, sdPerm_mk, MulEquiv.trans_apply, mul_inv_rev, map_mul, mul_assoc]

theorem sdPerm_inv {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) :
    (sdPerm t α τ)⁻¹ = sdPerm (fun i => α.symm (t (τ i))⁻¹) α.symm τ⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [sdPerm_mul]
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [sdPerm_mk, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, mul_inv_cancel,
      Perm.one_apply]
    congr 1; funext i; simp

theorem sdPerm_conj_sdNormalCore {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) {π : Perm (DiagSpace T k)} (hπ : π ∈ sdNormalCore T k) :
    sdPerm t α τ * π * (sdPerm t α τ)⁻¹ ∈ sdNormalCore T k := by
  obtain ⟨s, σ, hσ, rfl⟩ := hπ
  rw [sdPerm_inv, sdPerm_mul, sdPerm_mul]
  have hσ' : τ * σ * τ⁻¹ ∈ alternatingGroup (Fin k) :=
    (inferInstance : (alternatingGroup (Fin k)).Normal).conj_mem σ hσ τ
  refine ⟨fun i => t i * α (s (τ⁻¹ i)) * (t ((τ * σ * τ⁻¹)⁻¹ i))⁻¹,
    τ * σ * τ⁻¹, hσ', ?_⟩
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [sdPerm_mk, MulEquiv.trans_apply, MulEquiv.refl_apply, map_inv, mul_inv_rev,
      inv_inv, MulEquiv.apply_symm_apply]
    congr 1

theorem sdNormalCore_normal_of_le_sdTop {T : Type*} [Group T] {k : ℕ}
    {G' : Subgroup (Perm (DiagSpace T k))} (hG' : G' ≤ sdTop T k) :
    ((sdNormalCore T k).subgroupOf G').Normal := by
  refine ⟨fun ⟨n, hnG⟩ hn ⟨g, hgG⟩ => ?_⟩
  obtain ⟨t, α, τ, hgt⟩ := hG' hgG
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  change (g * n * g⁻¹) ∈ sdNormalCore T k
  rw [hgt]
  exact sdPerm_conj_sdNormalCore t α τ hn

/-- The right-coset quotient `DiagSpace T k` absorbs `innAut T` into `t`:
`sdPerm t (α * innAutHom T d) τ = sdPerm (fun i => t i * α d) α τ`. -/
theorem sdPerm_comp_innAut {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : MulAut T)
    (d : T) (τ : Perm (Fin k)) :
    sdPerm t (α * innAutHom T d) τ = sdPerm (fun i => t i * α d) α τ := by
  ext q
  induction q using Quotient.inductionOn with
  | h x =>
    simp only [sdPerm_mk]
    rw [diagSpace_mk_eq_mk_iff]
    refine ⟨α d, fun i => ?_⟩
    have hmul : (α * innAutHom T d) (x (τ⁻¹ i)) = α d * α (x (τ⁻¹ i)) * (α d)⁻¹ := by
      change α (d * x (τ⁻¹ i) * d⁻¹) = _
      simp [map_mul, map_inv]
    rw [hmul]
    simp [mul_assoc]

theorem card_sdTop_le (T : Type*) [Group T] [Finite T] (k : ℕ) :
    Nat.card (sdTop T k) ≤
      Nat.card T ^ k * Nat.card (MulAut T ⧸ innAut T) * Nat.factorial k := by
  let f : (Fin k → T) × (MulAut T ⧸ innAut T) × Perm (Fin k) → sdTop T k := fun p =>
    ⟨sdPerm p.1 p.2.1.out p.2.2, ⟨p.1, p.2.1.out, p.2.2, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨π, t, α, τ, rfl⟩
    let q : MulAut T ⧸ innAut T := QuotientGroup.mk α
    have hmem : q.out⁻¹ * α ∈ innAut T := by
      rw [← QuotientGroup.eq]
      exact Quotient.out_eq q
    obtain ⟨d, hd⟩ := hmem
    have hα : α = q.out * innAutHom T d := by
      calc α = q.out * (q.out⁻¹ * α) := by group
        _ = q.out * innAutHom T d := by rw [hd]
    refine ⟨(fun i => t i * q.out d, q, τ), Subtype.ext ?_⟩
    change sdPerm (fun i => t i * q.out d) q.out τ = sdPerm t α τ
    rw [hα, sdPerm_comp_innAut]
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_surjective f hsurj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_perm] at hle
  have hfin : Nat.card (Fin k) = k := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hfin] at hle
  simpa [mul_assoc] using hle

/-- Uniqueness of the `S_k` component of `sdPerm t α τ` for `3 ≤ k` and nontrivial `T`. -/
theorem sdPerm_eq_sdPerm_perm_eq {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 3 ≤ k)
    {t₁ t₂ : Fin k → T} {α₁ α₂ : MulAut T} {τ₁ τ₂ : Perm (Fin k)}
    (heq : sdPerm t₁ α₁ τ₁ = sdPerm t₂ α₂ τ₂) : τ₁ = τ₂ := by
  by_contra hne
  have hinv := congrArg (· * (sdPerm t₂ α₂ τ₂)⁻¹) heq
  rw [mul_inv_cancel, sdPerm_inv, sdPerm_mul] at hinv
  let t : Fin k → T := fun i => t₁ i * α₁ (α₂.symm (t₂ (τ₂ (τ₁⁻¹ i)))⁻¹)
  let α : MulAut T := α₂.symm.trans α₁
  let τ : Perm (Fin k) := τ₁ * τ₂⁻¹
  have hτ : τ ≠ 1 := fun h => hne (mul_inv_eq_one.1 h)
  have hτinv : τ⁻¹ ≠ 1 := by simp [hτ]
  obtain ⟨j, hj⟩ : ∃ j : Fin k, τ⁻¹ j ≠ j := by
    by_contra hall
    push Not at hall
    exact hτinv (Equiv.ext hall)
  have hex_u : ∃ u₀ : Fin k, u₀ ≠ j ∧ u₀ ≠ τ⁻¹ j := by
    have hcard : ({j, τ⁻¹ j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      have h2 : ({j, τ⁻¹ j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₀
    exact ⟨u₀, hu₀.1, hu₀.2⟩
  obtain ⟨u₀, hu₀j, hu₀τ⟩ := hex_u
  obtain ⟨c, hc⟩ := exists_ne (1 : T)
  have h1 := congrArg (· (⟦1⟧ : DiagSpace T k)) hinv
  simp only [Perm.one_apply, sdPerm_mk, Pi.one_apply, map_one, mul_one] at h1
  change (⟦t⟧ : DiagSpace T k) = ⟦1⟧ at h1
  rw [diagSpace_mk_eq_mk_iff] at h1
  obtain ⟨d₀, hd₀⟩ := h1
  have htconst : ∀ i, t i = d₀⁻¹ := fun i => by
    have hi := hd₀ i
    simp only [Pi.one_apply] at hi
    exact eq_inv_of_mul_eq_one_left hi.symm
  have hx := congrArg (· (⟦coordElem (τ⁻¹ j) c⟧ : DiagSpace T k)) hinv
  simp only [Perm.one_apply, sdPerm_mk] at hx
  rw [diagSpace_mk_eq_mk_iff] at hx
  obtain ⟨d, hd⟩ := hx
  have hdu₀ := hd u₀
  have hdj := hd j
  have hτu₀ : τ⁻¹ u₀ ≠ τ⁻¹ j := fun h => hu₀j (τ⁻¹.injective h)
  change coordElem (τ⁻¹ j) c u₀ = t u₀ * α (coordElem (τ⁻¹ j) c (τ⁻¹ u₀)) * d at hdu₀
  change coordElem (τ⁻¹ j) c j = t j * α (coordElem (τ⁻¹ j) c (τ⁻¹ j)) * d at hdj
  rw [coordElem_apply_ne hu₀τ, coordElem_apply_ne hτu₀, htconst u₀, map_one, mul_one] at hdu₀
  rw [coordElem_apply_ne (Ne.symm hj), coordElem_apply_self, htconst j] at hdj
  have hαc : α c = 1 := by
    have h' : d₀⁻¹ * α c * d = d₀⁻¹ * d := hdj.symm.trans hdu₀
    exact mul_left_cancel (a := d₀⁻¹) (by simpa [mul_assoc] using mul_right_cancel h')
  exact hc (α.injective (hαc.trans (map_one α).symm))

/-- Coordinate projection `sdTop T k →* Perm (Fin k)` (`sdPerm t α τ ↦ τ`). -/
def sdTopProj (T : Type*) [Group T] [Nontrivial T] (k : ℕ) (hk : 3 ≤ k) :
    sdTop T k →* Perm (Fin k) where
  toFun g := Classical.choose g.2.choose_spec.choose_spec
  map_one' := by
    have h1 : (1 : sdTop T k).1 = sdPerm (1 : Fin k → T) (MulEquiv.refl T) 1 := by
      ext q
      induction q using Quotient.inductionOn with
      | h x => simp
    have hspec := Classical.choose_spec (1 : sdTop T k).2.choose_spec.choose_spec
    exact sdPerm_eq_sdPerm_perm_eq hk (hspec.symm.trans h1)
  map_mul' g₁ g₂ := by
    have hg₁ := Classical.choose_spec g₁.2.choose_spec.choose_spec
    have hg₂ := Classical.choose_spec g₂.2.choose_spec.choose_spec
    have hmul := Classical.choose_spec (g₁ * g₂).2.choose_spec.choose_spec
    have hprod : (g₁ * g₂).1 = sdPerm
        (fun i => Classical.choose g₁.2 i * (Classical.choose g₁.2.choose_spec)
          (Classical.choose g₂.2 ((Classical.choose g₁.2.choose_spec.choose_spec)⁻¹ i)))
        ((Classical.choose g₂.2.choose_spec).trans (Classical.choose g₁.2.choose_spec))
        (Classical.choose g₁.2.choose_spec.choose_spec *
          Classical.choose g₂.2.choose_spec.choose_spec) := by
      change g₁.1 * g₂.1 = _
      conv_lhs => rw [hg₁, hg₂, sdPerm_mul]
    exact sdPerm_eq_sdPerm_perm_eq hk (hmul.symm.trans hprod)

theorem sdTopProj_apply {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 3 ≤ k)
    (t : Fin k → T) (α : MulAut T) (τ : Perm (Fin k)) :
    sdTopProj T k hk ⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ = τ := by
  have hspec := Classical.choose_spec
    (⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ : sdTop T k).2.choose_spec.choose_spec
  exact sdPerm_eq_sdPerm_perm_eq hk hspec.symm

theorem card_ker_sdTopProj_le (T : Type*) [Group T] [Finite T] [Nontrivial T] (k : ℕ) (hk : 3 ≤ k) :
    Nat.card (sdTopProj T k hk).ker ≤ Nat.card T ^ k * Nat.card (MulAut T ⧸ innAut T) := by
  let f : (Fin k → T) × (MulAut T ⧸ innAut T) → (sdTopProj T k hk).ker := fun p =>
    ⟨⟨sdPerm p.1 p.2.out 1, ⟨p.1, p.2.out, 1, rfl⟩⟩, by
      rw [MonoidHom.mem_ker, sdTopProj_apply]⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨π, ⟨t, α, τ, rfl⟩⟩, hker⟩
    rw [MonoidHom.mem_ker, sdTopProj_apply] at hker
    subst hker
    let q : MulAut T ⧸ innAut T := QuotientGroup.mk α
    have hmem : q.out⁻¹ * α ∈ innAut T := by
      rw [← QuotientGroup.eq]; exact Quotient.out_eq q
    obtain ⟨d, hd⟩ := hmem
    have hα : α = q.out * innAutHom T d := by
      calc α = q.out * (q.out⁻¹ * α) := by group
        _ = q.out * innAutHom T d := by rw [hd]
    refine ⟨(fun i => t i * q.out d, q), Subtype.ext (Subtype.ext ?_)⟩
    dsimp only [f]
    rw [hα, sdPerm_comp_innAut]
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_surjective f hsurj
  rw [Nat.card_prod, Nat.card_fun] at hle
  have hfin : Nat.card (Fin k) = k := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rwa [hfin] at hle

private theorem four_mul_log2_add_one_lt_self {n : ℕ} (hn : 60 ≤ n) :
    4 * (Nat.log 2 n + 1) < n := by
  by_cases h64 : n < 64
  · have hlog : Nat.log 2 n = 5 := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by norm_num; omega))
      · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
    rw [hlog]
    omega
  · have h6 : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hpow : 4 * (Nat.log 2 n + 1) < 2 ^ Nat.log 2 n := by
      have hex : ∀ m : ℕ, 6 ≤ m → 4 * (m + 1) < 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h2 : 64 ≤ 2 ^ m := (by norm_num : 64 = 2 ^ 6).trans_le (Nat.pow_le_pow_right (by norm_num) hm)
          rw [pow_succ']
          omega
      exact hex _ h6
    exact hpow.trans_le (Nat.pow_log_le_self 2 (by omega))

theorem card_out_mul_two_lt_card_T (hKohl : KohlOutBound) {T : Type} [Group T] [Finite T]
    (hS : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x) :
    60 ≤ Nat.card T ∧ 2 * Nat.card (MulAut T ⧸ innAut T) < Nat.card T := by
  obtain ⟨h60, -, hOut⟩ := hKohl T hS hNonab
  set t := Nat.card T
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hlt_pow : (t : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) t
  have hlog_lt : Real.logb 2 (t : ℝ) < ((Nat.log 2 t + 1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) ht_pos, Real.rpow_natCast]
    exact hlt_pow
  have hOut_nat : Nat.card (MulAut T ⧸ innAut T) < 2 * (Nat.log 2 t + 1) := by
    have hltR : (Nat.card (MulAut T ⧸ innAut T) : ℝ) < ((2 * (Nat.log 2 t + 1) : ℕ) : ℝ) := by
      push_cast at hlog_lt ⊢
      linarith
    exact_mod_cast hltR
  have h4 := four_mul_log2_add_one_lt_self h60
  exact ⟨h60, by omega⟩

private theorem sixty_pow_two_sub_gt_four_pow {k : ℕ} (hk : 3 ≤ k) :
    4 ^ k < 60 ^ (2 * (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  induction m with
  | zero => norm_num
  | succ m ih =>
    have e1 : 4 ^ (m + 1 + 3) = 4 * 4 ^ (m + 3) := by ring
    have e2 : 60 ^ (2 * (m + 1 + 3 - 1)) = 3600 * 60 ^ (2 * (m + 3 - 1)) := by
      have : 2 * (m + 1 + 3 - 1) = 2 * (m + 3 - 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [e1, e2]
    calc 4 * 4 ^ (m + 3) < 4 * 60 ^ (2 * (m + 3 - 1)) := Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)
      _ ≤ 3600 * 60 ^ (2 * (m + 3 - 1)) := Nat.mul_le_mul_right _ (by omega)

/-- If `G' ≤ sdTop T k` acts preprimitively on `DiagSpace T k` (`3 ≤ k`, `Nontrivial T`), then
its coordinate projection `P ≤ Perm (Fin k)` acts preprimitively on `Fin k`. -/
theorem sd_prim_top_of_prim {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 3 ≤ k)
    {G' : Subgroup (Perm (DiagSpace T k))} (hG' : G' ≤ sdTop T k)
    (hprim : IsPreprimitive G' (DiagSpace T k)) :
    IsPreprimitive ((G'.subgroupOf (sdTop T k)).map (sdTopProj T k hk)) (Fin k) := by
  let P := (G'.subgroupOf (sdTop T k)).map (sdTopProj T k hk)
  have hblock_to_G : ∀ (r : Fin k → Fin k → Prop),
      Equivalence r →
      (∃ i₀ j₀, ¬ r i₀ j₀) →
      (∃ i₁ j₁, i₁ ≠ j₁ ∧ r i₁ j₁) →
      (∀ τ ∈ P, ∀ i j, r i j ↔ r (τ i) (τ j)) →
      False := by
    intro r hr ⟨i₀, j₀, hr0⟩ ⟨i₁, j₁, hij1, hr1⟩ hinv
    classical
    let R : DiagSpace T k → DiagSpace T k → Prop := fun q₁ q₂ =>
      Quotient.liftOn₂ q₁ q₂ (fun x y => ∀ i j, r i j → x i * (x j)⁻¹ = y i * (y j)⁻¹) (by
        intro x₁ y₁ x₂ y₂ hx hy
        change (QuotientGroup.leftRel (diagSub T k)) x₁ x₂ at hx
        change (QuotientGroup.leftRel (diagSub T k)) y₁ y₂ at hy
        rw [QuotientGroup.leftRel_apply] at hx hy
        obtain ⟨dx, hdx⟩ := hx
        obtain ⟨dy, hdy⟩ := hy
        have hx' : ∀ i, x₂ i = x₁ i * dx := fun i => by
          have h := congrFun hdx i
          simp only [Pi.mul_apply, Pi.inv_apply] at h
          simpa [mul_assoc] using congrArg (x₁ i * ·) h
        have hy' : ∀ i, y₂ i = y₁ i * dy := fun i => by
          have h := congrFun hdy i
          simp only [Pi.mul_apply, Pi.inv_apply] at h
          simpa [mul_assoc] using congrArg (y₁ i * ·) h
        apply propext
        refine forall₂_congr fun i j => imp_congr_right fun _ => ?_
        rw [hx' i, hx' j, hy' i, hy' j]
        simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left])
    have hR_refl : ∀ q, R q q := fun q => Quotient.inductionOn q fun x _ _ _ => rfl
    have hR_symm : ∀ {q₁ q₂}, R q₁ q₂ → R q₂ q₁ := fun {q₁ q₂} h =>
      Quotient.inductionOn₂ q₁ q₂ (fun x y hxy i j hij => (hxy i j hij).symm) h
    have hR_trans : ∀ {q₁ q₂ q₃}, R q₁ q₂ → R q₂ q₃ → R q₁ q₃ := fun {q₁ q₂ q₃} h₁ h₂ =>
      Quotient.inductionOn₃ q₁ q₂ q₃
        (fun x y z hxy hyz i j hij => (hxy i j hij).trans (hyz i j hij)) h₁ h₂
    have hR_inv : ∀ g ∈ G', ∀ q₁ q₂, R q₁ q₂ ↔ R (g q₁) (g q₂) := by
      intro g hg q₁ q₂
      obtain ⟨t, α, τ, hgt⟩ := hG' hg
      have hτP : τ ∈ P := by
        refine ⟨⟨g, hG' hg⟩, hg, ?_⟩
        have heq : (⟨g, hG' hg⟩ : sdTop T k) = ⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ :=
          Subtype.ext hgt
        rw [heq, sdTopProj_apply]
      induction q₁ using Quotient.inductionOn with
      | h x =>
        induction q₂ using Quotient.inductionOn with
        | h y =>
          change (∀ i j, r i j → x i * (x j)⁻¹ = y i * (y j)⁻¹) ↔ _
          rw [hgt, sdPerm_mk, sdPerm_mk]
          change _ ↔ ∀ i j, r i j →
            (t i * α (x (τ⁻¹ i))) * (t j * α (x (τ⁻¹ j)))⁻¹ =
              (t i * α (y (τ⁻¹ i))) * (t j * α (y (τ⁻¹ j)))⁻¹
          constructor
          · intro h i j hij
            have hij' : r (τ⁻¹ i) (τ⁻¹ j) := by
              rw [hinv τ hτP (τ⁻¹ i) (τ⁻¹ j)]
              simpa using hij
            have hxy := h (τ⁻¹ i) (τ⁻¹ j) hij'
            have hα : α (x (τ⁻¹ i)) * (α (x (τ⁻¹ j)))⁻¹ = α (y (τ⁻¹ i)) * (α (y (τ⁻¹ j)))⁻¹ := by
              rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, hxy]
            calc (t i * α (x (τ⁻¹ i))) * (t j * α (x (τ⁻¹ j)))⁻¹
                = t i * (α (x (τ⁻¹ i)) * (α (x (τ⁻¹ j)))⁻¹) * (t j)⁻¹ := by group
              _ = t i * (α (y (τ⁻¹ i)) * (α (y (τ⁻¹ j)))⁻¹) * (t j)⁻¹ := by rw [hα]
              _ = (t i * α (y (τ⁻¹ i))) * (t j * α (y (τ⁻¹ j)))⁻¹ := by group
          · intro h i j hij
            have hij' : r (τ i) (τ j) := (hinv τ hτP i j).1 hij
            have hxy := h (τ i) (τ j) hij'
            have hτi : τ⁻¹ (τ i) = i := τ.left_inv i
            have hτj : τ⁻¹ (τ j) = j := τ.left_inv j
            rw [hτi, hτj] at hxy
            have hcancel1 : α (x i) * (α (x j))⁻¹ = α (y i) * (α (y j))⁻¹ := by
              have h1 := congrArg (fun z => (t (τ i))⁻¹ * z * t (τ j)) hxy
              simpa [mul_assoc] using h1
            have hcancel2 : α (x i * (x j)⁻¹) = α (y i * (y j)⁻¹) := by
              simpa [map_mul, map_inv] using hcancel1
            exact α.injective hcancel2
    let B : Set (DiagSpace T k) := {q | R (⟦1⟧ : DiagSpace T k) q}
    have hB_block : MulAction.IsBlock G' B := by
      rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
      rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ⟨z, hz₁, hz₂⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
      have h1 : R (g₁ (⟦1⟧ : DiagSpace T k)) z := by
        have := (hR_inv g₁ hg₁ (⟦1⟧) (g₁⁻¹ z)).1 hz₁
        rwa [perm_apply_inv_self] at this
      have h2 : R (g₂ (⟦1⟧ : DiagSpace T k)) z := by
        have := (hR_inv g₂ hg₂ (⟦1⟧) (g₂⁻¹ z)).1 hz₂
        rwa [perm_apply_inv_self] at this
      have h12 : R (g₁ (⟦1⟧ : DiagSpace T k)) (g₂ (⟦1⟧ : DiagSpace T k)) :=
        hR_trans h1 (hR_symm h2)
      ext w
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      change R (⟦1⟧ : DiagSpace T k) (g₁⁻¹ w) ↔ R (⟦1⟧ : DiagSpace T k) (g₂⁻¹ w)
      constructor
      · intro hw
        have hw1 : R (g₁ (⟦1⟧ : DiagSpace T k)) w := by
          have := (hR_inv g₁ hg₁ (⟦1⟧) (g₁⁻¹ w)).1 hw
          rwa [perm_apply_inv_self] at this
        have hw2 : R (g₂ (⟦1⟧ : DiagSpace T k)) w := hR_trans (hR_symm h12) hw1
        have h := (hR_inv g₂ hg₂ (⟦1⟧) (g₂⁻¹ w)).2
        rw [perm_apply_inv_self] at h
        exact h hw2
      · intro hw
        have hw2 : R (g₂ (⟦1⟧ : DiagSpace T k)) w := by
          have := (hR_inv g₂ hg₂ (⟦1⟧) (g₂⁻¹ w)).1 hw
          rwa [perm_apply_inv_self] at this
        have hw1 : R (g₁ (⟦1⟧ : DiagSpace T k)) w := hR_trans h12 hw2
        have h := (hR_inv g₁ hg₁ (⟦1⟧) (g₁⁻¹ w)).2
        rw [perm_apply_inv_self] at h
        exact h hw1
    obtain ⟨c, hc⟩ := exists_ne (1 : T)
    let q_in : DiagSpace T k := ⟦fun i => if r i i₀ then c else 1⟧
    have hq_in : q_in ∈ B := by
      intro i j hij
      simp only [Pi.one_apply, mul_one, inv_one]
      have hiff : r i i₀ ↔ r j i₀ := ⟨fun h => hr.trans (hr.symm hij) h, fun h => hr.trans hij h⟩
      by_cases hi : r i i₀
      · have hj : r j i₀ := hiff.1 hi
        simp [hi, hj]
      · have hj : ¬ r j i₀ := fun h => hi (hiff.2 h)
        simp [hi, hj]
    have hq_ne : q_in ≠ (⟦1⟧ : DiagSpace T k) := by
      intro heq
      rw [diagSpace_mk_eq_mk_iff] at heq
      obtain ⟨d, hd⟩ := heq
      have h1 := hd i₀
      have h2 := hd j₀
      have hrji : ¬ r j₀ i₀ := fun h => hr0 (hr.symm h)
      simp only [Pi.one_apply, hr.refl i₀, ↓reduceIte, hrji, one_mul] at h1 h2
      exact hc (mul_right_cancel (b := d) (by simpa using h1.symm.trans h2))
    let q_out : DiagSpace T k := ⟦coordElem i₁ c⟧
    have hq_out : q_out ∉ B := by
      intro hmem
      have h := hmem i₁ j₁ hr1
      simp only [Pi.one_apply, mul_one, inv_one, coordElem_apply_self,
        coordElem_apply_ne hij1.symm] at h
      exact hc h.symm
    rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
    · have h1B : (⟦1⟧ : DiagSpace T k) ∈ B := hR_refl (⟦1⟧ : DiagSpace T k)
      exact hq_ne (hsub hq_in h1B)
    · exact hq_out (huniv ▸ Set.mem_univ q_out)
  by_contra hnot
  by_cases htr : MulAction.IsPretransitive P (Fin k)
  · have hex_nt : ∃ B : Set (Fin k), MulAction.IsBlock P B ∧ ¬ IsTrivialBlock B := by
      by_contra hall
      push Not at hall
      exact hnot ⟨fun {B} hB => hall B hB⟩
    obtain ⟨B, hB, hB_nt⟩ := hex_nt
    have hB_nontriv : (∃ x₀ ∈ B, ∃ x₁ ∈ B, x₀ ≠ x₁) ∧ B ≠ Set.univ := by
      by_cases hsub : B.Subsingleton
      · exfalso; exact hB_nt (Or.inl hsub)
      · rw [Set.not_subsingleton_iff] at hsub
        obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hsub
        refine ⟨⟨x₀, hx₀, x₁, hx₁, hne⟩, fun huniv => hB_nt (Or.inr huniv)⟩
    obtain ⟨⟨x₀, hx₀, x₁, hx₁, hxne⟩, hB_univ⟩ := hB_nontriv
    have hex_out : ∃ y₀ : Fin k, y₀ ∉ B := by
      by_contra hall
      push Not at hall
      exact hB_univ (Set.eq_univ_iff_forall.2 hall)
    obtain ⟨y₀, hy₀⟩ := hex_out
    let r : Fin k → Fin k → Prop := fun i j => ∃ τ : P, i ∈ τ • B ∧ j ∈ τ • B
    have hr_equiv : Equivalence r := by
      refine ⟨fun i => ?_, fun ⟨τ, hi, hj⟩ => ⟨τ, hj, hi⟩, ?_⟩
      · obtain ⟨τ, hτ⟩ := htr.exists_smul_eq x₀ i
        refine ⟨τ, ?_, ?_⟩
        · rw [← hτ]; exact Set.smul_mem_smul_set (a := τ) hx₀
        · rw [← hτ]; exact Set.smul_mem_smul_set (a := τ) hx₀
      · rintro i j l ⟨τ₁, hi, hj₁⟩ ⟨τ₂, hj₂, hl⟩
        have heq := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB) ⟨j, hj₁, hj₂⟩
        exact ⟨τ₁, hi, heq ▸ hl⟩
    have hr0 : ¬ r x₀ y₀ := by
      rintro ⟨τ, hx, hy⟩
      have heq := (MulAction.isBlock_iff_smul_eq_smul_of_nonempty.1 hB)
        ⟨x₀, hx, show x₀ ∈ (1 : P) • B by rw [one_smul]; exact hx₀⟩
      have hy' : y₀ ∈ (1 : P) • B := heq ▸ hy
      rw [one_smul] at hy'
      exact hy₀ hy'
    have hr1 : x₀ ≠ x₁ ∧ r x₀ x₁ := ⟨hxne, ⟨1, by simpa using hx₀, by simpa using hx₁⟩⟩
    have hrinv : ∀ τ ∈ P, ∀ i j, r i j ↔ r (τ i) (τ j) := by
      intro τ hτ i j
      constructor
      · rintro ⟨σ, hi, hj⟩
        refine ⟨⟨τ, hτ⟩ * σ, ?_, ?_⟩
        · rw [mul_smul]; exact Set.smul_mem_smul_set (a := (⟨τ, hτ⟩ : P)) hi
        · rw [mul_smul]; exact Set.smul_mem_smul_set (a := (⟨τ, hτ⟩ : P)) hj
      · rintro ⟨σ, hi, hj⟩
        refine ⟨⟨τ, hτ⟩⁻¹ * σ, ?_, ?_⟩
        · rw [mul_smul]
          simpa [Subgroup.smul_def] using Set.smul_mem_smul_set (a := (⟨τ, hτ⟩ : P)⁻¹) hi
        · rw [mul_smul]
          simpa [Subgroup.smul_def] using Set.smul_mem_smul_set (a := (⟨τ, hτ⟩ : P)⁻¹) hj
    exact hblock_to_G r hr_equiv ⟨x₀, y₀, hr0⟩ ⟨x₀, x₁, hr1⟩ hrinv
  · classical
    let i₀ : Fin k := ⟨0, by omega⟩
    let I : Finset (Fin k) := Finset.univ.filter fun i => ∃ τ ∈ P, τ i₀ = i
    have hi₀ : i₀ ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, P.one_mem, rfl⟩
    have hex_out : ∃ j₀ : Fin k, j₀ ∉ I := by
      by_contra hall
      push Not at hall
      apply htr
      refine ⟨fun x y => ?_⟩
      have hx : x ∈ I := hall x
      have hy : y ∈ I := hall y
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      obtain ⟨τ₁, hτ₁, h1⟩ := hx
      obtain ⟨τ₂, hτ₂, h2⟩ := hy
      refine ⟨⟨τ₂ * τ₁⁻¹, P.mul_mem hτ₂ (P.inv_mem hτ₁)⟩, ?_⟩
      change (τ₂ * τ₁⁻¹) x = y
      simp [← h1, h2]
    obtain ⟨j₀, hj₀⟩ := hex_out
    have hge2 : ∃ i₁ j₁ : Fin k, i₁ ≠ j₁ ∧ (i₁ ∈ I ↔ j₁ ∈ I) := by
      by_cases hI : 2 ≤ I.card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
        exact ⟨a, b, hab, iff_of_true ha hb⟩
      · have hc : 2 ≤ (Finset.univ \ I).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ I).card)
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
        exact ⟨a, b, hab, iff_of_false ha hb⟩
    obtain ⟨i₁, j₁, hij1, hI1⟩ := hge2
    let r : Fin k → Fin k → Prop := fun i j => i ∈ I ↔ j ∈ I
    have hr_equiv : Equivalence r :=
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
    have hrinv : ∀ τ ∈ P, ∀ i j, r i j ↔ r (τ i) (τ j) := by
      intro τ hτ i j
      have hmem : ∀ u, τ u ∈ I ↔ u ∈ I := by
        intro u
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨σ, hσ, hsu⟩
          exact ⟨τ⁻¹ * σ, P.mul_mem (P.inv_mem hτ) hσ, by simp [hsu]⟩
        · rintro ⟨σ, hσ, hsu⟩
          exact ⟨τ * σ, P.mul_mem hτ hσ, by simp [hsu]⟩
      simp only [r, hmem]
    exact hblock_to_G r hr_equiv ⟨i₀, j₀, fun h => hj₀ (h.1 hi₀)⟩ ⟨i₁, j₁, hij1, hI1⟩ hrinv

/-- **Lemma A.1(1)**: If `G` is of type `SD` on `Ω` and `|G| > |Ω|^4`, then `k ≥ 3`,
`|T| ≥ 60`, `2 * |T| < k` (hence `k ≥ 121`), and `P` is a giant (`A_k ≤ P`). -/
theorem sd_threshold_of_card_gt (hPrimLit : PrimitiveLiterature)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : Subgroup (Perm Ω)}
    (hSD : IsSDType G) (hord : Fintype.card Ω ^ 4 < Nat.card G) :
    ∃ (T : Type) (_ : Group T) (_ : Fintype T) (_ : DecidableEq T) (k : ℕ),
      IsSimpleGroup T ∧ (∃ x y : T, x * y ≠ y * x) ∧ 60 ≤ Nat.card T ∧ 3 ≤ k ∧
      2 * Nat.card T < k ∧ 121 ≤ k ∧ Nat.card T ^ (k - 1) = Fintype.card Ω ∧
      ∃ ι : Ω ≃ DiagSpace T k,
        let G' := G.map (permCongrHom ι).toMonoidHom
        sdSocle T k ≤ G' ∧ G' ≤ sdTop T k ∧
        ∃ P : Subgroup (Perm (Fin k)), IsPreprimitive P (Fin k) ∧ IsGiant P ∧
          (∀ g ∈ G', ∃ τ ∈ P, ∃ (t : Fin k → T) (α : T ≃* T), g = sdPerm t α τ) ∧
          (∀ τ ∈ P, ∃ g ∈ G', ∃ (t : Fin k → T) (α : T ≃* T), g = sdPerm t α τ) := by
  obtain ⟨T, hGrp, hFin, hDec, k, hSimple, hNonab, hk2, ι, hSoc, hTop, P, hPprim, hP1, hP2⟩ := hSD
  let _ : Group T := hGrp
  let _ : Fintype T := hFin
  let _ : DecidableEq T := hDec
  obtain ⟨h60, hOut⟩ := card_out_mul_two_lt_card_T hPrimLit.kohl hSimple hNonab
  set t := Nat.card T
  have hcardΩ : Fintype.card Ω = t ^ (k - 1) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, card_diagSpace T k (by omega)]
  set G' := G.map (permCongrHom ι).toMonoidHom
  have hG'_card : Nat.card G' = Nat.card G :=
    Subgroup.card_map_of_injective (permCongrHom ι).injective
  have hn4 : t ^ (4 * (k - 1)) < Nat.card G' := by
    rw [mul_comm 4 (k - 1), pow_mul, ← hcardΩ, hG'_card]
    exact hord
  have hk3 : 3 ≤ k := by
    by_contra hklt
    have hk_eq : k = 2 := by omega
    subst hk_eq
    have htop_le := card_sdTop_le T 2
    have hG'_le : Nat.card G' ≤ Nat.card (sdTop T 2) := Subgroup.card_le_of_le hTop
    have hfac2 : Nat.factorial 2 = 2 := by decide
    have hbound : Nat.card G' < t ^ 3 := by
      have h1 : Nat.card G' ≤ t ^ 2 * (Nat.card (MulAut T ⧸ innAut T) * 2) := by
        calc Nat.card G' ≤ t ^ 2 * Nat.card (MulAut T ⧸ innAut T) * Nat.factorial 2 := hG'_le.trans htop_le
          _ = t ^ 2 * (Nat.card (MulAut T ⧸ innAut T) * 2) := by rw [hfac2]; ring
      have h2 : t ^ 2 * (Nat.card (MulAut T ⧸ innAut T) * 2) < t ^ 2 * t :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
      have h3 : t ^ 2 * t = t ^ 3 := by ring
      omega
    have ht3 : t ^ 3 ≤ t ^ (4 * (2 - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hnt : Nontrivial T := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    omega
  let π := sdTopProj T k hk3
  let P' := (G'.subgroupOf (sdTop T k)).map π
  have hP_eq : P' = P := by
    apply le_antisymm
    · rintro _ ⟨⟨g, hg_top⟩, hg, rfl⟩
      obtain ⟨τ, hτ, t', α', hge⟩ := hP1 g hg
      have heq : (⟨g, hg_top⟩ : sdTop T k) = ⟨sdPerm t' α' τ, ⟨t', α', τ, rfl⟩⟩ := Subtype.ext hge
      rwa [heq, sdTopProj_apply]
    · intro τ hτ
      obtain ⟨g, hg, t', α', hge⟩ := hP2 τ hτ
      refine ⟨⟨g, hTop hg⟩, hg, ?_⟩
      have heq : (⟨g, hTop hg⟩ : sdTop T k) = ⟨sdPerm t' α' τ, ⟨t', α', τ, rfl⟩⟩ := Subtype.ext hge
      rw [heq, sdTopProj_apply]
  -- Use `φ = (π.domRestrict (G'.subgroupOf (sdTop T k))).codRestrict P'`
  let φ : (G'.subgroupOf (sdTop T k)) →* P' :=
    (π.domRestrict (G'.subgroupOf (sdTop T k))).codRestrict P' fun x => ⟨x.1, x.2, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨τ, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hcard_G_sub : Nat.card (G'.subgroupOf (sdTop T k)) = Nat.card G' := by
    exact Nat.card_congr (Equiv.ofBijective
      (fun x : G'.subgroupOf (sdTop T k) => (⟨x.1.1, x.2⟩ : G'))
      ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : G' => z.1) h)),
       fun y => ⟨⟨⟨y.1, hTop y.2⟩, y.2⟩, rfl⟩⟩)
  have hcard_ker_le : Nat.card φ.ker ≤ Nat.card π.ker := by
    have hinj : Function.Injective (fun x : φ.ker => (⟨x.1.1, by
        have hx := x.2
        rw [MonoidHom.mem_ker] at hx
        exact congrArg (fun z : P' => z.1) hx⟩ : π.ker)) :=
      fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.1) h))
    exact Nat.card_le_card_of_injective _ hinj
  have hcard_prod : Nat.card G' = Nat.card P * Nat.card φ.ker := by
    rw [← hcard_G_sub, ← hP_eq]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card ((G'.subgroupOf (sdTop T k)) ⧸ φ.ker) = Nat.card P' :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rw [h2] at h1
    exact h1
  have hker_lt : Nat.card φ.ker < t ^ (k + 1) := by
    have hk1 : Nat.card π.ker ≤ t ^ k * Nat.card (MulAut T ⧸ innAut T) :=
      card_ker_sdTopProj_le T k hk3
    have h2 : t ^ k * Nat.card (MulAut T ⧸ innAut T) < t ^ k * t :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    have h3 : t ^ k * t = t ^ (k + 1) := by ring
    omega
  have hP_gt : t ^ (2 * (k - 1)) < Nat.card P := by
    by_contra hPle
    push Not at hPle
    have h1 : Nat.card P * Nat.card φ.ker < t ^ (2 * (k - 1)) * t ^ (k + 1) := by
      have hpos_ker : 0 < Nat.card φ.ker := Nat.card_pos
      calc Nat.card P * Nat.card φ.ker
          ≤ t ^ (2 * (k - 1)) * Nat.card φ.ker := Nat.mul_le_mul_right _ hPle
        _ < t ^ (2 * (k - 1)) * t ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hker_lt (Nat.pow_pos (by omega))
    have h2 : t ^ (2 * (k - 1)) * t ^ (k + 1) ≤ t ^ (4 * (k - 1)) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hP_gt_4 : 4 ^ k < Nat.card P := by
    have h4 : 4 ^ k < 60 ^ (2 * (k - 1)) := sixty_pow_two_sub_gt_four_pow hk3
    have h60p : 60 ^ (2 * (k - 1)) ≤ t ^ (2 * (k - 1)) := Nat.pow_le_pow_left h60 _
    omega
  have hP_giant : IsGiant P := by
    by_contra hng
    have hps := hPrimLit.praegerSaxl (Fin k) P (by rw [Fintype.card_fin]; omega) (hP_eq ▸ hPprim) hng
    rw [Fintype.card_fin] at hps
    omega
  have hP_le_fac : Nat.card P ≤ Nat.factorial k := by
    calc Nat.card P ≤ Nat.card (Perm (Fin k)) := Subgroup.card_le_card_group _
      _ = Nat.factorial k := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h2tk : 2 * t < k := sd_k_gt_two_T hk3 h60 (hP_gt.trans_le hP_le_fac)
  exact ⟨T, hGrp, hFin, hDec, k, hSimple, hNonab, h60, hk3, h2tk, by omega, hcardΩ.symm,
    ι, hSoc, hTop, P, hP_eq ▸ hPprim, hP_giant, hP1, hP2⟩

/-- **Lemma A.4**: Any preprimitive `G' ≤ sdTop T k` with `2 * |T| < k`, `|T| ≥ 60`,
and `|DiagSpace T k|^4 < |G'|` automatically contains `sdNormalCore T k = T^k : A_k`. -/
theorem sd_auto_normal_of_primitive (hPrimLit : PrimitiveLiterature)
    {T : Type} [Group T] [Finite T] [DecidableEq T]
    (hSimple : IsSimpleGroup T) (hNonab : ∃ x y : T, x * y ≠ y * x)
    {k : ℕ} (h2tk : 2 * Nat.card T < k)
    {G' : Subgroup (Perm (DiagSpace T k))}
    (hTop : G' ≤ sdTop T k)
    (hprim : IsPreprimitive G' (DiagSpace T k))
    (hord : Nat.card (DiagSpace T k) ^ 4 < Nat.card G') :
    sdNormalCore T k ≤ G' := by
  classical
  have _ : Fintype T := Fintype.ofFinite T
  obtain ⟨h60, hOut⟩ := card_out_mul_two_lt_card_T hPrimLit.kohl hSimple hNonab
  set t := Nat.card T
  have hk3 : 3 ≤ k := by omega
  have hnt : Nontrivial T := by
    rw [← Finite.one_lt_card_iff_nontrivial]; omega
  have hPprim : IsPreprimitive ((G'.subgroupOf (sdTop T k)).map (sdTopProj T k hk3)) (Fin k) :=
    sd_prim_top_of_prim hk3 hTop hprim
  let π := sdTopProj T k hk3
  let P := (G'.subgroupOf (sdTop T k)).map π
  -- Bound `|G'| > t^{4(k-1)}` to get `A_k ≤ P`
  have hcard_DS : Nat.card (DiagSpace T k) = t ^ (k - 1) := card_diagSpace T k (by omega)
  let φ : (G'.subgroupOf (sdTop T k)) →* P :=
    (π.domRestrict (G'.subgroupOf (sdTop T k))).codRestrict P fun x => ⟨x.1, x.2, rfl⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨τ, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hcard_G_sub : Nat.card (G'.subgroupOf (sdTop T k)) = Nat.card G' :=
    Nat.card_congr (Equiv.ofBijective (fun x : G'.subgroupOf (sdTop T k) => (⟨x.1.1, x.2⟩ : G'))
      ⟨fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : G' => z.1) h)),
       fun y => ⟨⟨⟨y.1, hTop y.2⟩, y.2⟩, rfl⟩⟩)
  have hcard_ker_le : Nat.card φ.ker ≤ Nat.card π.ker := by
    have hinj : Function.Injective (fun x : φ.ker => (⟨x.1.1, by
        have hx := x.2; rw [MonoidHom.mem_ker] at hx; exact congrArg (fun z : P => z.1) hx⟩ : π.ker)) :=
      fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => z.1) h))
    exact Nat.card_le_card_of_injective _ hinj
  have hcard_prod : Nat.card G' = Nat.card P * Nat.card φ.ker := by
    rw [← hcard_G_sub]
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card ((G'.subgroupOf (sdTop T k)) ⧸ φ.ker) = Nat.card P :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    rwa [h2] at h1
  have hker_lt : Nat.card φ.ker < t ^ (k + 1) := by
    have hk1 : Nat.card π.ker ≤ t ^ k * Nat.card (MulAut T ⧸ innAut T) :=
      card_ker_sdTopProj_le T k hk3
    have h2 : t ^ k * Nat.card (MulAut T ⧸ innAut T) < t ^ k * t :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    have h3 : t ^ k * t = t ^ (k + 1) := by ring
    omega
  have hP_gt : t ^ (2 * (k - 1)) < Nat.card P := by
    have hn4 : t ^ (4 * (k - 1)) < Nat.card G' := by
      rw [mul_comm 4 (k - 1), pow_mul, ← hcard_DS]
      exact hord
    by_contra hPle
    push Not at hPle
    have h1 : Nat.card P * Nat.card φ.ker < t ^ (2 * (k - 1)) * t ^ (k + 1) := by
      have : 0 < Nat.card φ.ker := Nat.card_pos
      calc Nat.card P * Nat.card φ.ker
          ≤ t ^ (2 * (k - 1)) * Nat.card φ.ker := Nat.mul_le_mul_right _ hPle
        _ < t ^ (2 * (k - 1)) * t ^ (k + 1) := Nat.mul_lt_mul_of_pos_left hker_lt (Nat.pow_pos (by omega))
    have h2 : t ^ (2 * (k - 1)) * t ^ (k + 1) ≤ t ^ (4 * (k - 1)) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hP_giant : alternatingGroup (Fin k) ≤ P := by
    have h4 : 4 ^ k < Nat.card P := by
      have := sixty_pow_two_sub_gt_four_pow hk3
      have := Nat.pow_le_pow_left h60 (2 * (k - 1))
      omega
    by_contra hng
    have hps := hPrimLit.praegerSaxl (Fin k) P (by rw [Fintype.card_fin]; omega) hPprim hng
    rw [Fintype.card_fin] at hps
    omega
  let K : Subgroup (Perm (DiagSpace T k)) := G' ⊓ sdSocle T k
  -- Construct `outProj : sdTop T k →* Out(T)` and `G₂ ≤ G' ∩ π⁻¹(A_k) ∩ outProj.ker` with `π(G₂) = A_k`.
  obtain ⟨outProj, outProj_apply, G₂, hG₂_le_G', hG₂_normal, hG₂_ker, hπG₂⟩ :
      ∃ (outProj : sdTop T k →* (MulAut T ⧸ innAut T)),
        (∀ (t : Fin k → T) (α : MulAut T) (τ : Perm (Fin k)),
          outProj ⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ = QuotientGroup.mk α) ∧
        ∃ G₂ : Subgroup (sdTop T k),
          G₂.map (sdTop T k).subtype ≤ G' ∧
          (G₂.map (sdTop T k).subtype |>.subgroupOf G').Normal ∧
          G₂ ≤ outProj.ker ∧
          (π.domRestrict G₂).range = alternatingGroup (Fin k) := by
    -- Let `E₁ := {g ∈ G' | π g ∈ A_k}`.
    -- Define `outHom : sdTop T k →* (MulAut T ⧸ innAut T)`?
    -- Wait: `sdPerm t α τ` has well-defined `α mod Inn(T)` because `sdPerm t₁ α₁ τ₁ = sdPerm t₂ α₂ τ₂`
    -- implies `α₁ * α₂⁻¹ ∈ Inn(T)`! Let's prove that directly when `K = ⊥` or in general!
    -- Actually, we can build `G₂` EVEN EASIER:
    -- Consider the commutator `E₂ := ⁅E₁, E₁⁆` where `E₁ := G' ⊓ (π⁻¹(A_k))`?
    -- Wait: `Out(T)` is SOLVABLE (`KohlOutBound`!), Wait: we don't even know `derivedSeries` length of `Out(T)`,
    -- OR we can prove `α mod Inn(T)` is well-defined on `sdTop T k`:
    -- Wait: on `sdTop T k`, `sdPerm t₁ α₁ τ₁ = sdPerm t₂ α₂ τ₂` implies `τ₁ = τ₂` (already proved!),
    -- and then `(t, α, 1)` fixes `⟦1⟧`? No, if `sdPerm t α 1 = 1`:
    -- `sdPerm t α 1 ⟦1⟧ = ⟦1⟧` gives `t i = t₀`, and for `x = coordElem i c` (`c ≠ 1`),
    -- `t₀ * α c = t₀ * c * d` and `t₀ = t₀ * d` (at `u ≠ i`), so `d = 1` and `α c = c`!
    -- Wait: `t₀ * α c = t₀ * c` means `α c = t₀⁻¹ * c * t₀`, i.e., `α = innAutHom T t₀⁻¹`!!
    -- OH!! `sdTop T k →* (MulAut T ⧸ innAut T)` IS A 10-LINE MONOID HOM!
    have hα_well : ∀ {t₁ t₂ : Fin k → T} {α₁ α₂ : MulAut T} {τ₁ τ₂ : Perm (Fin k)},
        sdPerm t₁ α₁ τ₁ = sdPerm t₂ α₂ τ₂ →
        (QuotientGroup.mk α₁ : MulAut T ⧸ innAut T) = QuotientGroup.mk α₂ := by
      intro t₁ t₂ α₁ α₂ τ₁ τ₂ heq
      have hτ := sdPerm_eq_sdPerm_perm_eq hk3 heq
      subst hτ
      have hinv := congrArg (· * (sdPerm t₂ α₂ τ₁)⁻¹) heq
      rw [mul_inv_cancel, sdPerm_inv, sdPerm_mul, mul_inv_cancel] at hinv
      let t := fun i => t₁ i * α₁ (α₂.symm (t₂ i)⁻¹)
      let α := α₁ * α₂⁻¹
      have h1 := congrArg (· (⟦1⟧ : DiagSpace T k)) hinv
      have hτi : ∀ i, τ₁ (τ₁⁻¹ i) = i := fun i => τ₁.apply_symm_apply i
      simp only [Perm.one_apply, sdPerm_mk, Pi.one_apply, map_one, mul_one, hτi] at h1
      change (⟦t⟧ : DiagSpace T k) = ⟦1⟧ at h1
      rw [diagSpace_mk_eq_mk_iff] at h1
      obtain ⟨d₀, hd₀⟩ := h1
      have htconst : ∀ i, t₁ i * (α₁ (α₂.symm (t₂ i)))⁻¹ = d₀⁻¹ := fun i => by
        have hi := hd₀ i; simp only [Pi.one_apply] at hi
        simpa [t, map_inv] using eq_inv_of_mul_eq_one_left hi.symm
      have hα_inn : ∀ c : T, α c = d₀ * c * d₀⁻¹ := fun c => by
        let i₀ : Fin k := ⟨0, by omega⟩
        let u₀ : Fin k := ⟨1, by omega⟩
        have hiu : u₀ ≠ i₀ := by simp [i₀, u₀, Fin.ext_iff]
        have hx := congrArg (· (⟦coordElem i₀ c⟧ : DiagSpace T k)) hinv
        simp only [Perm.one_apply, sdPerm_mk, _root_.inv_one, hτi] at hx
        rw [diagSpace_mk_eq_mk_iff] at hx
        obtain ⟨d, hd⟩ := hx
        have hdu := hd u₀
        have hdi := hd i₀
        have hdu' : (t₁ u₀ * (α₁ (α₂.symm (t₂ u₀)))⁻¹) * d = 1 := by
          simpa [coordElem_apply_ne hiu, map_one, mul_one, map_inv, mul_assoc] using hdu.symm
        rw [htconst u₀] at hdu'
        have hd_eq : d = d₀ := by
          have := congrArg (d₀ * ·) hdu'
          simpa [mul_assoc] using this
        have hdi' : (t₁ i₀ * (α₁ (α₂.symm (t₂ i₀)))⁻¹) * α c * d = c := by
          have hdi'' := hdi.symm
          simp only [coordElem_apply_self, map_inv] at hdi''
          simpa [mul_assoc, α] using hdi''
        rw [htconst i₀, hd_eq] at hdi'
        have h1' := congrArg (d₀ * · * d₀⁻¹) hdi'
        simpa [mul_assoc] using h1'
      have hmem : α₁ * α₂⁻¹ ∈ innAut T := ⟨d₀, by
        ext c
        exact (hα_inn c).symm⟩
      have hq : (QuotientGroup.mk (α₁ * α₂⁻¹) : MulAut T ⧸ innAut T) = 1 :=
        (QuotientGroup.eq_one_iff _).2 hmem
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at hq
      exact hq
    let outProj : sdTop T k →* (MulAut T ⧸ innAut T) :=
      { toFun := fun g => QuotientGroup.mk (Classical.choose g.2.choose_spec)
        map_one' := by
          have h1 : (1 : sdTop T k).1 = sdPerm (1 : Fin k → T) (MulEquiv.refl T) 1 := by
            ext q; induction q using Quotient.inductionOn with | h x => simp
          have hspec := Classical.choose_spec (Classical.choose_spec (1 : sdTop T k).2.choose_spec)
          have hq := hα_well (hspec.symm.trans h1)
          change QuotientGroup.mk (Classical.choose _) = (1 : MulAut T ⧸ innAut T)
          exact hq.trans (QuotientGroup.mk_one (N := innAut T))
        map_mul' := fun g₁ g₂ => by
          have hg₁ := Classical.choose_spec (Classical.choose_spec g₁.2.choose_spec)
          have hg₂ := Classical.choose_spec (Classical.choose_spec g₂.2.choose_spec)
          have hmul := Classical.choose_spec (Classical.choose_spec (g₁ * g₂).2.choose_spec)
          have hprod : ∃ t₀ τ₀, (g₁ * g₂).1 = sdPerm t₀
              ((Classical.choose g₂.2.choose_spec).trans (Classical.choose g₁.2.choose_spec)) τ₀ := by
            refine ⟨fun i => Exists.choose g₁.2 i * (Classical.choose g₁.2.choose_spec)
                (Exists.choose g₂.2 ((Classical.choose (Classical.choose_spec g₁.2.choose_spec))⁻¹ i)),
              Classical.choose (Classical.choose_spec g₁.2.choose_spec) *
                Classical.choose (Classical.choose_spec g₂.2.choose_spec), ?_⟩
            change g₁.1 * g₂.1 = _
            conv_lhs => rw [hg₁, hg₂]
            exact sdPerm_mul _ _ _ _ _ _
          obtain ⟨t₀, τ₀, ht0⟩ := hprod
          have heq := hα_well (hmul.symm.trans ht0)
          have htrans : (Classical.choose g₂.2.choose_spec).trans (Classical.choose g₁.2.choose_spec) =
              Classical.choose g₁.2.choose_spec * Classical.choose g₂.2.choose_spec := rfl
          rw [heq, htrans, QuotientGroup.mk_mul] }
    have outProj_apply : ∀ (t : Fin k → T) (α : MulAut T) (τ : Perm (Fin k)),
        outProj ⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ = QuotientGroup.mk α := fun t α τ => by
      have hspec := Classical.choose_spec (Classical.choose_spec
        (⟨sdPerm t α τ, ⟨t, α, τ, rfl⟩⟩ : sdTop T k).2.choose_spec)
      exact hα_well hspec.symm
    let G₁ : Subgroup (sdTop T k) := G'.subgroupOf (sdTop T k) ⊓ (alternatingGroup (Fin k)).comap π
    let G₂ : Subgroup (sdTop T k) := G₁ ⊓ outProj.ker
    have hG₂_le_G' : G₂.map (sdTop T k).subtype ≤ G' := by
      rintro x ⟨g, hg, rfl⟩; exact hg.1.1
    have hG₂_normal : (G₂.map (sdTop T k).subtype |>.subgroupOf G').Normal := by
      refine ⟨fun ⟨n, hnG⟩ hn ⟨g, hgG⟩ => ?_⟩
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      obtain ⟨n', hn', hne⟩ := hn
      have hg_top : g ∈ sdTop T k := hTop hgG
      let g' : sdTop T k := ⟨g, hg_top⟩
      refine ⟨g' * n' * g'⁻¹, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change g * n'.1 * g⁻¹ ∈ G'
        have hne' : n'.1 = n := hne
        rw [hne']
        exact G'.mul_mem (G'.mul_mem hgG hnG) (G'.inv_mem hgG)
      · change π (g' * n' * g'⁻¹) ∈ alternatingGroup (Fin k)
        rw [map_mul, map_mul, map_inv]
        exact (inferInstance : (alternatingGroup (Fin k)).Normal).conj_mem _ hn'.1.2 _
      · change outProj (g' * n' * g'⁻¹) = 1
        rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hn'.2]
        group
      · change g * n'.1 * g⁻¹ = g * n * g⁻¹
        have hne' : n'.1 = n := hne
        rw [hne']
    have hG₁_surj : (π.domRestrict G₁).range = alternatingGroup (Fin k) := by
      apply le_antisymm
      · rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hg.2
      · intro τ hτ
        have hτP : τ ∈ P := hP_giant hτ
        obtain ⟨g, hgG, hgτ⟩ := hτP
        exact ⟨⟨g, hgG, by change π g ∈ alternatingGroup (Fin k); rwa [hgτ]⟩, hgτ⟩
    have hπG₂ : (π.domRestrict G₂).range = alternatingGroup (Fin k) := by
      have hle : (π.domRestrict G₂).range ≤ alternatingGroup (Fin k) := by
        rintro _ ⟨⟨g, hg⟩, rfl⟩; exact hg.1.2
      have hnorm : ((π.domRestrict G₂).range.subgroupOf (alternatingGroup (Fin k))).Normal := by
        refine ⟨fun ⟨σ, hσA⟩ hmem ⟨τ, hτ⟩ => ?_⟩
        rw [Subgroup.mem_subgroupOf] at hmem ⊢
        obtain ⟨⟨g, hg⟩, hgs⟩ := hmem
        have hτ_mem : τ ∈ (π.domRestrict G₁).range := hG₁_surj.symm ▸ hτ
        obtain ⟨⟨g₁, hg₁⟩, hg₁τ⟩ := hτ_mem
        refine ⟨⟨g₁ * g * g₁⁻¹, ⟨G₁.mul_mem (G₁.mul_mem hg₁ hg.1) (G₁.inv_mem hg₁), ?_⟩⟩, ?_⟩
        · change outProj (g₁ * g * g₁⁻¹) = 1
          rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hg.2]
          group
        · change π (g₁ * g * g₁⁻¹) = τ * σ * τ⁻¹
          rw [map_mul, map_mul, map_inv]
          change π g₁ * (π.domRestrict G₂) ⟨g, hg⟩ * (π g₁)⁻¹ = _
          rw [hgs, show π g₁ = (π.domRestrict G₁) ⟨g₁, hg₁⟩ from rfl, hg₁τ]
      have h5 : 5 ≤ Nat.card (Fin k) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
      have hA_simp : IsSimpleGroup (alternatingGroup (Fin k)) :=
        alternatingGroup.isSimpleGroup h5
      have := hnorm
      rcases hA_simp.eq_bot_or_eq_top_of_normal
          ((π.domRestrict G₂).range.subgroupOf (alternatingGroup (Fin k))) with hbot | htop
      · exfalso
        have hidx : Nat.card (alternatingGroup (Fin k)) ≤ Nat.card (MulAut T ⧸ innAut T) := by
          let ψ : G₁ →* MulAut T ⧸ innAut T := outProj.domRestrict G₁
          have hker_sub : ψ.ker ≤ (π.domRestrict G₁).ker := by
            intro g hg
            have hg₂ : (g : sdTop T k) ∈ G₂ := ⟨g.2, hg⟩
            have hmem : (π.domRestrict G₂) ⟨g.1, hg₂⟩ ∈ (π.domRestrict G₂).range := ⟨⟨g.1, hg₂⟩, rfl⟩
            have h1 : (⟨(π.domRestrict G₂) ⟨g.1, hg₂⟩, hle hmem⟩ : alternatingGroup (Fin k)) ∈
                (π.domRestrict G₂).range.subgroupOf (alternatingGroup (Fin k)) := hmem
            rw [hbot, Subgroup.mem_bot] at h1
            exact Subtype.ext_iff.1 h1
          have hcard1 : Nat.card (alternatingGroup (Fin k)) ≤ Nat.card (G₁ ⧸ (π.domRestrict G₁).ker) := by
            have he := QuotientGroup.quotientKerEquivRange (π.domRestrict G₁)
            have hcard_eq : Nat.card (G₁ ⧸ (π.domRestrict G₁).ker) = Nat.card (π.domRestrict G₁).range :=
              Nat.card_congr he.toEquiv
            rw [hcard_eq, hG₁_surj]
          have hcard2 : Nat.card (G₁ ⧸ (π.domRestrict G₁).ker) ≤ Nat.card (G₁ ⧸ ψ.ker) := by
            let qmap : (G₁ ⧸ ψ.ker) → (G₁ ⧸ (π.domRestrict G₁).ker) :=
              QuotientGroup.lift ψ.ker ((QuotientGroup.mk' (π.domRestrict G₁).ker)) fun x hx =>
                (QuotientGroup.eq_one_iff _).2 (hker_sub hx)
            have hqsurj : Function.Surjective qmap := by
              intro y
              obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
              exact ⟨QuotientGroup.mk x, rfl⟩
            exact Nat.card_le_card_of_surjective qmap hqsurj
          have hcard3 : Nat.card (G₁ ⧸ ψ.ker) ≤ Nat.card (MulAut T ⧸ innAut T) := by
            have he := QuotientGroup.quotientKerEquivRange ψ
            rw [Nat.card_congr he.toEquiv]
            exact Subgroup.card_le_card_group _
          exact hcard1.trans (hcard2.trans hcard3)
        have hk5 : 5 ≤ k := by omega
        have hA_ge_k : k ≤ Nat.card (alternatingGroup (Fin k)) := by
          have hcardA : 2 * Nat.card (alternatingGroup (Fin k)) = Nat.factorial k := by
            let s₀ : Perm (Fin k) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
            have hs₀ : Equiv.Perm.sign s₀ = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
            have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ) := fun u => by
              rcases Int.units_eq_one_or u with rfl | rfl
              · exact ⟨1, by simp⟩
              · exact ⟨s₀, hs₀⟩
            have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup
              (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ).ker
            have he := QuotientGroup.quotientKerEquivOfSurjective
              (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ) hsurj
            rw [Nat.card_congr he.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card,
              Fintype.card_fin] at hq
            have h2z : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
            have hkerA : (Equiv.Perm.sign : Perm (Fin k) →* ℤˣ).ker = alternatingGroup (Fin k) := rfl
            rw [h2z, hkerA] at hq
            omega
          have hfact : 2 * k < Nat.factorial k := by
            have hgen : ∀ n : ℕ, 5 ≤ n → 2 * n < Nat.factorial n := fun n hn => by
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ m hm ih =>
                rw [Nat.factorial_succ]
                have hm6 : 6 ≤ m + 1 := by omega
                have h2m : 2 * (m + 1) < (m + 1) * (2 * m) := by nlinarith
                have hih : (m + 1) * (2 * m) < (m + 1) * Nat.factorial m :=
                  Nat.mul_lt_mul_of_pos_left ih (by omega)
                omega
            exact hgen k hk5
          omega
        omega
      · apply le_antisymm hle
        intro τ hτ
        have : (⟨τ, hτ⟩ : alternatingGroup (Fin k)) ∈
            (π.domRestrict G₂).range.subgroupOf (alternatingGroup (Fin k)) := by
          rw [htop]; exact Subgroup.mem_top _
        exact this
    exact ⟨outProj, outProj_apply, G₂, hG₂_le_G', hG₂_normal, fun _ hx => hx.2, hπG₂⟩
  have hex_lift : ∀ σ ∈ alternatingGroup (Fin k), ∃ cσ : Fin k → T,
      sdPerm cσ (MulEquiv.refl T) σ ∈ G₂.map (sdTop T k).subtype := by
    intro σ hσ
    have hmem : σ ∈ (π.domRestrict G₂).range := hπG₂.symm ▸ hσ
    obtain ⟨⟨g, hg⟩, hgs⟩ := hmem
    have hq1 : outProj g = 1 := hG₂_ker hg
    obtain ⟨t', α', τ', hge⟩ := g.2
    have hτ : τ' = σ := by
      have heq : g = ⟨sdPerm t' α' τ', ⟨t', α', τ', rfl⟩⟩ := Subtype.ext hge
      change π g = σ at hgs
      rwa [heq, sdTopProj_apply] at hgs
    have hout1 : QuotientGroup.mk α' = (1 : MulAut T ⧸ innAut T) := by
      have heq : g = ⟨sdPerm t' α' τ', ⟨t', α', τ', rfl⟩⟩ := Subtype.ext hge
      change outProj g = 1 at hq1
      rwa [heq, outProj_apply] at hq1
    rw [QuotientGroup.eq_one_iff] at hout1
    obtain ⟨d, hd⟩ := hout1
    have hα' : α' = (1 : MulAut T) * innAutHom T d := by rw [one_mul]; exact hd.symm
    refine ⟨fun i => t' i * d, ⟨g, hg, ?_⟩⟩
    change g.1 = _
    rw [hge, hτ, hα', sdPerm_comp_innAut]
    rfl
  have ht_unique : ∀ {t₁ t₂ : Fin k → T} {σ₁ σ₂ : Perm (Fin k)},
      sdPerm t₁ (MulEquiv.refl T) σ₁ = sdPerm t₂ (MulEquiv.refl T) σ₂ → t₁ = t₂ ∧ σ₁ = σ₂ := by
    intro t₁ t₂ σ₁ σ₂ heq
    have hσ := sdPerm_eq_sdPerm_perm_eq hk3 heq
    subst hσ
    refine ⟨?_, rfl⟩
    have hinv := congrArg (· * (sdPerm t₂ (MulEquiv.refl T) σ₁)⁻¹) heq
    rw [mul_inv_cancel, sdPerm_inv, sdPerm_mul] at hinv
    let t := fun i => t₁ i * (t₂ i)⁻¹
    have h1 := congrArg (· (⟦1⟧ : DiagSpace T k)) hinv
    have hσi : ∀ i, σ₁ (σ₁⁻¹ i) = i := fun i => σ₁.apply_symm_apply i
    simp only [Perm.one_apply, sdPerm_mk, MulEquiv.refl_apply, Pi.one_apply,
      hσi, map_one, mul_one] at h1
    change (⟦t⟧ : DiagSpace T k) = ⟦1⟧ at h1
    rw [diagSpace_mk_eq_mk_iff] at h1
    obtain ⟨d₀, hd₀⟩ := h1
    have htconst : ∀ i, t i = d₀⁻¹ := fun i => by
      have hi := hd₀ i; simp only [Pi.one_apply] at hi
      exact eq_inv_of_mul_eq_one_left hi.symm
    have hcenter : d₀⁻¹ ∈ Subgroup.center T := by
      rw [Subgroup.mem_center_iff]
      intro c
      let i₀ : Fin k := ⟨0, by omega⟩
      let u₀ : Fin k := ⟨1, by omega⟩
      have hiu : u₀ ≠ i₀ := by simp [i₀, u₀, Fin.ext_iff]
      have hx := congrArg (· (⟦coordElem i₀ c⟧ : DiagSpace T k)) hinv
      simp only [Perm.one_apply, sdPerm_mk, MulEquiv.refl_apply, _root_.inv_one, hσi] at hx
      rw [diagSpace_mk_eq_mk_iff] at hx
      obtain ⟨d, hd⟩ := hx
      have hdu := hd u₀
      have hdi := hd i₀
      have hdu' : (t₁ u₀ * (t₂ u₀)⁻¹) * d = 1 := by
        simpa [coordElem_apply_ne hiu, mul_one, mul_assoc] using hdu.symm
      change t u₀ * d = 1 at hdu'
      rw [htconst u₀] at hdu'
      have hd_eq : d = d₀ := by
        have := congrArg (d₀ * ·) hdu'
        simpa [mul_assoc] using this
      have hdi' : (t₁ i₀ * (t₂ i₀)⁻¹) * c * d = c := by
        simpa [coordElem_apply_self, mul_assoc] using hdi.symm
      change t i₀ * c * d = c at hdi'
      rw [htconst i₀, hd_eq] at hdi'
      have := congrArg (· * d₀⁻¹) hdi'
      simpa [mul_assoc] using this.symm
    have hZ : Subgroup.center T = ⊥ := by
      rcases hSimple.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
      · exact h
      · exfalso
        obtain ⟨x, y, hxy⟩ := hNonab
        have hx : x ∈ Subgroup.center T := h ▸ Subgroup.mem_top x
        exact hxy ((Subgroup.mem_center_iff.1 hx y).symm)
    have hd0 : d₀⁻¹ = 1 := by rw [hZ, Subgroup.mem_bot] at hcenter; exact hcenter
    funext i
    have hi := htconst i
    rw [hd0] at hi
    exact eq_of_mul_inv_eq_one hi
  -- Step 1: Show `K := G' ⊓ sdSocle T k ≠ ⊥`.
  have hK_ne_bot : K ≠ ⊥ := by
    intro hKbot
    have hker_G₂ : (π.domRestrict G₂).ker = ⊥ := by
      rw [eq_bot_iff]
      rintro ⟨⟨g, hg_top⟩, hgG₂⟩ hker
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Subtype.ext
      have hgK : g ∈ K := by
        refine ⟨hG₂_le_G' ⟨⟨g, hg_top⟩, hgG₂, rfl⟩, ?_⟩
        obtain ⟨t', α', τ', hge⟩ := hg_top
        have hτ1 : τ' = 1 := by
          have := hker
          rw [MonoidHom.mem_ker] at this
          change π ⟨g, ⟨t', α', τ', hge⟩⟩ = 1 at this
          have heq : (⟨g, ⟨t', α', τ', hge⟩⟩ : sdTop T k) = ⟨sdPerm t' α' τ', ⟨t', α', τ', rfl⟩⟩ := Subtype.ext hge
          rwa [heq, sdTopProj_apply] at this
        subst hτ1
        have hout1 : QuotientGroup.mk α' = (1 : MulAut T ⧸ innAut T) := by
          have := hG₂_ker hgG₂
          rw [MonoidHom.mem_ker] at this
          have heq : (⟨g, ⟨t', α', 1, hge⟩⟩ : sdTop T k) = ⟨sdPerm t' α' 1, ⟨t', α', 1, rfl⟩⟩ := Subtype.ext hge
          rwa [heq, outProj_apply] at this
        rw [QuotientGroup.eq_one_iff] at hout1
        obtain ⟨d, hd⟩ := hout1
        have hα' : α' = (1 : MulAut T) * innAutHom T d := by rw [one_mul]; exact hd.symm
        refine ⟨fun i => t' i * d, ?_⟩
        rw [hge, hα', sdPerm_comp_innAut]
        rfl
      rw [hKbot, Subgroup.mem_bot] at hgK
      exact hgK
    choose c hc using fun σ : alternatingGroup (Fin k) => hex_lift σ.1 σ.2
    have hcocycle : ∀ σ₁ σ₂ : alternatingGroup (Fin k),
        ∀ i, c (σ₁ * σ₂) i = c σ₁ i * c σ₂ (σ₁.1⁻¹ i) := by
      intro σ₁ σ₂ i
      have heq : sdPerm (c (σ₁ * σ₂)) (MulEquiv.refl T) (σ₁ * σ₂).1 =
          sdPerm (fun j => c σ₁ j * c σ₂ (σ₁.1⁻¹ j)) (MulEquiv.refl T) (σ₁.1 * σ₂.1) := by
        have hmul : sdPerm (fun j => c σ₁ j * c σ₂ (σ₁.1⁻¹ j)) (MulEquiv.refl T) (σ₁.1 * σ₂.1) =
            sdPerm (c σ₁) (MulEquiv.refl T) σ₁.1 * sdPerm (c σ₂) (MulEquiv.refl T) σ₂.1 := by
          rw [sdPerm_mul]
          rfl
        rw [hmul, Subgroup.coe_mul]
        have h1 : sdPerm (c (σ₁ * σ₂)) (MulEquiv.refl T) (σ₁ * σ₂).1 ∈ G₂.map (sdTop T k).subtype :=
          hc (σ₁ * σ₂)
        have h2 : sdPerm (c σ₁) (MulEquiv.refl T) σ₁.1 * sdPerm (c σ₂) (MulEquiv.refl T) σ₂.1 ∈
            G₂.map (sdTop T k).subtype :=
          (G₂.map (sdTop T k).subtype).mul_mem (hc σ₁) (hc σ₂)
        obtain ⟨g₁, hg₁, hge₁⟩ := h1
        obtain ⟨g₂, hg₂, hge₂⟩ := h2
        change g₁.1 = sdPerm (c (σ₁ * σ₂)) (MulEquiv.refl T) (σ₁ * σ₂).1 at hge₁
        change g₂.1 = sdPerm (c σ₁) (MulEquiv.refl T) σ₁.1 * sdPerm (c σ₂) (MulEquiv.refl T) σ₂.1 at hge₂
        have hker : (⟨g₁, hg₁⟩ : G₂)⁻¹ * ⟨g₂, hg₂⟩ ∈ (π.domRestrict G₂).ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv]
          change (π g₁)⁻¹ * π g₂ = 1
          have hp₁ : π g₁ = (σ₁ * σ₂).1 := by
            have he : g₁ = ⟨sdPerm (c (σ₁ * σ₂)) (MulEquiv.refl T) (σ₁ * σ₂).1,
                ⟨_, MulEquiv.refl T, _, rfl⟩⟩ := Subtype.ext hge₁
            rw [he, sdTopProj_apply]
          have hp₂ : π g₂ = (σ₁ * σ₂).1 := by
            have hmul : g₂ = ⟨sdPerm (fun j => c σ₁ j * c σ₂ (σ₁.1⁻¹ j)) (MulEquiv.refl T) (σ₁.1 * σ₂.1),
                ⟨_, MulEquiv.refl T, _, rfl⟩⟩ :=
              Subtype.ext (hge₂.trans (sdPerm_mul _ _ _ _ _ _))
            rw [hmul, sdTopProj_apply]
            rfl
          rw [hp₁, hp₂, inv_mul_cancel]
        have h12 : (⟨g₁, hg₁⟩ : G₂)⁻¹ * ⟨g₂, hg₂⟩ = 1 := by
          rw [← Subgroup.mem_bot, ← hker_G₂]; exact hker
        have hg_eq : g₁ = g₂ := congrArg Subtype.val (inv_mul_eq_one.1 h12)
        exact hge₁.symm.trans ((congrArg Subtype.val hg_eq).trans hge₂)
      exact congrFun (ht_unique heq).1 i
    -- `G₂` is nontrivial and normal in preprimitive `G'`, hence transitive on `DiagSpace T k`.
    have hG₂_ne_bot : G₂.map (sdTop T k).subtype ≠ ⊥ := by
      intro hbot
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let i2 : Fin k := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
      have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
      let τ0 : Perm (Fin k) := List.formPerm [i0, i1, i2]
      have h3 : τ0.IsThreeCycle := isThreeCycle_formPerm h01 h02 h12
      have hτ0A : τ0 ∈ alternatingGroup (Fin k) := h3.mem_alternatingGroup
      have hmem : τ0 ∈ (π.domRestrict G₂).range := hπG₂.symm ▸ hτ0A
      obtain ⟨⟨g, hg⟩, hgs⟩ := hmem
      have hg_one : g.1 = 1 := by
        have hmem_bot : g.1 ∈ (G₂.map (sdTop T k).subtype) := ⟨g, hg, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem_bot
        exact hmem_bot
      have hg1 : g = 1 := Subtype.ext hg_one
      have hτ_one : τ0 = 1 := by
        rw [← hgs]
        change (π.domRestrict G₂) ⟨g, hg⟩ = 1
        have heq : (⟨g, hg⟩ : G₂) = 1 := Subtype.ext hg1
        rw [heq, map_one]
      have hcard : τ0.support.card = 3 := h3.card_support
      rw [hτ_one, Perm.support_one, Finset.card_empty] at hcard
      omega
    have hG₂_trans : MulAction.IsPretransitive (G₂.map (sdTop T k).subtype) (DiagSpace T k) := by
      have : Nonempty (DiagSpace T k) := ⟨⟦1⟧⟩
      have hsub_ne : (G₂.map (sdTop T k).subtype |>.subgroupOf G') ≠ ⊥ := by
        intro hbot
        apply hG₂_ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : (⟨x, hG₂_le_G' hx⟩ : G') ∈ (G₂.map (sdTop T k).subtype |>.subgroupOf G') := hx
        rw [hbot, Subgroup.mem_bot] at hx'
        rw [Subgroup.mem_bot]
        exact congrArg Subtype.val hx'
      have := hG₂_normal
      have htr_sub : MulAction.IsPretransitive (G₂.map (sdTop T k).subtype |>.subgroupOf G')
          (DiagSpace T k) := by
        apply IsQuasiPreprimitive.isPretransitive_of_normal
        intro hfix
        apply hsub_ne
        rw [eq_bot_iff]
        intro a ha
        rw [Subgroup.mem_bot]
        apply Subtype.ext
        ext x
        have hx : x ∈ fixedPoints (G₂.map (sdTop T k).subtype |>.subgroupOf G') (DiagSpace T k) := by
          rw [hfix]; trivial
        have h1 := mem_fixedPoints.mp hx ⟨a, ha⟩
        exact h1
      refine ⟨fun x y => ?_⟩
      obtain ⟨⟨⟨g, hgG⟩, hg₂⟩, hxy⟩ := htr_sub.exists_smul_eq x y
      exact ⟨⟨g, hg₂⟩, hxy⟩
    -- Apply `sd_nonabelian_shapiro` to produce a `G₂`-fixed point in `DiagSpace T k`.
    let act : Fin k → alternatingGroup (Fin k) → Fin k := fun i σ => σ.1⁻¹ i
    have hact_one : ∀ i, act i 1 = i := fun i => by
      change (1 : alternatingGroup (Fin k)).1⁻¹ i = i
      simp
    have hact_mul : ∀ i g h, act i (g * h) = act (act i g) h := fun i g h => by
      change (g * h : alternatingGroup (Fin k)).1⁻¹ i = h.1⁻¹ (g.1⁻¹ i)
      simp [mul_inv_rev, Equiv.Perm.mul_apply]
    let i₀ : Fin k := ⟨0, by omega⟩
    have htrans_act : ∀ i : Fin k, ∃ τ : alternatingGroup (Fin k), act i₀ τ = i := by
      intro i
      by_cases hi : i = i₀
      · exact ⟨1, by rw [hi]; exact hact_one i₀⟩
      · obtain ⟨j, hj0, hji⟩ : ∃ j : Fin k, j ≠ i₀ ∧ j ≠ i := by
          let S : Finset (Fin k) := {i₀, i}
          have hcard : S.card ≤ 2 := Finset.card_le_two
          have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
            rw [Finset.card_univ, Fintype.card_fin]; omega
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨j, fun h => hj (by simp [S, h]), fun h => hj (by simp [S, h])⟩
        let τ0 : Perm (Fin k) := List.formPerm [i, i₀, j]
        have h3 : τ0.IsThreeCycle := isThreeCycle_formPerm hi hji.symm hj0.symm
        refine ⟨⟨τ0, h3.mem_alternatingGroup⟩, ?_⟩
        change τ0⁻¹ i₀ = i
        rw [Perm.inv_eq_iff_eq]
        dsimp only [τ0, List.formPerm]
        simp [Equiv.swap_apply_of_ne_of_ne, hi, hji.symm]
    let d : alternatingGroup (Fin k) → Fin k → T := fun σ j => (c σ⁻¹ j)⁻¹
    have hdcocycle : ∀ g h : alternatingGroup (Fin k), ∀ i : Fin k,
        d (g * h) (act i (g * h)) = d g (act i g) * d h (act i (g * h)) := by
      intro g h i
      simp only [d, act, mul_inv_rev]
      change (c (h⁻¹ * g⁻¹) ((h⁻¹).1 (g.1⁻¹ i)))⁻¹ = _
      rw [hcocycle h⁻¹ g⁻¹ ((h⁻¹).1 (g.1⁻¹ i))]
      have hsimp : (h⁻¹).1⁻¹ ((h⁻¹).1 (g.1⁻¹ i)) = g.1⁻¹ i := by simp
      rw [hsimp, mul_inv_rev]
      rfl
    have hstab_d : ∀ s : alternatingGroup (Fin k), act i₀ s = i₀ → d s i₀ = 1 := by
      intro s hs
      have hs0 : s.1 i₀ = i₀ := by
        change s.1⁻¹ i₀ = i₀ at hs
        rw [Perm.inv_eq_iff_eq] at hs
        exact hs.symm
      have hs_inv0 : s⁻¹.1 i₀ = i₀ := hs
      let S₀ : Subgroup (alternatingGroup (Fin k)) :=
        { carrier := {σ | σ.1 i₀ = i₀}
          one_mem' := rfl
          mul_mem' := fun {a b} ha hb => by
            change (a * b : alternatingGroup (Fin k)).1 i₀ = i₀
            change a.1 i₀ = i₀ at ha; change b.1 i₀ = i₀ at hb
            simp [Perm.mul_apply, ha, hb]
          inv_mem' := fun {a} ha => by
            change a⁻¹.1 i₀ = i₀
            change a.1 i₀ = i₀ at ha
            change a.1⁻¹ i₀ = i₀
            rw [Perm.inv_eq_iff_eq]; exact ha.symm }
      let ψ₀ : S₀ →* T :=
        { toFun := fun σ => c σ.1 i₀
          map_one' := by
            have h1 := hcocycle 1 1 i₀
            simp only [mul_one, Subgroup.coe_one, _root_.inv_one, Perm.one_apply] at h1
            exact (mul_left_cancel (a := c 1 i₀) (by simpa using h1.symm)).symm
          map_mul' := fun a b => by
            have ha_inv : a.1.1⁻¹ i₀ = i₀ := by
              have ha : a.1.1 i₀ = i₀ := a.2
              rw [Perm.inv_eq_iff_eq]; exact ha.symm
            have hmul := hcocycle a.1 b.1 i₀
            rw [ha_inv] at hmul
            exact hmul }
      let e0 : Fin (k - 1) ≃ {u : Fin k // u ≠ i₀} :=
        { toFun := fun u => ⟨⟨u.1 + 1, by omega⟩, by simp [i₀, Fin.ext_iff]⟩
          invFun := fun u => ⟨u.1.1 - 1, by
            have hu0 : u.1.1 ≠ 0 := fun h => u.2 (Fin.ext (by simp [i₀, h]))
            omega⟩
          left_inv := fun u => Fin.ext (by simp)
          right_inv := fun u => Subtype.ext (Fin.ext (by
            have hu0 : u.1.1 ≠ 0 := fun h => u.2 (Fin.ext (by simp [i₀, h]))
            simp; omega)) }
      let ι₀ : alternatingGroup (Fin (k - 1)) →* S₀ :=
        { toFun := fun τ =>
            ⟨⟨Equiv.Perm.ofSubtype (e0.permCongr τ.1), by
              rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_ofSubtype, Equiv.Perm.sign_permCongr]
              exact Equiv.Perm.mem_alternatingGroup.1 τ.2⟩, by
              change Equiv.Perm.ofSubtype (e0.permCongr τ.1) i₀ = i₀
              exact Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)⟩
          map_one' := Subtype.ext (Subtype.ext (Equiv.ext fun u => by
            change Equiv.Perm.ofSubtype (e0.permCongr 1) u = u
            by_cases hu : u ≠ i₀
            · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : Fin k => u ≠ i₀) _ hu]; simp
            · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun u : Fin k => u ≠ i₀) _ hu]))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (Equiv.ext fun u => by
            change Equiv.Perm.ofSubtype (e0.permCongr (a.1 * b.1)) u =
              Equiv.Perm.ofSubtype (e0.permCongr a.1) (Equiv.Perm.ofSubtype (e0.permCongr b.1) u)
            by_cases hu : u ≠ i₀
            · have hbu : Equiv.Perm.ofSubtype (e0.permCongr b.1) u ≠ i₀ :=
                (Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : Fin k => u ≠ i₀) (e0.permCongr b.1) hu) ▸
                  (e0.permCongr b.1 ⟨u, hu⟩).2
              have hbu_eq : (⟨Equiv.Perm.ofSubtype (e0.permCongr b.1) u, hbu⟩ : {x : Fin k // x ≠ i₀}) =
                  (e0.permCongr b.1) ⟨u, hu⟩ :=
                Subtype.ext (Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : Fin k => u ≠ i₀) (e0.permCongr b.1) hu)
              rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : Fin k => u ≠ i₀) _ hu,
                Equiv.Perm.ofSubtype_apply_of_mem (p := fun u : Fin k => u ≠ i₀) _ hbu, hbu_eq]
              simp
            · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun u : Fin k => u ≠ i₀) _ hu,
                Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun u : Fin k => u ≠ i₀) _ hu,
                Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun u : Fin k => u ≠ i₀) _ hu])) }
      let φ₀ : alternatingGroup (Fin (k - 1)) →* T := ψ₀.comp ι₀
      have h5 : 5 ≤ Nat.card (Fin (k - 1)) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
      have hsimp := alternatingGroup.isSimpleGroup h5
      have hker_top : φ₀.ker = ⊤ := by
        rcases hsimp.eq_bot_or_eq_top_of_normal φ₀.ker with hbot | htop
        · exfalso
          have hinj : Function.Injective φ₀ := (MonoidHom.ker_eq_bot_iff φ₀).1 hbot
          have hcard_le := Nat.card_le_card_of_injective φ₀ hinj
          have hcardA : 2 * Nat.card (alternatingGroup (Fin (k - 1))) = Nat.factorial (k - 1) := by
            let s₀ : Perm (Fin (k - 1)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
            have hs₀ : Equiv.Perm.sign s₀ = -1 := Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
            have hsurj : Function.Surjective (Equiv.Perm.sign : Perm (Fin (k - 1)) →* ℤˣ) := fun u => by
              rcases Int.units_eq_one_or u with rfl | rfl
              · exact ⟨1, by simp⟩
              · exact ⟨s₀, hs₀⟩
            have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup
              (Equiv.Perm.sign : Perm (Fin (k - 1)) →* ℤˣ).ker
            have he := QuotientGroup.quotientKerEquivOfSurjective
              (Equiv.Perm.sign : Perm (Fin (k - 1)) →* ℤˣ) hsurj
            rw [Nat.card_congr he.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card,
              Fintype.card_fin] at hq
            have h2z : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
            have hkerA : (Equiv.Perm.sign : Perm (Fin (k - 1)) →* ℤˣ).ker =
                alternatingGroup (Fin (k - 1)) := rfl
            rw [h2z, hkerA] at hq
            omega
          have hfac_gt : 2 * k < Nat.factorial (k - 1) := by
            have hk5' : 5 ≤ k - 1 := by omega
            have hgen : ∀ m, 5 ≤ m → 2 * (m + 1) < Nat.factorial m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => norm_num
              | succ r hr ih =>
                rw [Nat.factorial_succ]
                calc 2 * (r + 1 + 1) ≤ (r + 1) * (2 * (r + 1)) := by nlinarith
                  _ < (r + 1) * Nat.factorial r := Nat.mul_lt_mul_of_pos_left ih (by omega)
            have := hgen (k - 1) hk5'
            rwa [show k - 1 + 1 = k by omega] at this
          omega
        · exact htop
      have hι_surj : ∀ σ : S₀, ∃ τ : alternatingGroup (Fin (k - 1)), ι₀ τ = σ := by
        intro σ
        have hσ : σ.1.1 i₀ = i₀ := σ.2
        let σsub : Perm {u : Fin k // u ≠ i₀} := Equiv.Perm.subtypePerm σ.1.1 fun u => by
          constructor
          · intro hu hsu; exact hu (by rw [hsu, hσ])
          · intro hu hsu; apply hu; exact σ.1.1.injective (hsu.trans hσ.symm)
        let τ1 : Perm (Fin (k - 1)) := e0.symm.permCongr σsub
        have hof : Equiv.Perm.ofSubtype σsub = σ.1.1 := by
          ext u
          by_cases hu : u = i₀
          · subst hu
            rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)]
            exact congrArg Fin.val hσ.symm
          · rw [Equiv.Perm.ofSubtype_apply_of_mem _ (by simp [hu])]
            rfl
        have hτ1 : τ1 ∈ alternatingGroup (Fin (k - 1)) := by
          rw [Equiv.Perm.mem_alternatingGroup]
          rw [Equiv.Perm.sign_permCongr, ← Equiv.Perm.sign_ofSubtype σsub, hof]
          exact Equiv.Perm.mem_alternatingGroup.1 σ.1.2
        refine ⟨⟨τ1, hτ1⟩, Subtype.ext (Subtype.ext ?_)⟩
        change Equiv.Perm.ofSubtype (e0.permCongr (e0.symm.permCongr σsub)) = σ.1.1
        rw [← hof]
        congr 1
        ext ⟨u, hu⟩
        simp
      obtain ⟨τ, hτ⟩ := hι_surj ⟨s⁻¹, hs_inv0⟩
      have hτ_ker : τ ∈ φ₀.ker := hker_top ▸ Subgroup.mem_top τ
      rw [MonoidHom.mem_ker] at hτ_ker
      have hcs : c s⁻¹ i₀ = 1 := by
        have h1 : ψ₀ (ι₀ τ) = 1 := hτ_ker
        rw [hτ] at h1
        exact h1
      simp only [d, hcs, _root_.inv_one]
    obtain ⟨b', hb'⟩ := sd_nonabelian_shapiro act hact_one hact_mul i₀ htrans_act d hdcocycle hstab_d
    let b : Fin k → T := fun i => (b' i)⁻¹
    have hfix : ∀ σ : alternatingGroup (Fin k),
        sdPerm (c σ) (MulEquiv.refl T) σ (⟦b⟧ : DiagSpace T k) = ⟦b⟧ := by
      intro σ
      rw [sdPerm_mk]
      congr 1
      funext i
      have hb1 := hb' σ⁻¹ (σ.1⁻¹ i)
      have hact_s : act (σ.1⁻¹ i) σ⁻¹ = i := by
        change ((σ⁻¹ : alternatingGroup (Fin k)) : Perm (Fin k))⁻¹ (σ.1⁻¹ i) = i
        simp
      have hd_eq : d σ⁻¹ i = (c σ i)⁻¹ := by simp [d]
      rw [hact_s, hd_eq] at hb1
      have hcσ : c σ i = (b' i)⁻¹ * b' (σ.1⁻¹ i) := by
        have h1 := congrArg Inv.inv hb1
        simp only [inv_inv, mul_inv_rev] at h1
        exact h1
      simp only [MulEquiv.refl_apply, b, hcσ]
      group
    have htr_1 : ∀ q : DiagSpace T k, q = ⟦b⟧ := by
      intro q
      obtain ⟨⟨_, ⟨g', hg', rfl⟩⟩, hgq⟩ := hG₂_trans.exists_smul_eq (⟦b⟧ : DiagSpace T k) q
      rw [← hgq]
      change g'.1 (⟦b⟧ : DiagSpace T k) = ⟦b⟧
      have hπg : π g' ∈ alternatingGroup (Fin k) := by
        rw [← hπG₂]
        exact ⟨⟨g', hg'⟩, rfl⟩
      let σ : alternatingGroup (Fin k) := ⟨π g', hπg⟩
      let s_σ : G₂ := ⟨⟨sdPerm (c σ) (MulEquiv.refl T) σ.1, ⟨c σ, MulEquiv.refl T, σ.1, rfl⟩⟩,
        by
          obtain ⟨g'', hg'', hge''⟩ := hc σ
          have : g'' = ⟨sdPerm (c σ) (MulEquiv.refl T) σ.1, ⟨c σ, MulEquiv.refl T, σ.1, rfl⟩⟩ :=
            Subtype.ext hge''
          exact this ▸ hg''⟩
      have hker_g : (⟨g', hg'⟩ : G₂) * s_σ⁻¹ ∈ (π.domRestrict G₂).ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv]
        change π g' * (π s_σ.1)⁻¹ = 1
        have hs1 : s_σ.1 = ⟨sdPerm (c σ) (MulEquiv.refl T) σ.1, ⟨c σ, MulEquiv.refl T, σ.1, rfl⟩⟩ := rfl
        rw [hs1, sdTopProj_apply]
        exact mul_inv_cancel _
      have hg_eq : g'.1 = sdPerm (c σ) (MulEquiv.refl T) σ.1 := by
        rw [hker_G₂, Subgroup.mem_bot] at hker_g
        have h1 : g'.1 * (sdPerm (c σ) (MulEquiv.refl T) σ.1)⁻¹ = 1 :=
          congrArg (fun z : G₂ => z.1.1) hker_g
        exact mul_inv_eq_one.1 h1
      rw [hg_eq]
      exact hfix σ
    have hcard1 : Nat.card (DiagSpace T k) ≤ 1 := by
      have heqv : DiagSpace T k ≃ Unit :=
        ⟨fun _ => (), fun _ => ⟦b⟧, fun x => (htr_1 x).symm, fun _ => rfl⟩
      rw [Nat.card_congr heqv, Nat.card_unique]
    rw [hcard_DS] at hcard1
    have hgt1 : 1 < t ^ (k - 1) := one_lt_pow₀ (by omega) (by omega)
    omega
  -- Step 2: `K ⊴ G'` and `K ≠ ⊥` imply `sdSocle T k ≤ K ≤ G'` via `subdirect_eq_top_of_not_linked`.
  have hSoc_le_K : sdSocle T k ≤ K := by
    have hK_norm : (K.subgroupOf G').Normal := by
      refine ⟨fun ⟨n, hnG⟩ hn ⟨g, hgG⟩ => ?_⟩
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      refine ⟨G'.mul_mem (G'.mul_mem hgG hnG) (G'.inv_mem hgG), ?_⟩
      obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgG
      obtain ⟨s, hns⟩ := hn.2
      have hns' : n = sdPerm s (MulEquiv.refl T) 1 := hns
      change (g * n * g⁻¹) ∈ sdSocle T k
      rw [hgt, hns', sdPerm_inv, sdPerm_mul, sdPerm_mul]
      refine ⟨fun i => t₀ i * α₀ (s (τ₀⁻¹ i)) * (t₀ i)⁻¹, ?_⟩
      ext q
      induction q using Quotient.inductionOn with
      | h x =>
        simp only [sdPerm_mk, MulEquiv.trans_apply, MulEquiv.refl_apply, mul_one, mul_inv_cancel,
          _root_.inv_one, Perm.one_apply, map_inv, MulEquiv.apply_symm_apply]
        congr 1; funext i; simp [mul_assoc]
    have hK_trans : MulAction.IsPretransitive K (DiagSpace T k) := by
      have hsub_ne : K.subgroupOf G' ≠ ⊥ := by
        intro hbot
        apply hK_ne_bot
        rw [eq_bot_iff]
        intro x hx
        have hx' : (⟨x, hx.1⟩ : G') ∈ K.subgroupOf G' := hx
        rw [hbot, Subgroup.mem_bot] at hx'
        rw [Subgroup.mem_bot]
        exact congrArg (fun z : G' => z.1) hx'
      have := hK_norm
      have htr_sub : MulAction.IsPretransitive (K.subgroupOf G') (DiagSpace T k) := by
        apply IsQuasiPreprimitive.isPretransitive_of_normal
        intro hfix
        apply hsub_ne
        rw [eq_bot_iff]
        intro a ha
        rw [Subgroup.mem_bot]
        apply Subtype.ext
        ext x
        have hx : x ∈ fixedPoints (K.subgroupOf G') (DiagSpace T k) := by
          rw [hfix]; trivial
        have h1 := mem_fixedPoints.mp hx ⟨a, ha⟩
        exact h1
      refine ⟨fun x y => ?_⟩
      obtain ⟨⟨⟨g, hgG⟩, hgK⟩, hxy⟩ := htr_sub.exists_smul_eq x y
      exact ⟨⟨g, hgK⟩, hxy⟩
    let emb : (Fin k → T) →* Perm (DiagSpace T k) :=
      { toFun := fun s => sdPerm s (MulEquiv.refl T) 1
        map_one' := Equiv.ext fun q => Quotient.inductionOn q fun x =>
          congrArg Quotient.mk'' (by ext i; simp)
        map_mul' := fun s₁ s₂ => by
          rw [sdPerm_mul]
          congr 1 }
    have hemb_inj : Function.Injective emb := fun s₁ s₂ h => (ht_unique h).1
    let M : Subgroup (Fin k → T) := K.comap emb
    have hM_card : t ^ (k - 1) ≤ Nat.card M := by
      have hcardK : t ^ (k - 1) ≤ Nat.card K := by
        let orb : K → DiagSpace T k := fun g => g.1 (⟦1⟧ : DiagSpace T k)
        have hsurj : Function.Surjective orb := fun y => by
          obtain ⟨g, hg⟩ := hK_trans.exists_smul_eq (⟦1⟧ : DiagSpace T k) y
          exact ⟨g, hg⟩
        rw [← hcard_DS]
        exact Nat.card_le_card_of_surjective orb hsurj
      have hbij : Function.Bijective (fun m : M => (⟨emb m.1, m.2⟩ : K)) :=
        ⟨fun a b h => Subtype.ext (hemb_inj (congrArg Subtype.val h)),
         fun ⟨g, hg⟩ => by
          obtain ⟨s, rfl⟩ := hg.2
          exact ⟨⟨s, hg⟩, rfl⟩⟩
      rwa [Nat.card_congr (Equiv.ofBijective _ hbij)]
    have hconjM_full : ∀ (t₀ : Fin k → T) (α₀ : MulAut T) (τ₀ : Perm (Fin k)),
        sdPerm t₀ α₀ τ₀ ∈ G' → ∀ s ∈ M,
        (fun j => t₀ j * α₀ (s (τ₀⁻¹ j)) * (t₀ j)⁻¹) ∈ M := by
      intro t₀ α₀ τ₀ hgG s hs
      have hconj : sdPerm t₀ α₀ τ₀ * emb s * (sdPerm t₀ α₀ τ₀)⁻¹ ∈ K := by
        have := hK_norm
        have h := (inferInstance : (K.subgroupOf G').Normal).conj_mem ⟨emb s, hs.1⟩ hs ⟨_, hgG⟩
        exact h
      have heq : sdPerm t₀ α₀ τ₀ * emb s * (sdPerm t₀ α₀ τ₀)⁻¹ =
          emb (fun j => t₀ j * α₀ (s (τ₀⁻¹ j)) * (t₀ j)⁻¹) := by
        change sdPerm t₀ α₀ τ₀ * sdPerm s (MulEquiv.refl T) 1 * (sdPerm t₀ α₀ τ₀)⁻¹ =
          sdPerm (fun j => t₀ j * α₀ (s (τ₀⁻¹ j)) * (t₀ j)⁻¹) (MulEquiv.refl T) 1
        rw [sdPerm_inv, sdPerm_mul, sdPerm_mul]
        ext q
        induction q using Quotient.inductionOn with
        | h x =>
          simp only [sdPerm_mk, MulEquiv.trans_apply, MulEquiv.refl_apply, mul_one, mul_inv_cancel,
            _root_.inv_one, Perm.one_apply, map_inv, MulEquiv.apply_symm_apply]
          congr 1; funext j; simp [mul_assoc]
      change emb _ ∈ K
      rwa [← heq]
    let Mcoord (i : Fin k) : Subgroup T := M.map (Pi.evalMonoidHom (fun _ => T) i)
    have hMcoord_card : ∀ i j : Fin k, Nat.card (Mcoord i) = Nat.card (Mcoord j) := by
      have hle_perm : ∀ i j : Fin k, Nat.card (Mcoord i) ≤ Nat.card (Mcoord j) := by
        intro i j
        have hP_trans : MulAction.IsPretransitive P (Fin k) := hPprim.toIsPretransitive
        obtain ⟨⟨τ, hτP⟩, hτij⟩ := hP_trans.exists_smul_eq i j
        change τ i = j at hτij
        obtain ⟨g, hgG, hπg⟩ := hτP
        obtain ⟨t₀, α₀, τ₀, hgt⟩ := g.2
        have hτ : τ₀ = τ := by
          have heq : g = ⟨sdPerm t₀ α₀ τ₀, ⟨t₀, α₀, τ₀, rfl⟩⟩ := Subtype.ext hgt
          rw [← hπg, heq, sdTopProj_apply]
        subst hτ
        have hg' : sdPerm t₀ α₀ τ₀ ∈ G' := hgt ▸ hgG
        let φ : T ≃* T := α₀.trans (innAutHom T (t₀ j))
        have hinj : Function.Injective (fun x : Mcoord i => (⟨φ x.1, by
            obtain ⟨s, hs, hsi⟩ := x.2
            refine ⟨_, hconjM_full t₀ α₀ τ₀ hg' s hs, ?_⟩
            change t₀ j * α₀ (s (τ₀⁻¹ j)) * (t₀ j)⁻¹ = φ x.1
            have hinv : τ₀⁻¹ j = i := by rw [← hτij]; exact τ₀.left_inv i
            change s i = x.1 at hsi
            rw [hinv, hsi]
            rfl⟩ : Mcoord j)) :=
          fun a b h => Subtype.ext (φ.injective (congrArg Subtype.val h))
        exact Nat.card_le_card_of_injective _ hinj
      exact fun i j => le_antisymm (hle_perm i j) (hle_perm j i)
    let i₀ : Fin k := ⟨0, by omega⟩
    have hM_le_prod : Nat.card M ≤ Nat.card (Mcoord i₀) ^ k := by
      have hinj : Function.Injective (fun m : M => fun i : Fin k => (⟨m.1 i, ⟨m.1, m.2, rfl⟩⟩ : Mcoord i)) := by
        intro a b h
        apply Subtype.ext
        funext i
        exact congrArg Subtype.val (congrFun h i)
      have hle := Nat.card_le_card_of_injective _ hinj
      have hcard_pi : Nat.card (∀ i : Fin k, Mcoord i) = ∏ i : Fin k, Nat.card (Mcoord i) := by
        rw [Nat.card_pi]
      rw [hcard_pi] at hle
      have hprod_eq : (∏ i : Fin k, Nat.card (Mcoord i)) = Nat.card (Mcoord i₀) ^ k := by
        rw [Finset.prod_congr rfl (fun i _ => hMcoord_card i i₀), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      rwa [hprod_eq] at hle
    have hMcoord_top : ∀ i : Fin k, Mcoord i = ⊤ := by
      have hi₀_top : Mcoord i₀ = ⊤ := by
        by_contra hne
        have hdvd : Nat.card (Mcoord i₀) ∣ t := Subgroup.card_subgroup_dvd_card (Mcoord i₀)
        have hlt : Nat.card (Mcoord i₀) < t := by
          have hle : Nat.card (Mcoord i₀) ≤ t := Subgroup.card_le_card_group (Mcoord i₀)
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact absurd (Subgroup.eq_top_of_card_eq (Mcoord i₀) (by simpa [t] using heq)) hne
          · exact hlt
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hq1
          have : q = 0 ∨ q = 1 := by omega
          rcases this with rfl | rfl
          · simp at hq; omega
          · rw [mul_one] at hq; omega
        have hm2 : 2 * Nat.card (Mcoord i₀) ≤ t := by
          calc 2 * Nat.card (Mcoord i₀) ≤ q * Nat.card (Mcoord i₀) := Nat.mul_le_mul_right _ hq2
            _ = t := by rw [hq, mul_comm]
        have hpow_le : 2 ^ k * t ^ (k - 1) ≤ t ^ k := by
          calc 2 ^ k * t ^ (k - 1)
              ≤ 2 ^ k * Nat.card (Mcoord i₀) ^ k := Nat.mul_le_mul_left _ (hM_card.trans hM_le_prod)
            _ = (2 * Nat.card (Mcoord i₀)) ^ k := by rw [← mul_pow]
            _ ≤ t ^ k := Nat.pow_le_pow_left hm2 k
        have htk : t ^ k = t * t ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        rw [htk] at hpow_le
        have h2k_le_t : 2 ^ k ≤ t := Nat.le_of_mul_le_mul_right hpow_le (Nat.pow_pos (by omega))
        have hk_lt_2k : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      intro i
      apply Subgroup.eq_top_of_card_eq
      rw [hMcoord_card i i₀, hi₀_top, Subgroup.card_top]
    have hM_surj : ∀ i : Fin k, ∀ a : T, ∃ m ∈ M, m i = a := by
      intro i a
      have ha : a ∈ Mcoord i := by rw [hMcoord_top i]; exact Subgroup.mem_top a
      exact ha
    have hlinked_inv : ∀ τ ∈ P, ∀ i j : Fin k, Linked M i j → Linked M (τ i) (τ j) := by
      intro τ hτP i j ⟨ψ, hψ⟩
      obtain ⟨g, hgG, hπg⟩ := hτP
      obtain ⟨t₀, α₀, τ₀, hgt⟩ := g.2
      have hτ : τ₀ = τ := by
        have heq : g = ⟨sdPerm t₀ α₀ τ₀, ⟨t₀, α₀, τ₀, rfl⟩⟩ := Subtype.ext hgt
        rwa [← hπg, heq, sdTopProj_apply]
      subst hτ
      have hg_inv : (sdPerm t₀ α₀ τ₀)⁻¹ ∈ G' := G'.inv_mem (hgt ▸ hgG)
      rw [sdPerm_inv] at hg_inv
      let φi : T ≃* T := α₀.trans (innAutHom T (t₀ (τ₀ i)))
      let φj : T ≃* T := α₀.trans (innAutHom T (t₀ (τ₀ j)))
      refine ⟨(φi.symm.trans ψ).trans φj, fun m hm => ?_⟩
      let s := fun u => α₀.symm (t₀ (τ₀ u))⁻¹ * α₀.symm (m (τ₀ u)) * (α₀.symm (t₀ (τ₀ u))⁻¹)⁻¹
      have hsM : s ∈ M := by
        have h := hconjM_full _ _ _ hg_inv m hm
        simpa [s, inv_inv] using h
      have hsji := hψ s hsM
      have hsi : s i = φi.symm (m (τ₀ i)) := by
        apply φi.injective
        rw [MulEquiv.apply_symm_apply]
        simp only [s, φi, MulEquiv.trans_apply]
        change t₀ (τ₀ i) * α₀ (α₀.symm (t₀ (τ₀ i))⁻¹ * α₀.symm (m (τ₀ i)) *
          (α₀.symm (t₀ (τ₀ i))⁻¹)⁻¹) * (t₀ (τ₀ i))⁻¹ = m (τ₀ i)
        simp [map_mul, map_inv, mul_assoc]
      have hsj : m (τ₀ j) = φj (s j) := by
        simp only [s, φj, MulEquiv.trans_apply]
        change m (τ₀ j) = t₀ (τ₀ j) * α₀ (α₀.symm (t₀ (τ₀ j))⁻¹ * α₀.symm (m (τ₀ j)) *
          (α₀.symm (t₀ (τ₀ j))⁻¹)⁻¹) * (t₀ (τ₀ j))⁻¹
        simp [map_mul, map_inv, mul_assoc]
      rw [hsj, hsji, hsi]
      rfl
    let B : Set (Fin k) := {j | Linked M i₀ j}
    have hB_block : MulAction.IsBlock P B := by
      rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
      rintro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ ⟨z, hz₁, hz₂⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
      change Linked M i₀ (τ₁⁻¹ z) at hz₁
      change Linked M i₀ (τ₂⁻¹ z) at hz₂
      have h1 : Linked M (τ₁ i₀) z := by simpa using hlinked_inv τ₁ hτ₁ i₀ (τ₁⁻¹ z) hz₁
      have h2 : Linked M (τ₂ i₀) z := by simpa using hlinked_inv τ₂ hτ₂ i₀ (τ₂⁻¹ z) hz₂
      have h12 : Linked M (τ₁ i₀) (τ₂ i₀) :=
        linked_trans h1 (linked_symm h2)
      ext w
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      change Linked M i₀ (τ₁⁻¹ w) ↔ Linked M i₀ (τ₂⁻¹ w)
      constructor
      · intro hw
        have hw1 : Linked M (τ₁ i₀) w := by simpa using hlinked_inv τ₁ hτ₁ i₀ (τ₁⁻¹ w) hw
        have hw2 : Linked M (τ₂ i₀) w := linked_trans (linked_symm h12) hw1
        simpa using hlinked_inv τ₂⁻¹ (P.inv_mem hτ₂) (τ₂ i₀) w hw2
      · intro hw
        have hw2 : Linked M (τ₂ i₀) w := by simpa using hlinked_inv τ₂ hτ₂ i₀ (τ₂⁻¹ w) hw
        have hw1 : Linked M (τ₁ i₀) w := linked_trans h12 hw2
        simpa using hlinked_inv τ₁⁻¹ (P.inv_mem hτ₁) (τ₁ i₀) w hw1
    have hB_subsing : B.Subsingleton := by
      rcases hPprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
      · exact hsub
      · exfalso
        have hall : ∀ j : Fin k, Linked M i₀ j := fun j => by
          change j ∈ B; rw [huniv]; trivial
        choose ψ hψ using hall
        have hinj : Function.Injective (fun m : M => m.1 i₀) := by
          intro a b hab
          apply Subtype.ext
          funext j
          dsimp only at hab
          rw [hψ j a.1 a.2, hψ j b.1 b.2, hab]
        have hle := Nat.card_le_card_of_injective _ hinj
        have hlt : t < t ^ (k - 1) := by
          have hk2 : 2 ≤ k - 1 := by omega
          calc t = t ^ 1 := (pow_one t).symm
            _ < t ^ (k - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
    have hnot_linked : ∀ i j : Fin k, i ≠ j → ¬ ∃ φ : T ≃* T, ∀ m ∈ M, m j = φ (m i) := by
      intro i j hij hlink
      have hP_trans : MulAction.IsPretransitive P (Fin k) := hPprim.toIsPretransitive
      obtain ⟨⟨τ, hτP⟩, hτi⟩ := hP_trans.exists_smul_eq i i₀
      change τ i = i₀ at hτi
      have hlink' : Linked M i₀ (τ j) := by
        rw [← hτi]
        exact hlinked_inv τ hτP i j hlink
      have hi₀B : i₀ ∈ B := linked_refl M i₀
      have hτjB : τ j ∈ B := hlink'
      have heq := hB_subsing hi₀B hτjB
      rw [← hτi] at heq
      exact hij (τ.injective heq)
    have hM_top : M = ⊤ := subdirect_eq_top_of_not_linked hNonab M hM_surj hnot_linked
    rintro g ⟨s, rfl⟩
    have hsM : s ∈ M := by rw [hM_top]; exact Subgroup.mem_top s
    exact hsM
  have hSoc_le_G' : sdSocle T k ≤ G' := hSoc_le_K.trans inf_le_left
  -- Step 3: Lift any `σ ∈ A_k` via `hex_lift` and adjust by `sdSocle T k ≤ G'`.
  rintro g ⟨t₀, σ, hσ, rfl⟩
  obtain ⟨s, hsG₂⟩ := hex_lift σ hσ
  have hsG' : sdPerm s (MulEquiv.refl T) σ ∈ G' := hG₂_le_G' hsG₂
  have hsoc : sdPerm (fun i => t₀ i * (s i)⁻¹) (MulEquiv.refl T) 1 ∈ G' :=
    hSoc_le_G' ⟨fun i => t₀ i * (s i)⁻¹, rfl⟩
  have hprod : sdPerm (fun i => t₀ i * (s i)⁻¹) (MulEquiv.refl T) 1 *
      sdPerm s (MulEquiv.refl T) σ = sdPerm t₀ (MulEquiv.refl T) σ := by
    rw [sdPerm_mul]
    congr 1
    funext i; simp
  rw [← hprod]
  exact G'.mul_mem hsoc hsG'

end SDGroupStructure

end

end GaloisGroups.E2E.Primitive


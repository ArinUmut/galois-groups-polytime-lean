import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSLP
import GaloisGroups.E2E.Primitive.LiteratureExt

/-!
# Structural, Algebraic, and Analytic Helpers for `GiantCoreSpec` and Wave 2

This module collects the reusable proof building blocks for `WreathLift/GiantCoreSpec.lean` and
the Wave 2 lifting modules (`C2Extract`, `Case1Giant`, `Case2Abelian`, `Case2Simple`):

1. **SLP variable support (`VarsIn`) and constant bit-width (`ConstBitsLe`)**, preservation under
   all shared-DAG constructors, exact `O(n^2 (polySize f + n))` height bounds via
   `SLP.scan_mag_deg`, and precision/Lipschitz propagation including standalone
   `product_rule_lipschitz` (`Full_B_Algorithm.md` Lemma 1.1).
2. **Pigeonhole and polynomial-root existence lemmas** (`exists_sep_linear_comb`,
   `exists_nat_eval_ne_zero`, `exists_blockProd_distinct`, `exists_horner_sep`,
   `exists_prodShift_sep`) certifying all deterministic integer searches in `GiantCoreSLP`.
3. **Galois-orbit finset bridges** (`galOrbit_finset_of_stab`, `galOrbit_finset_of_blockProds`)
   connecting subgroup index bounds `[GalLab f ℓ : U] ≤ M` to `sepPairsRelabelP_spec` and
   `sepDistinctSLPsP_spec`.
4. **Potential logarithm (`potLog`), fuel measure (`fuelMeasure`), transversal tail helpers,
   and closed arithmetic bounds** for gate counts (`gates.length + 3 ≤ 10 * r^2 * D`), degrees
   (`deg ≤ 2 * r^2 + 4 * r * D`), and recursion call count (`2^(2 * r + potLog A T)`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E

/-! ## 1. `SLPGate` / `SLP` variable support and constant bit-width predicates -/

section SLPPredicates

variable {n : ℕ}

/-- Every variable referenced by `g` lies in `S`. -/
def SLPGate.varsIn (S : List (Fin n)) : SLPGate n → Prop
  | .var i => i ∈ S
  | _ => True

/-- Every variable referenced by any gate of `P` lies in `S`. -/
def SLP.VarsIn (P : SLP n) (S : List (Fin n)) : Prop :=
  ∀ g ∈ P.gates, g.varsIn S

/-- Every integer constant occurring in `g` has `bitLen c ≤ B`. -/
def SLPGate.constBitsLe (B : ℕ) : SLPGate n → Prop
  | .const c => bitLen c ≤ B
  | _ => True

/-- Every integer constant occurring in `P` has `bitLen c ≤ B`. -/
def SLP.ConstBitsLe (P : SLP n) (B : ℕ) : Prop :=
  ∀ g ∈ P.gates, g.constBitsLe B

theorem SLPGate.varsIn_mono {S₁ S₂ : List (Fin n)} (h : ∀ x ∈ S₁, x ∈ S₂) :
    ∀ g : SLPGate n, g.varsIn S₁ → g.varsIn S₂
  | .const _, _ => trivial
  | .var i, hi => h i hi
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul _ _, _ => trivial

theorem SLP.varsIn_mono {P : SLP n} {S₁ S₂ : List (Fin n)} (h : ∀ x ∈ S₁, x ∈ S₂)
    (hP : P.VarsIn S₁) : P.VarsIn S₂ :=
  fun g hg => SLPGate.varsIn_mono h g (hP g hg)

theorem SLPGate.varsIn_shift (off : ℕ) (S : List (Fin n)) :
    ∀ g : SLPGate n, (g.shift off).varsIn S ↔ g.varsIn S
  | .const _ => Iff.rfl
  | .var _ => Iff.rfl
  | .add _ _ => Iff.rfl
  | .sub _ _ => Iff.rfl
  | .mul _ _ => Iff.rfl

theorem SLPGate.varsIn_relabel {m : ℕ} (π : Fin n → Fin m) (S : List (Fin n)) :
    ∀ g : SLPGate n, g.varsIn S → (g.relabel π).varsIn (S.map π)
  | .const _, _ => trivial
  | .var i, hi => List.mem_map.2 ⟨i, hi, rfl⟩
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul _ _, _ => trivial

theorem SLP.varsIn_relabel {m : ℕ} {P : SLP n} {S : List (Fin n)} (π : Fin n → Fin m)
    (hP : P.VarsIn S) : (P.relabel π).VarsIn (S.map π) := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
  exact SLPGate.varsIn_relabel π S g₀ (hP g₀ hg₀)

theorem SLP.eval_congr_of_varsIn {R : Type*} [CommRing R] {P : SLP n} {S : List (Fin n)}
    (hP : P.VarsIn S) {x y : Fin n → R} (hxy : ∀ i ∈ S, x i = y i) :
    P.eval x = P.eval y := by
  have hscan : ∀ (gs : List (SLPGate n)) (acc : List R),
      (∀ g ∈ gs, g.varsIn S) →
      slpScan (fun vs g => g.eval x vs) gs acc = slpScan (fun vs g => g.eval y vs) gs acc := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g tl ih =>
      intro acc hgs
      simp only [slpScan_cons]
      have hg : g.eval x acc = g.eval y acc := by
        cases g with
        | const _ => rfl
        | var i => exact hxy i (hgs (.var i) (by simp))
        | add _ _ => rfl
        | sub _ _ => rfl
        | mul _ _ => rfl
      rw [hg]
      exact ih _ fun g' hg' => hgs g' (by simp [hg'])
  unfold SLP.eval SLP.values
  rw [hscan P.gates [] hP]

theorem SLP.eval_relabel_eq_of_eqOn {R : Type*} [CommRing R] {m : ℕ} {P : SLP n}
    {S : List (Fin n)} (hP : P.VarsIn S) {π σ : Fin n → Fin m}
    (heq : ∀ i ∈ S, π i = σ i) (x : Fin m → R) :
    (P.relabel π).eval x = (P.relabel σ).eval x := by
  rw [SLP.eval_relabel, SLP.eval_relabel]
  exact SLP.eval_congr_of_varsIn hP fun i hi => congrArg x (heq i hi)

theorem SLPGate.constBitsLe_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    ∀ g : SLPGate n, g.constBitsLe B₁ → g.constBitsLe B₂
  | .const _, hc => hc.trans hB
  | .var _, _ => trivial
  | .add _ _, _ => trivial
  | .sub _ _, _ => trivial
  | .mul _ _, _ => trivial

theorem SLP.constBitsLe_mono {P : SLP n} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (hP : P.ConstBitsLe B₁) : P.ConstBitsLe B₂ :=
  fun g hg => SLPGate.constBitsLe_mono hB g (hP g hg)

theorem SLPGate.constBitsLe_shift (off B : ℕ) :
    ∀ g : SLPGate n, (g.shift off).constBitsLe B ↔ g.constBitsLe B
  | .const _ => Iff.rfl
  | .var _ => Iff.rfl
  | .add _ _ => Iff.rfl
  | .sub _ _ => Iff.rfl
  | .mul _ _ => Iff.rfl

theorem SLPGate.constBitsLe_relabel {m : ℕ} (π : Fin n → Fin m) (B : ℕ) :
    ∀ g : SLPGate n, (g.relabel π).constBitsLe B ↔ g.constBitsLe B
  | .const _ => Iff.rfl
  | .var _ => Iff.rfl
  | .add _ _ => Iff.rfl
  | .sub _ _ => Iff.rfl
  | .mul _ _ => Iff.rfl

theorem SLP.constBitsLe_relabel {m : ℕ} {P : SLP n} (π : Fin n → Fin m) (B : ℕ) :
    (P.relabel π).ConstBitsLe B ↔ P.ConstBitsLe B := by
  constructor
  · intro h g hg
    exact (SLPGate.constBitsLe_relabel π B g).1 (h _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  · intro h g hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.1 hg
    exact (SLPGate.constBitsLe_relabel π B g₀).2 (h g₀ hg₀)

theorem SLPGate.constBits_le_of_constBitsLe {B : ℕ} :
    ∀ g : SLPGate n, g.constBitsLe B → g.constBits ≤ B
  | .const _, hc => hc
  | .var _, _ => Nat.zero_le B
  | .add _ _, _ => Nat.zero_le B
  | .sub _ _, _ => Nat.zero_le B
  | .mul _ _, _ => Nat.zero_le B

theorem SLP.size_le_of_constBitsLe {P : SLP n} {B : ℕ} (hP : P.ConstBitsLe B) :
    P.size ≤ P.gates.length * (B + 1) := by
  have hsum : ∀ gs : List (SLPGate n), (∀ g ∈ gs, g.constBitsLe B) →
      (gs.map SLPGate.constBits).sum ≤ gs.length * B := by
    intro gs; induction gs with
    | nil => intro _; simp
    | cons g tl ih =>
      intro hgs
      have hg := SLPGate.constBits_le_of_constBitsLe g (hgs g (by simp))
      have htl := ih fun g' hg' => hgs g' (by simp [hg'])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have := hsum P.gates hP
  unfold SLP.size
  rw [Nat.mul_add, mul_one]
  omega

theorem SLP.depth_le_length (P : SLP n) : P.depth ≤ P.gates.length := by
  have hscan : ∀ (gs : List (SLPGate n)) (ds : List ℕ),
      (∀ d ∈ ds, d ≤ ds.length) →
      ∀ d ∈ slpScan (fun ds g => g.depth ds) gs ds, d ≤ ds.length + gs.length := by
    intro gs; induction gs with
    | nil => intro ds hds d hd; simpa using hds d hd
    | cons g tl ih =>
      intro ds hds d hd
      simp only [slpScan_cons] at hd
      have hnext : ∀ x ∈ ds ++ [g.depth ds], x ≤ (ds ++ [g.depth ds]).length := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact (hds x hx).trans (by simp)
        · rw [List.mem_singleton.1 hx, List.length_append, List.length_singleton]
          have hget : ∀ i, ds.getD i 0 ≤ ds.length := fun i => by
            by_cases hi : i < ds.length
            · rw [List.getD_eq_getElem _ _ hi]; exact hds _ (List.getElem_mem hi)
            · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
          cases g with
          | const _ => simp [SLPGate.depth]
          | var _ => simp [SLPGate.depth]
          | add j k => simp only [SLPGate.depth]; have := hget j; have := hget k; omega
          | sub j k => simp only [SLPGate.depth]; have := hget j; have := hget k; omega
          | mul j k => simp only [SLPGate.depth]; have := hget j; have := hget k; omega
      have hres := ih (ds ++ [g.depth ds]) hnext d hd
      simp only [List.length_append, List.length_cons, List.length_nil] at hres ⊢
      omega
  have hall := hscan P.gates [] (by simp)
  unfold SLP.depth SLP.depths
  have hfold : ∀ l : List ℕ, (∀ d ∈ l, d ≤ P.gates.length) → l.foldr max 0 ≤ P.gates.length := by
    intro l; induction l with
    | nil => intro _; simp
    | cons d tl ih =>
      intro hl; simp only [List.foldr_cons]
      exact max_le (hl d (by simp)) (ih fun x hx => hl x (by simp [hx]))
  exact hfold _ fun d hd => by simpa using hall d hd

/-- **Sharp height bound from `ConstBitsLe`**: if every constant in `P` has `bitLen ≤ B` and
`‖x i‖ ≤ R` (`1 ≤ R`), then every gate value of `P` at `x` has norm at most `(2^(B + 1) * R)^P.deg`
(independent of `P.gates.length`!). -/
theorem SLP.norm_values_le_of_constBitsLe {P : SLP n} {B : ℕ} (hP : P.ConstBitsLe B)
    (x : Fin n → ℂ) {R : ℝ} (hR : 1 ≤ R) (hx : ∀ i, ‖x i‖ ≤ R) :
    ∀ v ∈ P.values x, ‖v‖ ≤ ((2 : ℝ) ^ (B + 1) * R) ^ P.deg := by
  set C : ℝ := (2 : ℝ) ^ (B + 1) * R
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (B + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : 2 ≤ C := by nlinarith
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hxC : ∀ i, ‖x i‖ ≤ C := fun i => (hx i).trans (by nlinarith)
  have hcC : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ ≤ C := by
    intro c hc
    have hb : bitLen c ≤ B := hP (.const c) hc
    calc ‖(c : ℂ)‖ ≤ (2 : ℝ) ^ bitLen c := SLP.abs_le_two_pow_bitLen c
      _ ≤ (2 : ℝ) ^ (B + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ C := le_mul_of_one_le_right (by positivity) hR
  have key := SLP.scan_mag_deg x hC hxC P.gates [] [] rfl hcC (fun i => by simp)
  intro v hv
  simp only [SLP.values] at hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have h1 := key i
  rw [List.getD_eq_getElem _ _ hi] at h1
  exact h1.trans (pow_le_pow_right₀ hC1 (getD_le_foldr_max _ _))

/-- **Sharp error / Lipschitz propagation from `ConstBitsLe`**: combines `norm_values_le_of_constBitsLe`
with `SLP.norm_evalApprox_sub_eval_le`. -/
theorem SLP.norm_evalApprox_sub_eval_le_of_constBitsLe {P : SLP n} {B : ℕ} (hP : P.ConstBitsLe B)
    (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) (p : ℕ) {R δ : ℝ} (hR : 1 ≤ R)
    (hx : ∀ i, ‖x i‖ ≤ R) (hδ : 0 ≤ δ) (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ δ)
    (hsmall : (4 * ((2 : ℝ) ^ (B + 1) * R) ^ P.deg) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) ≤ 1) :
    ‖toC (P.evalApprox p y) - P.eval x‖ ≤
      (4 * ((2 : ℝ) ^ (B + 1) * R) ^ P.deg) ^ P.depth * (δ + 2 ^ (-(p : ℤ))) := by
  have hB : (1 : ℝ) ≤ ((2 : ℝ) ^ (B + 1) * R) ^ P.deg :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR)
  exact SLP.norm_evalApprox_sub_eval_le P x y p hB hδ hxy
    (SLP.norm_values_le_of_constBitsLe hP x hR hx) hsmall

end SLPPredicates

end GaloisGroups.E2E

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 2. Product-rule Lipschitz propagation (`Full_B_Algorithm.md` Lemma 1.1) -/

section ProductRuleLipschitz

/-- **`Full_B_Algorithm.md` Lemma 1.1 (Product-rule Lipschitz propagation):**
for `u, v : Fin N → ℂ` with `‖u i‖ ≤ 2^H` (`H ≥ 1`), `‖v i - u i‖ ≤ 2^L * ε`, and `2^L * ε ≤ 1`,
`‖∏ i, u i‖ ≤ 2^(N * H)` and `‖∏ i, v i - ∏ i, u i‖ ≤ N * 2^((N - 1) * (H + 1) + L) * ε`. -/
theorem product_rule_lipschitz {N H L : ℕ} {ε : ℝ} {u v : Fin N → ℂ}
    (hH : 1 ≤ H) (hε : 0 ≤ ε)
    (hu : ∀ i, ‖u i‖ ≤ (2 : ℝ) ^ H)
    (hdiff : ∀ i, ‖v i - u i‖ ≤ (2 : ℝ) ^ L * ε)
    (hsmall : (2 : ℝ) ^ L * ε ≤ 1) :
    ‖∏ i, u i‖ ≤ (2 : ℝ) ^ (N * H) ∧
    ‖∏ i, v i - ∏ i, u i‖ ≤ (N : ℝ) * (2 : ℝ) ^ ((N - 1) * (H + 1) + L) * ε := by
  have hprod_gen : ∀ (M : ℕ) (w : Fin M → ℂ), (∀ i, ‖w i‖ ≤ (2 : ℝ) ^ H) →
      ‖∏ i, w i‖ ≤ (2 : ℝ) ^ (M * H) := fun M w hw => by
    rw [norm_prod]
    calc ∏ i : Fin M, ‖w i‖ ≤ ∏ _ : Fin M, (2 : ℝ) ^ H := by gcongr with i _; exact hw i
      _ = ((2 : ℝ) ^ H) ^ M := by simp
      _ = (2 : ℝ) ^ (M * H) := by rw [← pow_mul, mul_comm]
  refine ⟨hprod_gen N u hu, ?_⟩
  induction N with
  | zero => simp
  | succ k ih =>
    have hv0 : ‖v 0‖ ≤ (2 : ℝ) ^ (H + 1) := by
      have h1 : ‖v 0‖ ≤ ‖u 0‖ + ‖v 0 - u 0‖ := by
        simpa [add_sub_cancel] using norm_add_le (u 0) (v 0 - u 0)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ H := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℝ) ^ H + (2 : ℝ) ^ H = (2 : ℝ) ^ (H + 1) := by ring
      linarith [hu 0, hdiff 0]
    have hprod_u : ‖∏ i : Fin k, u i.succ‖ ≤ (2 : ℝ) ^ (k * H) :=
      hprod_gen k (fun i => u i.succ) (fun i => hu i.succ)
    have hih := ih (fun i => hu i.succ) (fun i => hdiff i.succ)
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have hsplit : v 0 * ∏ i : Fin k, v i.succ - u 0 * ∏ i : Fin k, u i.succ =
        (v 0 - u 0) * (∏ i : Fin k, u i.succ) +
        v 0 * (∏ i : Fin k, v i.succ - ∏ i : Fin k, u i.succ) := by ring
    rw [hsplit]
    have hterm1 : ‖(v 0 - u 0) * ∏ i : Fin k, u i.succ‖ ≤ (2 : ℝ) ^ (k * (H + 1) + L) * ε := by
      rw [norm_mul]
      have hkH : (2 : ℝ) ^ (k * H) ≤ (2 : ℝ) ^ (k * (H + 1)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k (by omega))
      calc ‖v 0 - u 0‖ * ‖∏ i : Fin k, u i.succ‖
          ≤ ((2 : ℝ) ^ L * ε) * (2 : ℝ) ^ (k * H) :=
            mul_le_mul (hdiff 0) hprod_u (norm_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ L * ε) * (2 : ℝ) ^ (k * (H + 1)) :=
            mul_le_mul_of_nonneg_left hkH (by positivity)
        _ = (2 : ℝ) ^ (k * (H + 1) + L) * ε := by rw [pow_add]; ring
    have hterm2 : ‖v 0 * (∏ i : Fin k, v i.succ - ∏ i : Fin k, u i.succ)‖ ≤
        (k : ℝ) * (2 : ℝ) ^ (k * (H + 1) + L) * ε := by
      rw [norm_mul]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel] at hih
        calc ‖v 0‖ * ‖∏ i : Fin (m + 1), v i.succ - ∏ i : Fin (m + 1), u i.succ‖
            ≤ (2 : ℝ) ^ (H + 1) * (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m * (H + 1) + L) * ε) :=
              mul_le_mul hv0 hih (norm_nonneg _) (by positivity)
          _ = ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((m + 1) * (H + 1) + L) * ε := by
              rw [show (m + 1) * (H + 1) + L = (H + 1) + (m * (H + 1) + L) by ring, pow_add]; ring
    calc ‖(v 0 - u 0) * ∏ i : Fin k, u i.succ + v 0 * (∏ i : Fin k, v i.succ - ∏ i : Fin k, u i.succ)‖
        ≤ ‖(v 0 - u 0) * ∏ i : Fin k, u i.succ‖ +
          ‖v 0 * (∏ i : Fin k, v i.succ - ∏ i : Fin k, u i.succ)‖ := norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (k * (H + 1) + L) * ε + (k : ℝ) * (2 : ℝ) ^ (k * (H + 1) + L) * ε :=
          add_le_add hterm1 hterm2
      _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1 - 1) * (H + 1) + L) * ε := by
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

/-- Linear-combination Lipschitz bound (`Full_B_Algorithm.md` Lemma 1.1). -/
theorem linear_comb_lipschitz {a a' b b' : ℂ} {μ : ℤ} {La Lb : ℕ} {ε : ℝ}
    (ha : ‖a' - a‖ ≤ (2 : ℝ) ^ La * ε) (hb : ‖b' - b‖ ≤ (2 : ℝ) ^ Lb * ε) :
    ‖(a' + (μ : ℂ) * b') - (a + (μ : ℂ) * b)‖ ≤
      ((2 : ℝ) ^ La + (2 : ℝ) ^ (Lb + bitLen μ)) * ε := by
  have hsplit : (a' + (μ : ℂ) * b') - (a + (μ : ℂ) * b) = (a' - a) + (μ : ℂ) * (b' - b) := by ring
  rw [hsplit]
  have hμ : ‖(μ : ℂ)‖ ≤ (2 : ℝ) ^ bitLen μ := SLP.abs_le_two_pow_bitLen μ
  calc ‖(a' - a) + (μ : ℂ) * (b' - b)‖
      ≤ ‖a' - a‖ + ‖(μ : ℂ) * (b' - b)‖ := norm_add_le _ _
    _ = ‖a' - a‖ + ‖(μ : ℂ)‖ * ‖b' - b‖ := by rw [norm_mul]
    _ ≤ (2 : ℝ) ^ La * ε + (2 : ℝ) ^ bitLen μ * ((2 : ℝ) ^ Lb * ε) :=
        add_le_add ha (mul_le_mul hμ hb (norm_nonneg _) (by positivity))
    _ = ((2 : ℝ) ^ La + (2 : ℝ) ^ (Lb + bitLen μ)) * ε := by rw [pow_add]; ring

end ProductRuleLipschitz

/-! ## 3. Preservation of `VarsIn` and `ConstBitsLe` under shared-DAG builders -/

section DAGPredicates

variable {n : ℕ}

theorem bitLen_le_of_lt_pow {k B : ℕ} (hk : k < 2 ^ B) : bitLen (k : ℤ) ≤ B + 1 := by
  unfold bitLen
  have h1 : ((k : ℤ).natAbs) = k := Int.natAbs_natCast k
  rw [h1]
  have hsz : Nat.size k ≤ B := Nat.size_le.2 hk
  omega

theorem bitLen_int_le_of_bounds {z : ℤ} {M B : ℕ} (h0 : 0 ≤ z) (hz : z ≤ (M : ℤ))
    (hM : M < 2 ^ B) : bitLen z ≤ B + 1 := by
  lift z to ℕ using h0
  exact bitLen_le_of_lt_pow (lt_of_le_of_lt (Int.ofNat_le.1 hz) hM)

theorem slpConstOne_varsIn (S : List (Fin n)) : (slpConstOne n).VarsIn S := by
  intro g hg; simp [slpConstOne] at hg; subst hg; trivial

theorem slpConstOne_constBitsLe {B : ℕ} (hB : 2 ≤ B) : (slpConstOne n).ConstBitsLe B := by
  intro g hg; simp [slpConstOne] at hg; subst hg
  change bitLen 1 ≤ B; unfold bitLen; simp; omega

theorem slpAddConstMul_varsIn {P₁ P₂ : SLP n} {S : List (Fin n)} (μ : ℤ)
    (h1 : P₁.VarsIn S) (h2 : P₂.VarsIn S) : (slpAddConstMul P₁ P₂ μ).VarsIn S := by
  intro g hg
  simp only [slpAddConstMul, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with (hg | ⟨g₂, hg₂, rfl⟩) | (rfl | rfl | rfl)
  · exact h1 g hg
  · exact (SLPGate.varsIn_shift _ S g₂).2 (h2 g₂ hg₂)
  · trivial
  · trivial
  · trivial

theorem slpAddConstMul_constBitsLe {P₁ P₂ : SLP n} {B : ℕ} {μ : ℤ}
    (h1 : P₁.ConstBitsLe B) (h2 : P₂.ConstBitsLe B) (hμ : bitLen μ ≤ B) :
    (slpAddConstMul P₁ P₂ μ).ConstBitsLe B := by
  intro g hg
  simp only [slpAddConstMul, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with (hg | ⟨g₂, hg₂, rfl⟩) | (rfl | rfl | rfl)
  · exact h1 g hg
  · exact (SLPGate.constBitsLe_shift _ B g₂).2 (h2 g₂ hg₂)
  · exact hμ
  · trivial
  · trivial

theorem emitLeafProdAux_varsIn (i_t : ℕ) (S : List (Fin n)) :
    ∀ (xs : List (Fin n)) (cur acc : ℕ), (∀ x ∈ xs, x ∈ S) →
      ∀ g ∈ emitLeafProdAux i_t xs cur acc, g.varsIn S
  | [], _, _, _, _, hg => by simp [emitLeafProdAux] at hg
  | x :: xs, cur, acc, hxs, g, hg => by
    simp only [emitLeafProdAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl | rfl) | hg
    · exact hxs x (by simp)
    · trivial
    · trivial
    · exact emitLeafProdAux_varsIn i_t S xs (cur + 3) (cur + 2)
        (fun y hy => hxs y (by simp [hy])) g hg

theorem emitLeafProdAux_constBitsLe (i_t B : ℕ) :
    ∀ (xs : List (Fin n)) (cur acc : ℕ) (g : SLPGate n),
      g ∈ emitLeafProdAux i_t xs cur acc → g.constBitsLe B
  | [], _, _, _, hg => by simp [emitLeafProdAux] at hg
  | _ :: xs, cur, acc, g, hg => by
    simp only [emitLeafProdAux, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl | rfl) | hg
    · trivial
    · trivial
    · trivial
    · exact emitLeafProdAux_constBitsLe i_t B xs (cur + 3) (cur + 2) g hg

theorem emitLeafProd_varsIn (t : ℤ) (xs S : List (Fin n)) (off : ℕ) (hxs : ∀ x ∈ xs, x ∈ S) :
    ∀ g ∈ emitLeafProd n t xs off, g.varsIn S := by
  intro g hg
  simp only [emitLeafProd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | hg
  · trivial
  · trivial
  · exact emitLeafProdAux_varsIn off S xs (off + 2) (off + 1) hxs g hg

theorem emitLeafProd_constBitsLe {t : ℤ} {B : ℕ} (ht : bitLen t ≤ B) (h1 : 2 ≤ B)
    (xs : List (Fin n)) (off : ℕ) : ∀ g ∈ emitLeafProd n t xs off, g.constBitsLe B := by
  intro g hg
  simp only [emitLeafProd, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | hg
  · exact ht
  · change bitLen 1 ≤ B; unfold bitLen; simp; omega
  · exact emitLeafProdAux_constBitsLe off B xs (off + 2) (off + 1) g hg

theorem blockProdAtSLP_varsIn (t : ℤ) (xs : List (Fin n)) :
    (blockProdAtSLP n t xs).VarsIn xs :=
  emitLeafProd_varsIn t xs xs 0 (fun _ h => h)

theorem blockProdAtSLP_constBitsLe {t : ℤ} {B : ℕ} (ht : bitLen t ≤ B) (h1 : 2 ≤ B)
    (xs : List (Fin n)) : (blockProdAtSLP n t xs).ConstBitsLe B :=
  emitLeafProd_constBitsLe ht h1 xs 0

theorem emitBlockProdsAux_varsIn (t : ℤ) (S : List (Fin n)) :
    ∀ (Ls : List (List (Fin n))) (gs : List (SLPGate n)) (idxs : List ℕ),
      (∀ g ∈ gs, g.varsIn S) → (∀ L ∈ Ls, ∀ x ∈ L, x ∈ S) →
      ∀ g ∈ (emitBlockProdsAux n t Ls gs idxs).1, g.varsIn S
  | [], _, _, hgs, _, g, hg => hgs g hg
  | L :: Ls, gs, idxs, hgs, hLs, g, hg => by
    refine emitBlockProdsAux_varsIn t S Ls _ _ ?_ (fun L' hL' => hLs L' (by simp [hL'])) g hg
    intro g' hg'
    rcases List.mem_append.1 hg' with hg' | hg'
    · exact hgs g' hg'
    · exact emitLeafProd_varsIn t L S gs.length (hLs L (by simp)) g' hg'

theorem emitBlockProdsAux_constBitsLe {t : ℤ} {B : ℕ} (ht : bitLen t ≤ B) (h1 : 2 ≤ B) :
    ∀ (Ls : List (List (Fin n))) (gs : List (SLPGate n)) (idxs : List ℕ),
      (∀ g ∈ gs, g.constBitsLe B) →
      ∀ g ∈ (emitBlockProdsAux n t Ls gs idxs).1, g.constBitsLe B
  | [], _, _, hgs, g, hg => hgs g hg
  | L :: Ls, gs, idxs, hgs, g, hg => by
    refine emitBlockProdsAux_constBitsLe ht h1 Ls _ _ ?_ g hg
    intro g' hg'
    rcases List.mem_append.1 hg' with hg' | hg'
    · exact hgs g' hg'
    · exact emitLeafProd_constBitsLe ht h1 L gs.length g' hg'

theorem hornerTailGates_varsIn (i_c : ℕ) (S : List (Fin n)) :
    ∀ (ridxs : List ℕ) (cur acc : ℕ) (g : SLPGate n),
      g ∈ hornerTailGates i_c ridxs cur acc → g.varsIn S
  | [], _, _, _, hg => by simp [hornerTailGates] at hg
  | _ :: rest, cur, acc, g, hg => by
    simp only [hornerTailGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · trivial
    · trivial
    · exact hornerTailGates_varsIn i_c S rest (cur + 2) (cur + 1) g hg

theorem hornerTailGates_constBitsLe (i_c B : ℕ) :
    ∀ (ridxs : List ℕ) (cur acc : ℕ) (g : SLPGate n),
      g ∈ hornerTailGates i_c ridxs cur acc → g.constBitsLe B
  | [], _, _, _, hg => by simp [hornerTailGates] at hg
  | _ :: rest, cur, acc, g, hg => by
    simp only [hornerTailGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · trivial
    · trivial
    · exact hornerTailGates_constBitsLe i_c B rest (cur + 2) (cur + 1) g hg

theorem hornerFromIdxs_varsIn (c : ℤ) (gs : List (SLPGate n)) (idxs : List ℕ) (S : List (Fin n))
    (hgs : ∀ g ∈ gs, g.varsIn S) : (hornerFromIdxs n c gs idxs).VarsIn S := by
  intro g hg
  simp only [hornerFromIdxs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | (rfl | rfl)) | hg
  · exact hgs g hg
  · trivial
  · trivial
  · exact hornerTailGates_varsIn _ S _ _ _ g hg

theorem hornerFromIdxs_constBitsLe {c : ℤ} {B : ℕ} (hc : bitLen c ≤ B) (h1 : 1 ≤ B)
    (gs : List (SLPGate n)) (idxs : List ℕ) (hgs : ∀ g ∈ gs, g.constBitsLe B) :
    (hornerFromIdxs n c gs idxs).ConstBitsLe B := by
  intro g hg
  simp only [hornerFromIdxs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | (rfl | rfl)) | hg
  · exact hgs g hg
  · exact hc
  · change bitLen 0 ≤ B; unfold bitLen; simp; omega
  · exact hornerTailGates_constBitsLe _ B _ _ _ g hg

theorem vdmTailGates_varsIn (S : List (Fin n)) :
    ∀ (ps : List (ℕ × ℕ)) (cur acc : ℕ) (g : SLPGate n),
      g ∈ vdmTailGates ps cur acc → g.varsIn S
  | [], _, _, _, hg => by simp [vdmTailGates] at hg
  | (_, _) :: rest, cur, acc, g, hg => by
    simp only [vdmTailGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · trivial
    · trivial
    · exact vdmTailGates_varsIn S rest (cur + 2) (cur + 1) g hg

theorem vdmTailGates_constBitsLe (B : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (cur acc : ℕ) (g : SLPGate n),
      g ∈ vdmTailGates ps cur acc → g.constBitsLe B
  | [], _, _, _, hg => by simp [vdmTailGates] at hg
  | (_, _) :: rest, cur, acc, g, hg => by
    simp only [vdmTailGates, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hg
    · trivial
    · trivial
    · exact vdmTailGates_constBitsLe B rest (cur + 2) (cur + 1) g hg

theorem vdmFromIdxs_varsIn (gs : List (SLPGate n)) (idxs : List ℕ) (S : List (Fin n))
    (hgs : ∀ g ∈ gs, g.varsIn S) : (vdmFromIdxs n gs idxs).VarsIn S := by
  intro g hg
  simp only [vdmFromIdxs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | rfl) | hg
  · exact hgs g hg
  · trivial
  · exact vdmTailGates_varsIn S _ _ _ g hg

theorem vdmFromIdxs_constBitsLe {B : ℕ} (h1 : 2 ≤ B) (gs : List (SLPGate n)) (idxs : List ℕ)
    (hgs : ∀ g ∈ gs, g.constBitsLe B) : (vdmFromIdxs n gs idxs).ConstBitsLe B := by
  intro g hg
  simp only [vdmFromIdxs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (hg | rfl) | hg
  · exact hgs g hg
  · change bitLen 1 ≤ B; unfold bitLen; simp; omega
  · exact vdmTailGates_constBitsLe B _ _ _ g hg

theorem prodShiftTail_varsIn (i_t : ℕ) (S : List (Fin n)) :
    ∀ (zs : List (SLP n)) (cur acc : ℕ), (∀ z ∈ zs, z.VarsIn S) →
      ∀ g ∈ prodShiftTail i_t zs cur acc, g.varsIn S
  | [], _, _, _, _, hg => by simp [prodShiftTail] at hg
  | z :: rest, cur, acc, hzs, g, hg => by
    simp only [prodShiftTail, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with (⟨g₀, hg₀, rfl⟩ | (rfl | rfl)) | hg
    · exact (SLPGate.varsIn_shift _ S g₀).2 (hzs z (by simp) g₀ hg₀)
    · trivial
    · trivial
    · exact prodShiftTail_varsIn i_t S rest _ _ (fun w hw => hzs w (by simp [hw])) g hg

theorem prodShiftTail_constBitsLe (i_t B : ℕ) :
    ∀ (zs : List (SLP n)) (cur acc : ℕ), (∀ z ∈ zs, z.ConstBitsLe B) →
      ∀ g ∈ prodShiftTail i_t zs cur acc, g.constBitsLe B
  | [], _, _, _, _, hg => by simp [prodShiftTail] at hg
  | z :: rest, cur, acc, hzs, g, hg => by
    simp only [prodShiftTail, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    rcases hg with (⟨g₀, hg₀, rfl⟩ | (rfl | rfl)) | hg
    · exact (SLPGate.constBitsLe_shift _ B g₀).2 (hzs z (by simp) g₀ hg₀)
    · trivial
    · trivial
    · exact prodShiftTail_constBitsLe i_t B rest _ _ (fun w hw => hzs w (by simp [hw])) g hg

theorem prodShiftSLP_varsIn (t : ℤ) (zs : List (SLP n)) (S : List (Fin n))
    (hzs : ∀ z ∈ zs, z.VarsIn S) : (prodShiftSLP n t zs).VarsIn S := by
  intro g hg
  simp only [prodShiftSLP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | hg
  · trivial
  · trivial
  · exact prodShiftTail_varsIn 0 S zs 2 1 hzs g hg

theorem prodShiftSLP_constBitsLe {t : ℤ} {B : ℕ} (ht : bitLen t ≤ B) (h1 : 2 ≤ B)
    (zs : List (SLP n)) (hzs : ∀ z ∈ zs, z.ConstBitsLe B) :
    (prodShiftSLP n t zs).ConstBitsLe B := by
  intro g hg
  simp only [prodShiftSLP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with (rfl | rfl) | hg
  · exact ht
  · change bitLen 1 ≤ B; unfold bitLen; simp; omega
  · exact prodShiftTail_constBitsLe 0 B zs 2 1 hzs g hg

end DAGPredicates

/-! ## 4. Pigeonhole and polynomial-root separating-integer existence lemmas -/

section SeparatingExistence

/-- Pigeonhole linear-combination separation: given `k` complex pairs `(u i, v i)` that are never
both zero, there exists `μ ∈ {0, …, k}` such that `u i + (1 + μ) * v i ≠ 0` for all `i : Fin k`. -/
theorem exists_sep_linear_comb {k : ℕ} (u v : Fin k → ℂ) (hne : ∀ i, u i ≠ 0 ∨ v i ≠ 0) :
    ∃ μ : ℕ, μ ≤ k ∧ ∀ i : Fin k, u i + ((1 + μ : ℕ) : ℂ) * v i ≠ 0 := by
  classical
  -- Each `i : Fin k` forbids at most one `μ ∈ Fin (k + 1)`
  let bad : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun μ => ∃ i : Fin k, u i + ((1 + μ.1 : ℕ) : ℂ) * v i = 0
  have hcard_lt : bad.card < (Finset.univ : Finset (Fin (k + 1))).card := by
    let pick : Fin k → Option (Fin (k + 1)) := fun i =>
      (List.finRange (k + 1)).find? fun μ => decide (u i + ((1 + μ.1 : ℕ) : ℂ) * v i = 0)
    have hsub : bad ⊆ Finset.univ.biUnion fun i : Fin k => (pick i).toFinset := by
      intro μ hμ
      rw [Finset.mem_filter] at hμ
      obtain ⟨-, i, hi⟩ := hμ
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      cases hf : pick i with
      | none =>
        have hnone := List.find?_eq_none.1 hf μ (List.mem_finRange μ)
        simp only [decide_eq_true_eq] at hnone
        exact absurd hi hnone
      | some μ' =>
        have hμ' : u i + ((1 + μ'.1 : ℕ) : ℂ) * v i = 0 := by
          have := List.find?_some hf; simpa using this
        have hEq : μ = μ' := by
          by_cases hv : v i = 0
          · rcases hne i with hu | hv'
            · simp [hv] at hi; exact absurd hi hu
            · exact absurd hv hv'
          · have hmul : (((1 + μ.1 : ℕ) : ℂ) - ((1 + μ'.1 : ℕ) : ℂ)) * v i = 0 := by
              linear_combination hi - hμ'
            have hcast : ((1 + μ.1 : ℕ) : ℂ) = ((1 + μ'.1 : ℕ) : ℂ) :=
              sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hv)
            have hnat : 1 + μ.1 = 1 + μ'.1 := Nat.cast_injective hcast
            exact Fin.ext (by omega)
        subst hEq; simp
    have hle : bad.card ≤ ∑ i : Fin k, (pick i).toFinset.card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have heach : ∀ i : Fin k, (pick i).toFinset.card ≤ 1 := fun i => by
      cases pick i <;> simp
    have hsum : ∑ i : Fin k, (pick i).toFinset.card ≤ k := by
      calc ∑ i : Fin k, (pick i).toFinset.card ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => heach i
        _ = k := by simp
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨μ, -, hμnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨μ.1, Nat.le_of_lt_succ μ.2, fun i hi => hμnot (Finset.mem_filter.2 ⟨Finset.mem_univ μ, i, hi⟩)⟩

/-- Polynomial-root avoidance over `ℕ`: given a list of nonzero complex polynomials `ps`, there is
a natural number `t ≤ (ps.map Polynomial.natDegree).sum` where every `p ∈ ps` evaluates to nonzero. -/
theorem exists_nat_eval_ne_zero (ps : List ℂ[X]) (hne : ∀ p ∈ ps, p ≠ 0) :
    ∃ t : ℕ, t ≤ (ps.map Polynomial.natDegree).sum ∧ ∀ p ∈ ps, p.eval (t : ℂ) ≠ 0 := by
  classical
  set P : ℂ[X] := ps.prod
  have hPne : P ≠ 0 := List.prod_ne_zero (fun h0 => hne 0 h0 rfl)
  have hdeg : P.natDegree ≤ (ps.map Polynomial.natDegree).sum := by
    clear hPne hne
    induction ps with
    | nil => simp [P]
    | cons p tl ih =>
      simp only [P, List.prod_cons, List.map_cons, List.sum_cons]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add_left ih _)
  set B := (ps.map Polynomial.natDegree).sum
  let cand : Finset ℂ := (Finset.range (B + 1)).image (fun t : ℕ => (t : ℂ))
  have hcand_card : cand.card = B + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hroots_card : P.roots.toFinset.card ≤ B :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg)
  have hlt : P.roots.toFinset.card < cand.card := by omega
  obtain ⟨z, hz_cand, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨t, ht_range, rfl⟩ := Finset.mem_image.1 hz_cand
  refine ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 ht_range), fun p hp heval => ?_⟩
  have hPeval : P.eval (t : ℂ) = 0 := by
    have hdvd : p ∣ P := List.dvd_prod hp
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Polynomial.eval_mul, heval, zero_mul]
  exact hz_not (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hPne).2 hPeval))

/-- Existence of `t ≤ r^3` separating the block products `∏_{x ∈ Ls[i]} (t - α x)` when `Ls` are
pairwise disjoint nonempty subsets of `Fin n` summing to `r` and `α` is injective. -/
theorem exists_blockProd_distinct {n : ℕ} (Ls : List (List (Fin n))) (α : Fin n → ℂ)
    (hinj : Function.Injective α)
    (hne : ∀ L ∈ Ls, L ≠ [])
    (hdisj : ∀ (i j : Fin Ls.length), i ≠ j → ∀ x, x ∈ Ls[i] → x ∉ Ls[j]) :
    let r := (Ls.map List.length).sum
    ∃ t : ℕ, t ≤ r ^ 3 ∧
      ∀ (i j : Fin Ls.length), i ≠ j →
        (Ls[i].map fun x => (t : ℂ) - α x).prod ≠ (Ls[j].map fun x => (t : ℂ) - α x).prod := by
  intro r
  let blockPoly : List (Fin n) → ℂ[X] := fun L => (L.map fun x => X - C (α x)).prod
  have hdeg_bp : ∀ L : List (Fin n), (blockPoly L).natDegree ≤ L.length := by
    intro L; induction L with
    | nil => simp [blockPoly]
    | cons x tl ih =>
      simp only [blockPoly, List.map_cons, List.prod_cons, List.length_cons]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hx1 : (X - C (α x) : ℂ[X]).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_X_sub_C]
      have htl : (tl.map fun x => X - C (α x)).prod.natDegree ≤ tl.length := ih
      omega
  have heval_bp : ∀ (L : List (Fin n)) (z : ℂ),
      (blockPoly L).eval z = (L.map fun x => z - α x).prod := by
    intro L z; induction L with
    | nil => simp [blockPoly]
    | cons x tl ih => simp [blockPoly, ih]
  let pairs : List (Fin Ls.length × Fin Ls.length) :=
    (List.finRange Ls.length).flatMap fun i =>
      ((List.finRange Ls.length).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)
  let ps : List ℂ[X] := pairs.map fun p => blockPoly Ls[p.1] - blockPoly Ls[p.2]
  have hps_ne : ∀ q ∈ ps, q ≠ 0 := by
    intro q hq
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.1 hq
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hp
    obtain ⟨i', j', hlt, hpair⟩ := hp
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    have hij : i' ≠ j' := fun h => by subst h; omega
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil Ls[i'] (hne _ (List.getElem_mem _))
    intro hzero
    have hev : (blockPoly Ls[i'] - blockPoly Ls[j']).eval (α x₀) = 0 := by rw [hzero]; simp
    rw [Polynomial.eval_sub, heval_bp, heval_bp] at hev
    have h1 : (Ls[i'].map fun x => α x₀ - α x).prod = 0 :=
      List.prod_eq_zero (List.mem_map.2 ⟨x₀, hx₀, sub_self _⟩)
    rw [h1, zero_sub, neg_eq_zero] at hev
    obtain ⟨y, hy, hy0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hev)
    have hxy : x₀ = y := hinj (sub_eq_zero.1 hy0)
    exact hdisj i' j' hij x₀ hx₀ (hxy ▸ hy)
  obtain ⟨t, ht_le, ht_ne⟩ := exists_nat_eval_ne_zero ps hps_ne
  -- Bound `(ps.map natDegree).sum ≤ r^3`
  have hlen_le : Ls.length ≤ r := by
    have aux : ∀ l : List (List (Fin n)), (∀ L ∈ l, L ≠ []) → l.length ≤ (l.map List.length).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons L tl ih =>
        intro hl
        have hpos : 0 < L.length := List.length_pos_iff.2 (hl L (by simp))
        have htl := ih fun L' hL' => hl L' (by simp [hL'])
        simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact aux Ls hne
  have hdeg_each : ∀ q ∈ ps, q.natDegree ≤ r := by
    intro q hq
    obtain ⟨⟨i, j⟩, -, rfl⟩ := List.mem_map.1 hq
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (hdeg_bp Ls[i]).trans (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem _)))
    · exact (hdeg_bp Ls[j]).trans (List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.getElem_mem _)))
  have hsum_le : (ps.map Polynomial.natDegree).sum ≤ ps.length * r := by
    have aux : ∀ l : List ℂ[X], (∀ q ∈ l, q.natDegree ≤ r) → (l.map Polynomial.natDegree).sum ≤ l.length * r := by
      intro l; induction l with
      | nil => intro _; simp
      | cons q tl ih =>
        intro hl
        have hq := hl q (by simp)
        have htl := ih fun q' hq' => hl q' (by simp [hq'])
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    exact aux ps hdeg_each
  have hpairs_le : pairs.length ≤ Ls.length * Ls.length := by
    have aux : ∀ l : List (Fin Ls.length),
        (l.flatMap fun i => ((List.finRange Ls.length).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)).length ≤
          l.length * Ls.length := by
      intro l; induction l with
      | nil => simp
      | cons i tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
        have hf : ((List.finRange Ls.length).filter fun j => decide (i.1 < j.1)).length ≤ Ls.length :=
          (List.length_filter_le _ _).trans (by simp)
        omega
    simpa [pairs] using aux (List.finRange Ls.length)
  have hps_len : ps.length ≤ r * r := by
    simp only [ps, List.length_map]
    exact hpairs_le.trans (Nat.mul_le_mul hlen_le hlen_le)
  have ht_r3 : t ≤ r ^ 3 := by
    calc t ≤ (ps.map Polynomial.natDegree).sum := ht_le
      _ ≤ ps.length * r := hsum_le
      _ ≤ (r * r) * r := Nat.mul_le_mul_right r hps_len
      _ = r ^ 3 := by ring
  refine ⟨t, ht_r3, fun i j hij heq => ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hmem : blockPoly Ls[i] - blockPoly Ls[j] ∈ ps :=
      List.mem_map.2 ⟨(i, j), List.mem_flatMap.2 ⟨i, List.mem_finRange i,
        List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hlt⟩, rfl⟩⟩, rfl⟩
    have hne0 := ht_ne _ hmem
    rw [Polynomial.eval_sub, heval_bp, heval_bp] at hne0
    exact hne0 (sub_eq_zero.2 heq)
  · have hmem : blockPoly Ls[j] - blockPoly Ls[i] ∈ ps :=
      List.mem_map.2 ⟨(j, i), List.mem_flatMap.2 ⟨j, List.mem_finRange j,
        List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_finRange i, by simpa using hgt⟩, rfl⟩⟩, rfl⟩
    have hne0 := ht_ne _ hmem
    rw [Polynomial.eval_sub, heval_bp, heval_bp] at hne0
    exact hne0 (sub_eq_zero.2 heq.symm)

/-- Existence of `c ≤ d * ts.length` separating Horner linear combinations `∑ c^j v (τ j)` from
`∑ c^j v j` for every nontrivial permutation `τ ∈ ts` when `v : Fin d → ℂ` is injective. -/
theorem exists_horner_sep {d : ℕ} (v : Fin d → ℂ) (hv : Function.Injective v)
    (ts : List (Perm (Fin d))) (hts : ∀ τ ∈ ts, τ ≠ 1) :
    ∃ c : ℕ, c ≤ d * ts.length ∧
      ∀ τ ∈ ts, (∑ j : Fin d, (c : ℂ) ^ j.1 * v (τ j)) ≠ ∑ j : Fin d, (c : ℂ) ^ j.1 * v j := by
  let polyOf : Perm (Fin d) → ℂ[X] := fun τ =>
    ∑ j : Fin d, C (v (τ j) - v j) * X ^ j.1
  let ps : List ℂ[X] := ts.map polyOf
  have hcoeff : ∀ (τ : Perm (Fin d)) (j : Fin d), (polyOf τ).coeff j.1 = v (τ j) - v j := by
    intro τ j
    change Polynomial.lcoeff ℂ j.1 (∑ k : Fin d, C (v (τ k) - v k) * X ^ k.1) = v (τ j) - v j
    rw [map_sum, Finset.sum_eq_single j]
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h.symm)
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        if_neg hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hps_ne : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hp
    have hne1 : τ ≠ 1 := hts τ hτ
    have hex : ∃ j : Fin d, τ j ≠ j := by
      by_contra hall; push Not at hall
      exact hne1 (Equiv.ext hall)
    obtain ⟨j, hj⟩ := hex
    intro h0
    have hc := hcoeff τ j
    rw [h0, Polynomial.coeff_zero] at hc
    exact hj (hv (sub_eq_zero.1 hc.symm))
  have hdeg_le : ∀ p ∈ ps, p.natDegree ≤ d := by
    intro p hp
    obtain ⟨τ, _, rfl⟩ := List.mem_map.1 hp
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le d, fun j _ => ?_⟩
    refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.natDegree_C]
  obtain ⟨c, hc_le, hc_ne⟩ := exists_nat_eval_ne_zero ps hps_ne
  have hsum : (ps.map Polynomial.natDegree).sum ≤ d * ts.length := by
    have aux : ∀ l : List ℂ[X], (∀ p ∈ l, p.natDegree ≤ d) →
        (l.map Polynomial.natDegree).sum ≤ d * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons p tl ih =>
        intro hl
        have h1 := hl p (by simp)
        have h2 := ih fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    simpa [ps] using aux ps hdeg_le
  refine ⟨c, hc_le.trans hsum, fun τ hτ heq => ?_⟩
  have hne0 := hc_ne (polyOf τ) (List.mem_map.2 ⟨τ, hτ, rfl⟩)
  have hev : (polyOf τ).eval (c : ℂ) =
      (∑ j : Fin d, (c : ℂ) ^ j.1 * v (τ j)) - ∑ j : Fin d, (c : ℂ) ^ j.1 * v j := by
    change Polynomial.evalRingHom (c : ℂ) (∑ j : Fin d, C (v (τ j) - v j) * X ^ j.1) = _
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [hev] at hne0
  exact hne0 (sub_eq_zero.2 heq)

/-- Existence of `t ≤ d * ws.length` separating shifted products `∏ j, (t - w j)` from
`∏ j, (t - z j)` whenever each `w ∈ ws` attains some value not in `{z j | j : Fin d}`. -/
theorem exists_prodShift_sep {d : ℕ} (z : Fin d → ℂ) (ws : List (Fin d → ℂ))
    (hws : ∀ w ∈ ws, ∃ j : Fin d, ∀ k : Fin d, w j ≠ z k) :
    ∃ t : ℕ, t ≤ d * ws.length ∧
      ∀ w ∈ ws, (∏ j : Fin d, ((t : ℂ) - w j)) ≠ ∏ j : Fin d, ((t : ℂ) - z j) := by
  let polyOf : (Fin d → ℂ) → ℂ[X] := fun w =>
    (∏ j : Fin d, (X - C (w j))) - ∏ j : Fin d, (X - C (z j))
  let ps : List ℂ[X] := ws.map polyOf
  have hps_ne : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hp
    obtain ⟨j₀, hj₀⟩ := hws w hw
    intro h0
    have hev : (polyOf w).eval (w j₀) = 0 := by rw [h0]; simp
    simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    have h1 : ∏ j : Fin d, (w j₀ - w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self _)
    rw [h1, zero_sub, neg_eq_zero] at hev
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 hev
    exact hj₀ k (sub_eq_zero.1 hk)
  have hdeg_prod : ∀ u : Fin d → ℂ, (∏ j : Fin d, (X - C (u j) : ℂ[X])).natDegree ≤ d := fun u => by
    refine (Polynomial.natDegree_prod_le _ _).trans (le_of_eq ?_)
    calc ∑ j : Fin d, (X - C (u j) : ℂ[X]).natDegree = ∑ _ : Fin d, 1 := by
          refine Finset.sum_congr rfl fun j _ => Polynomial.natDegree_X_sub_C _
      _ = d := by simp
  have hdeg_le : ∀ p ∈ ps, p.natDegree ≤ d := by
    intro p hp; obtain ⟨w, _, rfl⟩ := List.mem_map.1 hp
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_prod w) (hdeg_prod z))
  obtain ⟨t, ht_le, ht_ne⟩ := exists_nat_eval_ne_zero ps hps_ne
  have hsum : (ps.map Polynomial.natDegree).sum ≤ d * ws.length := by
    have aux : ∀ l : List ℂ[X], (∀ p ∈ l, p.natDegree ≤ d) →
        (l.map Polynomial.natDegree).sum ≤ d * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons p tl ih =>
        intro hl
        have h1 := hl p (by simp)
        have h2 := ih fun q hq => hl q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]; omega
    simpa [ps] using aux ps hdeg_le
  refine ⟨t, ht_le.trans hsum, fun w hw heq => ?_⟩
  have hne0 := ht_ne (polyOf w) (List.mem_map.2 ⟨w, hw, rfl⟩)
  simp only [polyOf, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X,
    Polynomial.eval_C] at hne0
  exact hne0 (sub_eq_zero.2 heq)

end SeparatingExistence

/-! ## 5. Galois-orbit finset bridges for `sepPairsRelabelP` and `sepDistinctSLPsP` -/

section GaloisOrbitBridges

/-- Relabel composition law for `SLP.relabel`. -/
theorem slp_relabel_comp {n : ℕ} (E : SLP n) (π σ : Perm (Fin n)) :
    (E.relabel σ).relabel π = E.relabel ⇑(π * σ) := by
  simp only [SLP.relabel, List.map_map]; congr 1
  exact List.map_congr_left fun g _ => by cases g <;> rfl

/-- Relabel by identity permutation is the identity. -/
theorem slp_relabel_one {n : ℕ} (E : SLP n) : E.relabel (1 : Perm (Fin n)) = E := by
  cases E with | mk gs =>
  simp only [SLP.relabel, SLP.mk.injEq]
  exact List.map_id'' (fun g => by cases g <;> rfl) gs

/-- Galois equivariance of `slpVal`: if `slpVal ℓ P = slpVal ℓ Q` and `π ∈ GalLab f ℓ`, then
`slpVal ℓ (P.relabel π) = slpVal ℓ (Q.relabel π)`. -/
theorem slpVal_relabel_eq_of_mem_galLab {f : ℤ[X]} {ℓ : Labelling f}
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ)
    {P Q : SLP f.natDegree} (hPQ : slpVal ℓ P = slpVal ℓ Q) :
    slpVal ℓ (P.relabel π) = slpVal ℓ (Q.relabel π) := by
  obtain ⟨τ, hτ⟩ := hπ
  let α : Fin f.natDegree → (fQ f).SplittingField := fun i =>
    (splittingFieldLabel (fQ f) ℂ ℓ i : (fQ f).SplittingField)
  let ι : (fQ f).SplittingField →+* ℂ := algebraMap (fQ f).SplittingField ℂ
  have hval : ∀ R : SLP f.natDegree, ι (R.eval α) = slpVal ℓ R := fun R => by
    rw [SLP.eval_map ι R α]
    change R.eval (fun i => ι (α i)) = R.eval (fun i => (ℓ i : ℂ))
    congr 1; funext i
    exact algebraMap_splittingFieldLabel (fQ f) ℂ ℓ i
  have hPQ_sf : P.eval α = Q.eval α := ι.injective (by rw [hval P, hval Q, hPQ])
  have hrel_sf : ∀ R : SLP f.natDegree, (R.relabel π).eval α = τ (R.eval α) := fun R => by
    rw [SLP.eval_relabel]
    change R.eval (α ∘ ⇑π) = τ.toRingHom (R.eval α)
    rw [SLP.eval_map τ.toRingHom R α]
    congr 1; funext i
    change α (π i) = τ (α i)
    rw [← hτ]
    exact splittingFieldLabel_galPerm (fQ f) ℂ ℓ τ i
  rw [← hval (P.relabel π), ← hval (Q.relabel π), hrel_sf P, hrel_sf Q, hPQ_sf]

/-- **Galois-orbit bridge for `sepPairsRelabelP_spec`**: if `U ≤ GalLab f ℓ` fixes `slpVal ℓ E`
and `U.relIndex (GalLab f ℓ) ≤ M`, and all permutations in `pairs` lie in `GalLab f ℓ`, then the
Galois-orbit hypothesis of `sepPairsRelabelP_spec` holds. -/
theorem galOrbit_finset_of_stab {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ}
    {U : Subgroup (Perm (Fin f.natDegree))} (_hUle : U ≤ GalLab f ℓ)
    (hUidx : U.relIndex (GalLab f ℓ) ≤ M)
    {E : SLP f.natDegree} (hEfix : ∀ u ∈ U, slpVal ℓ (E.relabel u) = slpVal ℓ E)
    {pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree))}
    (hpairs : ∀ p ∈ pairs, p.1 ∈ GalLab f ℓ ∧ p.2 ∈ GalLab f ℓ) :
    ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (E.relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (E.relabel σ) → slpVal ℓ (E.relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ p ∈ pairs, slpVal ℓ (E.relabel p.1) ∈ Eset ∧ slpVal ℓ (E.relabel p.2) ∈ Eset) := by
  classical
  let G := GalLab f ℓ
  let UG := U.subgroupOf G
  have hwell : ∀ g₁ g₂ : G, (g₁⁻¹ * g₂ : G) ∈ UG →
      slpVal ℓ (E.relabel g₁.1) = slpVal ℓ (E.relabel g₂.1) := by
    intro g₁ g₂ hrel
    have h1 : slpVal ℓ (E.relabel ⇑(g₁.1⁻¹ * g₂.1)) = slpVal ℓ E := hEfix (g₁.1⁻¹ * g₂.1) hrel
    have h2 := slpVal_relabel_eq_of_mem_galLab g₁.2 h1
    rw [slp_relabel_comp, mul_inv_cancel_left] at h2
    exact h2.symm
  let valQ : (G ⧸ UG) → ℂ := Quotient.lift (fun g : G => slpVal ℓ (E.relabel g.1)) (fun g₁ g₂ h =>
    hwell g₁ g₂ (QuotientGroup.leftRel_apply.1 h))
  let Eset : Finset ℂ := Finset.univ.image valQ
  have hmem_G : ∀ g : G, slpVal ℓ (E.relabel g.1) ∈ Eset := fun g =>
    Finset.mem_image.2 ⟨QuotientGroup.mk g, Finset.mem_univ _, rfl⟩
  have hcard : Eset.card ≤ M + 1 := by
    calc Eset.card ≤ (Finset.univ : Finset (G ⧸ UG)).card := Finset.card_image_le
      _ = Nat.card (G ⧸ UG) := (Nat.card_eq_fintype_card).symm
      _ = U.relIndex G := rfl
      _ ≤ M := hUidx
      _ ≤ M + 1 := Nat.le_succ M
  refine ⟨Eset, hcard, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
    induction q using QuotientGroup.induction_on with | H g =>
    exact ⟨g.1, rfl⟩
  · intro π hπ e he σ hσ
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
    induction q using QuotientGroup.induction_on with | H g =>
    change slpVal ℓ (E.relabel g.1) = slpVal ℓ (E.relabel σ) at hσ
    have hval_eq := slpVal_relabel_eq_of_mem_galLab hπ hσ.symm
    rw [slp_relabel_comp, slp_relabel_comp] at hval_eq
    rw [hval_eq]
    exact hmem_G ⟨π * g.1, G.mul_mem hπ g.2⟩
  · intro p hp
    have ⟨h1, h2⟩ := hpairs p hp
    exact ⟨hmem_G ⟨p.1, h1⟩, hmem_G ⟨p.2, h2⟩⟩

/-- **Galois-orbit bridge for `sepDistinctSLPsP_spec` on transitive block products**:
given a valid internal node `T = .node cs`, `A ≤ GalLab f ℓ` acting transitively on `cs` with
`InAutTree A T` and `A.relIndex (GalLab f ℓ) * cs.length ≤ M`, the block products
`Es = cs.map (fun c => blockProdAtSLP n t c.leaves)` satisfy the orbit hypothesis of
`sepDistinctSLPsP_spec`. -/
theorem galOrbit_finset_of_blockProds {f : ℤ[X]} {ℓ : Labelling f} {M : ℕ}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin f.natDegree))} (hAG : A ≤ GalLab f ℓ)
    (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hM : A.relIndex (GalLab f ℓ) * cs.length ≤ M) (t : ℤ) :
    let Es := cs.map fun c => blockProdAtSLP f.natDegree t c.leaves
    ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ E ∈ Es, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (E.relabel π)) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ E ∈ Es, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (E.relabel σ) → slpVal ℓ (E.relabel ⇑(π * σ)) ∈ Eset) ∧
      (∀ E ∈ Es, slpVal ℓ E ∈ Eset) := by
  classical
  intro Es
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have h0 : 0 < cs.length := by omega
  let E₀ := blockProdAtSLP f.natDegree t cs[0].leaves
  let H₀ := A ⊓ autTree cs[0]
  have hH₀_le_A : H₀ ≤ A := inf_le_left
  have hH₀_le_G : H₀ ≤ GalLab f ℓ := hH₀_le_A.trans hAG
  -- `H₀` fixes `E₀` because every `u ∈ H₀` permutes `cs[0].leaves` bijectively!
  have hperm_prod : ∀ {L₁ L₂ : List (Fin f.natDegree)} (g : Perm (Fin f.natDegree)),
      L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ ↔ g x ∈ L₂) →
      slpVal ℓ ((blockProdAtSLP f.natDegree t L₁).relabel g) =
        slpVal ℓ (blockProdAtSLP f.natDegree t L₂) := by
    intro L₁ L₂ g hnd₁ hnd₂ hiff
    change ((blockProdAtSLP f.natDegree t L₁).relabel g).eval (fun k => (ℓ k : ℂ)) =
      (blockProdAtSLP f.natDegree t L₂).eval (fun k => (ℓ k : ℂ))
    rw [SLP.eval_relabel, (blockProdAtSLP_spec f.natDegree t L₁).2.1,
      (blockProdAtSLP_spec f.natDegree t L₂).2.1]
    have hperm : (L₁.map g).Perm L₂ := by
      refine (List.perm_ext_iff_of_nodup (hnd₁.map g.injective) hnd₂).2 fun y => ?_
      simp only [List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact (hiff x).1 hx
      · intro hy; exact ⟨g⁻¹ y, (hiff (g⁻¹ y)).2 (by simpa using hy), by simp⟩
    have hmap : (L₁.map fun k => (t : ℂ) - (ℓ (g k) : ℂ)) =
        (L₁.map g).map (fun k => (t : ℂ) - (ℓ k : ℂ)) := by rw [List.map_map]; rfl
    dsimp only [Function.comp_apply]
    rw [hmap]
    exact (hperm.map _).prod_eq
  have hcs_nd : ∀ i : Fin cs.length, cs[i].leaves.Nodup := fun i =>
    RootTree.leaves_nodup_of_valid (hch cs[i] (List.getElem_mem _))
  have hE₀_fix : ∀ u ∈ H₀, slpVal ℓ (E₀.relabel u) = slpVal ℓ E₀ := fun u hu =>
    hperm_prod u (hcs_nd ⟨0, h0⟩) (hcs_nd ⟨0, h0⟩) (treeMapsTo_leaves_iff hu.2)
  -- Index `[A : H₀] = cs.length`, so `[GalLab : H₀] = [GalLab : A] * cs.length ≤ M`
  have hH₀_idx_A : H₀.relIndex A = cs.length := by
    let φ : (A ⧸ H₀.subgroupOf A) → Fin cs.length :=
      Quotient.lift (fun g : A => topPermOfTree cs g.1 ⟨0, h0⟩) (fun g₁ g₂ hrel => by
        have hu : (g₁⁻¹ * g₂ : A) ∈ H₀.subgroupOf A := QuotientGroup.leftRel_apply.1 hrel
        have hfix : topPermOfTree cs (g₁.1⁻¹ * g₂.1) ⟨0, h0⟩ = ⟨0, h0⟩ := by
          have hsp := topPermOfTree_spec hVnode (hAaut hu.1) ⟨0, h0⟩
          have hmt : TreeMapsTo (g₁.1⁻¹ * g₂.1) cs[0] cs[0] := hu.2
          by_contra hne
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[0].leaves
            (RootTree.leaves_ne_nil_of_valid (hch cs[0] (List.getElem_mem _)))
          exact RootTree.leaves_disjoint_of_valid hnd hne
            ((treeMapsTo_leaves_iff hsp x).1 hx) ((treeMapsTo_leaves_iff hmt x).1 hx)
        have hmul := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
        have hinv := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
        change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at hmul
        change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at hinv
        rw [hmul, hinv, Perm.mul_apply] at hfix
        exact ((Equiv.symm_apply_eq _).1 hfix).symm)
    have hbij : Function.Bijective φ := by
      constructor
      · intro q₁ q₂ heq
        induction q₁ using QuotientGroup.induction_on with | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with | H g₂ =>
        apply QuotientGroup.eq.2
        refine ⟨A.mul_mem (A.inv_mem g₁.2) g₂.2, ?_⟩
        have hsp := topPermOfTree_spec hVnode (hAaut (A.mul_mem (A.inv_mem g₁.2) g₂.2)) ⟨0, h0⟩
        have hhm : topPermOfTree cs (g₁.1⁻¹ * g₂.1) = (topPermOfTree cs g₁.1)⁻¹ * topPermOfTree cs g₂.1 := by
          have h1 := (topHom hVnode).map_mul ⟨g₁.1⁻¹, hAaut (A.inv_mem g₁.2)⟩ ⟨g₂.1, hAaut g₂.2⟩
          have h2 := (topHom hVnode).map_inv ⟨g₁.1, hAaut g₁.2⟩
          change topPermOfTree cs (g₁.1⁻¹ * g₂.1) = topPermOfTree cs g₁.1⁻¹ * topPermOfTree cs g₂.1 at h1
          change topPermOfTree cs g₁.1⁻¹ = (topPermOfTree cs g₁.1)⁻¹ at h2
          rw [h1, h2]
        have hfix : topPermOfTree cs (g₁.1⁻¹ * g₂.1) ⟨0, h0⟩ = ⟨0, h0⟩ := by
          change topPermOfTree cs g₁.1 ⟨0, h0⟩ = topPermOfTree cs g₂.1 ⟨0, h0⟩ at heq
          rw [hhm, Perm.mul_apply]; exact (Equiv.symm_apply_eq _).2 heq.symm
        have hcs : cs[topPermOfTree cs (g₁.1⁻¹ * g₂.1) ⟨0, h0⟩] = cs[0] :=
          congrArg (fun idx : Fin cs.length => cs[idx]) hfix
        exact hcs ▸ hsp
      · intro j
        obtain ⟨g, hg, hgj⟩ := htrans ⟨0, h0⟩ j
        exact ⟨QuotientGroup.mk ⟨g, hg⟩, hgj⟩
    have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
    simpa [Subgroup.relIndex, Subgroup.index] using hcard
  have hH₀_idx_G : H₀.relIndex (GalLab f ℓ) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex H₀ A (GalLab f ℓ) hH₀_le_A hAG
    rw [hH₀_idx_A, mul_comm] at hmul
    omega
  -- Every `Es[j]` equals `slpVal ℓ (E₀.relabel g_j)` for some `g_j ∈ A`
  have hEj_eq : ∀ E ∈ Es, ∃ g ∈ A, slpVal ℓ E = slpVal ℓ (E₀.relabel g) := by
    intro E hE
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hE
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
    obtain ⟨g, hg, hgj⟩ := htrans ⟨0, h0⟩ ⟨j, hj⟩
    refine ⟨g, hg, ?_⟩
    have hsp := topPermOfTree_spec hVnode (hAaut hg) ⟨0, h0⟩
    have hcs : cs[topPermOfTree cs g ⟨0, h0⟩] = cs[j] :=
      congrArg (fun idx : Fin cs.length => cs[idx]) hgj
    exact (hperm_prod g (hcs_nd ⟨0, h0⟩) (hcs_nd ⟨j, hj⟩) (treeMapsTo_leaves_iff (hcs ▸ hsp))).symm
  -- Build `Eset` from `galOrbit_finset_of_stab` for `E₀` and `H₀`
  obtain ⟨Eset, hcard, hform, hstab, hE0mem⟩ :=
    galOrbit_finset_of_stab hH₀_le_G hH₀_idx_G hE₀_fix
      (pairs := [(1, 1)]) (fun p hp => by simp at hp; subst hp; exact ⟨(GalLab f ℓ).one_mem, (GalLab f ℓ).one_mem⟩)
  have hE0_in : slpVal ℓ (E₀.relabel (1 : Perm (Fin f.natDegree))) ∈ Eset :=
    (hE0mem (1, 1) (by simp)).1
  have hE₀_in_Es : E₀ ∈ Es := List.mem_map.2 ⟨cs[0], List.getElem_mem h0, rfl⟩
  refine ⟨Eset, hcard, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨π, rfl⟩ := hform e he
    exact ⟨E₀, hE₀_in_Es, π, rfl⟩
  · intro π hπ e he E _ σ hσ
    obtain ⟨ρ, hρ⟩ := hform e he
    have hval_eq := slpVal_relabel_eq_of_mem_galLab hπ (hσ.symm.trans hρ)
    rw [slp_relabel_comp, slp_relabel_comp] at hval_eq
    rw [hval_eq]
    exact hstab π hπ e he ρ hρ
  · intro E hE
    obtain ⟨g, hg, heq⟩ := hEj_eq E hE
    rw [heq]
    have h1 := hstab g (hAG hg) (slpVal ℓ (E₀.relabel (1 : Perm (Fin f.natDegree)))) hE0_in 1 rfl
    simpa using h1

end GaloisOrbitBridges

/-! ## 6. Potential logarithm `potLog`, `fuelMeasure`, transversal tails, and arithmetic helpers -/

section PotentialAndArithmetic

/-- Binary logarithm of `treePotential A T`. Since `treePotential A T` is always an exact power of
2, `2 ^ potLog A T = treePotential A T`. -/
noncomputable def potLog {n : ℕ} (A : Subgroup (Perm (Fin n))) (T : RootTree n) : ℕ :=
  Nat.log 2 (treePotential A T)

/-- Combined termination measure `potLog A T + T.leaves.length` for `giantCoreRecP`. -/
noncomputable def fuelMeasure {n : ℕ} (A : Subgroup (Perm (Fin n))) (T : RootTree n) : ℕ :=
  potLog A T + T.leaves.length

theorem two_pow_potLog {n : ℕ} (A : Subgroup (Perm (Fin n))) (T : RootTree n) :
    2 ^ potLog A T = treePotential A T := by
  obtain ⟨e, he⟩ := treePotential_isTwoPow A T
  rw [potLog, he, Nat.log_pow (by norm_num)]

theorem potLog_le_iff {n : ℕ} {A B : Subgroup (Perm (Fin n))} {T₁ T₂ : RootTree n} :
    potLog A T₁ ≤ potLog B T₂ ↔ treePotential A T₁ ≤ treePotential B T₂ := by
  rw [← two_pow_potLog A T₁, ← two_pow_potLog B T₂]
  exact ⟨fun h => Nat.pow_le_pow_right (by norm_num) h,
         fun h => (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h⟩

theorem potLog_add_le_of_mul_le {n : ℕ} {A B : Subgroup (Perm (Fin n))} {T₁ T₂ : RootTree n}
    {k : ℕ} (h : 2 ^ k * treePotential A T₁ ≤ treePotential B T₂) :
    k + potLog A T₁ ≤ potLog B T₂ := by
  rw [← two_pow_potLog A T₁, ← two_pow_potLog B T₂, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h

theorem potLog_le_three_mul {n : ℕ} (A : Subgroup (Perm (Fin n))) {T : RootTree n} (hV : T.Valid) :
    potLog A T ≤ 3 * (T.leaves.length - 1) := by
  have hle := (treePotential_pos_and_le A hV).2
  rw [← two_pow_potLog A T, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul] at hle
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hle

theorem fuelMeasure_le_four_mul {n : ℕ} (A : Subgroup (Perm (Fin n))) {T : RootTree n}
    (hV : T.Valid) : fuelMeasure A T ≤ 4 * T.leaves.length := by
  have h1 := potLog_le_three_mul A hV
  unfold fuelMeasure; omega

theorem potLog_mono {n : ℕ} {W A : Subgroup (Perm (Fin n))} (hWA : W ≤ A) (T : RootTree n) :
    potLog W T ≤ potLog A T :=
  potLog_le_iff.2 (treePotential_mono hWA T)

theorem potLog_eq_zero_of_eq_one {n : ℕ} {A : Subgroup (Perm (Fin n))} {T : RootTree n}
    (h : treePotential A T = 1) : potLog A T = 0 := by
  simp [potLog, h]

/-- If `U ≤ A` has `IsLeftTransversal A U ts` with `ts.head? = some 1`, then every `t ∈ ts.tail`
lies in `A \ U`, and `∀ g ∈ A, g ∉ U → ∃ t ∈ ts.tail, t⁻¹ * g ∈ U`. -/
theorem isLeftTransversal_tail_spec {n : ℕ} {A U : Subgroup (Perm (Fin n))}
    {ts : List (Perm (Fin n))} (htr : IsLeftTransversal A U ts) (hh : ts.head? = some 1) :
    (∀ t ∈ ts.tail, t ∈ A ∧ t ∉ U) ∧
    (∀ g ∈ A, g ∉ U → ∃ t ∈ ts.tail, t⁻¹ * g ∈ U) := by
  cases ts with
  | nil => simp at hh
  | cons t₀ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    obtain ⟨hA, hnd, hdisj, hcov⟩ := htr
    simp only [List.tail_cons]
    refine ⟨fun t ht => ⟨hA t (List.mem_cons_of_mem _ ht), fun htU => ?_⟩, fun g hg hgU => ?_⟩
    · have h1 := hdisj 1 (by simp) t (List.mem_cons_of_mem _ ht) (by simpa using htU)
      subst h1
      exact (List.nodup_cons.1 hnd).1 ht
    · obtain ⟨t, ht, htg⟩ := hcov g hg
      rcases List.mem_cons.1 ht with rfl | ht
      · exact absurd (by simpa using htg) hgU
      · exact ⟨t, ht, htg⟩

/-- Exact stabilizer certification from a left transversal with `head? = some 1`: if `U ≤ A` fixes
`slpVal ℓ z` and every `t ∈ ts.tail` moves `slpVal ℓ z`, then `Stab_A(z) = U`. -/
theorem stab_eq_of_tail_ne {f : ℤ[X]} {ℓ : Labelling f}
    {A U : Subgroup (Perm (Fin f.natDegree))} (hAG : A ≤ GalLab f ℓ) (_hUA : U ≤ A)
    {ts : List (Perm (Fin f.natDegree))} (htr : IsLeftTransversal A U ts) (hh : ts.head? = some 1)
    {z : SLP f.natDegree}
    (hUfix : ∀ u ∈ U, slpVal ℓ (z.relabel u) = slpVal ℓ z)
    (htne : ∀ t ∈ ts.tail, slpVal ℓ (z.relabel t) ≠ slpVal ℓ z) :
    ∀ g ∈ A, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ U := by
  intro g hg
  refine ⟨fun hfix => ?_, hUfix g⟩
  by_contra hgU
  obtain ⟨t, ht, htg⟩ := (isLeftTransversal_tail_spec htr hh).2 g hg hgU
  have htA : t ∈ A := (isLeftTransversal_tail_spec htr hh).1 t ht |>.1
  have h1 := hUfix (t⁻¹ * g) htg
  have htg_eq := slpVal_relabel_eq_of_mem_galLab (hAG htA) h1
  rw [slp_relabel_comp, mul_inv_cancel_left] at htg_eq
  exact htne t ht (htg_eq.symm.trans hfix)

/-- Call-count sum lemma for `2^(2 * r + L)`: `∑ 2^(2 * r_i) ≤ 2^(2 * r - 1)` when `d ≥ 2`,
`r_i ≥ 1`, and `∑ r_i = r`. -/
theorem sum_two_pow_two_mul_le (rs : List ℕ) (hd : 2 ≤ rs.length) (hpos : ∀ x ∈ rs, 1 ≤ x) :
    (rs.map fun x => 2 ^ (2 * x)).sum ≤ 2 ^ (2 * rs.sum - 1) := by
  match rs with
  | [] => simp at hd
  | [_] => simp at hd
  | [a, b] =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hb : 1 ≤ b := hpos b (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have h1 : 2 ^ (2 * a) ≤ 2 ^ (2 * (a + b) - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 * b) ≤ 2 ^ (2 * (a + b) - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * (a + b) - 2) + 2 ^ (2 * (a + b) - 2) = 2 ^ (2 * (a + b) - 1) := by
      rw [← two_mul, ← pow_succ']
      congr 1; omega
    omega
  | a :: b :: c :: tl =>
    have ha : 1 ≤ a := hpos a (by simp)
    have hbc_len : 2 ≤ (b :: c :: tl).length := by simp
    have hih := sum_two_pow_two_mul_le (b :: c :: tl) hbc_len (fun x hx => hpos x (by simp [hx]))
    have hsum_bc : 2 ≤ b + (c + tl.sum) := by
      have hb : 1 ≤ b := hpos b (by simp)
      have hc : 1 ≤ c := hpos c (by simp)
      omega
    simp only [List.map_cons, List.sum_cons] at hih ⊢
    set S := b + (c + tl.sum)
    have h1 : 2 ^ (2 * a) ≤ 2 ^ (2 * (a + S) - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ (2 * S - 1) ≤ 2 ^ (2 * (a + S) - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 * (a + S) - 2) + 2 ^ (2 * (a + S) - 2) = 2 ^ (2 * (a + S) - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega

/-- Super-additive gate bound for `slpAddConstMul`: if `g1 + 3 ≤ 10 * r^2 * D1` and
`g2 + 3 ≤ 10 * r^2 * D2`, then `(g1 + g2 + 3) + 3 ≤ 10 * r^2 * (D1 + D2)`. -/
theorem gates_combine_bound {g1 g2 r D1 D2 D : ℕ}
    (h1 : g1 + 3 ≤ 10 * r ^ 2 * D1) (h2 : g2 + 3 ≤ 10 * r ^ 2 * D2) (hD : D1 + D2 ≤ D) :
    (g1 + g2 + 3) + 3 ≤ 10 * r ^ 2 * D := by
  have hsum : (g1 + g2 + 3) + 3 ≤ 10 * r ^ 2 * (D1 + D2) := by
    rw [mul_add]; omega
  exact hsum.trans (Nat.mul_le_mul_left _ hD)

/-- Degree bound for `slpAddConstMul`: if `d1 ≤ 2 * r^2 + 4 * r * D1`,
`d2 ≤ 2 * r^2 + 4 * r * D2`, `1 ≤ r`, `1 ≤ D1`, `1 ≤ D2`, `D1 + D2 ≤ D`, then
`max d1 d2 + 2 ≤ 2 * r^2 + 4 * r * D`. -/
theorem deg_combine_bound {d1 d2 r D1 D2 D : ℕ} (hr : 1 ≤ r)
    (hD1 : 1 ≤ D1) (hD2 : 1 ≤ D2) (hD : D1 + D2 ≤ D)
    (h1 : d1 ≤ 2 * r ^ 2 + 4 * r * D1) (h2 : d2 ≤ 2 * r ^ 2 + 4 * r * D2) :
    max d1 d2 + 2 ≤ 2 * r ^ 2 + 4 * r * D := by
  have hmax : max d1 d2 ≤ 2 * r ^ 2 + 4 * r * max D1 D2 := by
    refine max_le (h1.trans ?_) (h2.trans ?_)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_left _ _)) _
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_right _ _)) _
  have hm : max D1 D2 + 1 ≤ D := by omega
  have hmul : 4 * r * max D1 D2 + 4 * r ≤ 4 * r * D := by
    calc 4 * r * max D1 D2 + 4 * r = 4 * r * (max D1 D2 + 1) := by ring
      _ ≤ 4 * r * D := Nat.mul_le_mul_left _ hm
  omega

/-- Subcase III.2 gate and degree bounds for `zW = prodShiftSLP n tW zs'`. -/
theorem subcaseIII2_zW_bounds {d b g0 deg0 D0 DW : ℕ}
    (hd : 5 ≤ d) (hb : 2 ≤ b) (hD0 : 1 ≤ D0) (hDW : d * D0 ≤ DW)
    (hg0 : g0 + 3 ≤ 10 * b ^ 2 * D0) (hdeg0 : deg0 ≤ 2 * b ^ 2 + 4 * b * D0) :
    let r := b * d
    (2 + d * ((g0 + (2 + 3 * b) + 3) + 2)) + 3 ≤ 10 * r ^ 2 * DW ∧
    1 + d * (max (max deg0 (1 + 2 * b) + 2) 1 + 1) ≤ 2 * r ^ 2 + 4 * r * D0 := by
  intro r
  constructor
  · have hstep : g0 + (2 + 3 * b) + 5 ≤ 20 * b ^ 2 * D0 := by
      have : 3 * b + 4 ≤ 10 * b ^ 2 := by nlinarith
      nlinarith
    have hmul : d * (g0 + (2 + 3 * b) + 3 + 2) ≤ 20 * d * b ^ 2 * D0 := by
      calc d * (g0 + (2 + 3 * b) + 3 + 2) ≤ d * (20 * b ^ 2 * D0) := Nat.mul_le_mul_left d (by omega)
        _ = 20 * d * b ^ 2 * D0 := by ring
    have hr2 : 20 * d * b ^ 2 * D0 + 5 ≤ 10 * (b * d) ^ 2 * DW := by
      have hD0le : D0 ≤ DW := le_trans (Nat.le_mul_of_pos_left D0 (by omega)) hDW
      have h1 : 20 * d * b ^ 2 * D0 ≤ 4 * (b * d) ^ 2 * DW := by
        calc 20 * d * b ^ 2 * D0 = 20 * (d * b ^ 2 * D0) := by ring
          _ ≤ (4 * d) * (d * b ^ 2 * DW) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hD0le)
          _ = 4 * (b * d) ^ 2 * DW := by ring
      have h2 : 5 ≤ 6 * (b * d) ^ 2 * DW := by nlinarith
      rw [show 10 * (b * d) ^ 2 * DW = 4 * (b * d) ^ 2 * DW + 6 * (b * d) ^ 2 * DW by ring]
      omega
    dsimp only [r]; omega
  · have h12b : 1 + 2 * b ≤ 2 * b ^ 2 + 4 * b * D0 := by nlinarith
    have hmax1 : max (max deg0 (1 + 2 * b) + 2) 1 + 1 ≤ 2 * b ^ 2 + 4 * b * D0 + 3 := by omega
    have hmul : 1 + d * (max (max deg0 (1 + 2 * b) + 2) 1 + 1) ≤
        1 + 2 * d * b ^ 2 + 4 * (b * d) * D0 + 3 * d := by
      have := Nat.mul_le_mul_left d hmax1
      nlinarith
    have hquad : 1 + 2 * d * b ^ 2 + 3 * d ≤ 2 * (b * d) ^ 2 := by
      have h1 : 2 * d * b ^ 2 + 3 * d + 1 ≤ 2 * d * b ^ 2 + 4 * d := by omega
      have h2 : 4 * d ≤ 2 * (d - 1) * d * b ^ 2 := by
        have hd1 : 4 ≤ d - 1 := by omega
        have hb2 : 4 ≤ b ^ 2 := by nlinarith
        have hdb : 4 ≤ 2 * (d - 1) * b ^ 2 := by nlinarith
        calc 4 * d ≤ (2 * (d - 1) * b ^ 2) * d := Nat.mul_le_mul_right d hdb
          _ = 2 * (d - 1) * d * b ^ 2 := by ring
      have h3 : 2 * d * b ^ 2 + 2 * (d - 1) * d * b ^ 2 = 2 * (b * d) ^ 2 := by
        zify [show 1 ≤ d by omega]; ring
      omega
    dsimp only [r]; omega

/-- Vandermonde degree bound when every child has the same leaf count `b` (`b * d = r`). -/
theorem vdm_deg_bound_of_uniform {b d p : ℕ} (hb : 1 ≤ b) (hd : 2 ≤ d)
    (hp : 2 * p = d * (d - 1)) :
    (1 + 2 * b) + p * ((1 + 2 * b) + 1) ≤ 2 * (b * d) ^ 2 := by
  have hmul : p * ((1 + 2 * b) + 1) = d * (d - 1) * (b + 1) := by
    calc p * ((1 + 2 * b) + 1) = (2 * p) * (b + 1) := by ring
      _ = d * (d - 1) * (b + 1) := by rw [hp]
  have hbd : b * d ≥ d := Nat.le_mul_of_pos_left d hb
  have hd1 : d * (d - 1) * b ≤ (b * d) ^ 2 - b * d := by
    zify [show 1 ≤ d by omega, show b * d ≤ (b * d) ^ 2 by nlinarith]
    nlinarith
  have hd2 : d * (d - 1) ≤ (b * d) ^ 2 - b * d := by
    have : d * (d - 1) ≤ d * (d - 1) * b := Nat.le_mul_of_pos_right _ hb
    exact this.trans hd1
  have h12b : 1 + 2 * b ≤ 2 * (b * d) := by nlinarith
  have hsplit : d * (d - 1) * (b + 1) = d * (d - 1) * b + d * (d - 1) := by ring
  have hsq : b * d ≤ (b * d) ^ 2 := by nlinarith
  rw [hmul, hsplit]
  omega

/-- Constant bit-length bounds for all integer searches in `giantCoreRecP` (`1 ≤ n`). -/
theorem giantCore_const_bitLen_le {n : ℕ} (hn : 1 ≤ n) :
    (∀ t : ℤ, 0 ≤ t → t ≤ ((n ^ 3 : ℕ) : ℤ) → bitLen t ≤ 8 * n + 6) ∧
    (∀ μ : ℤ, 0 ≤ μ → μ ≤ ((1 + 8 ^ n : ℕ) : ℤ) → bitLen μ ≤ 8 * n + 6) ∧
    (∀ c : ℤ, 0 ≤ c → c ≤ ((n * 4 ^ n : ℕ) : ℤ) → bitLen c ≤ 8 * n + 6) ∧
    (∀ μ₀ : ℤ, 0 ≤ μ₀ → μ₀ ≤ ((1 + n ^ 2 * 64 ^ n : ℕ) : ℤ) → bitLen μ₀ ≤ 8 * n + 6) ∧
    (∀ tW : ℤ, 0 ≤ tW → tW ≤ ((n * 8 ^ n : ℕ) : ℤ) → bitLen tW ≤ 8 * n + 6) := by
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have h1 : n ^ 3 < 2 ^ (8 * n + 5) := by
    calc n ^ 3 < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left hn2 (by omega)
      _ = 2 ^ (3 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (8 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 1 + 8 ^ n < 2 ^ (8 * n + 5) := by
    have h8 : 8 ^ n = 2 ^ (3 * n) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    have hpow : 2 ^ (3 * n) + 2 ^ (3 * n) ≤ 2 ^ (8 * n + 5) := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hgt1 : 1 < 2 ^ (3 * n) := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [h8]; omega
  have h3 : n * 4 ^ n < 2 ^ (8 * n + 5) := by
    have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    calc n * 4 ^ n < 2 ^ n * 2 ^ (2 * n) := by
          rw [h4]; exact Nat.mul_lt_mul_of_pos_right hn2 (by positivity)
      _ = 2 ^ (3 * n) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (8 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 1 + n ^ 2 * 64 ^ n < 2 ^ (8 * n + 5) := by
    have h64 : 64 ^ n = 2 ^ (6 * n) := by rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    have hsq : n ^ 2 < 2 ^ (2 * n) := by
      calc n ^ 2 < (2 ^ n) ^ 2 := Nat.pow_lt_pow_left hn2 (by omega)
        _ = 2 ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have hprod : n ^ 2 * 64 ^ n < 2 ^ (8 * n) := by
      calc n ^ 2 * 64 ^ n < 2 ^ (2 * n) * 2 ^ (6 * n) := by
            rw [h64]; exact Nat.mul_lt_mul_of_pos_right hsq (by positivity)
        _ = 2 ^ (8 * n) := by rw [← pow_add]; congr 1; omega
    have hpos : 1 ≤ 2 ^ (8 * n) := Nat.one_le_pow _ _ (by norm_num)
    have h2x : 2 ^ (8 * n) + 2 ^ (8 * n) ≤ 2 ^ (8 * n + 5) := by
      rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h5 : n * 8 ^ n < 2 ^ (8 * n + 5) := by
    have h8 : 8 ^ n = 2 ^ (3 * n) := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    calc n * 8 ^ n < 2 ^ n * 2 ^ (3 * n) := by
          rw [h8]; exact Nat.mul_lt_mul_of_pos_right hn2 (by positivity)
      _ = 2 ^ (4 * n) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (8 * n + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨fun t h0 ht => bitLen_int_le_of_bounds h0 ht h1,
         fun μ h0 hμ => bitLen_int_le_of_bounds h0 hμ h2,
         fun c h0 hc => bitLen_int_le_of_bounds h0 hc h3,
         fun μ₀ h0 hμ₀ => bitLen_int_le_of_bounds h0 hμ₀ h4,
         fun tW h0 htW => bitLen_int_le_of_bounds h0 htW h5⟩

end PotentialAndArithmetic

end GaloisGroups.E2E.Primitive

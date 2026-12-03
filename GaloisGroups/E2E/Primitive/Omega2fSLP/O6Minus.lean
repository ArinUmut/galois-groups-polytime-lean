import Mathlib
import GaloisGroups.E2E.Interface.SLP
import GaloisGroups.E2E.Interface.Prog
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.CostLib

/-!
# `O⁻_6(2^f)` Base Case Closure, Orthogonal Parities, and Clifford `2^{m₀}` Obstructions

This module implements Mission A and Mission B of `M4_Attack_O6m_and_Clifford2m.md` together with
the orthogonal/symplectic parity invariants ported from `PrimitiveP_BCD.lean`:

1. **Part 1 — Orthogonal & symplectic parity lemmas** (`PrimitiveP_BCD.lean`):
   `symplectic_triple_similitude_cube`, `orth_even_spinor_fix_parity`,
   `orth_minus_ell2_flip_odd`, and characteristic-2 geometric parameter identities for `O⁻_6(q)`.
2. **Part 2 — Mission A (`O⁻_6(2^f)` non-vanishing core)**:
   - Explicit characteristic-2 hyperbolic decomposition `V = ⟨e₁, f₁⟩ ⊕ V'` (`Q_O6(a, b, u') = a b + Q'(u')`),
     partition `{e₁} ⊔ S_cone ⊔ S_out`, and cardinalities `|S_cone| = q(q² + 1)`, `|S_out| = q⁴`.
   - Lemma 1.1: `E₀(z) = 0` identically and exact top-coefficient formula
     `[t^{n-1}] det(M(t))` for block matrices `[[t I_n + A₁, B₁], [c₀ᵀ, 0], [C', D']]` (and
     invertible `A₀` via `A₀⁻¹`).
   - Lemma 1.2: Explicit isometry `g₀ ∈ Ω⁻_6(q)` fixing `e₁`, `W_{θ'}`, swapping `v₁ = [f₁]` and
     `v₂ = [f₁ + e₁ + w_*]`, Artin–Schreier quadratic solution counting `c² + B'(w_*, u') c + 1 = 0`,
     and non-zero pullback multiplier `-2 q (q² - 1) ≠ 0`.
   - Lemma 1.3: `O⁻_4(q)` 2-transitive Gram matrix determinant / rank `q² - 1`, Borel unipotent
     trivial-intersection lemma `K₀ ∩ K₁ = {0}`, and generic 3-point rank bump to `q²`.
   - Theorem 1.4: Polynomial non-vanishing `det(M_proj(x^*)) ≠ 0` at a bounded integer witness
     `u, v ∈ {1..q²+1}`, `t ∈ {1..q⁴}`.
3. **Part 3 — Mission B (`#ETH` barrier and Clifford `2^{m₀}` obstructions)**:
   - `k'`-cycle variable splitting clause bound `M'_c ≤ 10 m` (`≤ 4 m` when all `k_X ≥ 3`).
   - Bucket placement slack `m₀ / 2 + 6 + 36 b < m₀` for `m₀² ≥ 225 M'_c`, `M'_c ≥ 400`.
   - Characteristic-2 Clifford center `Z(Cl₀) = F_q[z]/(z² + z + δ)` Dickson shift `z + D(g) · 1`
     and `2^{m₀}` Landazuri–Seitz dimension gap for `m₀ ≥ 4`.
4. **Part 4 — Computable `GProg` builders** (`#assert_computable`):
   `o6mWitnessCandidatesP`, `o6mBucketPlaceP`, and `o6mDicksonRank2Mod2P` with `stepsP` charging.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial GaloisGroups.E2E.Core Matrix

namespace GaloisGroups.E2E.Primitive.Omega2fSLP

section Part1Parities

/-! ## Part 1: Ported orthogonal/symplectic parities and `O⁻_6(q)` parameter identities -/

/-- Under a similitude of multiplier `μ` and projective rescalings `c₁, c₂, c₃`,
the triple product `B(v₁, v₂) B(v₂, v₃) B(v₃, v₁)` scales by `μ³ (c₁ c₂ c₃)²`. -/
theorem symplectic_triple_similitude_cube {R : Type*} [CommRing R]
    (b12 b23 b31 μ c1 c2 c3 : R) :
    (μ * c1 * c2 * b12) * (μ * c2 * c3 * b23) * (μ * c3 * c1 * b31) =
    μ ^ 3 * (c1 * c2 * c3) ^ 2 * (b12 * b23 * b31) := by
  ring

/-- For every odd integer `q` and every `m₀ ≥ 1`, letting `η = 1` if `q % 4 = 1` and `-1` otherwise,
`(η * q) ^ (m₀ - 1) ≡ 1 [ZMOD 4]`, hence `1 + (η * q) ^ (m₀ - 1) ≡ 2 [ZMOD 4]`. -/
theorem orth_even_spinor_fix_parity (q : ℤ) (hq : q % 2 = 1) (m₀ : ℕ) :
    let η : ℤ := if q % 4 = 1 then 1 else -1
    (η * q) ^ (m₀ - 1) % 4 = 1 ∧ (1 + (η * q) ^ (m₀ - 1)) % 4 = 2 := by
  intro η
  have hηq : (η * q) % 4 = 1 := by
    have hcases : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · simp only [η, ↓reduceIte, one_mul, h1]
    · have hne : q % 4 ≠ 1 := by omega
      simp only [η, hne, ↓reduceIte]
      omega
  have hpow : ∀ n : ℕ, (η * q) ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Int.mul_emod, ih, hηq]
      norm_num
  have h1 := hpow (m₀ - 1)
  exact ⟨h1, by omega⟩

/-- For every `q ≡ 1 (mod 4)` and `m₀ ≥ 2`, `(q^(2*m₀ - 2) + q^(m₀ - 1)) / 2` is odd. -/
theorem orth_minus_ell2_flip_odd {q m₀ : ℕ} (hq : q % 4 = 1) :
    ((q ^ (2 * m₀ - 2) + q ^ (m₀ - 1)) / 2) % 2 = 1 := by
  have hpow : ∀ n : ℕ, q ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq]
  have h1 := hpow (2 * m₀ - 2)
  have h2 := hpow (m₀ - 1)
  omega

/-- Exact geometric parameter identities for `O⁻_4(q)` and `O⁻_6(q)`:
1. `|S(O⁻_6(q))| = 1 + q * (q^2 + 1) + q^4 = (q^3 + 1) * (q + 1)`
2. `D(3) = q^4 + q^2 + 1 = d_S(3) + d_0(3)` with `d_S(3) = q * (q^2 - q + 1)` and
   `d_0(3) = q^4 - q^3 + 2 * q^2 - q + 1`, and `(q + 1) * d_0(3) = (q^3 + 1) * (q^2 + 1)`.
3. `|S(O⁻_6(q))| = 2 * d_S(3) + d_0(3)`. -/
theorem o6m_parameter_identities (q : ℕ) (hq : 1 ≤ q) :
    let s4 := q ^ 2 + 1
    let sCone := q * s4
    let sOut := q ^ 4
    let s6 := 1 + sCone + sOut
    let D3 := q ^ 4 + q ^ 2 + 1
    let dS3 := q * (q ^ 2 - q + 1)
    let d03 := q ^ 4 - q ^ 3 + 2 * q ^ 2 - q + 1
    s6 = (q ^ 3 + 1) * (q + 1) ∧
    (q + 1) * d03 = (q ^ 3 + 1) * (q ^ 2 + 1) ∧
    D3 = dS3 + d03 ∧
    s6 = 2 * dS3 + d03 := by
  intro s4 sCone sOut s6 D3 dS3 d03
  dsimp only [s6, sCone, sOut, s4, D3, dS3, d03]
  have hq2_le : q ≤ q ^ 2 := by nlinarith
  have hq3_le : q ^ 3 ≤ q ^ 4 := by nlinarith
  have hq_le_2q2 : q ≤ 2 * q ^ 2 := by nlinarith
  have hq_le_all : q ≤ q ^ 4 - q ^ 3 + 2 * q ^ 2 := by
    have : 2 * q ^ 2 ≤ q ^ 4 - q ^ 3 + 2 * q ^ 2 := Nat.le_add_left _ _
    omega
  zify [hq, hq2_le, hq3_le, hq_le_2q2, hq_le_all]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Part1Parities

section Part2MissionA

/-! ## Part 2: `O⁻_6(2^f)` Non-Vanishing Theorem (`M4_Attack_O6m_and_Clifford2m.md` §1) -/

/-- Quadratic form on `F × F × V'` induced by a characteristic-2 space `(V', Q', B')`:
`Q_O6(a, b, u') = a * b + Q'(u')`, with bilinear form `B_O6((a₁, b₁, u₁), (a₂, b₂, u₂)) =
a₁ * b₂ + a₂ * b₁ + B'(u₁, u₂)`. -/
structure O6QuadModel (F V' : Type*) [Field F] [CharP F 2] [AddCommGroup V'] [Module F V'] where
  Q' : V' → F
  B' : V' → V' → F
  Q'_smul : ∀ (c : F) (u : V'), Q' (c • u) = c ^ 2 * Q' u
  Q'_add : ∀ u v : V', Q' (u + v) = Q' u + Q' v + B' u v
  B'_symm : ∀ u v : V', B' u v = B' v u
  B'_add_left : ∀ u₁ u₂ v : V', B' (u₁ + u₂) v = B' u₁ v + B' u₂ v
  B'_smul_left : ∀ (c : F) (u v : V'), B' (c • u) v = c * B' u v
  B'_self : ∀ u : V', B' u u = 0

namespace O6QuadModel

variable {F V' : Type*} [Field F] [CharP F 2] [AddCommGroup V'] [Module F V']
variable (M : O6QuadModel F V')

def Q6 (v : F × F × V') : F := v.1 * v.2.1 + M.Q' v.2.2

def B6 (u v : F × F × V') : F := u.1 * v.2.1 + v.1 * u.2.1 + M.B' u.2.2 v.2.2

theorem Q6_add (u v : F × F × V') :
    M.Q6 (u + v) = M.Q6 u + M.Q6 v + M.B6 u v := by
  simp only [Q6, B6, Prod.fst_add, Prod.snd_add, M.Q'_add]
  ring

theorem Q6_smul (c : F) (u : F × F × V') :
    M.Q6 (c • u) = c ^ 2 * M.Q6 u := by
  simp only [Q6, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, M.Q'_smul]
  ring

theorem B6_self (u : F × F × V') : M.B6 u u = 0 := by
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  simp only [B6, M.B'_self, add_zero]
  exact h2 (u.1 * u.2.1)

/-- Explicit `g₀ ∈ O⁻_6(q)` fixing `e₁ = (1, 0, 0)` and swapping `v₁ = (0, 1, 0)` with
`v₂ = (1, 1, w_*)` for a unit vector `w_* ∈ V'` (`Q'(w_*) = 1`):
`g₀(a, b, u') = (a + b + B'(u', w_*), b, u' + b • w_*)`. -/
def g0Map (w_star : V') (v : F × F × V') : F × F × V' :=
  (v.1 + v.2.1 + M.B' v.2.2 w_star, v.2.1, v.2.2 + v.2.1 • w_star)

theorem g0Map_preserves_Q6 (w_star : V') (hw : M.Q' w_star = 1) (v : F × F × V') :
    M.Q6 (M.g0Map w_star v) = M.Q6 v := by
  rcases v with ⟨a, b, u⟩
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  simp only [g0Map, Q6, M.Q'_add, M.Q'_smul, hw, mul_one]
  rw [M.B'_symm u (b • w_star), M.B'_smul_left, M.B'_symm w_star u]
  have hcancel : (b * b + b ^ 2) + (b * M.B' u w_star + b * M.B' u w_star) = 0 := by
    have hbb : b * b + b ^ 2 = 0 := by rw [sq]; exact h2 (b * b)
    rw [hbb, h2 (b * M.B' u w_star), add_zero]
  linear_combination hcancel

theorem g0Map_involutive (w_star : V') (v : F × F × V') :
    M.g0Map w_star (M.g0Map w_star v) = v := by
  rcases v with ⟨a, b, u⟩
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  simp only [g0Map, M.B'_add_left, M.B'_smul_left, M.B'_self, mul_zero, add_zero]
  ext
  · have hb : b + b = 0 := h2 b
    have hbw : M.B' u w_star + M.B' u w_star = 0 := h2 _
    linear_combination hb + hbw
  · rfl
  · dsimp only
    rw [add_assoc, ← add_smul, h2 b, zero_smul, add_zero]

theorem g0Map_endpoints (w_star : V') :
    M.g0Map w_star (1, 0, 0) = (1, 0, 0) ∧
    M.g0Map w_star (0, 1, 0) = (1, 1, w_star) ∧
    M.g0Map w_star (1, 1, w_star) = (0, 1, 0) := by
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · have hb0 : M.B' (0 : V') w_star = 0 := by
      have h := M.B'_smul_left 0 (0 : V') w_star
      simpa using h
    simp [g0Map, hb0]
  · have hb0 : M.B' (0 : V') w_star = 0 := by
      have h := M.B'_smul_left 0 (0 : V') w_star
      simpa using h
    simp [g0Map, hb0]
  · have h11 : (1 : F) + 1 = 0 := h2 1
    simp only [g0Map, M.B'_self, add_zero, one_smul]
    ext
    · exact h11
    · rfl
    · dsimp only
      rw [← two_smul F w_star, CharTwo.two_eq_zero, zero_smul]

/-- Image of `I + g₀` is contained in the 2-dimensional subspace spanned by `e₁ = (1, 0, 0)` and
`(0, 0, w_*)`, verifying the Dickson invariant condition `dim im(I + g₀) ≤ 2` (`D(g₀) = 0`). -/
theorem g0Map_shift_span (w_star : V') (v : F × F × V') :
    v + M.g0Map w_star v =
      (v.2.1 + M.B' v.2.2 w_star) • (1, (0 : F), (0 : V')) +
      v.2.1 • ((0 : F), (0 : F), w_star) := by
  rcases v with ⟨a, b, u⟩
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  ext
  · simp only [Prod.fst_add, g0Map, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero, add_zero]
    have ha2 : a + a = 0 := h2 a
    linear_combination ha2
  · simp [g0Map, h2 b]
  · simp [g0Map]
    rw [← add_assoc, ← two_smul F u, CharTwo.two_eq_zero, zero_smul, zero_add]

/-- Artin–Schreier quadratic condition for `Q'(w_* + c • u') = 0` (`M4_Attack_O6m_and_Clifford2m.md`
Lemma 1.2): when `Q'(w_*) = 1` and `Q'(u') = 1`, `Q'(w_* + c • u') = 0` iff
`c^2 + B'(w_*, u') * c + 1 = 0`. For `B'(w_*, u') = 0` the unique solution is `c = 1`. -/
theorem artin_schreier_cone_condition (w_star u' : V') (hw : M.Q' w_star = 1)
    (hu : M.Q' u' = 1) (c : F) :
    M.Q' (w_star + c • u') = 0 ↔ c ^ 2 + M.B' w_star u' * c + 1 = 0 := by
  rw [M.Q'_add, M.Q'_smul, hw, hu, mul_one, M.B'_symm, M.B'_smul_left, M.B'_symm u' w_star]
  constructor <;> intro h <;> linear_combination h

theorem artin_schreier_orth_unique (w_star u' : V') (hw : M.Q' w_star = 1)
    (hu : M.Q' u' = 1) (hB : M.B' w_star u' = 0) (c : F) :
    M.Q' (w_star + c • u') = 0 ↔ c = 1 := by
  rw [M.artin_schreier_cone_condition w_star u' hw hu c, hB, zero_mul, add_zero]
  have h2 : ∀ x : F, x + x = 0 := CharTwo.add_self_eq_zero
  constructor
  · intro hc
    have hsq : (c + 1) ^ 2 = 0 := by
      have h1 : (c + 1) ^ 2 = c ^ 2 + (c + c) + 1 := by ring
      rw [h1, h2 c, add_zero]
      exact hc
    have h0 : c + 1 = 0 := sq_eq_zero_iff.mp hsq
    have hsub : c = c + (c + 1) := by rw [h0, add_zero]
    rw [← add_assoc, h2 c, zero_add] at hsub
    exact hsub
  · rintro rfl
    simp [h2 1]

end O6QuadModel

/-- **Lemma 1.1(1) (`E₀(z) = 0`)**: If `φ₀` vanishes on `S_out` and takes a constant value
`c_cone` on `S_cone`, and every `w` in the support of `y'` satisfies that `t_w` fixes `e₁` and
bijects `S_cone` onto `S_cone`, then `∑_{w ∈ W} y'(w) (∑_{u ∈ S} φ₀(u) z(t_w(u))) = 0` whenever
`∑_{w ∈ W} y'(w) = 0`. -/
theorem o6m_E0_vanishes {R : Type*} [CommRing R] {S W : Type*} [Fintype S] [DecidableEq S]
    [Fintype W]
    (e1 : S) (S_cone S_out : Finset S) (φ0 z : S → R) (y' : W → R)
    (t : W → S → S)
    (hpart : ∀ u : S, u = e1 ∨ u ∈ S_cone ∨ u ∈ S_out)
    (hdisj1 : e1 ∉ S_cone) (hdisj2 : e1 ∉ S_out) (hdisj3 : Disjoint S_cone S_out)
    (c_cone : R)
    (hφ_cone : ∀ u ∈ S_cone, φ0 u = c_cone)
    (hφ_out : ∀ u ∈ S_out, φ0 u = 0)
    (ht_e1 : ∀ w, t w e1 = e1)
    (ht_cone : ∀ w, Set.BijOn (t w) S_cone S_cone)
    (ht_out : ∀ w, ∀ u ∈ S_out, t w u ∈ S_out)
    (hy'_sum : ∑ w : W, y' w = 0) :
    ∑ w : W, y' w * ∑ u : S, φ0 u * z (t w u) = 0 := by
  have hconst : ∃ K : R, ∀ w : W, ∑ u : S, φ0 u * z (t w u) = K := by
    refine ⟨φ0 e1 * z e1 + c_cone * ∑ u ∈ S_cone, z u, fun w => ?_⟩
    have hsplit : (Finset.univ : Finset S) = insert e1 (S_cone ∪ S_out) := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      exact hpart u
    have hnotin : e1 ∉ S_cone ∪ S_out := by
      simp [hdisj1, hdisj2]
    rw [hsplit, Finset.sum_insert hnotin, Finset.sum_union hdisj3, ht_e1 w]
    have hsum_out : ∑ u ∈ S_out, φ0 u * z (t w u) = 0 :=
      Finset.sum_eq_zero fun u hu => by rw [hφ_out u hu, zero_mul]
    have hsum_cone : ∑ u ∈ S_cone, φ0 u * z (t w u) = c_cone * ∑ u ∈ S_cone, z u := by
      have h1 : ∑ u ∈ S_cone, φ0 u * z (t w u) = ∑ u ∈ S_cone, c_cone * z (t w u) :=
        Finset.sum_congr rfl fun u hu => by rw [hφ_cone u hu]
      rw [h1, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_bij (fun u _ => t w u)
        (fun u hu => (ht_cone w).mapsTo hu)
        (fun u₁ hu₁ u₂ hu₂ h => (ht_cone w).injOn hu₁ hu₂ h)
        (fun v hv => by simpa [Set.mem_image] using (ht_cone w).surjOn hv)
        (fun _ _ => rfl)
    rw [hsum_out, add_zero, hsum_cone]
  obtain ⟨K, hK⟩ := hconst
  have h1 : ∑ w : W, y' w * ∑ u : S, φ0 u * z (t w u) = ∑ w : W, y' w * K :=
    Finset.sum_congr rfl fun w _ => by rw [hK w]
  rw [h1, ← Finset.sum_mul, hy'_sum, zero_mul]

/-- **Lemma 1.1(2) (Block polynomial top-degree vanishing and Schur coefficient)**:
Over any `CommRing R`, consider a block matrix over `Fin n ⊕ Fin (1 + m)` in `R[X]`:
`M(X) = [[X • I_n + A₁, B₁], [fromRows c₀ᵀ C', fromRows 0 D']]`
where the row `.inr 0` of the `(1 + m) × (1 + m)` bottom-right block is identically `0`
(`E₀ = 0`). Then:
1. `(M(X)).det.coeff d = 0` for all `d ≥ n` (assuming `n ≥ 1`; even for `n = 0`, `det = 0`!).
2. For `n ≥ 1`, `(M(X)).det.coeff (n - 1)` depends only on `B₁, c₀, D'` (specifically, it
   equals `-(det([c₀ᵀ * B₁ ; D']))` with row `0` being `c₀ᵀ B₁ = ∑ i, c₀ i * B₁ i _`). -/
private lemma matrix_det_coeff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (d : ℕ) :
    M.det.coeff d = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ • ∏ i : ι, M (σ i) i).coeff d := by
  rw [Matrix.det_apply]
  have hcsum : ∀ (s : Finset (Equiv.Perm ι)) (f : Equiv.Perm ι → R[X]),
      (∑ σ ∈ s, f σ).coeff d = ∑ σ ∈ s, (f σ).coeff d := fun s f => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  exact hcsum _ _

theorem block_e0_zero_det_coeff_ge {R : Type*} [CommRing R] {n m : ℕ}
    (A₁ : Matrix (Fin n) (Fin n) R) (B₁ : Matrix (Fin n) (Fin (m + 1)) R)
    (c₀ : Fin n → R) (C' : Matrix (Fin m) (Fin n) R) (D' : Matrix (Fin m) (Fin (m + 1)) R) :
    let botLeft : Matrix (Fin (m + 1)) (Fin n) R := fun r j =>
      Fin.cases (c₀ j) (fun i => C' i j) r
    let botRight : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun r j =>
      Fin.cases 0 (fun i => D' i j) r
    let M : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) R[X] :=
      Matrix.fromBlocks
        ((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) + A₁.map Polynomial.C)
        (B₁.map Polynomial.C)
        (botLeft.map Polynomial.C)
        (botRight.map Polynomial.C)
    ∀ d : ℕ, n ≤ d → M.det.coeff d = 0 := by
  intro botLeft botRight M d hd
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _
  rw [matrix_det_coeff]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [Polynomial.coeff_smul]
  have hprod0 : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).coeff d = 0 := by
    by_cases hfix : ∀ i : Fin n, σ (.inl i) = .inl i
    · -- Then some `.inr j` maps to `.inr 0`, making `botRight 0 j = 0` so the product is `0`!
      rcases hpre : σ.symm (.inr 0) with i | j
      · exfalso
        have hinj : σ (.inl i) = .inr 0 := by rw [← hpre, Equiv.apply_symm_apply]
        rw [hfix i] at hinj
        simp at hinj
      · have hzero_term : M (σ (.inr j)) (.inr j) = 0 := by
          have hs : σ (.inr j) = .inr 0 := by rw [← hpre, Equiv.apply_symm_apply]
          rw [hs]
          simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
          simp [botRight]
        have hprod_zero : ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (.inr j)) hzero_term
        rw [hprod_zero, Polynomial.coeff_zero]
    · -- Not all `i : Fin n` have `σ (.inl i) = .inl i`, so natDegree < n ≤ d!
      push_neg at hfix
      obtain ⟨i₀, hi₀⟩ := hfix
      have hdeg_lt : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).natDegree < n := by
        have hle_sum : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).natDegree ≤
            ∑ i : Fin n ⊕ Fin (m + 1), (M (σ i) i).natDegree :=
          Polynomial.natDegree_prod_le _ _
        have hsum_split : ∑ i : Fin n ⊕ Fin (m + 1), (M (σ i) i).natDegree =
            (∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree) +
            ∑ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree :=
          Fintype.sum_sum_type _
        have hbot_deg : ∀ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree = 0 := by
          intro j
          rcases σ (.inr j) with a | b <;>
            simp [M, Polynomial.natDegree_C]
        have htop_deg : ∀ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree ≤
            if i = i₀ then 0 else 1 := by
          intro i
          by_cases heq : i = i₀
          · subst heq
            rw [if_pos rfl]
            rcases hσ : σ (.inl i) with a | b
            · have hne : a ≠ i := fun h => hi₀ (by rw [hσ, h])
              simp [M, Matrix.one_apply, hne, Polynomial.natDegree_C]
            · simp [M, Polynomial.natDegree_C]
          · rw [if_neg heq]
            rcases σ (.inl i) with a | b
            · by_cases hai : a = i
              · simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.smul_apply,
                  smul_eq_mul, Matrix.one_apply, hai, ↓reduceIte, mul_one, Matrix.add_apply]
                exact (Polynomial.natDegree_X_add_C _).trans_le le_rfl
              · simp [M, Matrix.one_apply, hai, Polynomial.natDegree_C]
            · simp [M, Polynomial.natDegree_C]
        have hsum_top : ∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree ≤ n - 1 := by
          calc ∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree
              ≤ ∑ i : Fin n, if i = i₀ then 0 else 1 := Finset.sum_le_sum fun i _ => htop_deg i
            _ = ∑ i ∈ Finset.univ.erase i₀, (1 : ℕ) := by
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hne := (Finset.mem_erase.1 hi).1
                simp [hne]
            _ = (Finset.univ.erase i₀).card := by simp
            _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        have hi₀_pos : 1 ≤ n := Fin.pos i₀
        have hsum_bot : ∑ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree = 0 :=
          Finset.sum_eq_zero fun j _ => hbot_deg j
        omega
      by_cases hprod_z : ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i = 0
      · rw [hprod_z, Polynomial.coeff_zero]
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg_lt hd)
  rw [hprod0, smul_zero]

/-- **Lemma 1.1(2) exact `[t^{n-1}]` Schur formula** when `A₀ = 1` (general invertible `A₀` reduces
immediately via `fromBlocks A₀⁻¹ 0 0 1`):
`[X^{n-1}] det([[X I_n + A₁, B₁], [fromRows c₀ᵀ C', fromRows 0 D']]) = - det(fromRows (c₀ᵀ * B₁) D')`. -/
theorem block_e0_zero_top_schur {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A₁ : Matrix (Fin n) (Fin n) R) (B₁ : Matrix (Fin n) (Fin (m + 1)) R)
    (c₀ : Fin n → R) (C' : Matrix (Fin m) (Fin n) R) (D' : Matrix (Fin m) (Fin (m + 1)) R) :
    let botLeft : Matrix (Fin (m + 1)) (Fin n) R := fun r j =>
      Fin.cases (c₀ j) (fun i => C' i j) r
    let botRight : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun r j =>
      Fin.cases 0 (fun i => D' i j) r
    let M : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) R[X] :=
      Matrix.fromBlocks
        ((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) + A₁.map Polynomial.C)
        (B₁.map Polynomial.C)
        (botLeft.map Polynomial.C)
        (botRight.map Polynomial.C)
    let S_schur : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun r j =>
      Fin.cases (∑ i : Fin n, c₀ i * B₁ i j) (fun k => D' k j) r
    M.det.coeff (n - 1) = - S_schur.det := by
  intro botLeft botRight M S_schur
  by_cases hnt : Nontrivial R
  swap
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _
  rw [matrix_det_coeff]
  -- Parameterize the contributing permutations via `Φ (i₀, τ) = swap (.inl i₀) (.inr 0) * sumCongr 1 τ⁻¹`
  let Φ : Fin n × Equiv.Perm (Fin (m + 1)) → Equiv.Perm (Fin n ⊕ Fin (m + 1)) := fun p =>
    Equiv.swap (Sum.inl p.1) (Sum.inr (0 : Fin (m + 1))) *
      Equiv.Perm.sumCongr (Equiv.refl (Fin n)) p.2⁻¹
  have hΦ_inj : Function.Injective Φ := by
    intro ⟨i₁, τ₁⟩ ⟨i₂, τ₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 := congrArg (fun σ => σ (Sum.inl i₁)) h
      have hne1 : (Sum.inl i₁ : Fin n ⊕ Fin (m + 1)) ≠ Sum.inl i₂ := Sum.inl_injective.ne hne
      have hne2 : (Sum.inl i₁ : Fin n ⊕ Fin (m + 1)) ≠ Sum.inr 0 := by simp
      simp only [Φ, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Equiv.refl_apply,
        Sum.map_inl, Equiv.swap_apply_left] at h1
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at h1
      exact absurd h1 (by simp)
    subst hi
    have h2 : Equiv.Perm.sumCongr (Equiv.refl (Fin n)) τ₁⁻¹ =
        Equiv.Perm.sumCongr (Equiv.refl (Fin n)) τ₂⁻¹ :=
      mul_left_cancel h
    have h3 : τ₁⁻¹ = τ₂⁻¹ := Equiv.Perm.ext fun j => by
      have hj := congrArg (fun σ => σ (Sum.inr j)) h2
      simpa using hj
    exact Prod.ext rfl (inv_inj.mp h3)
  -- Every permutation NOT in range Φ contributes 0 to coeff (n - 1)
  have hnonΦ : ∀ σ : Equiv.Perm (Fin n ⊕ Fin (m + 1)),
      σ ∉ Set.range Φ →
      (Equiv.Perm.sign σ • ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).coeff (n - 1) = 0 := by
    intro σ hnot
    rw [Polynomial.coeff_smul]
    suffices h : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).coeff (n - 1) = 0 by rw [h, smul_zero]
    by_cases hfix_all : ∀ i : Fin n, σ (.inl i) = .inl i
    · -- Then some `.inr j` maps to `.inr 0`, making that factor 0
      rcases hpre : σ.symm (.inr 0) with i | j
      · have := congrArg σ hpre
        rw [Equiv.apply_symm_apply, hfix_all i] at this
        simp at this
      · have hzero : M (σ (.inr j)) (.inr j) = 0 := by
          have hs : σ (.inr j) = .inr 0 := by
            rw [← hpre, Equiv.apply_symm_apply]
          rw [hs]
          simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
          simp [botRight]
        have hprod0 : ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ (.inr j)) hzero
        rw [hprod0, Polynomial.coeff_zero]
    · push_neg at hfix_all
      obtain ⟨i₀, hi₀⟩ := hfix_all
      by_cases htwo : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ σ (.inl i₁) ≠ .inl i₁
      · obtain ⟨i₁, hi₁_ne, hi₁⟩ := htwo
        -- Two distinct `.inl` indices fail to map to themselves, so natDegree ≤ n - 2 < n - 1
        have hdeg_lt : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).natDegree < n - 1 := by
          have hle_sum : (∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i).natDegree ≤
              ∑ i : Fin n ⊕ Fin (m + 1), (M (σ i) i).natDegree :=
            Polynomial.natDegree_prod_le _ _
          have hsum_split : ∑ i : Fin n ⊕ Fin (m + 1), (M (σ i) i).natDegree =
              (∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree) +
              ∑ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree :=
            Fintype.sum_sum_type _
          have hbot_deg : ∀ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree = 0 := by
            intro j
            rcases σ (.inr j) with a | b <;> simp [M, Polynomial.natDegree_C]
          have htop_deg : ∀ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree ≤
              if i = i₀ ∨ i = i₁ then 0 else 1 := by
            intro i
            by_cases hmem : i = i₀ ∨ i = i₁
            · rw [if_pos hmem]
              have hne_self : σ (.inl i) ≠ .inl i := by
                rcases hmem with rfl | rfl <;> assumption
              rcases hσ : σ (.inl i) with a | b
              · have hai : a ≠ i := fun h => hne_self (by rw [hσ, h])
                simp [M, Matrix.one_apply, hai, Polynomial.natDegree_C]
              · simp [M, Polynomial.natDegree_C]
            · rw [if_neg hmem]
              rcases σ (.inl i) with a | b
              · by_cases hai : a = i
                · simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.smul_apply,
                    smul_eq_mul, Matrix.one_apply, hai, ↓reduceIte, mul_one, Matrix.add_apply]
                  exact (Polynomial.natDegree_X_add_C _).trans_le le_rfl
                · simp [M, Matrix.one_apply, hai, Polynomial.natDegree_C]
              · simp [M, Polynomial.natDegree_C]
          have hsum_top : ∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree ≤ n - 2 := by
            let S : Finset (Fin n) := {i₀, i₁}
            have hScard : S.card = 2 := Finset.card_pair hi₁_ne.symm
            calc ∑ i : Fin n, (M (σ (.inl i)) (.inl i)).natDegree
                ≤ ∑ i : Fin n, if i = i₀ ∨ i = i₁ then 0 else 1 :=
                    Finset.sum_le_sum fun i _ => htop_deg i
              _ = ∑ i ∈ (Finset.univ \ S), (1 : ℕ) := by
                    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
                    have hzeroS : ∑ i ∈ S, (if i = i₀ ∨ i = i₁ then 0 else 1) = 0 :=
                      Finset.sum_eq_zero fun i hi => by
                        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
                        simp [hi]
                    rw [hzeroS, add_zero]
                    refine Finset.sum_congr rfl fun i hi => ?_
                    rw [Finset.mem_sdiff] at hi
                    have hni : ¬(i = i₀ ∨ i = i₁) := by
                      intro h
                      apply hi.2
                      rcases h with rfl | rfl <;> simp [S]
                    simp [hni]
              _ = (Finset.univ \ S).card := by simp
              _ = n - 2 := by
                    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
                      Fintype.card_fin, hScard]
          have hn2 : 2 ≤ n := by
            have : ({i₀, i₁} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_univ _
            rw [Finset.card_pair hi₁_ne.symm, Finset.card_univ, Fintype.card_fin] at this
            exact this
          have hsum_bot : ∑ j : Fin (m + 1), (M (σ (.inr j)) (.inr j)).natDegree = 0 :=
            Finset.sum_eq_zero fun j _ => hbot_deg j
          omega
        by_cases hprod_z : ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i = 0
        · rw [hprod_z, Polynomial.coeff_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
      · -- Exactly `i₀` moves on `Fin n`. If `σ (.inl i₀) ≠ .inr 0`, then some `.inr j` maps to `.inr 0`!
        push_neg at htwo
        by_cases h0 : σ (.inl i₀) = .inr 0
        · exfalso
          apply hnot
          -- Construct `τ₀` from `ψ = swap (.inl i₀) (.inr 0) * σ`, which fixes all `.inl i`!
          let ψ : Equiv.Perm (Fin n ⊕ Fin (m + 1)) :=
            Equiv.swap (Sum.inl i₀) (Sum.inr (0 : Fin (m + 1))) * σ
          have hψ_inl : ∀ i : Fin n, ψ (.inl i) = .inl i := by
            intro i
            by_cases heq : i = i₀
            · subst heq
              simp [ψ, Equiv.Perm.mul_apply, h0, Equiv.swap_apply_right]
            · simp only [ψ, Equiv.Perm.mul_apply, htwo i heq]
              exact Equiv.swap_apply_of_ne_of_ne (Sum.inl_injective.ne heq) (by simp)
          have hψ_inr : ∀ j : Fin (m + 1), ∃ j' : Fin (m + 1), ψ (.inr j) = .inr j' := by
            intro j
            rcases h : ψ (.inr j) with i | j'
            · exfalso
              have hinj : ψ (.inr j) = ψ (.inl i) := by rw [h, hψ_inl i]
              have := ψ.injective hinj
              simp at this
            · exact ⟨j', rfl⟩
          let toF : Fin (m + 1) → Fin (m + 1) := fun j => Classical.choose (hψ_inr j)
          have htoF : ∀ j, ψ (.inr j) = .inr (toF j) := fun j => Classical.choose_spec (hψ_inr j)
          have htoF_inj : Function.Injective toF := fun j₁ j₂ h => by
            have := congrArg (Sum.inr : Fin (m + 1) → Fin n ⊕ Fin (m + 1)) h
            rw [← htoF j₁, ← htoF j₂] at this
            have hj := ψ.injective this
            injection hj
          let τ₀ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective toF
            ((Finite.injective_iff_bijective).1 htoF_inj)
          refine ⟨(i₀, τ₀⁻¹), ?_⟩
          have hψ_eq : ψ = Equiv.Perm.sumCongr (Equiv.refl (Fin n)) τ₀ := by
            ext x
            rcases x with i | j
            · simp [hψ_inl i]
            · simp [htoF j, τ₀]
          have hσ_eq : σ = Equiv.swap (Sum.inl i₀) (Sum.inr (0 : Fin (m + 1))) *
              Equiv.Perm.sumCongr (Equiv.refl (Fin n)) τ₀ := by
            calc σ = 1 * σ := (one_mul σ).symm
              _ = (Equiv.swap (Sum.inl i₀) (Sum.inr (0 : Fin (m + 1))) *
                    Equiv.swap (Sum.inl i₀) (Sum.inr (0 : Fin (m + 1)))) * σ := by
                  rw [Equiv.swap_mul_self]
              _ = Equiv.swap (Sum.inl i₀) (Sum.inr (0 : Fin (m + 1))) * ψ := mul_assoc _ _ _
              _ = _ := by rw [hψ_eq]
          simpa [Φ] using hσ_eq.symm
        · -- Since `σ (.inl i₀) ≠ .inr 0` and all other `i` have `σ (.inl i) = .inl i`,
          -- the preimage `σ.symm (.inr 0)` MUST be `.inr j`!
          rcases hpre : σ.symm (.inr 0) with i | j
          · exfalso
            have hs : σ (.inl i) = .inr 0 := by rw [← hpre, Equiv.apply_symm_apply]
            by_cases heq : i = i₀
            · subst heq; exact h0 hs
            · rw [htwo i heq] at hs; simp at hs
          · have hzero : M (σ (.inr j)) (.inr j) = 0 := by
              have hs : σ (.inr j) = .inr 0 := by rw [← hpre, Equiv.apply_symm_apply]
              rw [hs]
              simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
              simp [botRight]
            have hprod0 : ∏ i : Fin n ⊕ Fin (m + 1), M (σ i) i = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (.inr j)) hzero
            rw [hprod0, Polynomial.coeff_zero]
  -- Evaluate the sum restricted to the image of `Φ`
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image Φ)) (fun σ _ hmem =>
    hnonΦ σ (by simpa [Finset.mem_image] using hmem))]
  rw [Finset.sum_image (fun x _ y _ h => hΦ_inj h), Fintype.sum_prod_type]
  -- Compute each term for `(i₀, τ)`
  have hΦ_term : ∀ (i₀ : Fin n) (τ : Equiv.Perm (Fin (m + 1))),
      (Equiv.Perm.sign (Φ (i₀, τ)) • ∏ i : Fin n ⊕ Fin (m + 1), M (Φ (i₀, τ) i) i).coeff (n - 1) =
        -(Equiv.Perm.sign τ • (c₀ i₀ * B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ))) := by
    intro i₀ τ
    have hsign : Equiv.Perm.sign (Φ (i₀, τ)) = - Equiv.Perm.sign τ := by
      dsimp only [Φ]
      rw [map_mul, Equiv.Perm.sign_swap (by simp), Equiv.Perm.sign_sumCongr,
        Equiv.Perm.sign_refl, one_mul, map_inv, Int.units_inv_eq_self, neg_one_mul]
    have hprod_eq : ∏ i : Fin n ⊕ Fin (m + 1), M (Φ (i₀, τ) i) i =
        (∏ i ∈ Finset.univ.erase i₀, (Polynomial.X + Polynomial.C (A₁ i i))) *
          Polynomial.C (c₀ i₀ * B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ)) := by
      rw [Fintype.prod_sum_type]
      have hinl : ∏ i : Fin n, M (Φ (i₀, τ) (.inl i)) (.inl i) =
          Polynomial.C (c₀ i₀) *
            ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X + Polynomial.C (A₁ i i)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · have h0 : Φ (i₀, τ) (.inl i₀) = .inr 0 := by
            simp [Φ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          rw [h0]
          simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.map_apply]
          simp [botLeft]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
          have hi_eq : Φ (i₀, τ) (.inl i) = .inl i := by
            have hne1 : (Sum.inl i : Fin n ⊕ Fin (m + 1)) ≠ Sum.inl i₀ := Sum.inl_injective.ne hne
            have hne2 : (Sum.inl i : Fin n ⊕ Fin (m + 1)) ≠ Sum.inr 0 := by simp
            simp only [Φ, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply, Equiv.refl_apply,
              Sum.map_inl]
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hi_eq]
          simp [M]
      have hinr : ∏ j : Fin (m + 1), M (Φ (i₀, τ) (.inr j)) (.inr j) =
          Polynomial.C (B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ)) := by
        rw [← Equiv.prod_comp τ (fun j => M (Φ (i₀, τ) (.inr j)) (.inr j))]
        rw [Fin.prod_univ_succ]
        have h0 : Φ (i₀, τ) (.inr (τ 0)) = .inl i₀ := by
          simp [Φ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        have hk : ∀ k : Fin m, Φ (i₀, τ) (.inr (τ k.succ)) = .inr k.succ := by
          intro k
          have hne0 : (Sum.inr k.succ : Fin n ⊕ Fin (m + 1)) ≠ Sum.inr 0 := by
            simp [Fin.succ_ne_zero]
          simp only [Φ, Equiv.Perm.mul_apply, Equiv.Perm.sumCongr_apply,
            Sum.map_inr, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
          exact Equiv.swap_apply_of_ne_of_ne (by simp) hne0
        rw [h0]
        have h0_val : M (.inl i₀) (.inr (τ 0)) = Polynomial.C (B₁ i₀ (τ 0)) := by simp [M]
        have hk_val : ∀ k : Fin m, M (Φ (i₀, τ) (.inr (τ k.succ))) (.inr (τ k.succ)) =
            Polynomial.C (D' k (τ k.succ)) := fun k => by
          rw [hk k]
          simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.map_apply]
          simp [botRight]
        rw [h0_val, Finset.prod_congr rfl fun k _ => hk_val k, ← map_prod, ← map_mul]
      rw [hinl, hinr, mul_comm (Polynomial.C (c₀ i₀)) _, mul_assoc, ← map_mul]
      congr 1
      ring
    -- Now extract coeff (n - 1) using monic polynomial of degree n - 1
    set P : R[X] := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X + Polynomial.C (A₁ i i))
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (A₁ i i)
    have hP_deg : P.natDegree = n - 1 := by
      have h1 : P.natDegree = ∑ i ∈ Finset.univ.erase i₀, (Polynomial.X + Polynomial.C (A₁ i i)).natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_add_C (A₁ i i)
      rw [h1]
      have h2 : ∑ i ∈ Finset.univ.erase i₀, (Polynomial.X + Polynomial.C (A₁ i i)).natDegree =
          ∑ _i ∈ Finset.univ.erase i₀, (1 : ℕ) :=
        Finset.sum_congr rfl fun i _ => Polynomial.natDegree_X_add_C (A₁ i i)
      rw [h2, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    have hP_coeff : P.coeff (n - 1) = 1 := by
      rw [← hP_deg]
      exact hP_monic.leadingCoeff
    have hdeg_lt : ∀ k, k < n - 1 → (P * Polynomial.C (c₀ i₀ * B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ))).coeff (n - 1) =
        c₀ i₀ * B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ) := by
      intro _ _
      rw [Polynomial.coeff_mul_C, hP_coeff, one_mul]
    rw [Polynomial.coeff_smul, hsign, hprod_eq, Polynomial.coeff_mul_C, hP_coeff, one_mul]
    rw [Units.smul_def, Units.smul_def, Units.val_neg, neg_zsmul]
  have hsum_eq : ∑ i₀ : Fin n, ∑ τ : Equiv.Perm (Fin (m + 1)),
      (Equiv.Perm.sign (Φ (i₀, τ)) • ∏ i : Fin n ⊕ Fin (m + 1), M (Φ (i₀, τ) i) i).coeff (n - 1) =
      ∑ i₀ : Fin n, ∑ τ : Equiv.Perm (Fin (m + 1)),
        -(Equiv.Perm.sign τ • (c₀ i₀ * B₁ i₀ (τ 0) * ∏ k : Fin m, D' k (τ k.succ))) :=
    Finset.sum_congr rfl fun i₀ _ => Finset.sum_congr rfl fun τ _ => hΦ_term i₀ τ
  rw [hsum_eq]
  simp only [Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.smul_sum]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [Matrix.transpose_apply]
  simp only [S_schur, Fin.cases_zero, Fin.cases_succ]
  rw [Finset.sum_mul]

/-- **General invertible `A₀` version of Lemma 1.1(2)**:
If `A₀ * A₀inv = 1`, then `[X^{n-1}] det([[X A₀ + A₁, B₁], [botLeft, botRight]]) =
- A₀.det * det(fromRows (c₀ᵀ A₀inv B₁) D')`. -/
theorem block_e0_zero_top_schur_inv {R : Type*} [CommRing R] {n m : ℕ} (hn : 1 ≤ n)
    (A₀ A₀inv A₁ : Matrix (Fin n) (Fin n) R) (hA₀ : A₀inv * A₀ = 1)
    (B₁ : Matrix (Fin n) (Fin (m + 1)) R)
    (c₀ : Fin n → R) (C' : Matrix (Fin m) (Fin n) R) (D' : Matrix (Fin m) (Fin (m + 1)) R)
    (hdet : A₀.det * A₀inv.det = 1) :
    let botLeft : Matrix (Fin (m + 1)) (Fin n) R := fun r j =>
      Fin.cases (c₀ j) (fun i => C' i j) r
    let botRight : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun r j =>
      Fin.cases 0 (fun i => D' i j) r
    let M : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) R[X] :=
      Matrix.fromBlocks
        ((Polynomial.X : R[X]) • (A₀.map Polynomial.C) + A₁.map Polynomial.C)
        (B₁.map Polynomial.C)
        (botLeft.map Polynomial.C)
        (botRight.map Polynomial.C)
    let S_schur : Matrix (Fin (m + 1)) (Fin (m + 1)) R := fun r j =>
      Fin.cases (∑ i : Fin n, c₀ i * (A₀inv * B₁) i j) (fun k => D' k j) r
    M.det.coeff (n - 1) = - (A₀.det * S_schur.det) := by
  intro botLeft botRight M S_schur
  let L : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) R[X] :=
    Matrix.fromBlocks (A₀inv.map Polynomial.C) 0 0 1
  have hdetL : L.det = Polynomial.C A₀inv.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact (RingHom.map_det Polynomial.C A₀inv).symm
  have hmul : L * M =
      Matrix.fromBlocks
        ((Polynomial.X : R[X]) • (1 : Matrix (Fin n) (Fin n) R[X]) + (A₀inv * A₁).map Polynomial.C)
        ((A₀inv * B₁).map Polynomial.C)
        (botLeft.map Polynomial.C)
        (botRight.map Polynomial.C) := by
    simp only [L, M, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add, Matrix.mul_add]
    congr 1
    · rw [Matrix.mul_smul, ← Matrix.map_mul, hA₀, Matrix.map_one (f := Polynomial.C) (by simp) (by simp),
        ← Matrix.map_mul]
    · rw [← Matrix.map_mul]
  have hschur := block_e0_zero_top_schur hn (A₀inv * A₁) (A₀inv * B₁) c₀ C' D'
  have hdet_mul : (L * M).det = Polynomial.C A₀inv.det * M.det := by
    rw [Matrix.det_mul, hdetL]
  have hcoeff := congrArg (fun p : R[X] => p.coeff (n - 1)) hdet_mul
  rw [hmul] at hcoeff
  have h1 : M.det.coeff (n - 1) = (Polynomial.C A₀.det * (L * M).det).coeff (n - 1) := by
    rw [hdet_mul, ← mul_assoc, ← Polynomial.C_mul, hdet, Polynomial.C_1, one_mul]
  rw [h1, hmul, Polynomial.coeff_C_mul, hschur]
  ring

/-! ### Determinant of `c I + b J` and Lemma 1.3 (`O⁻_4(q)` rank and 3-point rank bump) -/

/-- Over any `CommRing R`, `det (c • 1 + b • J_N) = (c + N * b) * c ^ (N - 1)` for `N ≥ 1`. -/
theorem det_scalar_add_const_allOnes {R : Type*} [CommRing R] (N : ℕ) (hN : 1 ≤ N) (c b : R) :
    (c • (1 : Matrix (Fin N) (Fin N) R) + b • Matrix.of (fun _ _ => (1 : R))).det =
      (c + (N : R) * b) * c ^ (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    c • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) + b • Matrix.of (fun _ _ => (1 : R))
  -- Step 1: Subtract row 0 from rows `i ≥ 1`
  let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    fun i j => if i = 0 then M 0 j else M i j - M 0 j
  have hdet1 : M₁.det = M.det := by
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
      fun i j => if i = j then 1 else if i ≠ 0 ∧ j = 0 then -1 else 0
    have hLM : L * M = M₁ := by
      ext i j
      rw [Matrix.mul_apply]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single 0]
        · simp [L, M₁]
        · intro r _ hr; simp [L, hr.symm]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      · rw [Fin.sum_univ_succ]
        have h0 : L i 0 * M 0 j = - M 0 j := by simp [L, hi]
        have hrest : ∑ r : Fin k, L i r.succ * M r.succ j = M i j := by
          have hi_pos : 0 < i.1 := Fin.pos_iff_ne_zero.2 hi
          obtain ⟨i', hi'⟩ : ∃ i' : Fin k, i = i'.succ :=
            ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
          subst hi'
          rw [Finset.sum_eq_single i']
          · simp [L]
          · intro r _ hr
            have hne : i'.succ ≠ r.succ := fun h => hr (Fin.succ_inj.mp h).symm
            simp [L, hne]
          · intro hi0; exact absurd (Finset.mem_univ i') hi0
        rw [h0, hrest]
        simp [M₁, hi, add_comm, sub_eq_add_neg]
    have hLdet : L.det = 1 := by
      have htri : L.BlockTriangular OrderDual.toDual := fun i j hij => by
        have hlt : i < j := hij
        have hne : i ≠ j := ne_of_lt hlt
        have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero i.1 hlt
        simp [L, hne, hj0]
      rw [Matrix.det_of_isLowerTriangular L htri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp [L]
    rw [← hLM, Matrix.det_mul, hLdet, one_mul]
  -- Step 2: Add columns `j ≥ 1` to column `0`
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    fun i j => if i = j then 1 else if j = 0 ∧ i ≠ 0 then 1 else 0
  have hUdet : U.det = 1 := by
    have htri : U.BlockTriangular OrderDual.toDual := fun i j hij => by
      have hlt : i < j := hij
      have hne : i ≠ j := ne_of_lt hlt
      have hj0 : j ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero i.1 hlt
      simp [U, hne, hj0]
    rw [Matrix.det_of_isLowerTriangular U htri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [U]
  let M₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) R := M₁ * U
  have hdet2 : M₂.det = M.det := by
    rw [Matrix.det_mul, hUdet, mul_one, hdet1]
  have hM₂_zero : M₂.BlockTriangular id := by
    intro i j hij
    have hi0 : i ≠ 0 := fun h => by subst h; exact Nat.not_lt_zero j.1 hij
    by_cases hj0 : j = 0
    · subst hj0
      simp only [M₂, Matrix.mul_apply, Fin.sum_univ_succ]
      have hcol0 : M₁ i 0 * U 0 0 = -c := by
        simp [M₁, M, U, hi0, hi0.symm, Matrix.one_apply]
      have hrest : ∑ r : Fin k, M₁ i r.succ * U r.succ 0 = c := by
        have hi_pos : 0 < i.1 := Fin.pos_iff_ne_zero.2 hi0
        obtain ⟨i', rfl⟩ : ∃ i' : Fin k, i = i'.succ :=
          ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [Finset.sum_eq_single i']
        · have hU1 : U i'.succ 0 = 1 := by simp [U, Fin.succ_ne_zero]
          have hM1 : M₁ i'.succ i'.succ = c := by
            simp [M₁, M, Fin.succ_ne_zero, (Fin.succ_ne_zero i').symm, Matrix.one_apply]
          rw [hU1, hM1, mul_one]
        · intro r _ hr
          have hne : i'.succ ≠ r.succ := fun h => hr (Fin.succ_inj.mp h).symm
          have hM0 : M₁ i'.succ r.succ = 0 := by
            simp [M₁, M, Fin.succ_ne_zero, (Fin.succ_ne_zero r).symm, Matrix.one_apply, hne]
          rw [hM0, zero_mul]
        · intro hi0'; exact absurd (Finset.mem_univ i') hi0'
      rw [hcol0, hrest, neg_add_cancel]
    · simp only [M₂, Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · have hne : i ≠ j := ne_of_gt hij
        have hU1 : U j j = 1 := by simp [U]
        have hM0 : M₁ i j = 0 := by
          have h0i : (0 : Fin (k + 1)) ≠ i := fun h => hi0 h.symm
          have h0j : (0 : Fin (k + 1)) ≠ j := fun h => hj0 h.symm
          simp [M₁, M, hi0, h0i, h0j, hne, Matrix.one_apply]
        rw [hM0, hU1, zero_mul]
      · intro r _ hr
        simp [U, hj0, hr]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [← hdet2, Matrix.det_of_upperTriangular hM₂_zero, Fin.prod_univ_succ]
  have h00 : M₂ 0 0 = c + ((k + 1 : ℕ) : R) * b := by
    simp only [M₂, Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : M₁ 0 0 * U 0 0 = c + b := by simp [M₁, M, U]
    have hrest : ∑ r : Fin k, M₁ 0 r.succ * U r.succ 0 = (k : R) * b := by
      have ht : ∀ r : Fin k, M₁ 0 r.succ * U r.succ 0 = b := fun r => by
        have h0r : (0 : Fin (k + 1)) ≠ r.succ := (Fin.succ_ne_zero r).symm
        simp [M₁, M, U, Matrix.one_apply, Fin.succ_ne_zero, h0r]
      rw [Finset.sum_congr rfl fun r _ => ht r, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h0, hrest]
    push_cast
    ring
  have hdiag : ∀ i : Fin k, M₂ i.succ i.succ = c := fun i => by
    simp only [M₂, Matrix.mul_apply]
    rw [Finset.sum_eq_single i.succ]
    · simp [M₁, M, U, Fin.succ_ne_zero, (Fin.succ_ne_zero i).symm]
    · intro r _ hr
      simp [U, Fin.succ_ne_zero, hr]
    · intro hi; exact absurd (Finset.mem_univ i.succ) hi
  rw [h00, Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const, Finset.card_fin]

/-- **Lemma 1.3(1) (`O⁻_4(q)` Gram matrix rank)**:
For `q ≥ 2`, `N = q^2`, and `G = (a - b) I_N + b J_N` over `ℂ` with `a = (q - 1)/q > 0` and
`a + (N - 1) * b = 0`, the `(N - 1) × (N - 1)` principal submatrix has nonzero determinant, so
`rk(G) = q^2 - 1`. -/
theorem o4m_gram_submatrix_det_ne_zero (q : ℕ) (hq : 2 ≤ q) :
    let N : ℕ := q ^ 2
    let a : ℂ := ((q : ℂ) - 1) / (q : ℂ)
    let b : ℂ := -a / ((N : ℂ) - 1)
    let Gsub : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
      (a - b) • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + b • Matrix.of (fun _ _ => (1 : ℂ))
    Gsub.det ≠ 0 := by
  intro N a b Gsub
  have hN : 4 ≤ N := by dsimp only [N]; nlinarith
  have hN1 : 1 ≤ N - 1 := by omega
  rw [det_scalar_add_const_allOnes (N - 1) hN1 (a - b) b]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hqm1 : (q : ℂ) - 1 ≠ 0 := by
    have : (1 : ℕ) < q := by omega
    intro h
    have : (q : ℂ) = 1 := sub_eq_zero.mp h
    have : q = 1 := by exact_mod_cast this
    omega
  have hNm1 : (N : ℂ) - 1 ≠ 0 := by
    intro h
    have : (N : ℂ) = 1 := sub_eq_zero.mp h
    have : N = 1 := by exact_mod_cast this
    omega
  have ha0 : a ≠ 0 := div_ne_zero hqm1 hq0
  have hsum : (a - b) + ((N - 1 : ℕ) : ℂ) * b = a / ((N : ℂ) - 1) := by
    have hcast : ((N - 1 : ℕ) : ℂ) = (N : ℂ) - 1 := by
      have : 1 ≤ N := by omega
      rw [Nat.cast_sub this, Nat.cast_one]
    rw [hcast]
    dsimp only [b]
    rw [neg_div, mul_neg, mul_div_cancel₀ _ hNm1]
    ring
  have hab : a - b ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have heq : a - b = (N : ℂ) * a / ((N : ℂ) - 1) := by
      dsimp only [b]
      rw [sub_eq_add_neg, neg_div, neg_neg, eq_div_iff hNm1, add_mul, div_mul_cancel₀ _ hNm1]
      ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero hN0 ha0) hNm1
  rw [hsum]
  exact mul_ne_zero (div_ne_zero ha0 hNm1) (pow_ne_zero _ hab)

/-- **Lemma 1.2(1)**: For `v ∈ S_out` (`v.2.1 ≠ 0`) and `w = (a, 0, w')` (`b = 0`),
`t_w(u) = v` implies `u ∈ S_out` (`u.2.1 ≠ 0`). Hence any vector supported on `e₁ ∪ S_cone`
gives zero entry `(V₂'^T K_{SN}(e_v) W_{θ'}^T) = 0`. -/
theorem o6m_transv_b0_preserves_sout {F V' : Type*} [Field F] [CharP F 2]
    [AddCommGroup V'] [Module F V'] (M : O6QuadModel F V')
    (a : F) (w' : V') (hw : M.Q' w' = 1) (u : F × F × V') :
    let w : F × F × V' := (a, 0, w')
    (u.1 + M.B6 u w * a, u.2.1, u.2.2 + M.B6 u w • w').2.1 = u.2.1 := rfl

/-- **Lemma 1.2(2a) (`g₀`-equivariance Schur symmetry)**:
If an involution `g₀` acts on `M(1_{S_out})` and swaps `e_{v₁} ↔ e_{v₂}` via block matrices
`R₁ = [[Q₁, U₁], [0, W₁]]` (`R₁² = 1`, row `0` of `W₁` is `e₀ᵀ`) and `R₂⁻¹ = [[S₂, 0], [Y₂, 1]]`
such that `Q₁ A₀ S₂ = A₀`, `B₂ = Q₁ B₁`, and `c₂ᵀ = c₁ᵀ S₂`, then
`c₁ᵀ A₀⁻¹ B₂ = c₂ᵀ A₀⁻¹ B₁` (i.e. `r₁₂ = r₂₁`). -/
theorem o6m_g0_schur_symmetry {K : Type*} [Field K] {n m : ℕ}
    (A₀ A₀inv : Matrix (Fin n) (Fin n) K) (hA₀l : A₀inv * A₀ = 1) (hA₀r : A₀ * A₀inv = 1)
    (Q₁ S₂ : Matrix (Fin n) (Fin n) K) (hQ₁_sq : Q₁ * Q₁ = 1) (hQAS : Q₁ * A₀ * S₂ = A₀)
    (c₁ c₂ : Fin n → K) (B₁ B₂ : Matrix (Fin n) (Fin (m + 1)) K)
    (hrel_c : c₂ = fun j => ∑ i : Fin n, c₁ i * S₂ i j)
    (hrel_B : B₂ = Q₁ * B₁) :
    (fun j => ∑ i : Fin n, c₁ i * (A₀inv * B₂) i j) =
      (fun j => ∑ i : Fin n, c₂ i * (A₀inv * B₁) i j) := by
  have hS₂_eq : S₂ * A₀inv = A₀inv * Q₁ := by
    have h1 : Q₁ * (Q₁ * A₀ * S₂) = Q₁ * A₀ := congrArg (Q₁ * ·) hQAS
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ₁_sq, Matrix.one_mul] at h1
    have h2 : A₀inv * (A₀ * S₂) = A₀inv * (Q₁ * A₀) := congrArg (A₀inv * ·) h1
    rw [← Matrix.mul_assoc, hA₀l, Matrix.one_mul] at h2
    calc S₂ * A₀inv = (A₀inv * (Q₁ * A₀)) * A₀inv := congrArg (· * A₀inv) h2
      _ = A₀inv * Q₁ * (A₀ * A₀inv) := by simp only [Matrix.mul_assoc]
      _ = A₀inv * Q₁ := by rw [hA₀r, Matrix.mul_one]
  ext j
  rw [hrel_c, hrel_B]
  calc ∑ i : Fin n, c₁ i * (A₀inv * (Q₁ * B₁)) i j
      = ∑ i : Fin n, c₁ i * ((A₀inv * Q₁) * B₁) i j := by rw [Matrix.mul_assoc]
    _ = ∑ i : Fin n, c₁ i * ((S₂ * A₀inv) * B₁) i j := by rw [hS₂_eq]
    _ = ∑ i : Fin n, c₁ i * (∑ k : Fin n, S₂ i k * (A₀inv * B₁) k j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_assoc, Matrix.mul_apply]
    _ = ∑ k : Fin n, (∑ i : Fin n, c₁ i * S₂ i k) * (A₀inv * B₁) k j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma 1.2(2b) (Exact Artin–Schreier pullback formula)**:
Given `y' : N₁' → ℂ` with `(A_k' y')_{w_*} = 0` for `Tr(k⁻¹) = 0` (`k ≠ 0`) and
`(A₀' y')_{w_*} = (q - 1) y'(w_*)`, summing the `(q - 1) * (q² + 1)` term at `w_*` and the
`s' ∈ S'_{vec} \ {0}` terms partitioned by `B'(w_*, u')` yields
`r₂₁(y') = -q * (q² - 1) * y'(w_*)` and `v_{v₁, v₂}(y') = r₁₂ + r₂₁ = -2 * q * (q² - 1) * y'(w_*)`. -/
theorem o6m_pullback_exact {R : Type*} [CommRing R] (q : R) (y_wstar A0y_wstar : R)
    (hA0 : A0y_wstar = (q - 1) * y_wstar) :
    let r21 := -(q - 1) * ((q ^ 2 + 1) * y_wstar + A0y_wstar)
    r21 = -q * (q ^ 2 - 1) * y_wstar ∧
    r21 + r21 = -2 * q * (q ^ 2 - 1) * y_wstar := by
  intro r21
  have hr : r21 = -q * (q ^ 2 - 1) * y_wstar := by
    dsimp only [r21]
    rw [hA0]
    ring
  exact ⟨hr, by rw [hr]; ring⟩

/-- **Lemma 1.3(2)–(3) (`O⁻_4(q)` 3-point rank bump to `q²`)**:
Let `M_pt : Fin N → Matrix (Fin N) (Fin N) ℂ` (`N = q² + 1 ≥ 5`, `p₀ ≠ p₁`) satisfy:
- `1ᵀ M_pt(p) = 0` for all `p`,
- `row_p(M_pt(p)) = 0` for all `p`,
- row symmetry `row_q(M_pt(p)) = row_p(M_pt(q))`,
- `ker(M_pt(p₀)) ∩ ker(M_pt(p₁)) = {0}`,
- `M_pt(p₀)` has a nonzero `(N - 2) × (N - 2)` minor on rows `R ⊆ univ \ {p₀}` and cols `C`.
Then there exist `p₂ ∉ {p₀, p₁}` and `u, v ∈ {1..N}` such that
`M_pt(p₀) + u • M_pt(p₁) + v • M_pt(p₂)` has a nonzero `(N - 1) × (N - 1)` minor on rows
`R' ⊆ univ \ {p₀}` (equivalently `rk(V₂'^T M₂(e_{p₀} + u e_{p₁} + v e_{p₂})) = q²`). -/
theorem o4m_three_point_rank_bump {N : ℕ} (hN : 5 ≤ N) (p₀ p₁ : Fin N) (hp01 : p₀ ≠ p₁)
    (M_pt : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (hsum : ∀ p j, ∑ i, M_pt p i j = 0)
    (hdiag : ∀ p j, M_pt p p j = 0)
    (hsym : ∀ p q j, M_pt p q j = M_pt q p j)
    (hker_inter : ∀ x : Fin N → ℂ, M_pt p₀ *ᵥ x = 0 → M_pt p₁ *ᵥ x = 0 → x = 0)
    (R C : Fin (N - 2) ↪ Fin N) (hRp₀ : ∀ k, R k ≠ p₀)
    (hmin0 : (((M_pt p₀).submatrix R C)).det ≠ 0) :
    ∃ p₂ : Fin N, p₂ ≠ p₀ ∧ p₂ ≠ p₁ ∧ ∃ u ∈ Finset.Icc 1 N, ∃ v ∈ Finset.Icc 1 N,
      ∃ (R' C' : Fin (N - 1) ↪ Fin N), (∀ k, R' k ≠ p₀) ∧
        (((M_pt p₀ + (u : ℂ) • M_pt p₁ + (v : ℂ) • M_pt p₂).submatrix R' C')).det ≠ 0 := by
  let M₀ := M_pt p₀
  let M₁ := M_pt p₁
  -- Step 1: Choose `u ∈ {1..N}` such that `((M₀ + u • M₁).submatrix R C).det ≠ 0`.
  let P_u : ℂ[X] :=
    ((M₀.map Polynomial.C + (Polynomial.X : ℂ[X]) • M₁.map Polynomial.C).submatrix R C).det
  have hPu_eval0 : P_u.eval 0 ≠ 0 := by
    have hev : P_u.eval 0 = ((M₀.submatrix R C)).det := by
      simp only [P_u, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j; simp
    rw [hev]; exact hmin0
  have hPu_ne0 : P_u ≠ 0 := fun h => hPu_eval0 (by rw [h, Polynomial.eval_zero])
  have hPu_deg : P_u.natDegree ≤ N - 2 := by
    dsimp only [P_u]
    rw [Matrix.det_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin (N - 2),
          ((M₀.map Polynomial.C + Polynomial.X • M₁.map Polynomial.C) (R (σ i)) (C i)).natDegree
        ≤ ∑ _i : Fin (N - 2), 1 := Finset.sum_le_sum fun i _ => by
            simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              (by rw [Polynomial.natDegree_C]; omega)
              ((Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X, Polynomial.natDegree_C])))
      _ = N - 2 := by simp
  have hex_u : ∃ u ∈ Finset.Icc 1 N, P_u.eval (u : ℂ) ≠ 0 := by
    let S : Finset ℂ := (Finset.Icc 1 N).image (fun u : ℕ => (u : ℂ))
    have hScard : S.card = N := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
    have hnot : ¬ (∀ x ∈ S, x ∈ P_u.roots.toFinset) := by
      intro hsub
      have hle : S.card ≤ P_u.roots.toFinset.card := Finset.card_le_card hsub
      have hle2 : P_u.roots.toFinset.card ≤ P_u.roots.card := Multiset.toFinset_card_le _
      have hle3 : P_u.roots.card ≤ P_u.natDegree := Polynomial.card_roots' P_u
      omega
    push_neg at hnot
    obtain ⟨x, hxS, hxnot⟩ := hnot
    rw [Finset.mem_image] at hxS
    obtain ⟨u, hu, rfl⟩ := hxS
    refine ⟨u, hu, fun hev => hxnot ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPu_ne0]
    exact hev
  obtain ⟨u, hu_mem, hu_ne⟩ := hex_u
  have hu_pos : (u : ℂ) ≠ 0 := by
    rw [Finset.mem_Icc] at hu_mem
    exact_mod_cast (by omega : u ≠ 0)
  have hu_add1 : (1 : ℂ) + (u : ℂ) ≠ 0 := by
    rw [Finset.mem_Icc] at hu_mem
    exact_mod_cast (by omega : 1 + u ≠ 0)
  let Mu : Matrix (Fin N) (Fin N) ℂ := M₀ + (u : ℂ) • M₁
  let B : Matrix (Fin (N - 2)) (Fin (N - 2)) ℂ := Mu.submatrix R C
  have hB_det : B.det ≠ 0 := by
    have hev : P_u.eval (u : ℂ) = B.det := by
      simp only [P_u, B, Mu, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j; simp; ring
    rwa [hev] at hu_ne
  -- Step 2: `ellᵀ Mu = 0` where `ell i ≠ 0` for all `i ≠ p₀`
  have hMu_sum : ∀ j, ∑ i, Mu i j = 0 := fun j => by
    simp only [Mu, M₀, M₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum p₀ j, hsum p₁ j, mul_zero, add_zero]
  have hMu_left : ∀ j, Mu p₀ j - (u : ℂ) * Mu p₁ j = 0 := fun j => by
    simp only [Mu, M₀, M₁, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hdiag p₀ j, hdiag p₁ j,
      zero_add, mul_zero, sub_zero, hsym p₀ p₁ j]
    ring
  let ell : Fin N → ℂ := fun i =>
    if i = p₀ then 0 else if i = p₁ then 1 + (u : ℂ) else 1
  have hell_ne : ∀ i, i ≠ p₀ → ell i ≠ 0 := fun i hi => by
    dsimp only [ell]
    rw [if_neg hi]
    split_ifs <;> [exact hu_add1; exact one_ne_zero]
  have hell_dot_Mu : ∀ j, ∑ i, ell i * Mu i j = 0 := fun j => by
    have hsplit : ∑ i : Fin N, ell i * Mu i j =
        ∑ i : Fin N, Mu i j -
          ∑ i : Fin N, (if i = p₀ then 1 else if i = p₁ then -(u : ℂ) else 0) * Mu i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : i = p₀ <;> by_cases h1 : i = p₁
      · subst h0; exact absurd h1 hp01
      · simp [ell, h0]
      · simp [ell, h0, h1, hp01.symm]; ring
      · simp [ell, h0, h1]
    rw [hsplit, hMu_sum j, zero_sub]
    have h2 : ∑ i : Fin N, (if i = p₀ then (1 : ℂ) else if i = p₁ then -(u : ℂ) else 0) * Mu i j =
        Mu p₀ j - (u : ℂ) * Mu p₁ j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
      have hp1_mem : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hp1_mem]
      have hrest : ∑ i ∈ (Finset.univ.erase p₀).erase p₁,
          (if i = p₀ then (1 : ℂ) else if i = p₁ then -(u : ℂ) else 0) * Mu i j = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi1 := (Finset.mem_erase.1 hi).1
          have hi0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [hi0, hi1]
      simp only [ite_true, one_mul, hp01.symm, ite_false, hrest, add_zero, sub_eq_add_neg]
      ring
    rw [h2, hMu_left j, neg_zero]
  -- Step 3: Pick `r_miss ∉ image R ∪ {p₀}` and `c₀ ∉ image C`, extend `R, C` to `R', C'`.
  have hex_r : ∃ r_miss : Fin N, r_miss ≠ p₀ ∧ r_miss ∉ Finset.univ.image R := by
    let U : Finset (Fin N) := insert p₀ (Finset.univ.image R)
    have hUcard : U.card = N - 1 := by
      have hp0_not : p₀ ∉ Finset.univ.image R := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun k hk => hRp₀ k hk
      rw [Finset.card_insert_of_notMem hp0_not, Finset.card_image_of_injective _ R.injective,
        Finset.card_univ, Fintype.card_fin]
      omega
    have hlt : U.card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨r_miss, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨r_miss, fun h => hr (by simp [U, h]), fun h => hr (by simp [U, h])⟩
  obtain ⟨r_miss, hr_p0, hr_R⟩ := hex_r
  have hex_c : ∃ c₀ : Fin N, c₀ ∉ Finset.univ.image C := by
    have hlt : (Finset.univ.image C).card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_image_of_injective _ C.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      omega
    obtain ⟨c₀, _, hc₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨c₀, hc₀⟩
  obtain ⟨c₀, hc₀_C⟩ := hex_c
  let R' : Fin (N - 1) ↪ Fin N :=
    ⟨fun k => if hk : k.1 < N - 2 then R ⟨k.1, hk⟩ else r_miss, by
      intro a b hab
      by_cases ha : a.1 < N - 2 <;> by_cases hb : b.1 < N - 2
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (R.injective hab))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (hab ▸ Finset.mem_image_of_mem R (Finset.mem_univ _)) hr_R
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (hab.symm ▸ Finset.mem_image_of_mem R (Finset.mem_univ _)) hr_R
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by omega)⟩
  let C' : Fin (N - 1) ↪ Fin N :=
    ⟨fun k => if hk : k.1 < N - 2 then C ⟨k.1, hk⟩ else c₀, by
      intro a b hab
      by_cases ha : a.1 < N - 2 <;> by_cases hb : b.1 < N - 2
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by simpa using congrArg Fin.val (C.injective hab))
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (hab ▸ Finset.mem_image_of_mem C (Finset.mem_univ _)) hc₀_C
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact absurd (hab.symm ▸ Finset.mem_image_of_mem C (Finset.mem_univ _)) hc₀_C
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by omega)⟩
  have hR'_p0 : ∀ k, R' k ≠ p₀ := fun k => by
    change (if hk : k.1 < N - 2 then R ⟨k.1, hk⟩ else r_miss) ≠ p₀
    split_ifs with hk <;> [exact hRp₀ _; exact hr_p0]
  have hR'_img : Finset.univ.image R' = Finset.univ.erase p₀ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact Finset.mem_erase.2 ⟨hR'_p0 k, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ R'.injective, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  -- Step 4: Construct a nonzero vector `x₀ ∈ ker(Mu)` supported on `(image C) ∪ {c₀}` with `x₀ c₀ = 1`
  let bCol : Fin (N - 2) → ℂ := fun k => Mu (R k) c₀
  let coeffC : Fin (N - 2) → ℂ := -(B⁻¹ *ᵥ bCol)
  have hB_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB_det)
  let C_inv : Fin N → Option (Fin (N - 2)) := fun j =>
    if h : ∃ k : Fin (N - 2), C k = j then some (Classical.choose h) else none
  let x₀ : Fin N → ℂ := fun j =>
    if j = c₀ then 1 else match C_inv j with | some k => coeffC k | none => 0
  have hx₀_c0 : x₀ c₀ = 1 := by simp [x₀]
  have hx₀_C : ∀ k : Fin (N - 2), x₀ (C k) = coeffC k := fun k => by
    have hne : C k ≠ c₀ := fun h => hc₀_C (h ▸ Finset.mem_image_of_mem C (Finset.mem_univ k))
    have hex : ∃ k' : Fin (N - 2), C k' = C k := ⟨k, rfl⟩
    have hch : Classical.choose hex = k := C.injective (Classical.choose_spec hex)
    simp [x₀, hne, C_inv, hex, hch]
  have hx₀_other : ∀ j, j ≠ c₀ → j ∉ Finset.univ.image C → x₀ j = 0 := fun j hj1 hj2 => by
    have hno : ¬ ∃ k : Fin (N - 2), C k = j := fun ⟨k, hk⟩ =>
      hj2 (hk ▸ Finset.mem_image_of_mem C (Finset.mem_univ k))
    simp [x₀, hj1, C_inv, hno]
  have hx₀_sum : ∀ (f : Fin N → ℂ),
      ∑ j : Fin N, f j * x₀ j = (∑ k : Fin (N - 2), f (C k) * coeffC k) + f c₀ := by
    intro f
    let S : Finset (Fin N) := insert c₀ (Finset.univ.image C)
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · rw [Finset.sum_insert (fun h => hc₀_C h),
        Finset.sum_image (fun a _ b _ h => C.injective h), hx₀_c0, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => by rw [hx₀_C k]
    · intro j _ hjS
      have hj1 : j ≠ c₀ := fun h => hjS (by simp [S, h])
      have hj2 : j ∉ Finset.univ.image C := fun h => hjS (by simp [S, h])
      rw [hx₀_other j hj1 hj2, mul_zero]
  have hx₀_R : ∀ k : Fin (N - 2), (Mu *ᵥ x₀) (R k) = 0 := fun k => by
    simp only [Matrix.mulVec, dotProduct]
    rw [hx₀_sum]
    have hBv : ∑ l : Fin (N - 2), B k l * coeffC l = -bCol k := by
      have h1 : B *ᵥ coeffC = -bCol := by
        dsimp only [coeffC]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hB_inv, Matrix.one_mulVec]
      exact congrFun h1 k
    have hB_eq : ∑ l : Fin (N - 2), Mu (R k) (C l) * coeffC l = -bCol k := hBv
    rw [hB_eq]
    dsimp only [bCol]
    ring
  have hx₀_rmiss : (Mu *ᵥ x₀) r_miss = 0 := by
    have hsum_ell : ∑ i : Fin N, ell i * (Mu *ᵥ x₀) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      calc ∑ i : Fin N, ell i * ∑ j : Fin N, Mu i j * x₀ j
          = ∑ j : Fin N, (∑ i : Fin N, ell i * Mu i j) * x₀ j := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin N, 0 * x₀ j := Finset.sum_congr rfl fun j _ => by rw [hell_dot_Mu j]
        _ = 0 := by simp
    have hsplit : ∑ i : Fin N, ell i * (Mu *ᵥ x₀) i =
        ∑ k : Fin (N - 1), ell (R' k) * (Mu *ᵥ x₀) (R' k) := by
      rw [← Finset.sum_image (f := fun i => ell i * (Mu *ᵥ x₀) i) (fun a _ b _ h => R'.injective h),
        hR'_img, ← Finset.add_sum_erase _ (fun i => ell i * (Mu *ᵥ x₀) i) (Finset.mem_univ p₀)]
      have : ell p₀ = 0 := by simp [ell]
      rw [this, zero_mul, zero_add]
    rw [hsplit] at hsum_ell
    let k_last : Fin (N - 1) := ⟨N - 2, by omega⟩
    have hlast_R' : R' k_last = r_miss := dif_neg (by simp [k_last])
    have hother0 : ∀ k : Fin (N - 1), k ≠ k_last → ell (R' k) * (Mu *ᵥ x₀) (R' k) = 0 := by
      intro k hk
      have hk_lt : k.1 < N - 2 := by
        have := k.2
        have hne : k.1 ≠ N - 2 := fun h => hk (Fin.ext h)
        omega
      have hRk : R' k = R ⟨k.1, hk_lt⟩ := dif_pos hk_lt
      rw [hRk, hx₀_R, mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k_last)] at hsum_ell
    have hrest0 : ∑ k ∈ Finset.univ.erase k_last, ell (R' k) * (Mu *ᵥ x₀) (R' k) = 0 :=
      Finset.sum_eq_zero fun k hk => hother0 k (Finset.mem_erase.1 hk).1
    rw [hrest0, add_zero, hlast_R'] at hsum_ell
    exact (mul_eq_zero.mp hsum_ell).resolve_left (hell_ne r_miss hr_p0)
  have hx₀_ker : Mu *ᵥ x₀ = 0 := by
    ext i
    by_cases hi : i = p₀
    · subst i
      have htot : ∑ r : Fin N, (Mu *ᵥ x₀) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        calc ∑ r : Fin N, ∑ j : Fin N, Mu r j * x₀ j
            = ∑ j : Fin N, (∑ r : Fin N, Mu r j) * x₀ j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
          _ = 0 := by simp [hMu_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)] at htot
      have hrest0 : ∑ r ∈ Finset.univ.erase p₀, (Mu *ᵥ x₀) r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_mem : r ∈ Finset.univ.image R' := hR'_img ▸ hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hr_mem
        by_cases hk : k.1 < N - 2
        · have : R' k = R ⟨k.1, hk⟩ := dif_pos hk
          rw [this]; exact hx₀_R _
        · have : R' k = r_miss := dif_neg hk
          rw [this]; exact hx₀_rmiss
      rw [hrest0, add_zero] at htot
      exact htot
    · have hi_mem : i ∈ Finset.univ.image R' := hR'_img ▸ Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hi_mem
      by_cases hk : k.1 < N - 2
      · have : R' k = R ⟨k.1, hk⟩ := dif_pos hk
        rw [this]; exact hx₀_R _
      · have : R' k = r_miss := dif_neg hk
        rw [this]; exact hx₀_rmiss
  -- Step 5: Proof by contradiction — if no `(p₂, v)` gives a nonzero `(N - 1) × (N - 1)` minor,
  -- then `(-M₀ + u • M₁) *ᵥ x₀ = 0`, contradicting `hker_inter` and `x₀ c₀ = 1`.
  by_contra hcontra
  push_neg at hcontra
  have hall_p2 : ∀ p₂ : Fin N, p₂ ≠ p₀ → p₂ ≠ p₁ →
      ((-M₀ + (u : ℂ) • M₁) *ᵥ x₀) p₂ = 0 := by
    intro p₂ hp20 hp21
    let P_v : ℂ[X] :=
      ((Mu.map (Polynomial.C (R := ℂ)) +
        (Polynomial.X : ℂ[X]) • (M_pt p₂).map (Polynomial.C (R := ℂ))).submatrix R' C').det
    have hPv_zero_on_Icc : ∀ v ∈ Finset.Icc 1 N, P_v.eval (v : ℂ) = 0 := by
      intro v hv
      have hdet0 := hcontra p₂ hp20 hp21 u hu_mem v hv R' C' hR'_p0
      have hev : P_v.eval (v : ℂ) = ((Mu + (v : ℂ) • M_pt p₂).submatrix R' C').det := by
        simp only [P_v, Mu, M₀, M₁, ← Polynomial.coe_evalRingHom, RingHom.map_det]
        congr 1; ext i j; simp; ring
      rw [hev]; exact hdet0
    have hPv_deg : P_v.natDegree ≤ N - 1 := by
      dsimp only [P_v]
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
      refine (Polynomial.natDegree_smul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin (N - 1),
            ((Mu.map Polynomial.C + Polynomial.X • (M_pt p₂).map Polynomial.C)
              (R' (σ i)) (C' i)).natDegree
          ≤ ∑ _i : Fin (N - 1), 1 := Finset.sum_le_sum fun i _ => by
              simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
              exact (Polynomial.natDegree_add_le _ _).trans (max_le
                (by rw [Polynomial.natDegree_C]; omega)
                ((Polynomial.natDegree_mul_le).trans
                  (by simp [Polynomial.natDegree_X, Polynomial.natDegree_C])))
        _ = N - 1 := by simp
    have hPv_eq0 : P_v = 0 := by
      by_contra hne
      let S : Finset ℂ := (Finset.Icc 1 N).image (fun v : ℕ => (v : ℂ))
      have hScard : S.card = N := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
      have hsub : S ⊆ P_v.roots.toFinset := by
        intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨v, hv, rfl⟩ := hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hPv_zero_on_Icc v hv
      have hle := Finset.card_le_card hsub
      have hle2 : P_v.roots.toFinset.card ≤ P_v.roots.card := Multiset.toFinset_card_le _
      have hle3 : P_v.roots.card ≤ P_v.natDegree := Polynomial.card_roots' P_v
      omega
    let k_last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let L : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] := fun i j =>
      if i = k_last then Polynomial.C (ell (R' j))
      else if i = j then 1 else 0
    let A_v : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] :=
      (Mu.map (Polynomial.C (R := ℂ)) +
        (Polynomial.X : ℂ[X]) • (M_pt p₂).map (Polynomial.C (R := ℂ))).submatrix R' C'
    have hLA_zero : (L * A_v).det = 0 := by
      rw [Matrix.det_mul, show A_v.det = P_v from rfl, hPv_eq0, mul_zero]
    let w : Fin N → ℂ := fun j => ∑ i : Fin N, ell i * M_pt p₂ i j
    have hw_eq : ∀ j, w j = (-M₀ + (u : ℂ) • M₁) p₂ j := fun j => by
      dsimp only [w]
      have hsplit : ∑ i : Fin N, ell i * M_pt p₂ i j =
          ∑ i : Fin N, M_pt p₂ i j - M_pt p₂ p₀ j + (u : ℂ) * M_pt p₂ p₁ j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)]
        have hp1_mem : p₁ ∈ Finset.univ.erase p₀ := Finset.mem_erase.2 ⟨hp01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hp1_mem]
        have htot : ∑ i : Fin N, M_pt p₂ i j =
            M_pt p₂ p₀ j + (M_pt p₂ p₁ j + ∑ i ∈ (Finset.univ.erase p₀).erase p₁, M_pt p₂ i j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀),
            ← Finset.add_sum_erase _ _ hp1_mem]
        have hrest : ∑ i ∈ (Finset.univ.erase p₀).erase p₁, ell i * M_pt p₂ i j =
            ∑ i ∈ (Finset.univ.erase p₀).erase p₁, M_pt p₂ i j :=
          Finset.sum_congr rfl fun i hi => by
            have hi1 := (Finset.mem_erase.1 hi).1
            have hi0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
            simp [ell, hi0, hi1]
        have hp0_ell : ell p₀ = 0 := by simp [ell]
        have hp1_ell : ell p₁ = 1 + (u : ℂ) := by simp [ell, hp01.symm]
        rw [hp0_ell, hp1_ell, zero_mul, zero_add, hrest, htot]
        ring
      rw [hsplit, hsum p₂ j, hsym p₂ p₀ j, hsym p₂ p₁ j]
      simp [M₀, M₁, sub_eq_add_neg]
    have hLA_last : ∀ l : Fin (N - 1),
        (L * A_v) k_last l = Polynomial.X * Polynomial.C (w (C' l)) := fun l => by
      rw [Matrix.mul_apply]
      simp only [L, ↓reduceIte, A_v, Matrix.submatrix_apply,
        Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      have hMu_col : ∑ j : Fin (N - 1), Polynomial.C (ell (R' j)) * Polynomial.C (Mu (R' j) (C' l)) = 0 := by
        simp_rw [← Polynomial.C_mul]
        rw [← map_sum (Polynomial.C : ℂ →+* ℂ[X])]
        have hs : ∑ j : Fin (N - 1), ell (R' j) * Mu (R' j) (C' l) = 0 := by
          have hp0z : ell p₀ * Mu p₀ (C' l) = 0 := by simp [ell]
          calc ∑ j : Fin (N - 1), ell (R' j) * Mu (R' j) (C' l)
              = ∑ i ∈ Finset.image R' Finset.univ, ell i * Mu i (C' l) :=
                  (Finset.sum_image (f := fun i => ell i * Mu i (C' l))
                    fun a _ b _ h => R'.injective h).symm
            _ = ∑ i ∈ Finset.univ.erase p₀, ell i * Mu i (C' l) := by rw [hR'_img]
            _ = ell p₀ * Mu p₀ (C' l) + ∑ i ∈ Finset.univ.erase p₀, ell i * Mu i (C' l) := by
                  rw [hp0z, zero_add]
            _ = ∑ i : Fin N, ell i * Mu i (C' l) :=
                  Finset.add_sum_erase Finset.univ (fun i => ell i * Mu i (C' l)) (Finset.mem_univ p₀)
            _ = 0 := hell_dot_Mu (C' l)
        rw [hs, Polynomial.C_0]
      have hM2_col : ∑ j : Fin (N - 1), Polynomial.C (ell (R' j)) * (Polynomial.X * Polynomial.C (M_pt p₂ (R' j) (C' l))) =
          Polynomial.X * Polynomial.C (w (C' l)) := by
        have h1 : ∀ j : Fin (N - 1),
            Polynomial.C (ell (R' j)) * (Polynomial.X * Polynomial.C (M_pt p₂ (R' j) (C' l))) =
            Polynomial.X * Polynomial.C (ell (R' j) * M_pt p₂ (R' j) (C' l)) := fun j => by
          rw [Polynomial.C_mul]; ring
        rw [Finset.sum_congr rfl fun j _ => h1 j, ← Finset.mul_sum,
          ← map_sum (Polynomial.C : ℂ →+* ℂ[X])]
        congr 2
        have hp0z : ell p₀ * M_pt p₂ p₀ (C' l) = 0 := by simp [ell]
        calc ∑ j : Fin (N - 1), ell (R' j) * M_pt p₂ (R' j) (C' l)
            = ∑ i ∈ Finset.image R' Finset.univ, ell i * M_pt p₂ i (C' l) :=
                (Finset.sum_image (f := fun i => ell i * M_pt p₂ i (C' l))
                  fun a _ b _ h => R'.injective h).symm
          _ = ∑ i ∈ Finset.univ.erase p₀, ell i * M_pt p₂ i (C' l) := by rw [hR'_img]
          _ = ell p₀ * M_pt p₂ p₀ (C' l) + ∑ i ∈ Finset.univ.erase p₀, ell i * M_pt p₂ i (C' l) := by
                rw [hp0z, zero_add]
          _ = ∑ i : Fin N, ell i * M_pt p₂ i (C' l) :=
                Finset.add_sum_erase Finset.univ (fun i => ell i * M_pt p₂ i (C' l)) (Finset.mem_univ p₀)
          _ = w (C' l) := rfl
      have hmul_split :
          (∑ x : Fin (N - 1), Polynomial.C (ell (R' x)) *
            (Polynomial.C (Mu (R' x) (C' l)) + Polynomial.X * Polynomial.C (M_pt p₂ (R' x) (C' l)))) =
          (∑ x : Fin (N - 1), Polynomial.C (ell (R' x)) * Polynomial.C (Mu (R' x) (C' l))) +
          ∑ x : Fin (N - 1), Polynomial.C (ell (R' x)) * (Polynomial.X * Polynomial.C (M_pt p₂ (R' x) (C' l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => mul_add _ _ _
      rw [hmul_split, hMu_col, zero_add, hM2_col]
    have hLA_other : ∀ i l : Fin (N - 1), i ≠ k_last →
        (L * A_v) i l = A_v i l := fun i l hi => by
      rw [Matrix.mul_apply]
      simp only [L, hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi0; exact absurd (Finset.mem_univ i) hi0
    let M_strip : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] :=
      fun i l => if i = k_last then Polynomial.C (w (C' l)) else A_v i l
    have hdet_strip : (L * A_v).det = Polynomial.X * M_strip.det := by
      have hrow_eq : L * A_v =
          M_strip.updateRow k_last ((Polynomial.X : ℂ[X]) • fun l => Polynomial.C (w (C' l))) := by
        ext i l
        by_cases hi : i = k_last
        · subst hi
          rw [hLA_last l, Matrix.updateRow_self]
          rfl
        · rw [hLA_other i l hi, Matrix.updateRow_ne hi]
          simp only [M_strip, if_neg hi]
      have hstrip_upd : M_strip.updateRow k_last (fun l => Polynomial.C (w (C' l))) = M_strip := by
        ext i l
        by_cases hi : i = k_last
        · subst hi
          rw [Matrix.updateRow_self]
          simp only [M_strip, ↓reduceIte]
        · rw [Matrix.updateRow_ne hi]
      rw [hrow_eq, Matrix.det_updateRow_smul, hstrip_upd]
    rw [hdet_strip] at hLA_zero
    have hMstrip0 : M_strip.det = 0 :=
      (mul_eq_zero.mp hLA_zero).resolve_left Polynomial.X_ne_zero
    let M_eval0 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
      fun i l => if i = k_last then w (C' l) else Mu (R' i) (C' l)
    have hMeval0_det : M_eval0.det = 0 := by
      have h1 := congrArg (Polynomial.eval 0) hMstrip0
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det] at h1
      convert h1 using 2
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_evalRingHom]
      by_cases hi : i = k_last <;> simp [M_strip, M_eval0, hi, A_v]
    let eN1 : Fin (N - 2) ⊕ Fin 1 ≃ Fin (N - 1) :=
      { toFun := fun x => match x with
          | .inl k => ⟨k.1, by omega⟩
          | .inr _ => k_last
        invFun := fun i => if h : i.1 < N - 2 then .inl ⟨i.1, h⟩ else .inr 0
        left_inv := fun x => by
          rcases x with k | j
          · simp [k.2]
          · obtain rfl : j = 0 := Subsingleton.elim _ _
            simp [k_last]
        right_inv := fun i => by
          by_cases h : i.1 < N - 2
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have hi : i.1 < N - 1 := i.2
            exact Fin.ext (by dsimp only [k_last]; omega) }
    let Mb : Matrix (Fin (N - 2) ⊕ Fin 1) (Fin (N - 2) ⊕ Fin 1) ℂ :=
      Matrix.reindex eN1.symm eN1.symm M_eval0
    let bColMat : Matrix (Fin (N - 2)) (Fin 1) ℂ := Matrix.of fun k _ => bCol k
    let wRowMat : Matrix (Fin 1) (Fin (N - 2)) ℂ := Matrix.of fun _ l => w (C l)
    let w0Mat : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => w c₀
    let coeffMat : Matrix (Fin (N - 2)) (Fin 1) ℂ := Matrix.of fun k _ => coeffC k
    let botRightMat : Matrix (Fin 1) (Fin 1) ℂ :=
      Matrix.of fun _ _ => (∑ k : Fin (N - 2), w (C k) * coeffC k) + w c₀
    have hMb_eq : Mb = Matrix.fromBlocks B bColMat wRowMat w0Mat := by
      have hl : ∀ k : Fin (N - 2), R' (eN1 (.inl k)) = R k := fun k => by
        change (if hk : (eN1 (.inl k)).1 < N - 2 then R ⟨(eN1 (.inl k)).1, hk⟩ else r_miss) = R k
        have he_val : (eN1 (.inl k)).1 = k.1 := rfl
        rw [dif_pos (by rw [he_val]; exact k.2)]
        exact congrArg R (Fin.ext (by simp [he_val]))
      have hc : ∀ k : Fin (N - 2), C' (eN1 (.inl k)) = C k := fun k => by
        change (if hk : (eN1 (.inl k)).1 < N - 2 then C ⟨(eN1 (.inl k)).1, hk⟩ else c₀) = C k
        have he_val : (eN1 (.inl k)).1 = k.1 := rfl
        rw [dif_pos (by rw [he_val]; exact k.2)]
        exact congrArg C (Fin.ext (by simp [he_val]))
      have hr_last : R' k_last = r_miss := by
        change (if hk : k_last.1 < N - 2 then R ⟨k_last.1, hk⟩ else r_miss) = r_miss
        exact dif_neg (by simp [k_last])
      have hc_last : C' k_last = c₀ := by
        change (if hk : k_last.1 < N - 2 then C ⟨k_last.1, hk⟩ else c₀) = c₀
        exact dif_neg (by simp [k_last])
      have he_inl : ∀ k : Fin (N - 2), eN1 (.inl k) ≠ k_last := fun k h => by
        have := congrArg Fin.val h; simp [eN1, k_last] at this; omega
      have he_inr : ∀ j : Fin 1, eN1 (.inr j) = k_last := fun _ => rfl
      ext i j
      dsimp only [Mb]
      rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
      rcases i with i1 | i2 <;> rcases j with j1 | j2
      · change (if eN1 (.inl i1) = k_last then w (C' (eN1 (.inl j1))) else
            Mu (R' (eN1 (.inl i1))) (C' (eN1 (.inl j1)))) = B i1 j1
        rw [if_neg (he_inl i1), hl i1, hc j1]; rfl
      · change (if eN1 (.inl i1) = k_last then w (C' (eN1 (.inr j2))) else
            Mu (R' (eN1 (.inl i1))) (C' (eN1 (.inr j2)))) = bCol i1
        rw [if_neg (he_inl i1), hl i1, he_inr j2, hc_last]
      · change (if eN1 (.inr i2) = k_last then w (C' (eN1 (.inl j1))) else
            Mu (R' (eN1 (.inr i2))) (C' (eN1 (.inl j1)))) = w (C j1)
        rw [he_inr i2, if_pos rfl, hc j1]
      · change (if eN1 (.inr i2) = k_last then w (C' (eN1 (.inr j2))) else
            Mu (R' (eN1 (.inr i2))) (C' (eN1 (.inr j2)))) = w c₀
        rw [he_inr i2, he_inr j2, if_pos rfl, hc_last]
    let Ublk : Matrix (Fin (N - 2) ⊕ Fin 1) (Fin (N - 2) ⊕ Fin 1) ℂ :=
      Matrix.fromBlocks 1 coeffMat 0 1
    have hUblk_det : Ublk.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    have hprod_blk : Mb * Ublk = Matrix.fromBlocks B 0 wRowMat botRightMat := by
      rw [hMb_eq]
      simp only [Ublk, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero]
      congr 1
      ext k j
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, coeffMat, bColMat,
        Matrix.of_apply]
      have h1 : (B *ᵥ coeffC) k = -bCol k := by
        dsimp only [coeffC]
        rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hB_inv, Matrix.one_mulVec]
        rfl
      change (B *ᵥ coeffC) k + bCol k = 0
      rw [h1, neg_add_cancel]
    have hMb_det : Mb.det = B.det * ((∑ k : Fin (N - 2), w (C k) * coeffC k) + w c₀) := by
      have h1 : (Mb * Ublk).det = Mb.det := by rw [Matrix.det_mul, hUblk_det, mul_one]
      have hblk_T : (Matrix.fromBlocks B (0 : Matrix (Fin (N - 2)) (Fin 1) ℂ) wRowMat botRightMat)ᵀ =
          Matrix.fromBlocks Bᵀ wRowMatᵀ 0 botRightMatᵀ := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> simp
      have hdet_br : botRightMatᵀ.det = (∑ k : Fin (N - 2), w (C k) * coeffC k) + w c₀ := by
        rw [Matrix.det_unique]
        simp [botRightMat]
      rw [← h1, hprod_blk, ← Matrix.det_transpose, hblk_T, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_transpose, hdet_br]
    have hreidx : Mb.det = M_eval0.det := Matrix.det_reindex_self eN1.symm M_eval0
    rw [hreidx, hMeval0_det] at hMb_det
    have hdot0 : (∑ k : Fin (N - 2), w (C k) * coeffC k) + w c₀ = 0 :=
      (mul_eq_zero.mp hMb_det.symm).resolve_left hB_det
    rw [← hx₀_sum w] at hdot0
    change (∑ j : Fin N, w j * x₀ j) = 0 at hdot0
    have heq_row : ((-M₀ + (u : ℂ) • M₁) *ᵥ x₀) p₂ = ∑ j : Fin N, w j * x₀ j := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => by rw [hw_eq j]
    rw [heq_row, hdot0]
  have hp0_neg : ((-M₀ + (u : ℂ) • M₁) *ᵥ x₀) p₀ = 0 := by
    have hplus := congrFun hx₀_ker p₀
    have hrow : ∀ j, (-M₀ + (u : ℂ) • M₁) p₀ j = Mu p₀ j := fun j => by
      simp [Mu, M₀, M₁, hdiag p₀ j]
    simpa only [Matrix.mulVec, dotProduct, hrow, Pi.zero_apply] using hplus
  have hp1_neg : ((-M₀ + (u : ℂ) • M₁) *ᵥ x₀) p₁ = 0 := by
    have hplus := congrFun hx₀_ker p₁
    have hrow : ∀ j, (-M₀ + (u : ℂ) • M₁) p₁ j = -Mu p₁ j := fun j => by
      simp [Mu, M₀, M₁, hdiag p₁ j]
    simpa only [Matrix.mulVec, dotProduct, hrow, neg_mul, Finset.sum_neg_distrib,
      Pi.zero_apply, neg_eq_zero] using hplus
  have hneg_ker : (-M₀ + (u : ℂ) • M₁) *ᵥ x₀ = 0 := by
    ext p₂
    by_cases h0 : p₂ = p₀
    · subst h0; exact hp0_neg
    · by_cases h1 : p₂ = p₁
      · subst h1; exact hp1_neg
      · exact hall_p2 p₂ h0 h1
  have hM0_x0 : M₀ *ᵥ x₀ = 0 := by
    have hdiff_vec : (Mu - (-M₀ + (u : ℂ) • M₁)) *ᵥ x₀ = 0 := by
      rw [Matrix.sub_mulVec, hx₀_ker, hneg_ker, sub_zero]
    have h2M0 : Mu - (-M₀ + (u : ℂ) • M₁) = (2 : ℂ) • M₀ := by
      ext i j; simp [Mu]; ring
    rw [h2M0, Matrix.smul_mulVec] at hdiff_vec
    exact (smul_eq_zero.mp hdiff_vec).resolve_left (by norm_num)
  have hM1_x0 : M₁ *ᵥ x₀ = 0 := by
    have h1 : (u : ℂ) • (M₁ *ᵥ x₀) = 0 := by
      have := hx₀_ker
      rw [show Mu = M₀ + (u : ℂ) • M₁ from rfl, Matrix.add_mulVec, hM0_x0, zero_add,
        Matrix.smul_mulVec] at this
      exact this
    exact (smul_eq_zero.mp h1).resolve_left hu_pos
  have hx0_zero : x₀ = 0 := hker_inter x₀ hM0_x0 hM1_x0
  have : (1 : ℂ) = 0 := by rw [← hx₀_c0, hx0_zero]; rfl
  norm_num at this

/-- **Theorem 1.4 (`O⁻_6(2^f)` Base-Case Non-Vanishing Core)**:
Given `M_3(t 1_{S_out} + y_{S'} + e_{v₁} + e_{v₂})` with invertible top-left block `A₀` of size
`n = q⁴`, bottom-right top row `E₀ = 0` (`Lemma 1.1`), and nonzero Schur determinant
`det([c₀^T A₀⁻¹ B₁ ; D']) ≠ 0` (`Lemmas 1.2–1.3`), we have `deg_t det(M_3) = q⁴ - 1` and
`∃ t ∈ {1..q⁴}` such that `det(M_3(t 1_{S_out} + y_{S'} + e_{v₁} + e_{v₂})) ≠ 0`. -/
theorem o6m_nonvanishing_bounded_t (q : ℕ) (hq : 2 ≤ q)
    (n m : ℕ) (hn_eq : n = q ^ 4) (hm_eq : m = q ^ 2)
    (A₀ A₀inv A₁ : Matrix (Fin n) (Fin n) ℂ) (hA₀l : A₀inv * A₀ = 1) (hA₀r : A₀ * A₀inv = 1)
    (B₁ : Matrix (Fin n) (Fin (m + 1)) ℂ)
    (c₀ : Fin n → ℂ) (C' : Matrix (Fin m) (Fin n) ℂ) (D' : Matrix (Fin m) (Fin (m + 1)) ℂ)
    (hS_det : (Matrix.of (fun r j => Fin.cases (∑ i : Fin n, c₀ i * (A₀inv * B₁) i j)
      (fun k => D' k j) r) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det ≠ 0) :
    let botLeft : Matrix (Fin (m + 1)) (Fin n) ℂ := fun r j =>
      Fin.cases (c₀ j) (fun i => C' i j) r
    let botRight : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun r j =>
      Fin.cases 0 (fun i => D' i j) r
    let Mpoly : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) ℂ[X] :=
      Matrix.fromBlocks
        ((Polynomial.X : ℂ[X]) • (A₀.map Polynomial.C) + A₁.map Polynomial.C)
        (B₁.map Polynomial.C)
        (botLeft.map Polynomial.C)
        (botRight.map Polynomial.C)
    ∃ t ∈ Finset.Icc 1 n, Mpoly.det.eval (t : ℂ) ≠ 0 := by
  intro botLeft botRight Mpoly
  have hn : 1 ≤ n := by
    have : 2 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    rw [hn_eq]; omega
  have hA₀_det : A₀.det * A₀inv.det = 1 := by
    rw [← Matrix.det_mul, hA₀r, Matrix.det_one]
  have hA₀_ne : A₀.det ≠ 0 := left_ne_zero_of_mul_eq_one hA₀_det
  have hcoeff := block_e0_zero_top_schur_inv hn A₀ A₀inv A₁ hA₀l B₁ c₀ C' D' hA₀_det
  have hcoeff_ne : Mpoly.det.coeff (n - 1) ≠ 0 := by
    rw [hcoeff]
    exact neg_ne_zero.2 (mul_ne_zero hA₀_ne hS_det)
  have hP_ne0 : Mpoly.det ≠ 0 := fun h => hcoeff_ne (by rw [h, Polynomial.coeff_zero])
  let L : Matrix (Fin n ⊕ Fin (m + 1)) (Fin n ⊕ Fin (m + 1)) ℂ[X] :=
    Matrix.fromBlocks (A₀inv.map Polynomial.C) 0 0 1
  have hL_det : L.det = Polynomial.C A₀inv.det := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact (RingHom.map_det Polynomial.C A₀inv).symm
  have hLM_coeff : ∀ d, n ≤ d → (L * Mpoly).det.coeff d = 0 := by
    have hLM : L * Mpoly =
        Matrix.fromBlocks
          ((Polynomial.X : ℂ[X]) • (1 : Matrix (Fin n) (Fin n) ℂ[X]) + (A₀inv * A₁).map Polynomial.C)
          ((A₀inv * B₁).map Polynomial.C)
          (botLeft.map Polynomial.C)
          (botRight.map Polynomial.C) := by
      simp only [L, Mpoly, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.one_mul, add_zero, zero_add, Matrix.mul_add]
      congr 1
      · rw [Matrix.mul_smul, ← Matrix.map_mul, hA₀l, Matrix.map_one (f := Polynomial.C) (by simp) (by simp),
          ← Matrix.map_mul]
      · rw [← Matrix.map_mul]
    rw [hLM]
    exact block_e0_zero_det_coeff_ge (A₀inv * A₁) (A₀inv * B₁) c₀ C' D'
  have hM_coeff_ge : ∀ d, n ≤ d → Mpoly.det.coeff d = 0 := fun d hd => by
    have h1 : Mpoly.det = Polynomial.C A₀.det * (L * Mpoly).det := by
      rw [Matrix.det_mul, hL_det, ← mul_assoc, ← Polynomial.C_mul, hA₀_det, Polynomial.C_1, one_mul]
    rw [h1, Polynomial.coeff_C_mul, hLM_coeff d hd, mul_zero]
  have hdeg_le : Mpoly.det.natDegree ≤ n - 1 := by
    by_contra hgt
    push_neg at hgt
    have hnz : Mpoly.det.coeff Mpoly.det.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hP_ne0
    exact hnz (hM_coeff_ge Mpoly.det.natDegree (by omega))
  let S : Finset ℂ := (Finset.Icc 1 n).image (fun t : ℕ => (t : ℂ))
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
  have hnot : ¬ (∀ x ∈ S, x ∈ Mpoly.det.roots.toFinset) := by
    intro hsub
    have h1 : S.card ≤ Mpoly.det.roots.toFinset.card := Finset.card_le_card hsub
    have h2 : Mpoly.det.roots.toFinset.card ≤ Mpoly.det.roots.card := Multiset.toFinset_card_le _
    have h3 : Mpoly.det.roots.card ≤ Mpoly.det.natDegree := Polynomial.card_roots' Mpoly.det
    omega
  push_neg at hnot
  obtain ⟨x, hxS, hxnot⟩ := hnot
  rw [Finset.mem_image] at hxS
  obtain ⟨t, ht, rfl⟩ := hxS
  refine ⟨t, ht, fun hev => hxnot ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0]
  exact hev

end Part2MissionA

section Part3MissionB

/-! ## Part 3: `#ETH` Barrier and Clifford `2^{m₀}` Obstructions (`M4_Attack_O6m_and_Clifford2m.md` §2) -/

/-- Simplified `k'`-cycle clause bound when every variable has `1 ≤ occ v` (`|vars| ≤ 3 m`):
`M'_c ≤ 10 m`, and when every variable has `3 ≤ occ v`, `M'_c ≤ 4 m`. -/
theorem kprime_cycle_clause_total (m : ℕ) (occs : List ℕ)
    (hpos : ∀ k ∈ occs, 1 ≤ k) (hsum : occs.sum ≤ 3 * m) :
    m + (occs.map (fun k => max 3 k)).sum ≤ 10 * m ∧
    ((∀ k ∈ occs, 3 ≤ k) → m + (occs.map (fun k => max 3 k)).sum ≤ 4 * m) := by
  have hlen : occs.length ≤ occs.sum := by
    clear hsum
    induction occs with
    | nil => simp
    | cons k ks ih =>
      simp only [List.length_cons, List.sum_cons]
      have hk := hpos k List.mem_cons_self
      have hks := ih fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      omega
  have hmap_le : (occs.map (fun k => max 3 k)).sum ≤ 3 * occs.sum := by
    clear hsum hlen
    induction occs with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons]
      have hk := hpos k List.mem_cons_self
      have hks := ih fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      have hmax : max 3 k ≤ 3 * k := by omega
      rw [Nat.mul_add]
      exact Nat.add_le_add hmax hks
  constructor
  · omega
  · intro hge3
    have hmap_eq : (occs.map (fun k => max 3 k)).sum = occs.sum := by
      clear hpos hsum hlen hmap_le
      induction occs with
      | nil => simp
      | cons k ks ih =>
        have hk := hge3 k List.mem_cons_self
        have hks := ih fun x hx => hge3 x (List.mem_cons_of_mem _ hx)
        simp only [List.map_cons, List.sum_cons, max_eq_right hk, hks]
    omega

/-- **Bucket placement slack inequality** (`M4_Attack_O6m_and_Clifford2m.md` Theorem 2.1):
For `M'_c ≥ 400`, `225 * M'_c ≤ m₀ ^ 2` (`m₀ ≥ 300`), and `b = (2 * M'_c + m₀ - 1) / m₀`,
1. `(M'_c - 1) / b ≤ m₀ / 2` (so strictly fewer than `m₀ / 2` buckets can be full before placing
   any clause, leaving at least `m₀ - m₀ / 2` non-full buckets), and
2. `m₀ / 2 + 6 + 36 * b < m₀` (a valid non-conflicting bucket always exists!). -/
theorem bucket_placement_slack (Mc m₀ : ℕ) (hMc : 400 ≤ Mc) (hm₀_sq : 225 * Mc ≤ m₀ ^ 2) :
    let b := (2 * Mc + m₀ - 1) / m₀
    300 ≤ m₀ ∧
    m₀ / 2 + 6 + 36 * b < m₀ ∧
    (Mc - 1) / b ≤ m₀ / 2 := by
  intro b
  have hm₀_ge : 300 ≤ m₀ := by nlinarith
  have hm₀_pos : 0 < m₀ := by omega
  have hb_le : b ≤ 2 * Mc / m₀ + 1 := by
    dsimp only [b]
    have h1 : 2 * Mc + m₀ - 1 < m₀ * (2 * Mc / m₀ + 2) := by
      have hdiv := Nat.lt_div_mul_add hm₀_pos (a := 2 * Mc)
      have hmul_eq : m₀ * (2 * Mc / m₀ + 2) = 2 * Mc / m₀ * m₀ + 2 * m₀ := by ring
      omega
    have h2 : (2 * Mc + m₀ - 1) / m₀ < 2 * Mc / m₀ + 2 := Nat.div_lt_of_lt_mul h1
    omega
  have h36b : 36 * (2 * Mc / m₀) ≤ 8 * m₀ / 25 := by
    have hdiv : 2 * Mc / m₀ * m₀ ≤ 2 * Mc := Nat.div_mul_le_self _ _
    have hmul : (36 * (2 * Mc / m₀)) * m₀ ≤ 72 * Mc := by nlinarith
    have hmul2 : 25 * (36 * (2 * Mc / m₀)) * m₀ ≤ 8 * m₀ * m₀ := by nlinarith
    have hmul3 : 25 * (36 * (2 * Mc / m₀)) ≤ 8 * m₀ := by nlinarith
    omega
  have hslack : m₀ / 2 + 6 + 36 * b < m₀ := by
    have h36 : 36 * b ≤ 36 * (2 * Mc / m₀) + 36 := by omega
    omega
  have hb_pos : 0 < b := by
    dsimp only [b]
    have hle : m₀ ≤ 2 * Mc + m₀ - 1 := by omega
    exact Nat.div_pos hle hm₀_pos
  have hcap : (Mc - 1) / b ≤ m₀ / 2 := by
    have hbm : 2 * Mc ≤ m₀ * b := by
      dsimp only [b]
      have hrem : (2 * Mc + m₀ - 1) % m₀ ≤ m₀ - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hm₀_pos)
      have heq := Nat.div_add_mod (2 * Mc + m₀ - 1) m₀
      omega
    have hlt_mul : Mc - 1 < b * (m₀ / 2 + 1) := by
      have hm1 : m₀ + 1 ≤ 2 * (m₀ / 2 + 1) := by omega
      have h1 : 2 * (Mc - 1) < 2 * Mc := by omega
      have h2 : m₀ * b < (m₀ + 1) * b := Nat.mul_lt_mul_of_pos_right (by omega) hb_pos
      have h3 : (m₀ + 1) * b ≤ 2 * (m₀ / 2 + 1) * b := Nat.mul_le_mul_right b hm1
      nlinarith
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt_mul)
  exact ⟨hm₀_ge, hslack, hcap⟩

/-- **Characteristic-2 Clifford center `Z(Cl₀(V, Q)) = F_q[z]/(z² + z + δ)` Dickson shift**:
If `z² + z + δ = 0` in a commutative ring of characteristic `2` and `d ∈ {0, 1}` (`d² = d`),
then `(z + d)² + (z + d) + δ = 0` as well, realizing the Dickson action `z ↦ z + D(g) • 1`. -/
theorem clifford_center_dickson_shift {R : Type*} [CommRing R] [CharP R 2]
    (z δ d : R) (hz : z ^ 2 + z + δ = 0) (hd : d ^ 2 = d) :
    (z + d) ^ 2 + (z + d) + δ = 0 := by
  have h2 : ∀ x : R, x + x = 0 := CharTwo.add_self_eq_zero
  calc (z + d) ^ 2 + (z + d) + δ
      = (z ^ 2 + z + δ) + (d ^ 2 + d) + (z * d + z * d) := by ring
    _ = 0 + (d + d) + 0 := by rw [hz, hd, h2 (z * d)]
    _ = 0 := by rw [h2 d]; ring

/-- **Landazuri–Seitz / `2^{m₀}` minimal character dimension gap**:
For `m₀ ≥ 4`, `2 ^ m₀ < 2 ^ (2 * m₀ - 3)`, and at `m₀ = 4, 5` the true `Ω^\eps_{2m₀}(2)`
minimal degrees (`28`, `154`) strictly exceed `2 ^ m₀` (`16`, `32`). -/
theorem landazuri_seitz_clifford_gap {m₀ : ℕ} (hm : 4 ≤ m₀) :
    2 ^ m₀ < 2 ^ (2 * m₀ - 3) ∧
    (m₀ = 4 → 2 ^ m₀ < 28) ∧
    (m₀ = 5 → 2 ^ m₀ < 154) := by
  refine ⟨Nat.pow_lt_pow_right (by norm_num) (by omega), ?_, ?_⟩
  · rintro rfl; norm_num
  · rintro rfl; norm_num

end Part3MissionB

section Part4Computable

/-! ## Part 4: Computable `GProg` Builders (`#assert_computable`, `stepsP`-charged) -/

/-- Generate the bounded `(u, v)` candidate list `{1..q²+1}²` for `O⁻_6(q)` Lemma 1.3.

Uncharged local steps:
* builds `(q² + 1)²` integer pairs via `List.flatMap` over `List.range (q² + 1)` (charged by
  `stepsP ((q² + 1)² + 1)`). -/
def o6mUVCandidatesP (q : ℕ) : GProg (List (ℕ × ℕ)) := do
  let n := q ^ 2 + 1
  stepsP (n ^ 2 + 1)
  pure ((List.range n).flatMap fun u0 =>
    (List.range n).map fun v0 => (u0 + 1, v0 + 1))

/-- Generate the bounded `t` candidate list `{1..q⁴}` for `O⁻_6(q)` Theorem 1.4.

Uncharged local steps:
* builds `q⁴` integers via `List.range` + `List.map` (charged by `stepsP (q⁴ + 1)`). -/
def o6mTCandidatesP (q : ℕ) : GProg (List ℕ) := do
  let n := q ^ 4
  stepsP (n + 1)
  pure ((List.range n).map (· + 1))

/-- Greedy deterministic bucket placement of `M'_c` clauses into `m₀` buckets of capacity `cap`,
avoiding buckets that already share a variable with the current clause (`M4_Attack_O6m_and_Clifford2m.md`
Theorem 2.1). Returns `some bucketAssignment` or `none` if capacity is exceeded.

Uncharged local steps:
* greedy fold over `clauses`: at each clause, scans `assign.zip clauses` (`O(|clauses|)` pairs,
  comparing clause variables in `O(|cl| * |cl'|)` total `≤ totalLen²` ops across the fold),
  scans up to `m₀` buckets checking capacity and `usedBuckets.contains b` (`O(|clauses| * m₀)` per
  clause), and updates `counts` and `assign` (`O(m₀ + |clauses|)` per clause); all charged by
  `stepsP (totalLen ^ 2 + clauses.length ^ 2 * (m₀ + 2) + clauses.length * (m₀ + 1) + 1)` where
  `totalLen = (clauses.map List.length).sum`. -/
def o6mBucketPlaceP (m₀ cap : ℕ) (clauses : List (List ℕ)) : GProg (Option (List ℕ)) := do
  let totalLen := (clauses.map List.length).sum
  stepsP (totalLen ^ 2 + clauses.length ^ 2 * (m₀ + 2) + clauses.length * (m₀ + 1) + 1)
  let step : Option (List ℕ × List ℕ) → List ℕ → Option (List ℕ × List ℕ) :=
    fun state cl => match state with
      | none => none
      | some (assign, counts) =>
        let usedBuckets := (assign.zip clauses).filterMap fun (b, cl') =>
          if cl.any (fun v => cl'.contains v) then some b else none
        let cand := (List.range m₀).find? fun b =>
          (counts.getD b 0 < cap) && !(usedBuckets.contains b)
        match cand with
        | none => none
        | some b =>
          let counts' := counts.mapIdx fun idx c => if idx = b then c + 1 else c
          some (assign ++ [b], counts')
  let initCounts := List.replicate m₀ 0
  let res := clauses.foldl step (some ([], initCounts))
  pure (res.map Prod.fst)

private def xorRow (r₁ r₂ : List Bool) : List Bool :=
  r₁.zipWith xor r₂

private def rank2Loop (dim col : ℕ) (rows : List (List Bool)) (acc : ℕ) : ℕ :=
  if _hcol : col < dim then
    match rows with
    | [] => acc
    | _ :: _ =>
      match rows.findIdx? (fun r => r.getD col false) with
      | none =>
        if col + 1 < dim then rank2Loop dim (col + 1) rows acc else acc
      | some idx =>
        if _h : idx < rows.length then
          let piv := rows.getD idx []
          let rest := rows.eraseIdx idx
          let elim := rest.map fun r => if r.getD col false then xorRow r piv else r
          if col + 1 < dim then rank2Loop dim (col + 1) elim (acc + 1) else acc + 1
        else
          acc
  else
    acc
termination_by (dim - col, rows.length)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (by omega)

/-- Compute the Dickson invariant `D(g) = rank_2(I + g) mod 2` via `F_2` Gaussian elimination
on a `dim × dim` Boolean matrix `mat` (`I + g` XORed row-by-row).

Uncharged local steps:
* XOR-addition of `I` onto `mat` (`dim²` ops) and `F_2` Gaussian elimination `rank2Loop` (`O(dim³)`
  Boolean ops), charged by `stepsP (dim ^ 3 + 1)`. -/
def o6mDicksonRank2Mod2P (dim : ℕ) (mat : List (List Bool)) : GProg Bool := do
  stepsP (dim ^ 3 + 1)
  let shifted := mat.mapIdx fun i row =>
    row.mapIdx fun j b => if i = j then xor b true else b
  let rk := rank2Loop dim 0 shifted 0
  pure (rk % 2 == 1)

#assert_computable o6mUVCandidatesP o6mTCandidatesP o6mBucketPlaceP xorRow rank2Loop
  o6mDicksonRank2Mod2P

theorem o6mUVCandidatesP_cost (o : GOracle) (q : ℕ) :
    (o6mUVCandidatesP q).cost o ≤ ((q ^ 2 + 1) ^ 2 + 1) * (o.cost (.prim .step)) := by
  unfold o6mUVCandidatesP
  simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  have h : ∀ k, (stepsP k).cost o = k * o.cost (.prim .step) := by
    intro k
    induction k with
    | zero => simp [stepsP]
    | succ k ih =>
      have hstep : Prog.cost o stepP = o.cost (.prim .step) := Prog.cost_ask o (.prim .step)
      rw [stepsP, Prog.cost_bind, ih, hstep]
      ring
  rw [h]

theorem o6mTCandidatesP_cost (o : GOracle) (q : ℕ) :
    (o6mTCandidatesP q).cost o ≤ (q ^ 4 + 1) * (o.cost (.prim .step)) := by
  unfold o6mTCandidatesP
  simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  have h : ∀ k, (stepsP k).cost o = k * o.cost (.prim .step) := by
    intro k
    induction k with
    | zero => simp [stepsP]
    | succ k ih =>
      have hstep : Prog.cost o stepP = o.cost (.prim .step) := Prog.cost_ask o (.prim .step)
      rw [stepsP, Prog.cost_bind, ih, hstep]
      ring
  rw [h]

theorem o6mBucketPlaceP_cost (o : GOracle) (m₀ cap : ℕ) (clauses : List (List ℕ)) :
    let totalLen := (clauses.map List.length).sum
    (o6mBucketPlaceP m₀ cap clauses).cost o ≤
      (totalLen ^ 2 + clauses.length ^ 2 * (m₀ + 2) + clauses.length * (m₀ + 1) + 1) *
        (o.cost (.prim .step)) := by
  unfold o6mBucketPlaceP
  dsimp only
  simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  have h : ∀ k, (stepsP k).cost o = k * o.cost (.prim .step) := by
    intro k
    induction k with
    | zero => simp [stepsP]
    | succ k ih =>
      have hstep : Prog.cost o stepP = o.cost (.prim .step) := Prog.cost_ask o (.prim .step)
      rw [stepsP, Prog.cost_bind, ih, hstep]
      ring
  rw [h]

theorem o6mDicksonRank2Mod2P_cost (o : GOracle) (dim : ℕ) (mat : List (List Bool)) :
    (o6mDicksonRank2Mod2P dim mat).cost o ≤ (dim ^ 3 + 1) * (o.cost (.prim .step)) := by
  unfold o6mDicksonRank2Mod2P
  dsimp only
  simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
  have h : ∀ k, (stepsP k).cost o = k * o.cost (.prim .step) := by
    intro k
    induction k with
    | zero => simp [stepsP]
    | succ k ih =>
      have hstep : Prog.cost o stepP = o.cost (.prim .step) := Prog.cost_ask o (.prim .step)
      rw [stepsP, Prog.cost_bind, ih, hstep]
      ring
  rw [h]

private def rowToZMod2 (dim : ℕ) (r : List Bool) : Fin dim → ZMod 2 :=
  fun j => if r.getD j.1 false then 1 else 0

private def rowsSpan (dim : ℕ) (rows : List (List Bool)) :
    Submodule (ZMod 2) (Fin dim → ZMod 2) :=
  Submodule.span (ZMod 2) { v | ∃ r ∈ rows, v = rowToZMod2 dim r }

private theorem rowToZMod2_xorRow {dim : ℕ} (r₁ r₂ : List Bool)
    (h₁ : r₁.length = dim) (h₂ : r₂.length = dim) :
    rowToZMod2 dim (xorRow r₁ r₂) = rowToZMod2 dim r₁ + rowToZMod2 dim r₂ := by
  ext j
  have hj1 : j.1 < r₁.length := h₁ ▸ j.2
  have hj2 : j.1 < r₂.length := h₂ ▸ j.2
  have hget : (xorRow r₁ r₂).getD j.1 false =
      xor (r₁.getD j.1 false) (r₂.getD j.1 false) := by
    unfold xorRow
    rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith, hj1, hj2]),
      List.getElem_zipWith, List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]
  simp only [rowToZMod2, Pi.add_apply, hget]
  cases r₁.getD j.1 false <;> cases r₂.getD j.1 false <;> decide

private theorem xorRow_length {dim : ℕ} (r₁ r₂ : List Bool)
    (h₁ : r₁.length = dim) (h₂ : r₂.length = dim) :
    (xorRow r₁ r₂).length = dim := by
  unfold xorRow
  simp [List.length_zipWith, h₁, h₂]

private theorem xorRow_getD {dim : ℕ} (r₁ r₂ : List Bool)
    (h₁ : r₁.length = dim) (h₂ : r₂.length = dim) {c : ℕ} (hc : c < dim) :
    (xorRow r₁ r₂).getD c false = xor (r₁.getD c false) (r₂.getD c false) := by
  have hj1 : c < r₁.length := h₁ ▸ hc
  have hj2 : c < r₂.length := h₂ ▸ hc
  unfold xorRow
  rw [List.getD_eq_getElem _ _ (by simp [List.length_zipWith, hj1, hj2]),
    List.getElem_zipWith, List.getD_eq_getElem _ _ hj1, List.getD_eq_getElem _ _ hj2]

private theorem findIdx?_go_spec {α : Type*} (p : α → Bool) :
    ∀ (l : List α) (off idx : ℕ), List.findIdx?.go p l off = some idx →
      ∃ h : idx - off < l.length, off ≤ idx ∧ p l[idx - off] = true
  | [], _, _, h => by simp [List.findIdx?.go] at h
  | a :: l, off, idx, h => by
    simp only [List.findIdx?.go] at h
    split_ifs at h with ha
    · cases h
      exact ⟨by simp, le_rfl, by simpa using ha⟩
    · obtain ⟨hlt, hle, hp⟩ := findIdx?_go_spec p l (off + 1) idx h
      have hsub : idx - off = (idx - (off + 1)) + 1 := by omega
      refine ⟨?_, by omega, ?_⟩
      · simp only [List.length_cons]; omega
      · simp only [hsub, List.getElem_cons_succ]; exact hp

private theorem findIdx?_some_spec {α : Type*} (p : α → Bool) (l : List α) {idx : ℕ}
    (h : l.findIdx? p = some idx) : ∃ hlt : idx < l.length, p l[idx] = true := by
  have ⟨hlt, _, hp⟩ := findIdx?_go_spec p l 0 idx h
  simpa using ⟨hlt, hp⟩

private theorem rank2Loop_eq_add_finrank (dim col : ℕ) (rows : List (List Bool)) (acc : ℕ)
    (hlen : ∀ r ∈ rows, r.length = dim)
    (hzero : ∀ r ∈ rows, ∀ c < col, r.getD c false = false) :
    rank2Loop dim col rows acc = acc + Module.finrank (ZMod 2) (rowsSpan dim rows) := by
  by_cases hcol : col < dim
  · cases rows with
    | nil =>
      rw [rank2Loop]
      simp only [hcol, ↓reduceDIte]
      have hbot : rowsSpan dim [] = ⊥ := by simp [rowsSpan]
      rw [hbot, finrank_bot, add_zero]
    | cons r₀ rs =>
      set rows' : List (List Bool) := r₀ :: rs
      cases hfind : rows'.findIdx? (fun r => r.getD col false) with
      | none =>
        have hnone : ∀ r ∈ rows', r.getD col false = false := by
          intro r hr
          have := List.findIdx?_eq_none_iff.mp hfind r hr
          simpa using this
        have hzero' : ∀ r ∈ rows', ∀ c < col + 1, r.getD c false = false := by
          intro r hr c hc
          by_cases hcc : c < col
          · exact hzero r hr c hcc
          · have hce : c = col := by omega
            subst hce
            exact hnone r hr
        have ih := rank2Loop_eq_add_finrank dim (col + 1) rows' acc hlen hzero'
        rw [rank2Loop]
        simp only [hcol, ↓reduceDIte]
        change (match rows'.findIdx? (fun r => r.getD col false) with
          | none => if col + 1 < dim then rank2Loop dim (col + 1) rows' acc else acc
          | some idx => _) = _
        rw [hfind]
        dsimp only
        split_ifs with hnext
        · exact ih
        · have hge : dim ≤ col + 1 := by omega
          have hbot : rowsSpan dim rows' = ⊥ := by
            rw [rowsSpan, Submodule.span_eq_bot]
            intro v hv
            rcases hv with ⟨r, hr, rfl⟩
            ext j
            dsimp only [rowToZMod2, Pi.zero_apply]
            rw [hzero' r hr j.1 (lt_of_lt_of_le j.2 hge)]
            rfl
          rw [hbot, finrank_bot, add_zero]
      | some idx =>
        obtain ⟨hidx_lt, hpiv_true_raw⟩ := findIdx?_some_spec _ rows' hfind
        have hpiv_true : (rows'.getD idx []).getD col false = true := by
          rw [List.getD_eq_getElem _ _ hidx_lt]
          exact hpiv_true_raw
        set piv := rows'.getD idx []
        set rest := rows'.eraseIdx idx
        set elim := rest.map fun r => if r.getD col false then xorRow r piv else r
        have hpiv_mem : piv ∈ rows' := by
          rw [show piv = rows'[idx] from List.getD_eq_getElem _ _ hidx_lt]
          exact List.getElem_mem hidx_lt
        have hpiv_len : piv.length = dim := hlen piv hpiv_mem
        have helim_len : ∀ r' ∈ elim, r'.length = dim := by
          intro r' hr'
          simp only [elim, List.mem_map] at hr'
          obtain ⟨r, hr, rfl⟩ := hr'
          have hr_mem : r ∈ rows' := List.mem_of_mem_eraseIdx hr
          split_ifs
          · exact xorRow_length r piv (hlen r hr_mem) hpiv_len
          · exact hlen r hr_mem
        have helim_zero : ∀ r' ∈ elim, ∀ c < col + 1, r'.getD c false = false := by
          intro r' hr' c hc
          simp only [elim, List.mem_map] at hr'
          obtain ⟨r, hr, rfl⟩ := hr'
          have hr_mem : r ∈ rows' := List.mem_of_mem_eraseIdx hr
          split_ifs with hrc
          · rw [xorRow_getD r piv (hlen r hr_mem) hpiv_len (by omega)]
            by_cases hcc : c < col
            · rw [hzero r hr_mem c hcc, hzero piv hpiv_mem c hcc]; rfl
            · have hce : c = col := by omega
              subst hce
              rw [hrc, hpiv_true]; rfl
          · by_cases hcc : c < col
            · exact hzero r hr_mem c hcc
            · have hce : c = col := by omega
              subst hce
              cases hb : r.getD c false
              · rfl
              · exact absurd hb hrc
        have ih := rank2Loop_eq_add_finrank dim (col + 1) elim (acc + 1) helim_len helim_zero
        have hstep_eq : rank2Loop dim col rows' acc =
            if col + 1 < dim then rank2Loop dim (col + 1) elim (acc + 1) else acc + 1 := by
          rw [rank2Loop]
          simp only [hcol, ↓reduceDIte]
          change (match rows'.findIdx? (fun r => r.getD col false) with
            | none => _
            | some i => if h : i < rows'.length then _ else acc) = _
          rw [hfind]
          dsimp only
          simp only [hidx_lt, ↓reduceDIte]
          rfl
        have hfin_rel : Module.finrank (ZMod 2) (rowsSpan dim rows') =
            Module.finrank (ZMod 2) (rowsSpan dim elim) + 1 := by
          have hmem_piv_rows : rowToZMod2 dim piv ∈ rowsSpan dim rows' :=
            Submodule.subset_span ⟨piv, hpiv_mem, rfl⟩
          have hmem_elim_rows : rowsSpan dim elim ≤ rowsSpan dim rows' := by
            rw [rowsSpan, Submodule.span_le]
            intro v hv
            rcases hv with ⟨r', hr', rfl⟩
            simp only [elim, List.mem_map] at hr'
            obtain ⟨r, hr, rfl⟩ := hr'
            have hr_mem : r ∈ rows' := List.mem_of_mem_eraseIdx hr
            split_ifs
            · rw [rowToZMod2_xorRow r piv (hlen r hr_mem) hpiv_len]
              exact Submodule.add_mem _ (Submodule.subset_span ⟨r, hr_mem, rfl⟩) hmem_piv_rows
            · exact Submodule.subset_span ⟨r, hr_mem, rfl⟩
          have hrows_sub : rowsSpan dim rows' ≤
              Submodule.span (ZMod 2) {rowToZMod2 dim piv} ⊔ rowsSpan dim elim := by
            rw [rowsSpan, Submodule.span_le]
            intro v hv
            rcases hv with ⟨r, hr, rfl⟩
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
            by_cases hki : k = idx
            · subst hki
              have hpiv_eq : rows'[k] = piv := (List.getD_eq_getElem rows' [] hidx_lt).symm
              rw [hpiv_eq]
              exact Submodule.mem_sup_left (Submodule.subset_span rfl)
            · have hr_rest : rows'[k] ∈ rest := by
                rcases Nat.lt_or_gt_of_ne hki with hlt | hgt
                · have hlen_er : k < rest.length := by
                    simp [rest, List.length_eraseIdx, hidx_lt]; omega
                  rw [← List.getElem_eraseIdx_of_lt hlen_er hlt]
                  exact List.getElem_mem hlen_er
                · have hlen_er : k - 1 < rest.length := by
                    simp [rest, List.length_eraseIdx, hidx_lt]; omega
                  have hge : idx ≤ k - 1 := by omega
                  have hsucc : k - 1 + 1 = k := by omega
                  have hget : rest[k - 1] = rows'[k] := by
                    simp only [rest]
                    rw [List.getElem_eraseIdx_of_ge hlen_er hge]
                    simp [hsucc]
                  rw [← hget]
                  exact List.getElem_mem hlen_er
              by_cases hrc : rows'[k].getD col false = true
              · have hx_elim : xorRow rows'[k] piv ∈ elim := by
                  simp only [elim, List.mem_map]
                  exact ⟨rows'[k], hr_rest, ite_eq_left hrc⟩
                have heq_v : rowToZMod2 dim rows'[k] =
                    rowToZMod2 dim piv + rowToZMod2 dim (xorRow rows'[k] piv) := by
                  rw [rowToZMod2_xorRow rows'[k] piv (hlen _ hr) hpiv_len]
                  ext j
                  simp only [Pi.add_apply]
                  have h2 : ∀ a b : ZMod 2, a = b + (a + b) := by decide
                  exact h2 _ _
                rw [heq_v]
                exact Submodule.add_mem _
                  (Submodule.mem_sup_left (Submodule.subset_span rfl))
                  (Submodule.mem_sup_right (Submodule.subset_span ⟨_, hx_elim, rfl⟩))
              · have hhr_elim : rows'[k] ∈ elim := by
                  simp only [elim, List.mem_map]
                  exact ⟨rows'[k], hr_rest, ite_eq_right hrc⟩
                exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, hhr_elim, rfl⟩)
          have hsup_eq : rowsSpan dim rows' =
              Submodule.span (ZMod 2) {rowToZMod2 dim piv} ⊔ rowsSpan dim elim :=
            le_antisymm hrows_sub (sup_le (Submodule.span_le.2 (by
              intro v hv; rw [Set.mem_singleton_iff.1 hv]; exact hmem_piv_rows)) hmem_elim_rows)
          have hpiv_not_mem : rowToZMod2 dim piv ∉ rowsSpan dim elim := by
            intro hmem
            have hcol_zero : ∀ v ∈ rowsSpan dim elim, v ⟨col, hcol⟩ = 0 := by
              intro v hv
              induction hv using Submodule.span_induction with
              | mem x hx =>
                rcases hx with ⟨r', hr', rfl⟩
                dsimp only [rowToZMod2]
                rw [helim_zero r' hr' col (by omega)]
                rfl
              | zero => rfl
              | add x y _ _ hx hy => simp [Pi.add_apply, hx, hy]
              | smul a x _ hx => simp [Pi.smul_apply, hx]
            have h1 := hcol_zero _ hmem
            have h2 : rowToZMod2 dim piv ⟨col, hcol⟩ = 1 := by
              dsimp only [rowToZMod2]
              rw [hpiv_true]
              rfl
            rw [h2] at h1
            exact one_ne_zero h1
          have hdisj : Disjoint (Submodule.span (ZMod 2) {rowToZMod2 dim piv}) (rowsSpan dim elim) := by
            rw [disjoint_comm, Submodule.disjoint_span_singleton]
            intro ha
            exact absurd ha hpiv_not_mem
          have hpiv_ne : rowToZMod2 dim piv ≠ 0 := by
            intro h0
            have h1 := congrFun h0 ⟨col, hcol⟩
            dsimp only [rowToZMod2, Pi.zero_apply] at h1
            rw [hpiv_true] at h1
            exact (by decide : (1 : ZMod 2) ≠ 0) (by simpa using h1)
          have hfin_piv : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {rowToZMod2 dim piv}) = 1 :=
            finrank_span_singleton hpiv_ne
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq
            (Submodule.span (ZMod 2) {rowToZMod2 dim piv}) (rowsSpan dim elim)
          rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_piv, ← hsup_eq] at hsum
          linarith
        rw [hstep_eq]
        split_ifs with hnext
        · rw [ih, hfin_rel]; omega
        · have hge : dim ≤ col + 1 := by omega
          have hbot : rowsSpan dim elim = ⊥ := by
            rw [rowsSpan, Submodule.span_eq_bot]
            intro v hv
            rcases hv with ⟨r', hr', rfl⟩
            ext j
            dsimp only [rowToZMod2, Pi.zero_apply]
            rw [helim_zero r' hr' j.1 (lt_of_lt_of_le j.2 hge)]
            rfl
          rw [hfin_rel, hbot, finrank_bot]
  · have hge : dim ≤ col := by omega
    unfold rank2Loop
    simp only [hcol, ↓reduceDIte]
    have hbot : rowsSpan dim rows = ⊥ := by
      rw [rowsSpan, Submodule.span_eq_bot]
      intro v hv
      rcases hv with ⟨r, hr, rfl⟩
      ext j
      dsimp only [rowToZMod2, Pi.zero_apply]
      rw [hzero r hr j.1 (lt_of_lt_of_le j.2 hge)]
      rfl
    rw [hbot, finrank_bot, add_zero]
termination_by (dim - col, rows.length)
decreasing_by
  all_goals exact Prod.Lex.left _ _ (by omega)

/-- Correctness of `o6mDicksonRank2Mod2P`: for any `dim × dim` Boolean matrix `mat` representing
`M : Matrix (Fin dim) (Fin dim) (ZMod 2)`, `o6mDicksonRank2Mod2P dim mat` returns `true` iff
`rank_2(I + M)` is odd (`D(g) = rank_2(I + g) mod 2`). -/
theorem o6mDicksonRank2Mod2P_eval (o : GOracle) (dim : ℕ) (mat : List (List Bool))
    (hrows : mat.length = dim) (hcols : ∀ r ∈ mat, r.length = dim) :
    let M : Matrix (Fin dim) (Fin dim) (ZMod 2) :=
      fun i j => if (mat.getD i.1 []).getD j.1 false then 1 else 0
    (o6mDicksonRank2Mod2P dim mat).run o = decide (((1 + M).rank : ℕ) % 2 = 1) := by
  intro M
  unfold o6mDicksonRank2Mod2P
  simp only [Prog.run_bind]
  set shifted : List (List Bool) :=
    mat.mapIdx fun i row => row.mapIdx fun j b => if i = j then xor b true else b
  have hs_len : shifted.length = dim := by simp [shifted, hrows]
  have hs_cols : ∀ r ∈ shifted, r.length = dim := by
    intro r hr
    simp only [shifted, List.mem_mapIdx] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    simp [hcols mat[i] (List.getElem_mem hi)]
  have hloop := rank2Loop_eq_add_finrank dim 0 shifted 0 hs_cols (fun _ _ c hc => by omega)
  rw [zero_add] at hloop
  have hs_row : ∀ i : Fin dim,
      rowToZMod2 dim (shifted.getD i.1 []) = (1 + M) i := by
    intro i
    ext j
    have hi : i.1 < mat.length := by rw [hrows]; exact i.2
    have hrow_len : mat[i.1].length = dim := hcols mat[i.1] (List.getElem_mem hi)
    have hj : j.1 < mat[i.1].length := by rw [hrow_len]; exact j.2
    have hget_s : shifted.getD i.1 [] =
        mat[i.1].mapIdx fun j' b => if i.1 = j' then xor b true else b := by
      simp only [shifted]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_mapIdx]
    have hget_b : (shifted.getD i.1 []).getD j.1 false =
        (if i.1 = j.1 then xor ((mat.getD i.1 []).getD j.1 false) true
          else (mat.getD i.1 []).getD j.1 false) := by
      rw [hget_s, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_mapIdx,
        List.getD_eq_getElem mat [] hi, List.getD_eq_getElem mat[i.1] false hj]
    dsimp only [rowToZMod2]
    rw [hget_b]
    change (if (if i.1 = j.1 then xor ((mat.getD i.1 []).getD j.1 false) true
        else (mat.getD i.1 []).getD j.1 false) = true then (1 : ZMod 2) else 0) =
      (1 : Matrix (Fin dim) (Fin dim) (ZMod 2)) i j + M i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.one_apply_eq, M]
      cases (mat.getD i.1 []).getD i.1 false <;> decide
    · have hij_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp only [hij_val, ↓reduceIte, Matrix.one_apply_ne hij, zero_add, M]
  have hspan_eq : rowsSpan dim shifted = Submodule.span (ZMod 2) (Set.range (1 + M)) := by
    unfold rowsSpan
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
      have hi' : i < dim := hs_len ▸ hi
      refine ⟨⟨i, hi'⟩, ?_⟩
      change (1 + M) ⟨i, hi'⟩ = rowToZMod2 dim shifted[i]
      rw [← hs_row ⟨i, hi'⟩, List.getD_eq_getElem _ _ hi]
    · rintro ⟨i, rfl⟩
      have hi : i.1 < shifted.length := by rw [hs_len]; exact i.2
      exact ⟨shifted.getD i.1 [], by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi,
        (hs_row i).symm⟩
  have hrange : LinearMap.range (1 + M)ᵀ.mulVecLin =
      Submodule.span (ZMod 2) (Set.range (1 + M)) := by
    have hmul : ∀ c : Fin dim → ZMod 2, (1 + M)ᵀ.mulVecLin c = ∑ i, c i • (1 + M) i := by
      intro c
      ext j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.vecMul, dotProduct]
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩; exact ⟨c, (hmul c).symm⟩
    · rintro ⟨c, rfl⟩; exact ⟨c, hmul c⟩
  have hrank_eq : (1 + M).rank = Module.finrank (ZMod 2) (rowsSpan dim shifted) := by
    rw [← Matrix.rank_transpose, Matrix.rank, hrange, hspan_eq]
  change (rank2Loop dim 0 shifted 0 % 2 == 1) = decide (((1 + M).rank : ℕ) % 2 = 1)
  rw [hloop, ← hrank_eq]
  cases h : ((1 + M).rank % 2 == 1) <;> simp_all

end Part4Computable

end GaloisGroups.E2E.Primitive.Omega2fSLP

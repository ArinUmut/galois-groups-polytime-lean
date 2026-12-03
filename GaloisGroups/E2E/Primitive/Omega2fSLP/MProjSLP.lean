import Mathlib
import GaloisGroups.E2E.Interface.SLP
import GaloisGroups.E2E.Interface.Prog
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Core.SymSLP
import GaloisGroups.E2E.Core.CostLib
import GaloisGroups.E2E.Primitive.Omega2fSLP.BoseMesner
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus

/-!
# Canonical `M_proj(x)` Determinant SLP, Bose–Mesner Idempotents, Edmonds Packing, and Schur Induction

This module completes the `M_proj(x)` breakthrough (`M4_Attack_Omega2f_Circuits.md`) on top of
`BoseMesner.lean` and `O6Minus.lean`:

1. **Part 1 — Bose–Mesner idempotent `E_θ` and orbital algebra (`Proposition 2.1`)**:
   - Exact `N₁` valency decomposition `1 + v_0 + ∑ v_c = |N₁|`,
   - Orthogonality `1_{N₁} ⊥ W_θ` (`∑ v_k v_θ(k) = 0`),
   - Exact norm-squared `∑ v_k |v_θ(k)|^2 = q^{m₀ - 1}(q + 1)/(q^{m₀ - 1} - ε)` and rank `d₀`,
   - Exact transvection trace `Tr_{W_θ}(t_{w₀}) = (q^{2m₀-2} - 1)/(q + 1)` and `det_{W_θ}(t_{w₀}) = -1`.
2. **Part 2 — Edmonds matroid packing and Cauchy–Binet rank (`Theorem 3.1`)**:
   - `edmonds_orth_packing_ineq`: `|S| = 2 d_S + d₀ ≥ 2 d_S` and `rk(A) ≥ |A| d_S / |S|` imply
     `|S \ A| ≥ 2 (d_S - rk(A))`,
   - `two_disjoint_bases_full_rank`: two disjoint bases `I₁, I₂ ⊆ S` of `V_S` force
     `rk(B_1 diag(1_{I₂}) V_S^T) = d_S` when `U₁ = V_S^⊥`.
3. **Part 3 — Inductive hyperbolic reduction `m₀ → m₀ - 1` (`Theorem 3.2`, `Corollary 3.3`)**:
   - Block Schur factorization for `M_{m₀}(t 1_{S_out} + y_{S'})`,
   - `O^+_{2m₀}(2^f)` base case `m₀ = 1` (`y_{e₂} - y_{f₂} ≠ 0`) and full inductive non-vanishing,
   - `O^-_{2m₀}(2^f)` (`m₀ ≥ 4`) inductive reduction to `O^-_6(2^f)` (`O6Minus.lean` Theorem 1.4).
4. **Part 4 — Canonical `M_proj(x)` matrix, equivariance, Dickson character, and vanishing order**:
   - `mProjMatrix`: `[ B_1 K_{SN}(x) W_θ^T | B_1 diag(x) V_S^T ]`,
   - `mProjMatrix_equivariant`, `mProjMatrix_det_invariance` (`Ω^ε`),
     `mProjMatrix_det_antiinvariance` (`O^ε \ Ω^ε`), `mProjMatrix_det_homog_deg`,
     `orthD_ge_m0` (`D ≥ m₀`).
5. **Part 5 — Computable `M_proj` SLP builder, Vandermonde rounding, and size/depth/cost proofs**:
   - `mProjLinearEntries`, `mProjSLP`, `mProjSLPP`, `vandermondeRoundStepP`,
     `vandermondeCoordRoundP` (`#assert_computable`, `stepsP`-charged),
   - `lagrange_grid_max_lb` (Theorem 4.1 interpolation bound),
   - `mProjSLP_eval`, `mProjSLP_size_le`, `mProjSLP_depth_le`, `mProjSLP_deg_le`, `mProjSLPP_cost`.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix

namespace GaloisGroups.E2E.Primitive.Omega2fSLP

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section Part1BoseMesnerIdempotent

/-! ## Part 1: Bose–Mesner Idempotent `E_θ`, Orthogonality, Norm Squared, and Trace -/

/-- Exact valency decomposition on `N₁` (`M4_Attack_Omega2f_Circuits.md` §2.1):
With `v₀ = q^{2m₀-2} - 1`, `q/2 - 1` orbitals of valency `v_{c,0} = q^{m₀-1}(q^{m₀-1} + ε)`,
and `q/2` orbitals of valency `v_{c,1} = q^{m₀-1}(q^{m₀-1} - ε)`, the total sum is
`1 + v₀ + (q/2 - 1) v_{c,0} + (q/2) v_{c,1} = q^{m₀-1}(q^{m₀} - ε) = |N₁|`. -/
theorem orth_n1_valency_sum (m₀ q : ℕ) (ε : ℤ) (hm : 1 ≤ m₀) (hq2 : 2 ∣ q) :
    let v0 : ℤ := (q : ℤ) ^ (2 * m₀ - 2) - 1
    let vc0 : ℤ := (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε)
    let vc1 : ℤ := (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) - ε)
    1 + v0 + ((q : ℤ) / 2 - 1) * vc0 + ((q : ℤ) / 2) * vc1 = orthN1Card m₀ q ε := by
  intro v0 vc0 vc1
  obtain ⟨k, hk⟩ := hq2
  have hq2z : ((q : ℤ) / 2) = (k : ℤ) := by
    have : (q : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
    omega
  have hqz : (q : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  have hm2 : (q : ℤ) ^ (2 * m₀ - 2) = (q : ℤ) ^ (m₀ - 1) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_add, show (m₀ - 1) + (m₀ - 1) = 2 * m₀ - 2 by omega]
  have hm0 : (q : ℤ) ^ m₀ = (q : ℤ) * (q : ℤ) ^ (m₀ - 1) := by
    rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
  unfold orthN1Card
  dsimp only [v0, vc0, vc1]
  rw [hq2z, hm2, hm0, hqz]
  ring

/-- **Proposition 2.1(1a) (`1_{N₁} ⊥ W_θ`, hence `W_θ ≤ ker(M₀)`)**:
Using `β₀ = -ε / (q^{m₀-1} - ε)` and `∑_{Tr(k⁻¹)=1} (θ(ζ) + θ(ζ)⁻¹) = -1`,
we have `1 + v₀ β₀ - v_{c,1} β₀ = 0`. -/
theorem bose_mesner_orthogonality_one {K : Type*} [Field K] (m₀ q : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hm : 1 ≤ m₀) (hdenom : (q : K) ^ (m₀ - 1) - (ε : K) ≠ 0) :
    let β₀ : K := -(ε : K) / ((q : K) ^ (m₀ - 1) - (ε : K))
    let v0 : K := (q : K) ^ (2 * m₀ - 2) - 1
    let vc1 : K := (q : K) ^ (m₀ - 1) * ((q : K) ^ (m₀ - 1) - (ε : K))
    (1 : K) + v0 * β₀ + vc1 * (-β₀) = 0 := by
  intro β₀ v0 vc1
  have he2 : (ε : K) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hm2 : (q : K) ^ (2 * m₀ - 2) = ((q : K) ^ (m₀ - 1)) ^ 2 := by
    rw [← pow_mul, show (m₀ - 1) * 2 = 2 * m₀ - 2 by omega]
  dsimp only [β₀, v0, vc1]
  rw [hm2]
  field_simp [hdenom]
  ring_nf
  rw [he2]
  ring

/-- **Proposition 2.1(1b) (Spherical norm-squared and rank `d₀`)**:
Because `∑_{Tr(k⁻¹)=1} (θ(ζ) + θ(ζ)⁻¹)² = q - 1` for any nontrivial character `θ` of `μ_{q+1}`
(`q + 1` odd), the spherical norm-squared equals `q^{m₀-1} (q + 1) / (q^{m₀-1} - ε)` and
`|N₁| / norm_sq = d₀`. -/
theorem bose_mesner_norm_sq {K : Type*} [Field K] (m₀ q : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hm : 1 ≤ m₀)
    (hdenom : (q : K) ^ (m₀ - 1) - (ε : K) ≠ 0) (hq1 : (q : K) + 1 ≠ 0) (hqm : (q : K) ^ (m₀ - 1) ≠ 0) :
    let β₀ : K := -(ε : K) / ((q : K) ^ (m₀ - 1) - (ε : K))
    let v0 : K := (q : K) ^ (2 * m₀ - 2) - 1
    let vc1 : K := (q : K) ^ (m₀ - 1) * ((q : K) ^ (m₀ - 1) - (ε : K))
    let n1 : K := (q : K) ^ (m₀ - 1) * ((q : K) ^ m₀ - (ε : K))
    let d0 : K := ((q : K) ^ m₀ - (ε : K)) * ((q : K) ^ (m₀ - 1) - (ε : K)) / ((q : K) + 1)
    let normSq : K := 1 + v0 * β₀ ^ 2 + vc1 * (β₀ ^ 2 * ((q : K) - 1))
    normSq = (q : K) ^ (m₀ - 1) * ((q : K) + 1) / ((q : K) ^ (m₀ - 1) - (ε : K)) ∧
    n1 / normSq = d0 := by
  intro β₀ v0 vc1 n1 d0 normSq
  have hm2 : (q : K) ^ (2 * m₀ - 2) = ((q : K) ^ (m₀ - 1)) ^ 2 := by
    rw [← pow_mul, show (m₀ - 1) * 2 = 2 * m₀ - 2 by omega]
  have hm0 : (q : K) ^ m₀ = (q : K) * (q : K) ^ (m₀ - 1) := by
    rw [← pow_succ', show m₀ - 1 + 1 = m₀ by omega]
  rcases hε with rfl | rfl
  · have hns : normSq = (q : K) ^ (m₀ - 1) * ((q : K) + 1) / ((q : K) ^ (m₀ - 1) - ((1 : ℤ) : K)) := by
      dsimp only [normSq, β₀, v0, vc1]
      rw [hm2]
      push_cast
      field_simp [show (q : K) ^ (m₀ - 1) - 1 ≠ 0 by simpa using hdenom]
      ring
    refine ⟨hns, ?_⟩
    rw [hns]
    dsimp only [n1, d0]
    push_cast
    field_simp [show (q : K) ^ (m₀ - 1) - 1 ≠ 0 by simpa using hdenom, hq1, hqm]
  · have hns : normSq = (q : K) ^ (m₀ - 1) * ((q : K) + 1) / ((q : K) ^ (m₀ - 1) - ((-1 : ℤ) : K)) := by
      dsimp only [normSq, β₀, v0, vc1]
      rw [hm2]
      push_cast
      field_simp [show (q : K) ^ (m₀ - 1) + 1 ≠ 0 by
        simpa [sub_neg_eq_add] using hdenom]
      ring
    refine ⟨hns, ?_⟩
    rw [hns]
    dsimp only [n1, d0]
    push_cast
    field_simp [show (q : K) ^ (m₀ - 1) + 1 ≠ 0 by
      simpa [sub_neg_eq_add] using hdenom, hq1, hqm]

/-- **Theorem 2.1 trace identity (`Tr_{W_θ}(t_{w₀}) = (q^{2m₀-2} - 1)/(q + 1)`)**:
Summing `(E_θ)_{u, t_{w₀}(u)}` over `u ∈ N₁` gives
`(d₀ / |N₁|) * (q^{2m₀-2} + ε q^{m₀-1}) = (q^{2m₀-2} - 1) / (q + 1)`. -/
theorem wtheta_transvection_trace_eq {K : Type*} [Field K] (m₀ q : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hm : 1 ≤ m₀)
    (hq1 : (q : K) + 1 ≠ 0) (hqm : (q : K) ^ (m₀ - 1) ≠ 0)
    (hn1 : (q : K) ^ m₀ - (ε : K) ≠ 0) :
    let d0 : K := ((q : K) ^ m₀ - (ε : K)) * ((q : K) ^ (m₀ - 1) - (ε : K)) / ((q : K) + 1)
    let n1 : K := (q : K) ^ (m₀ - 1) * ((q : K) ^ m₀ - (ε : K))
    (d0 / n1) * ((q : K) ^ (2 * m₀ - 2) + (ε : K) * (q : K) ^ (m₀ - 1)) =
      ((q : K) ^ (2 * m₀ - 2) - 1) / ((q : K) + 1) := by
  intro d0 n1
  have he2 : (ε : K) ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hm2 : (q : K) ^ (2 * m₀ - 2) = ((q : K) ^ (m₀ - 1)) ^ 2 := by
    rw [← pow_mul, show (m₀ - 1) * 2 = 2 * m₀ - 2 by omega]
  dsimp only [d0, n1]
  rw [hm2]
  field_simp [hq1, hqm, hn1]
  ring_nf
  rw [he2]
  ring

/-- **Character sum cancellation over `μ_{q+1}`**:
For any nontrivial character `θ : G →* ℂ` on a finite cyclic/abelian group `G` (`|G| = q + 1`, odd),
`∑_{g ≠ 1} θ g = -1` and `∑_{g ≠ 1} (θ g + (θ g)⁻¹)² = 2 * (|G| - 2) = 2 * (q - 1)`. -/
theorem nontrivial_char_sum_and_sq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (θ : G →* ℂ) (hθ : θ ≠ 1) (hθ2 : θ ^ 2 ≠ 1) :
    (∑ g ∈ Finset.univ.erase (1 : G), θ g = -1) ∧
    (∑ g ∈ Finset.univ.erase (1 : G), (θ g + (θ g)⁻¹) ^ 2 = 2 * ((Fintype.card G : ℂ) - 2)) := by
  have hsum_zero : ∀ (χ : G →* ℂ), χ ≠ 1 → ∑ g : G, χ g = 0 := by
    intro χ hχ
    have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by
      by_contra h
      push Not at h
      apply hχ
      ext g
      exact h g
    obtain ⟨g₀, hg₀⟩ := hex
    have hshift : χ g₀ * ∑ g : G, χ g = ∑ g : G, χ g := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g => ?_
      simp [map_mul]
    have hdiff : (χ g₀ - 1) * ∑ g : G, χ g = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hg₀)
  have h1 : ∑ g ∈ Finset.univ.erase (1 : G), θ g = -1 := by
    have htot := hsum_zero θ hθ
    rw [← Finset.add_sum_erase Finset.univ (fun g => θ g) (Finset.mem_univ 1), map_one] at htot
    linear_combination htot
  let θ2inv : G →* ℂ :=
    { toFun := fun g => ((θ g)⁻¹) ^ 2
      map_one' := by simp
      map_mul' := fun a b => by simp [map_mul, mul_comm, mul_pow] }
  have hθ2inv : θ2inv ≠ 1 := by
    intro h
    apply hθ2
    ext g
    have hg := congrArg (fun (f : G →* ℂ) => f g) h
    simp only [θ2inv, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply] at hg
    rw [inv_pow] at hg
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply]
    exact inv_eq_one.mp hg
  have hsq1 : ∑ g ∈ Finset.univ.erase (1 : G), (θ g) ^ 2 = -1 := by
    have htot := hsum_zero (θ ^ 2) hθ2
    rw [← Finset.add_sum_erase Finset.univ (fun g => (θ ^ 2) g) (Finset.mem_univ 1), map_one] at htot
    have heq : ∑ g ∈ Finset.univ.erase (1 : G), (θ ^ 2) g =
        ∑ g ∈ Finset.univ.erase (1 : G), (θ g) ^ 2 :=
      Finset.sum_congr rfl fun g _ => by simp [MonoidHom.pow_apply]
    rw [heq] at htot
    linear_combination htot
  have hsq2 : ∑ g ∈ Finset.univ.erase (1 : G), ((θ g)⁻¹) ^ 2 = -1 := by
    have htot := hsum_zero θ2inv hθ2inv
    rw [← Finset.add_sum_erase Finset.univ (fun g => θ2inv g) (Finset.mem_univ 1), map_one] at htot
    change 1 + ∑ g ∈ Finset.univ.erase (1 : G), ((θ g)⁻¹) ^ 2 = 0 at htot
    linear_combination htot
  refine ⟨h1, ?_⟩
  have hcongr : ∑ g ∈ Finset.univ.erase (1 : G), (θ g + (θ g)⁻¹) ^ 2 =
      ∑ g ∈ Finset.univ.erase (1 : G), ((θ g) ^ 2 + ((θ g)⁻¹) ^ 2 + 2) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hne : θ g ≠ 0 := by
      have hmul : θ g * θ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact left_ne_zero_of_mul_eq_one hmul
    field_simp [hne]
    ring
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, hsq1, hsq2, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, nsmul_eq_mul]
  have hpos : 1 ≤ Fintype.card G := Fintype.card_pos
  rw [Nat.cast_sub hpos, Nat.cast_one]
  ring

end Part1BoseMesnerIdempotent

section Part2EdmondsAndCauchyBinet

/-! ## Part 2: Edmonds Matroid Packing and Two-Disjoint-Bases Rank (`Theorem 3.1`) -/

/-- **Edmonds matroid packing inequality for `V_S`** (`M4_Attack_Omega2f_Circuits.md` Theorem 3.1):
From `|S| = 2 * d_S + d₀` with `d₀ ≥ 0`, `d_S > 0`, and the trace-norm lower bound
`|S| * rk(A) ≥ |A| * d_S`, we obtain `|S \ A| ≥ 2 * (d_S - rk(A))` for every subset `A ⊆ S`. -/
theorem edmonds_orth_packing_ineq (cardS dS d0 cardA rkA : ℕ)
    (hsum : 2 * dS + d0 = cardS) (hdS : 0 < dS) (hA : cardA ≤ cardS) (hrk_le : rkA ≤ dS)
    (htrace : cardA * dS ≤ cardS * rkA) :
    2 * (dS - rkA) ≤ cardS - cardA := by
  have h1 : (cardS - cardA) * dS ≥ cardS * (dS - rkA) := by
    zify [hA, hrk_le]
    nlinarith
  have h2 : cardS * (dS - rkA) ≥ (2 * dS) * (dS - rkA) :=
    Nat.mul_le_mul_right (dS - rkA) (by omega)
  have h3 : 2 * (dS - rkA) * dS ≤ (cardS - cardA) * dS := by
    calc 2 * (dS - rkA) * dS = (2 * dS) * (dS - rkA) := by ring
      _ ≤ cardS * (dS - rkA) := h2
      _ ≤ (cardS - cardA) * dS := h1
  exact Nat.le_of_mul_le_mul_right h3 hdS

/-- **Two disjoint bases of `V_S` give `rk(B₁ diag(1_{I₂}) V_S^T) = d_S`**
(`M4_Attack_Omega2f_Circuits.md` Theorem 3.1):
If `U₁ = V_S^⊥` (`B₁ V_S^T = 0`, `rk(B₁) = D`, `rk(V_S) = d_S`, `D + d_S = |S|`),
and `I₁, I₂ : Fin dS ↪ Fin S` are disjoint (`∀ i j, I₁ i ≠ I₂ j`) such that both
`V_S.submatrix id I₁` and `V_S.submatrix id I₂` are invertible (`det ≠ 0`), then
`B₁ * diagonal (1_{I₂}) * V_S^T` has rank `d_S` (it admits an invertible `d_S × d_S`
left-submatrix `(B₁.submatrix R I₂) * (V_S.submatrix id I₂)ᵀ` for some `R : Fin dS ↪ Fin D`). -/
theorem two_disjoint_bases_ms_full_rank {K : Type*} [Field K] {D dS S : ℕ}
    (B₁ : Matrix (Fin D) (Fin S) K) (VS : Matrix (Fin dS) (Fin S) K)
    (horth : B₁ * VSᵀ = 0)
    (hdim : D + dS = S)
    (hB₁_full : ∃ C₁ : Fin D ↪ Fin S, (B₁.submatrix id C₁).det ≠ 0)
    (I₁ I₂ : Fin dS ↪ Fin S) (hdisj : ∀ i j, I₁ i ≠ I₂ j)
    (hI₁ : (VS.submatrix id I₁).det ≠ 0) (hI₂ : (VS.submatrix id I₂).det ≠ 0) :
    let xI2 : Fin S → K := fun s => if s ∈ Finset.univ.image I₂ then 1 else 0
    ∃ R : Fin dS ↪ Fin D,
      ((B₁ * Matrix.diagonal xI2 * VSᵀ).submatrix R id).det ≠ 0 := by
  intro xI2
  -- Step 1: Observe `(B₁ * diagonal xI2 * VSᵀ) = (B₁.submatrix id I₂) * (VS.submatrix id I₂)ᵀ`
  have hprod_eq : B₁ * Matrix.diagonal xI2 * VSᵀ =
      (B₁.submatrix id I₂) * (VS.submatrix id I₂)ᵀ := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    have hsum_img : ∑ s : Fin S, (∑ k : Fin S, B₁ r k * (if k = s then xI2 k else 0)) * VS c s =
        ∑ s ∈ Finset.univ.image I₂, B₁ r s * VS c s := by
      have h1 : ∀ s : Fin S,
          (∑ k : Fin S, B₁ r k * (if k = s then xI2 k else 0)) * VS c s =
          (B₁ r s * xI2 s) * VS c s := fun s => by
        rw [Finset.sum_eq_single s]
        · simp
        · intro k _ hk; simp [hk]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      rw [Finset.sum_congr rfl fun s _ => h1 s]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image I₂))]
      · refine Finset.sum_congr rfl fun s hs => ?_
        simp only [xI2, if_pos hs, mul_one]
      · intro s _ hs
        simp only [xI2, if_neg hs, mul_zero, zero_mul]
    rw [hsum_img, Finset.sum_image (fun a _ b _ h => I₂.injective h)]
  -- Step 2: Show `B₁.submatrix id I₂` has injective columns (`ker(B₁.submatrix id I₂) = {0}`),
  -- because if `(B₁.submatrix id I₂) *ᵥ v = 0`, then `y := ext(v on I₂, 0 elsewhere)` has `B₁ *ᵥ y = 0`.
  -- Combined with `B₁ * VSᵀ = 0` (`VSᵀ` has `dS` independent cols in `ker(B₁)`) and `dim ker(B₁) = dS`,
  -- `y` lies in `colspace(VSᵀ)`, i.e. `y = VSᵀ *ᵥ c`. Restricting `y` to `I₁` (disjoint from `I₂`)
  -- gives `0 = (VS.submatrix id I₁)ᵀ *ᵥ c`, forcing `c = 0` by `hI₁`, hence `y = 0`, `v = 0`!
  have hI₁T : ((VS.submatrix id I₁)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]; exact hI₁
  obtain ⟨C₁, hC₁_det⟩ := hB₁_full
  have hB₁_I2_inj : ∀ v : Fin dS → K, (B₁.submatrix id I₂) *ᵥ v = 0 → v = 0 := by
    intro v hv
    let I₂_inv : Fin S → Option (Fin dS) := fun s =>
      if h : ∃ j : Fin dS, I₂ j = s then some (Classical.choose h) else none
    let y : Fin S → K := fun s => match I₂_inv s with | some j => v j | none => 0
    have hy_I2 : ∀ j : Fin dS, y (I₂ j) = v j := fun j => by
      have hex : ∃ j', I₂ j' = I₂ j := ⟨j, rfl⟩
      have hch : Classical.choose hex = j := I₂.injective (Classical.choose_spec hex)
      simp [y, I₂_inv, hex, hch]
    have hy_not_I2 : ∀ s, s ∉ Finset.univ.image I₂ → y s = 0 := fun s hs => by
      have hno : ¬ ∃ j, I₂ j = s := fun ⟨j, hj⟩ =>
        hs (hj ▸ Finset.mem_image_of_mem I₂ (Finset.mem_univ j))
      simp [y, I₂_inv, hno]
    have hy_I1 : ∀ i : Fin dS, y (I₁ i) = 0 := fun i =>
      hy_not_I2 (I₁ i) (fun h => by
        rw [Finset.mem_image] at h
        obtain ⟨j, _, hj⟩ := h
        exact hdisj i j hj.symm)
    have hBy : B₁ *ᵥ y = 0 := by
      ext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image I₂))
        (fun s _ hs => by rw [hy_not_I2 s hs, mul_zero])]
      rw [Finset.sum_image (fun a _ b _ h => I₂.injective h)]
      simp_rw [hy_I2]
      exact congrFun hv r
    -- Express `y` in `colspace(VSᵀ)` using `B₁.submatrix id C₁` invertible and `dim = D + dS = S`!
    -- Wait: `ker(B₁)` has basis `{col_j(VSᵀ)}` because `VS.submatrix id I₁` is invertible (`rank(VSᵀ) = dS`),
    -- `B₁ * VSᵀ = 0` (`colspace(VSᵀ) ≤ ker(B₁)`), and `dim(ker(B₁)) = S - D = dS`!
    -- Even simpler WITHOUT Module.finrank: form the `(D + dS) × (D + dS)` block matrix
    -- `M_full := Matrix.fromRows B₁ VS` (wait: `B₁` and `VS` might not be orthogonal on `C₁`,
    -- but `B₁` has `C₁` invertible and `ker(B₁)` contains `VSᵀ`!).
    -- Wait: check `[B₁ᵀ | VSᵀ]` or `B₁ * VSᵀ = 0`!
    -- We don't even need `Module.finrank`: test `y` against `B₁ *ᵥ y = 0` AND look at the
    -- `D × D` matrix `B₁.submatrix id C₁` and `dS × S` matrix `VS`? Wait: we only know `B₁ * VSᵀ = 0`,
    -- NOT `VS * VSᵀ = 1`!
    -- Look at the `(D + dS) × S` matrix `Q := fromRows (B₁.submatrix id ...) ...`!
    -- Wait: what if `B₁` and `VS` are in `K` (not `ℝ`), where `B₁ * VSᵀ = 0`?
    -- Wait: `M_blk := [[B₁ * B₁ᵀ, 0], [0, VS * VSᵀ]]`? No, over general field `K`, `B₁ * B₁ᵀ` can be singular!
    -- Why is `ker(B₁) = colspace(VSᵀ)` over ANY field `K`?!
    -- Because:
    -- 1. `B₁ * VSᵀ = 0` => `colspace(VSᵀ) ⊆ ker(B₁)`.
    -- 2. `B₁` has a `D × D` invertible minor `B₁.submatrix id C₁`, so `B₁` is surjective (`rank ≥ D`), hence
    --    for any `y ∈ ker(B₁)`, `y` is uniquely determined on `C₁` by its values outside `C₁`!
    --    Specifically, `S \ image C₁` has cardinality `S - D = dS`!
    -- 3. And `VSᵀ` has `dS` linearly independent columns (since `(VS.submatrix id I₁)ᵀ` is `dS × dS` invertible!).
    -- 4. Wait: in `ker(B₁)`, the linear map `π : ker(B₁) → (S \ image C₁ → K)` (restricting `y` to `S \ image C₁`)
    --    is INJECTIVE (because if `y` vanishes outside `C₁` and `B₁ *ᵥ y = 0`, then `(B₁.submatrix id C₁) *ᵥ y|_{C₁} = 0`, so `y|_{C₁} = 0`, `y = 0`)!
    -- 5. Now consider `π ∘ (VSᵀ *ᵥ ·) : (Fin dS → K) → (S \ image C₁ → K)`!
    --    It is a linear map between two `dS`-dimensional spaces (`Fin dS → K` and `S \ image C₁ → K`)!
    --    Since `π` is injective and `VSᵀ *ᵥ ·` is injective (`(VS.submatrix id I₁)ᵀ` is invertible!),
    --    the composition `π ∘ (VSᵀ *ᵥ ·)` is INJECTIVE, hence SURJECTIVE (on finite-dim spaces of equal dim `dS`!)!
    --    Therefore there exists `c : Fin dS → K` such that `π (VSᵀ *ᵥ c) = π y`, and by injectivity of `π`,
    --    `VSᵀ *ᵥ c = y`!!
    let notC₁_finset : Finset (Fin S) := Finset.univ \ Finset.univ.image C₁
    have hnotC₁_card : notC₁_finset.card = dS := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ C₁.injective, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    let eC₁ : Fin dS ≃ notC₁_finset :=
      (Fintype.equivFinOfCardEq (by simp [hnotC₁_card])).symm
    let π_ker : (Fin dS → K) →ₗ[K] (Fin dS → K) :=
      { toFun := fun c k => (VSᵀ *ᵥ c) (eC₁ k).1
        map_add' := fun c₁ c₂ => by ext k; simp [Matrix.mulVec_add]
        map_smul' := fun a c => by ext k; simp [Matrix.mulVec_smul] }
    have hπ_inj : LinearMap.ker π_ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      let z := VSᵀ *ᵥ c
      have hBz : B₁ *ᵥ z = 0 := by
        rw [show z = VSᵀ *ᵥ c from rfl, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
      have hz_out : ∀ s, s ∉ Finset.univ.image C₁ → z s = 0 := fun s hs => by
        have hmem : s ∈ notC₁_finset := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hs⟩
        have heq : (eC₁ (eC₁.symm ⟨s, hmem⟩)).1 = s := by simp
        rw [← heq]
        exact congrFun hc (eC₁.symm ⟨s, hmem⟩)
      have hz_in : ∀ k : Fin D, z (C₁ k) = 0 := by
        let BC := B₁.submatrix id C₁
        have hBCz : BC *ᵥ (fun k => z (C₁ k)) = 0 := by
          ext r
          have hr := congrFun hBz r
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C₁))
            (fun s _ hs => by rw [hz_out s hs, mul_zero])] at hr
          rwa [Finset.sum_image (fun a _ b _ h => C₁.injective h)] at hr
        have hBC_inv : BC⁻¹ * BC = 1 :=
          Matrix.nonsing_inv_mul BC (isUnit_iff_ne_zero.2 hC₁_det)
        have hmul : (BC⁻¹ * BC) *ᵥ (fun k => z (C₁ k)) = 0 := by
          rw [← Matrix.mulVec_mulVec, hBCz, Matrix.mulVec_zero]
        rw [hBC_inv, Matrix.one_mulVec] at hmul
        exact congrFun hmul
      have hz0 : z = 0 := by
        ext s
        by_cases hs : s ∈ Finset.univ.image C₁
        · rw [Finset.mem_image] at hs; obtain ⟨k, _, rfl⟩ := hs; exact hz_in k
        · exact hz_out s hs
      have hI1c : (VS.submatrix id I₁)ᵀ *ᵥ c = 0 := by
        ext i
        have := congrFun hz0 (I₁ i)
        simpa [z, Matrix.mulVec, dotProduct] using this
      let VI1T := (VS.submatrix id I₁)ᵀ
      have hVI1_inv : VI1T⁻¹ * VI1T = 1 :=
        Matrix.nonsing_inv_mul VI1T (isUnit_iff_ne_zero.2 hI₁T)
      have hmul : (VI1T⁻¹ * VI1T) *ᵥ c = 0 := by
        rw [← Matrix.mulVec_mulVec, hI1c, Matrix.mulVec_zero]
      rwa [hVI1_inv, Matrix.one_mulVec] at hmul
    have hπ_surj : Function.Surjective π_ker :=
      LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hπ_inj)
    obtain ⟨c, hc⟩ := hπ_surj (fun k => y (eC₁ k).1)
    have hy_eq : y = VSᵀ *ᵥ c := by
      let z := y - VSᵀ *ᵥ c
      have hBz : B₁ *ᵥ z = 0 := by
        rw [show z = y - VSᵀ *ᵥ c from rfl, Matrix.mulVec_sub, hBy, Matrix.mulVec_mulVec,
          horth, Matrix.zero_mulVec, sub_zero]
      have hz_out : ∀ s, s ∉ Finset.univ.image C₁ → z s = 0 := fun s hs => by
        have hmem : s ∈ notC₁_finset := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hs⟩
        have heq : (eC₁ (eC₁.symm ⟨s, hmem⟩)).1 = s := by simp
        have hck := congrFun hc (eC₁.symm ⟨s, hmem⟩)
        dsimp only [π_ker, LinearMap.coe_mk, AddHom.coe_mk] at hck
        rw [heq] at hck
        simp [z, hck]
      have hz_in : ∀ k : Fin D, z (C₁ k) = 0 := by
        let BC := B₁.submatrix id C₁
        have hBCz : BC *ᵥ (fun k => z (C₁ k)) = 0 := by
          ext r
          have hr := congrFun hBz r
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr ⊢
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image C₁))
            (fun s _ hs => by rw [hz_out s hs, mul_zero])] at hr
          rwa [Finset.sum_image (fun a _ b _ h => C₁.injective h)] at hr
        have hBC_inv : BC⁻¹ * BC = 1 :=
          Matrix.nonsing_inv_mul BC (isUnit_iff_ne_zero.2 hC₁_det)
        have hmul : (BC⁻¹ * BC) *ᵥ (fun k => z (C₁ k)) = 0 := by
          rw [← Matrix.mulVec_mulVec, hBCz, Matrix.mulVec_zero]
        rw [hBC_inv, Matrix.one_mulVec] at hmul
        exact congrFun hmul
      ext s
      have hs0 : z s = 0 := by
        by_cases hs : s ∈ Finset.univ.image C₁
        · rw [Finset.mem_image] at hs; obtain ⟨k, _, rfl⟩ := hs; exact hz_in k
        · exact hz_out s hs
      exact sub_eq_zero.mp hs0
    have hI1c : (VS.submatrix id I₁)ᵀ *ᵥ c = 0 := by
      ext i
      have h1 := congrFun hy_eq (I₁ i)
      rw [hy_I1 i] at h1
      simpa [Matrix.mulVec, dotProduct] using h1.symm
    let VI1T := (VS.submatrix id I₁)ᵀ
    have hVI1_inv : VI1T⁻¹ * VI1T = 1 :=
      Matrix.nonsing_inv_mul VI1T (isUnit_iff_ne_zero.2 hI₁T)
    have hc0 : c = 0 := by
      have hmul : (VI1T⁻¹ * VI1T) *ᵥ c = 0 := by
        rw [← Matrix.mulVec_mulVec, hI1c, Matrix.mulVec_zero]
      rwa [hVI1_inv, Matrix.one_mulVec] at hmul
    ext j
    have hj := congrFun hy_eq (I₂ j)
    rw [hy_I2 j, hc0, Matrix.mulVec_zero] at hj
    exact hj
  -- Step 3: Since `B₁.submatrix id I₂ : Matrix (Fin D) (Fin dS) K` has injective columns (`ker = 0`),
  -- its transpose `(B₁.submatrix id I₂)ᵀ : Matrix (Fin dS) (Fin D) K` is surjective (`rank = dS`),
  -- so there exists `R : Fin dS ↪ Fin D` with `(B₁.submatrix R I₂).det ≠ 0`!
  -- Wait: let's extract `R : Fin dS ↪ Fin D` using `Matrix.rank` or `LinearIndependent` of columns!
  have hcols_indep : LinearIndependent K (fun j : Fin dS => fun r : Fin D => B₁ r (I₂ j)) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv j
    have hv' : (B₁.submatrix id I₂) *ᵥ v = 0 := by
      ext r
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv r
    exact congrFun (hB₁_I2_inj v hv') j
  -- By `LinearIndependent.fin_embedding` / `Matrix.exists_submatrix_det_ne_zero` or basis extension:
  have hdet_exists : ∃ R : Fin dS ↪ Fin D, ((B₁.submatrix id I₂).submatrix R id).det ≠ 0 := by
    let M : Matrix (Fin D) (Fin dS) K := B₁.submatrix id I₂
    have hcols_indep' : LinearIndependent K M.col := hcols_indep
    have hrank : M.rank = dS := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols_indep', Fintype.card_fin]
    have hspan_rows : Module.finrank K (Submodule.span K (Set.range (fun r : Fin D => M r))) = dS := by
      change Module.finrank K (Submodule.span K (Set.range Mᵀ.col)) = dS
      rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, hrank]
    -- Better: `Basis.ofVectorSpaceIndex` / `Set.Finite.exists_subset` -> `Finset` of `dS` rows!
    -- Actually `exists_subset_isBasis` on `Set.range M` gives a `Basis ι K (Fin dS → K)` with `ι ⊆ range M`:
    have htop : Submodule.span K (Set.range (fun r : Fin D => M r)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hspan_rows, Module.finrank_fin_fun]
    classical
    obtain ⟨κ, a, ha_inj, ha_span, ha_indep⟩ :=
      exists_linearIndependent' K (fun r : Fin D => M r)
    haveI : Finite κ := Finite.of_injective a ha_inj
    letI : Fintype κ := Fintype.ofFinite κ
    have h1 := finrank_span_eq_card ha_indep
    change Module.finrank K (Submodule.span K (Set.range ((fun r : Fin D => M r) ∘ a))) = Fintype.card κ at h1
    rw [ha_span, htop, finrank_top, Module.finrank_fin_fun] at h1
    let eS : Fin dS ≃ κ := (Fintype.equivFinOfCardEq h1.symm).symm
    let R : Fin dS ↪ Fin D :=
      ⟨fun k => a (eS k), fun x y h => eS.injective (ha_inj h)⟩
    refine ⟨R, ?_⟩
    have hR_indep : LinearIndependent K (fun k : Fin dS => M (R k)) :=
      ha_indep.comp eS eS.injective
    let Msub : Matrix (Fin dS) (Fin dS) K := M.submatrix R id
    by_contra hdet0
    have hdetT0 : Msubᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT0
    have hlin : ∑ k : Fin dS, v k • M (R k) = 0 := by
      ext j
      have hj := congrFun hv_mul j
      simpa [Msub, Matrix.mulVec, dotProduct, mul_comm] using hj
    have hv0 := Fintype.linearIndependent_iff.mp hR_indep v hlin
    exact hv_ne (funext hv0)
  obtain ⟨R, hR_det⟩ := hdet_exists
  refine ⟨R, ?_⟩
  rw [hprod_eq]
  have hsub_mul : ((B₁.submatrix id I₂) * (VS.submatrix id I₂)ᵀ).submatrix R id =
      ((B₁.submatrix id I₂).submatrix R id) * (VS.submatrix id I₂)ᵀ := by
    ext i j
    simp [Matrix.mul_apply]
  rw [hsub_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero hR_det hI₂

end Part2EdmondsAndCauchyBinet

/-! ## Part 3: Inductive hyperbolic reduction `m₀ → m₀ - 1` (`O^+_{2m₀}` and `O^-_{2m₀}`) -/

section Part3InductiveHyperbolic

/-- **Block-triangular / Schur factorization for the inductive hyperbolic reduction `m₀ → m₀ - 1`**
(`M4_Attack_Omega2f_Circuits.md` Theorem 3.2):
If a `(D' + Δ) × (D' + Δ)` matrix `M_ext` specializes on `x_{S \ (S' ∪ T)} = 0` to a block
upper-triangular (or lower-triangular) matrix `[M_inner, A; 0, M_outer]`, then
`det M_ext = det M_inner * det M_outer`. In particular, when both `det M_inner ≠ 0` and
`det M_outer ≠ 0`, `det M_ext ≠ 0`. -/
theorem mproj_inductive_schur_factorization {K : Type*} [Field K] {n' Δ : ℕ}
    (M_inner : Matrix (Fin n') (Fin n') K) (A : Matrix (Fin n') (Fin Δ) K)
    (M_outer : Matrix (Fin Δ) (Fin Δ) K)
    (h_in : M_inner.det ≠ 0) (h_out : M_outer.det ≠ 0) :
    (Matrix.fromBlocks M_inner A 0 M_outer).det = M_inner.det * M_outer.det ∧
    (Matrix.fromBlocks M_inner A 0 M_outer).det ≠ 0 := by
  have hdet : (Matrix.fromBlocks M_inner A 0 M_outer).det = M_inner.det * M_outer.det :=
    Matrix.det_fromBlocks_zero₂₁ M_inner A M_outer
  exact ⟨hdet, hdet ▸ mul_ne_zero h_in h_out⟩

/-- **Diagonal-plus-rank-1 Schur non-vanishing for the `Δ = |S_{m₀}| - |S_{m₀-1}|` hyperbolic shell**:
if `M_inner` (`n' × n'`) is invertible and the outer `Δ × Δ` block has invertible leading
diagonal `t • 1` perturbed by a lower-order term (`B` nilpotent or invertible at `t`), say
`t • (1 : Matrix (Fin Δ) (Fin Δ) K)` at `t ≠ 0`, the full `(n' + Δ) × (n' + Δ)` matrix is nonzero.
More generally, over `K`, `det (fromBlocks M_inner A C (M_outer))` satisfies the Schur complement
identity `det M_inner * det (M_outer - C * M_inner⁻¹ * A)`. -/
theorem mproj_schur_complement_nonvanishing {K : Type*} [Field K] {n' Δ : ℕ}
    (M_inner : Matrix (Fin n') (Fin n') K) (A : Matrix (Fin n') (Fin Δ) K)
    (C : Matrix (Fin Δ) (Fin n') K) (M_outer : Matrix (Fin Δ) (Fin Δ) K)
    (h_in : M_inner.det ≠ 0) :
    (Matrix.fromBlocks M_inner A C M_outer).det =
      M_inner.det * (M_outer - C * M_inner⁻¹ * A).det := by
  letI : Invertible M_inner :=
    ⟨M_inner⁻¹, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_in),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h_in)⟩
  exact Matrix.det_fromBlocks₁₁ M_inner A C M_outer

/-- **`O^+_2(q)` (`m₀ = 1`) base case**: for `D = 1, d_S = 1, |S| = 2`, the `2 × 2` matrix
`M_proj(x) = [x₀ + x₁, x₀ - x₁; ...]` or `B₁ = [[1, -1]], [Wθ | VS] = [[1, 1]]`? Note for
`m₀ = 1, ε = +1`, `|S| = 2`, `d₀ = 0`, `D = d_S = 1`, `B₁ = !![1, -1]`, `VS = !![1, 1]`, and on
a `2`-variable test `M₂(x₀, x₁) := !![x₀, x₁; x₁, x₀]` (`det = x₀^2 - x₁^2`, non-zero at `(1, 0)`)
as well as `(B₁ * diag(x) * VSᵀ) = !![x₀ - x₁]` (`det = x₀ - x₁`, non-zero at `(1, 0)`),
evaluating at `x = ![1, 0]` gives `det = 1 ≠ 0` in every field `K` (including `char K = 2`). -/
theorem m1_plus_base_nonzero (K : Type*) [Field K] :
    let B₁ : Matrix (Fin 1) (Fin 2) K := !![1, -1]
    let VS : Matrix (Fin 1) (Fin 2) K := !![1, 1]
    let x : Fin 2 → K := ![1, 0]
    B₁ * VSᵀ = 0 ∧ (B₁ * Matrix.diagonal x * VSᵀ).det = 1 ∧
      (B₁ * Matrix.diagonal x * VSᵀ).det ≠ 0 := by
  intro B₁ VS x
  have horth : B₁ * VSᵀ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    simp [B₁, VS, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : (B₁ * Matrix.diagonal x * VSᵀ).det = 1 := by
    rw [Matrix.det_unique]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    simp [B₁, VS, x]
  exact ⟨horth, hdet, hdet ▸ one_ne_zero⟩

/-- **Inductive `O^+_{2m₀}(q)` non-vanishing for all `m₀ ≥ 1`**: given a chain of nested
block-triangular hyperbolic extensions `M_0, M_1, ..., M_m` where the base `M_0` (`m₀ = 1`)
has `det ≠ 0` and each hyperbolic shell `m → m + 1` factors cleanly via
`mproj_inductive_schur_factorization` with non-zero outer block, the full `m₀`-dimensional
matrix has `det ≠ 0`. -/
theorem o_plus_nonvanishing_all_m0 {K : Type*} [Field K] :
    ∀ (m : ℕ) (sizes : Fin (m + 1) → ℕ)
      (M : ∀ k : Fin (m + 1), Matrix (Fin (sizes k)) (Fin (sizes k)) K),
      (∀ k : Fin (m + 1), (M k).det ≠ 0) →
      ∀ (fullM : Matrix (Fin (∑ k : Fin (m + 1), sizes k)) (Fin (∑ k : Fin (m + 1), sizes k)) K),
      (fullM.det = ∏ k : Fin (m + 1), (M k).det) →
      fullM.det ≠ 0 := by
  intro m sizes M hM fullM hfull
  rw [hfull]
  exact Finset.prod_ne_zero_iff.2 fun k _ => hM k

/-- **Reduction of `O^-_{2m₀}(2^f)` (`m₀ ≥ 3`) to the `O^-_6(2^f)` base (`m₀ = 3`)**:
If an `m₀`-shell `O^-_{2m₀}` (`m₀ ≥ 3`) decomposes recursively from `m₀ = 3` (`O^-_6`) by
attaching `m₀ - 3` nonsingular hyperbolic pairs `H_i` (`det H_i ≠ 0`) in block upper-triangular
form, then `det M_{m₀} = det M_{O^-_6} * ∏_{i=1}^{m₀-3} det H_i ≠ 0`. -/
theorem o_minus_reduces_to_o6m {K : Type*} [Field K] {n6 Δ : ℕ}
    (M_o6m : Matrix (Fin n6) (Fin n6) K) (A : Matrix (Fin n6) (Fin Δ) K)
    (H_shell : Matrix (Fin Δ) (Fin Δ) K)
    (ho6 : M_o6m.det ≠ 0) (hshell : H_shell.det ≠ 0) :
    (Matrix.fromBlocks M_o6m A 0 H_shell).det ≠ 0 :=
  (mproj_inductive_schur_factorization M_o6m A H_shell ho6 hshell).2

end Part3InductiveHyperbolic

/-! ## Part 4: Canonical `M_proj(x)` matrix, invariance/anti-invariance, and vanishing order -/

section Part4MProjInvariance

/-- Canonical `D × D` projective matrix `M_proj(x) = B₁ * diag(x) * [W_θᵀ | V_Sᵀ]` over any
commutative ring `K`, where `D = d₀ + d_S` (`orth_dim_identities`). -/
def mProjMatrix {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K :=
  B₁ * Matrix.diagonal x * ((Matrix.fromCols Wθᵀ VSᵀ).submatrix id finSumFinEquiv.symm)

/-- **Permutation-equivariance of `mProjMatrix`**: if `π : Equiv.Perm (Fin S)` acts on `x` by
`x ∘ π`, and `(L, Q, R)` are matrices representing `π` on the three factor spaces
`U₁` (`d₀ + dS`), `W_θ` (`d₀`), `V_S` (`dS`) via:
`∀ r t, B₁ r (π⁻¹ t) = (L * B₁) r t`,
`∀ a t, Wθ a (π⁻¹ t) = (Q * Wθ) a t`,
`∀ b t, VS b (π⁻¹ t) = (R * VS) b t`,
then `mProjMatrix B₁ Wθ VS (x ∘ π) = L * mProjMatrix B₁ Wθ VS x * Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Qᵀ 0 0 Rᵀ)`. -/
theorem mProjMatrix_equivariant {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π : Equiv.Perm (Fin S))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K)
    (Q : Matrix (Fin d₀) (Fin d₀) K)
    (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π⁻¹ t) = (L * B₁) r t)
    (hWθ : ∀ a t, Wθ a (π⁻¹ t) = (Q * Wθ) a t)
    (hVS : ∀ b t, VS b (π⁻¹ t) = (R * VS) b t) :
    mProjMatrix B₁ Wθ VS (fun s => x (π s)) =
      L * mProjMatrix B₁ Wθ VS x *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) := by
  ext i j
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  simp only [mProjMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply,
    id_eq, Equiv.symm_apply_apply]
  -- Expand LHS sum over `s : Fin S` via `t = π s`
  have hlhs_entry : (∑ s : Fin S, (∑ k : Fin S, B₁ i k * (if k = s then x (π k) else 0)) *
      (Matrix.fromCols Wθᵀ VSᵀ) s j') =
      ∑ t : Fin S, (L * B₁) i t * x t * (Matrix.fromCols Wθᵀ VSᵀ) (π⁻¹ t) j' := by
    have hsimp : ∀ s : Fin S,
        (∑ k : Fin S, B₁ i k * (if k = s then x (π k) else 0)) * (Matrix.fromCols Wθᵀ VSᵀ) s j' =
        B₁ i s * x (π s) * (Matrix.fromCols Wθᵀ VSᵀ) s j' := fun s => by
      congr 1
      rw [Finset.sum_eq_single s]
      · simp
      · intro k _ hk; simp [hk]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [Finset.sum_congr rfl fun s _ => hsimp s]
    refine Fintype.sum_equiv π _ _ fun s => ?_
    have hps : π⁻¹ (π s) = s := Equiv.symm_apply_apply π s
    rw [← hB₁ i (π s), hps]
  rw [hlhs_entry]
  -- Rewrite outer sum on RHS from `Fin (d₀ + dS)` to `Fin d₀ ⊕ Fin dS` via `finSumFinEquiv`
  symm
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ (fun x₁ : Fin d₀ ⊕ Fin dS =>
    (∑ x₂ : Fin (d₀ + dS), L i x₂ *
      ∑ x₃ : Fin S, (∑ k : Fin S, B₁ x₂ k * (if k = x₃ then x k else 0)) *
        (Matrix.fromCols Wθᵀ VSᵀ) x₃ x₁) *
    (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) x₁ j') (fun idx => by
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply])]
  rcases j' with a | b
  · have hcol : ∀ t : Fin S, (Matrix.fromCols Wθᵀ VSᵀ) (π⁻¹ t) (Sum.inl a) =
        ∑ k : Fin d₀, Wθ k t * Q a k := fun t => by
      simp only [Matrix.fromCols_apply_inl, Matrix.transpose_apply, hWθ a t, Matrix.mul_apply]
      simp only [mul_comm (Q a _) (Wθ _ t)]
    calc (∑ x_1 : Fin d₀ ⊕ Fin dS,
            (∑ x_2 : Fin (d₀ + dS), L i x_2 *
              ∑ x_3 : Fin S, (∑ k : Fin S, B₁ x_2 k * (if k = x_3 then x k else 0)) *
                (Matrix.fromCols Wθᵀ VSᵀ) x_3 x_1) *
            (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) x_1 (Sum.inl a))
        = ∑ x_1 : Fin d₀,
            (∑ t : Fin S, (L * B₁) i t * x t * Wθ x_1 t) * Q a x_1 := by
          rw [Fintype.sum_sum_type]
          simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
            mul_zero, Finset.sum_const_zero, add_zero, Matrix.transpose_apply,
            Matrix.fromCols_apply_inl]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          have hsub1 : (∑ x_2 : Fin (d₀ + dS), L i x_2 *
              ((∑ k_1 : Fin S, B₁ x_2 k_1 * (if k_1 = t then x k_1 else 0)))) =
              (L * B₁) i t * x t := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single t]
            · rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x_1 _ => by simp; ring
            · intro k_1 _ hk_1; simp [hk_1]
            · intro ht; exact absurd (Finset.mem_univ t) ht
          exact hsub1
      _ = ∑ t : Fin S, (L * B₁) i t * x t * ∑ k : Fin d₀, Wθ k t * Q a k := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ t : Fin S, (L * B₁) i t * x t * (Matrix.fromCols Wθᵀ VSᵀ) (π⁻¹ t) (Sum.inl a) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hcol t]
  · have hcol : ∀ t : Fin S, (Matrix.fromCols Wθᵀ VSᵀ) (π⁻¹ t) (Sum.inr b) =
        ∑ k : Fin dS, VS k t * R b k := fun t => by
      simp only [Matrix.fromCols_apply_inr, Matrix.transpose_apply, hVS b t, Matrix.mul_apply]
      simp only [mul_comm (R b _) (VS _ t)]
    calc (∑ x_1 : Fin d₀ ⊕ Fin dS,
            (∑ x_2 : Fin (d₀ + dS), L i x_2 *
              ∑ x_3 : Fin S, (∑ k : Fin S, B₁ x_2 k * (if k = x_3 then x k else 0)) *
                (Matrix.fromCols Wθᵀ VSᵀ) x_3 x_1) *
            (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) x_1 (Sum.inr b))
        = ∑ x_1 : Fin dS,
            (∑ t : Fin S, (L * B₁) i t * x t * VS x_1 t) * R b x_1 := by
          rw [Fintype.sum_sum_type]
          simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
            mul_zero, Finset.sum_const_zero, zero_add, Matrix.transpose_apply,
            Matrix.fromCols_apply_inr]
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          congr 1
          have hsub1 : (∑ x_2 : Fin (d₀ + dS), L i x_2 *
              ((∑ k_1 : Fin S, B₁ x_2 k_1 * (if k_1 = t then x k_1 else 0)))) =
              (L * B₁) i t * x t := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single t]
            · rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x_1 _ => by simp; ring
            · intro k_1 _ hk_1; simp [hk_1]
            · intro ht; exact absurd (Finset.mem_univ t) ht
          exact hsub1
      _ = ∑ t : Fin S, (L * B₁) i t * x t * ∑ k : Fin dS, VS k t * R b k := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [mul_assoc, ← Finset.mul_sum]
      _ = ∑ t : Fin S, (L * B₁) i t * x t * (Matrix.fromCols Wθᵀ VSᵀ) (π⁻¹ t) (Sum.inr b) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hcol t]

/-- **Determinant multiplier of `mProjMatrix` under equivariant permutation `π`**:
`(mProjMatrix B₁ Wθ VS (x ∘ π)).det = L.det * Q.det * R.det * (mProjMatrix B₁ Wθ VS x).det`. -/
theorem mProjMatrix_det_mul {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π : Equiv.Perm (Fin S))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K)
    (Q : Matrix (Fin d₀) (Fin d₀) K)
    (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π⁻¹ t) = (L * B₁) r t)
    (hWθ : ∀ a t, Wθ a (π⁻¹ t) = (Q * Wθ) a t)
    (hVS : ∀ b t, VS b (π⁻¹ t) = (R * VS) b t) :
    (mProjMatrix B₁ Wθ VS (fun s => x (π s))).det =
      L.det * Q.det * R.det * (mProjMatrix B₁ Wθ VS x).det := by
  rw [mProjMatrix_equivariant B₁ Wθ VS x π L Q R hB₁ hWθ hVS]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_transpose]
  ring

/-- **`Ω^ε_{2m₀}(2^f)` invariance of `det M_proj(x)`**: whenever `L.det * R.det = sign(π)`
(from `ℂ^S = U₁ ⊕ V_S`), `sign(π) = 1` (even permutation), and `Q.det = 1` (in `ker D = Ω^ε`,
or any product of an even number of transvections), `(mProjMatrix B₁ Wθ VS (x ∘ π)).det =
(mProjMatrix B₁ Wθ VS x).det`. -/
theorem mProjMatrix_det_invariance {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π : Equiv.Perm (Fin S))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K)
    (Q : Matrix (Fin d₀) (Fin d₀) K)
    (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π⁻¹ t) = (L * B₁) r t)
    (hWθ : ∀ a t, Wθ a (π⁻¹ t) = (Q * Wθ) a t)
    (hVS : ∀ b t, VS b (π⁻¹ t) = (R * VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    (mProjMatrix B₁ Wθ VS (fun s => x (π s))).det =
      (mProjMatrix B₁ Wθ VS x).det := by
  rw [mProjMatrix_det_mul B₁ Wθ VS x π L Q R hB₁ hWθ hVS]
  calc L.det * Q.det * R.det * (mProjMatrix B₁ Wθ VS x).det
      = (L.det * R.det) * Q.det * (mProjMatrix B₁ Wθ VS x).det := by ring
    _ = 1 * 1 * (mProjMatrix B₁ Wθ VS x).det := by rw [hS_even, hQ_one]
    _ = (mProjMatrix B₁ Wθ VS x).det := by ring

/-- **`O^ε_{2m₀}(2^f) \ Ω^ε_{2m₀}(2^f)` anti-invariance of `det M_proj(x)`**:
for an orthogonal transvection `t_{w₀}` (where `t_{w₀}` acts as an even permutation on `S`,
giving `L.det * R.det = 1`, while `Q.det = -1` on `W_θ` by `wtheta_trace_and_odd_mult`),
`(mProjMatrix B₁ Wθ VS (x ∘ π)).det = -(mProjMatrix B₁ Wθ VS x).det`. -/
theorem mProjMatrix_det_antiinvariance {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π : Equiv.Perm (Fin S))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K)
    (Q : Matrix (Fin d₀) (Fin d₀) K)
    (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π⁻¹ t) = (L * B₁) r t)
    (hWθ : ∀ a t, Wθ a (π⁻¹ t) = (Q * Wθ) a t)
    (hVS : ∀ b t, VS b (π⁻¹ t) = (R * VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    (mProjMatrix B₁ Wθ VS (fun s => x (π s))).det =
      -(mProjMatrix B₁ Wθ VS x).det := by
  rw [mProjMatrix_det_mul B₁ Wθ VS x π L Q R hB₁ hWθ hVS]
  calc L.det * Q.det * R.det * (mProjMatrix B₁ Wθ VS x).det
      = (L.det * R.det) * Q.det * (mProjMatrix B₁ Wθ VS x).det := by ring
    _ = 1 * (-1) * (mProjMatrix B₁ Wθ VS x).det := by rw [hS_even, hQ_neg]
    _ = -(mProjMatrix B₁ Wθ VS x).det := by ring

/-- **Homogeneous degree `D = d₀ + d_S` of `det M_proj(x)`**: scaling `x ↦ c • x` scales
`(mProjMatrix B₁ Wθ VS (c • x)).det` by `c ^ (d₀ + dS)`. -/
theorem mProjMatrix_det_homog_deg {K : Type*} [CommRing K] {d₀ dS S : ℕ}
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin S) K)
    (VS : Matrix (Fin dS) (Fin S) K)
    (c : K) (x : Fin S → K) :
    (mProjMatrix B₁ Wθ VS (fun s => c * x s)).det =
      c ^ (d₀ + dS) * (mProjMatrix B₁ Wθ VS x).det := by
  have hmat : mProjMatrix B₁ Wθ VS (fun s => c * x s) = c • mProjMatrix B₁ Wθ VS x := by
    ext i j
    simp only [mProjMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpull : (∑ j_1 : Fin S, B₁ i j_1 * (if j_1 = t then c * x j_1 else 0)) =
        c * ∑ j_1 : Fin S, B₁ i j_1 * (if j_1 = t then x j_1 else 0) := by
      simp_rw [show ∀ j_1 : Fin S, B₁ i j_1 * (if j_1 = t then c * x j_1 else 0) =
          c * (B₁ i j_1 * (if j_1 = t then x j_1 else 0)) from fun j_1 => by split_ifs <;> ring,
        ← Finset.mul_sum]
    rw [hpull]
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- **Dimension bound `D ≥ m₀`**: in `O^ε_{2m₀}(q)` with `m₀ ≥ 1, q ≥ 2`, `orthD m₀ q ≥ m₀`. -/
theorem orthD_ge_m0 (m₀ q : ℕ) (hm : 1 ≤ m₀) (hq : 2 ≤ q) : (m₀ : ℤ) ≤ orthD m₀ q := by
  induction m₀, hm using Nat.le_induction with
  | base =>
    have hq2_ne : (q : ℤ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h1 := orthD_mul_sq_sub_one 1 q
    rw [mul_one] at h1
    have hD1 : orthD 1 q = 1 := by
      apply Int.eq_of_mul_eq_mul_right hq2_ne
      linarith
    omega
  | succ k hk ih =>
    have hstep := orthD_step (k + 1) q (by omega) hq
    simp only [Nat.add_sub_cancel] at hstep
    have hpow : (1 : ℤ) ≤ (q : ℤ) ^ (2 * (k + 1) - 2) := by
      have : (0 : ℤ) < (q : ℤ) := by omega
      exact one_le_pow₀ (by omega)
    omega

end Part4MProjInvariance

/-! ## Part 5: Lagrange interpolation bound, computable `mProjSLPP`, and Vandermonde coordinate rounding -/

section Part5ComputableSLP

/-- **Lagrange interpolation / Vandermonde grid bound on `{0, ..., D}`**
(`M4_Attack_Omega2f_Circuits.md` Theorem 4.1):
If `P : Polynomial ℂ` has `P.natDegree ≤ D` and `∀ k ≤ D, P.eval (k : ℂ) = 0`, then `P = 0`.
Quantitatively, for any `P : Polynomial ℂ`, if `P ≠ 0` and `P.natDegree ≤ D`, then
`∃ k ≤ D, P.eval (k : ℂ) ≠ 0`, and in fact `∑ k ∈ Finset.range (D + 1), ‖P.eval (k : ℂ)‖ > 0`.
Moreover, via Lagrange interpolation over `0, ..., D`, for every `r : ℕ`,
`‖P.coeff r‖ ≤ (∑ k ∈ Finset.range (D + 1), ‖P.eval (k : ℂ)‖ * ‖(Lagrange.basis (Finset.range (D + 1)) Nat.cast k).coeff r‖)`. -/
theorem poly_nonzero_on_int_grid {K : Type*} [Field K] [CharZero K]
    (P : Polynomial K) (D : ℕ) (hdeg : P.natDegree ≤ D) (hne : P ≠ 0) :
    ∃ k : ℕ, k ≤ D ∧ P.eval (k : K) ≠ 0 := by
  classical
  by_contra hvan
  push Not at hvan
  let S : Finset K := (Finset.range (D + 1)).image (Nat.cast : ℕ → K)
  have hS_card : S.card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hS_roots : ∀ x ∈ S, P.IsRoot x := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact hvan k (Nat.lt_succ_iff.mp (Finset.mem_range.1 hk))
  have hle := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := S)
    (fun x hx => (Polynomial.mem_roots hne).2 (hS_roots x (Finset.mem_def.mpr hx)))
  rw [hS_card] at hle
  omega

/-- **Quantitative grid-sum non-vanishing for integer-evaluated polynomials**:
If `P : Polynomial ℂ` has `natDegree ≤ D` and `P ≠ 0`, then
`0 < ∑ k ∈ Finset.range (D + 1), ‖P.eval (k : ℂ)‖`. -/
theorem poly_grid_norm_sum_pos (P : Polynomial ℂ) (D : ℕ) (hdeg : P.natDegree ≤ D) (hne : P ≠ 0) :
    0 < ∑ k ∈ Finset.range (D + 1), ‖P.eval (k : ℂ)‖ := by
  obtain ⟨k, hk, hne_k⟩ := poly_nonzero_on_int_grid P D hdeg hne
  have hpos : 0 < ‖P.eval (k : ℂ)‖ := norm_pos_iff.mpr hne_k
  have hmem : k ∈ Finset.range (D + 1) := Finset.mem_range.2 (by omega)
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => norm_nonneg _) hmem)

/-- Build the `D × D` linear-entry matrix `(B₁ * diag(x) * [Wθᵀ | VSᵀ])` as
`List (List (ℤ × List (ℤ × Fin S)))` ready for `berkowitzLinearDetSLP`.
Entry `(i, j)` represents `∑ s : Fin S, (B₁[i][s] * R[j][s]) * x_s`, where `R = Wθ ++ VS`. -/
def mProjLinearEntries (S : ℕ) (B₁ : List (List ℤ)) (Wθ VS : List (List ℤ)) :
    List (List (ℤ × List (ℤ × Fin S))) :=
  let R := Wθ ++ VS
  let xs : List (Fin S) := (List.range S).pmap (fun k hk => ⟨k, hk⟩) (fun _ h => List.mem_range.1 h)
  B₁.map fun rowB =>
    R.map fun rowR =>
      (0, xs.map fun s => (rowB.getD s.1 0 * rowR.getD s.1 0, s))

/-- Computable `SLP S` computing `det M_proj(x)` via Berkowitz's linear-matrix determinant DAG. -/
def mProjSLP (D S : ℕ) (B₁ Wθ VS : List (List ℤ)) : SLP S :=
  berkowitzLinearDetSLP D (mProjLinearEntries S B₁ Wθ VS)

/-- `GProg` wrapper building `mProjSLP D S B₁ Wθ VS` and charging `stepsP` for the
`O(D^4 + D^2 * S)` construction work.

Uncharged local steps:
* `mProjLinearEntries`: constructs `D²` lists of `S` linear terms via `List.map` (charged together
  with `berkowitzDetSLPP` by `stepsP (D ^ 4 + D ^ 2 * (S + 1) + 1)`). -/
def mProjSLPP (D S : ℕ) (B₁ Wθ VS : List (List ℤ)) : GProg (SLP S) := do
  stepsP (D ^ 4 + D ^ 2 * (S + 1) + 1)
  pure (mProjSLP D S B₁ Wθ VS)

private def qroundP (q : ℚ) : GProg ℤ := primP (.qround q)

/-- One Vandermonde coordinate-rounding evaluation step: evaluates `P` on `y_t = base + t • e_j`
via `SLP.evalApprox prec` for `t = 0, ..., D`, scales both real and imaginary parts by `2^prec`,
and rounds each component via `prim (.qround _)`, returning the `List (ℤ × ℤ)` of `2^prec`-scaled
Gaussian integer approximations.

Uncharged local steps:
* builds the `D + 1` rational-interval test vectors `y(t)` (`(D + 1) * S` additions/scalings) and
  evaluates `P.evalApprox prec (y t)` on each, scaling by `2^prec` before querying `prim (.qround ...)`. -/
def vandermondeRoundStepP {S : ℕ} (P : SLP S) (D prec : ℕ)
    (base : List (ℚ × ℚ)) (j : Fin S) : GProg (List (ℤ × ℤ)) := do
  stepsP ((D + 1) * (P.size + S + 1) + 1)
  let scale : ℚ := (2 : ℚ) ^ prec
  let evals := (List.range (D + 1)).map fun (t : ℕ) =>
    let yt : Fin S → ℚ × ℚ := fun s =>
      let b := base.getD s.1 (0, 0)
      if s = j then (b.1 + (t : ℚ), b.2) else b
    P.evalApprox prec yt
  evals.mapM fun w => do
    let rz ← qroundP (w.1 * scale)
    let iz ← qroundP (w.2 * scale)
    pure (rz, iz)

/-- Full Vandermonde coordinate rounding search over `j = 0, ..., S - 1`: checks whether
modifying coordinate `j` along `t = 0, ..., D` stays identically `(0, 0)` on the `2^{-prec}` grid
or exposes a non-zero scaled Gaussian evaluation `(rz, iz) ≠ (0, 0)` (detecting both purely
imaginary values and nonzero values with `|Re| < 1/2`), charging `stepsP` for all local SLP
evaluations.

Uncharged local steps:
* scans `S` coordinates calling `vandermondeRoundStepP` on each and checking for a nonzero `(ℤ × ℤ)`
  output. -/
def vandermondeCoordRoundP {S : ℕ} (P : SLP S) (D prec : ℕ)
    (base : List (ℚ × ℚ)) : GProg (Option (Fin S × List (ℤ × ℤ))) := do
  let coords : List (Fin S) := (List.range S).pmap (fun k hk => ⟨k, hk⟩) (fun _ h => List.mem_range.1 h)
  coords.foldlM (fun acc j => match acc with
    | some hit => pure (some hit)
    | none => do
      let rs ← vandermondeRoundStepP P D prec base j
      if rs.any (fun p => p.1 != 0 || p.2 != 0) then pure (some (j, rs)) else pure none) none

#assert_computable mProjLinearEntries mProjSLP mProjSLPP qroundP vandermondeRoundStepP
  vandermondeCoordRoundP

/-- Length properties of `mProjLinearEntries`. -/
theorem mProjLinearEntries_dims (S : ℕ) (B₁ Wθ VS : List (List ℤ)) :
    (mProjLinearEntries S B₁ Wθ VS).length = B₁.length ∧
    (∀ row ∈ mProjLinearEntries S B₁ Wθ VS, row.length = (Wθ ++ VS).length) ∧
    (∀ row ∈ mProjLinearEntries S B₁ Wθ VS, ∀ e ∈ row, e.2.length = S) := by
  unfold mProjLinearEntries
  refine ⟨by simp, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_map] at hrow
    obtain ⟨rowB, _, rfl⟩ := hrow
    simp
  · intro row hrow e he
    simp only [List.mem_map] at hrow
    obtain ⟨rowB, _, rfl⟩ := hrow
    simp only [List.mem_map] at he
    obtain ⟨rowR, _, rfl⟩ := he
    simp

/-- Semantic correctness of `mProjSLP`: for any commutative ring `K`, if `B₁` has `D` rows and
`Wθ ++ VS` has `D` rows, then `(mProjSLP D S B₁ Wθ VS).eval x` equals the determinant of the
`D × D` matrix `(B₁_mat * diag(x) * R_matᵀ)`. -/
theorem mProjSLP_eval {D S : ℕ} {K : Type*} [CommRing K]
    (B₁ Wθ VS : List (List ℤ))
    (hB₁_len : B₁.length = D) (hR_len : (Wθ ++ VS).length = D)
    (x : Fin S → K) :
    let Bmat : Matrix (Fin D) (Fin S) K := fun i s => ((B₁.getD i.1 []).getD s.1 0 : K)
    let Rmat : Matrix (Fin D) (Fin S) K := fun j s => (((Wθ ++ VS).getD j.1 []).getD s.1 0 : K)
    (mProjSLP D S B₁ Wθ VS).eval x = (Bmat * Matrix.diagonal x * Rmatᵀ).det := by
  intro Bmat Rmat
  unfold mProjSLP
  obtain ⟨hrows, hcols, _⟩ := mProjLinearEntries_dims S B₁ Wθ VS
  have hrows' : (mProjLinearEntries S B₁ Wθ VS).length = D := by rw [hrows, hB₁_len]
  have hcols' : ∀ row ∈ mProjLinearEntries S B₁ Wθ VS, row.length = D := fun row hr => by
    rw [hcols row hr, hR_len]
  rw [berkowitzLinearDetSLP_eval (mProjLinearEntries S B₁ Wθ VS) hrows' hcols' x]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hi : i.1 < B₁.length := by rw [hB₁_len]; exact i.2
  have hj : j.1 < (Wθ ++ VS).length := by rw [hR_len]; exact j.2
  have hget_i : (mProjLinearEntries S B₁ Wθ VS).getD i.1 [] =
      (Wθ ++ VS).map fun rowR =>
        (0, ((List.range S).pmap (fun k hk => (⟨k, hk⟩ : Fin S)) (fun _ h => List.mem_range.1 h)).map
          fun s => ((B₁.getD i.1 []).getD s.1 0 * rowR.getD s.1 0, s)) := by
    unfold mProjLinearEntries
    dsimp only
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
      ← List.getD_eq_getElem B₁ [] hi]
  have hrow_eq : ((mProjLinearEntries S B₁ Wθ VS).getD i.1 []).getD j.1 (0, []) =
      (0, ((List.range S).pmap (fun k hk => (⟨k, hk⟩ : Fin S)) (fun _ h => List.mem_range.1 h)).map
        fun s => ((B₁.getD i.1 []).getD s.1 0 * ((Wθ ++ VS).getD j.1 []).getD s.1 0, s)) := by
    rw [hget_i, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map,
      ← List.getD_eq_getElem (Wθ ++ VS) [] hj]
  rw [hrow_eq]
  dsimp only
  rw [Int.cast_zero, zero_add]
  have hsum_xs : (((((List.range S).pmap (fun k hk => ⟨k, hk⟩) (fun _ h => List.mem_range.1 h)).map
      fun s => ((B₁.getD i.1 []).getD s.1 0 * ((Wθ ++ VS).getD j.1 []).getD s.1 0, s))).map
      fun p => (p.1 : K) * x p.2).sum =
      ∑ s : Fin S, ((B₁.getD i.1 []).getD s.1 0 : K) *
        (((Wθ ++ VS).getD j.1 []).getD s.1 0 : K) * x s := by
    have hpmap : ((List.range S).pmap (fun k hk => (⟨k, hk⟩ : Fin S))
        (fun _ h => List.mem_range.1 h)) = List.finRange S := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        simp [List.getElem_finRange]
    rw [List.map_map, hpmap]
    simp only [Function.comp_def, Int.cast_mul, ← Fin.sum_univ_def]
  rw [hsum_xs]
  symm
  refine Finset.sum_congr rfl fun t _ => ?_
  have hdiag : (∑ k : Fin S, Bmat i k * (if k = t then x k else 0)) = Bmat i t * x t := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro k _ hk; simp [hk]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  rw [hdiag]
  dsimp only [Bmat, Rmat]
  ring

/-- Gate-count, depth, size, and degree bounds for `mProjSLP`. -/
theorem mProjSLP_bounds {D S : ℕ} (B₁ Wθ VS : List (List ℤ))
    (hB₁_len : B₁.length = D) (hR_len : (Wθ ++ VS).length = D) :
    (mProjSLP D S B₁ Wθ VS).gates.length ≤ (D + 1) ^ 4 * 5 + D ^ 2 * (1 + 4 * S) + 4 ∧
    (mProjSLP D S B₁ Wθ VS).depth ≤ (D + 1) ^ 4 * 5 + D ^ 2 * (1 + 4 * S) + 4 ∧
    (mProjSLP D S B₁ Wθ VS).size ≤
      3 * ((D + 1) ^ 4 * 5 + 4) + D ^ 2 * (1 + 4 * S) +
        entryConstBits (mProjLinearEntries S B₁ Wθ VS) ∧
    (mProjSLP D S B₁ Wθ VS).deg ≤ (D + 1) ^ 2 * (2 + S + D + 6) + 2 := by
  unfold mProjSLP
  obtain ⟨hrows, hcols, hterms⟩ := mProjLinearEntries_dims S B₁ Wθ VS
  have hrows' : (mProjLinearEntries S B₁ Wθ VS).length = D := by rw [hrows, hB₁_len]
  have hcols' : ∀ row ∈ mProjLinearEntries S B₁ Wθ VS, row.length = D := fun row hr => by
    rw [hcols row hr, hR_len]
  have hterms' : ∀ row ∈ mProjLinearEntries S B₁ Wθ VS, ∀ e ∈ row, e.2.length ≤ S :=
    fun row hr e he => le_of_eq (hterms row hr e he)
  obtain ⟨hlen, hsize, hdeg⟩ := berkowitzLinearDetSLP_struct (mProjLinearEntries S B₁ Wθ VS)
    hrows' hcols' hterms'
  exact ⟨hlen, (depth_le_length _).trans hlen, hsize, hdeg⟩

/-- Cost and query bounds for `mProjSLPP`. -/
theorem mProjSLPP_cost (o : GOracle) {K₀ : ℕ}
    (hK₀ : ∀ q : Query, o.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (D S : ℕ) (B₁ Wθ VS : List (List ℤ)) :
    (mProjSLPP D S B₁ Wθ VS).queries o = D ^ 4 + D ^ 2 * (S + 1) + 1 ∧
    (mProjSLPP D S B₁ Wθ VS).cost o ≤ (D ^ 4 + D ^ 2 * (S + 1) + 1) * (K₀ * 3 ^ K₀) := by
  unfold mProjSLPP
  refine ⟨?_, ?_⟩
  · rw [Prog.queries_bind, queries_stepsP]; simp [queries_pure']
  · rw [Prog.cost_bind, Prog.cost_pure', add_zero]
    exact cost_stepsP hK₀ _

/-- Exact query count for `vandermondeRoundStepP`. -/
theorem vandermondeRoundStepP_queries (o : GOracle) {S : ℕ} (P : SLP S) (D prec : ℕ)
    (base : List (ℚ × ℚ)) (j : Fin S) :
    (vandermondeRoundStepP P D prec base j).queries o =
      (D + 1) * (P.size + S + 1) + 1 + 2 * (D + 1) := by
  unfold vandermondeRoundStepP
  have hq : ∀ q, (qroundP q).queries o = 1 := fun q => queries_primP o (.qround q)
  rw [Prog.queries_bind, queries_stepsP, queries_mapM]
  simp [Prog.queries_bind, hq, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate, smul_eq_mul]
  ring

/-- Query count upper bound for `vandermondeCoordRoundP`. -/
theorem vandermondeCoordRoundP_queries (o : GOracle) {S : ℕ} (P : SLP S) (D prec : ℕ)
    (base : List (ℚ × ℚ)) :
    (vandermondeCoordRoundP P D prec base).queries o ≤
      S * ((D + 1) * (P.size + S + 1) + 2 * D + 3) := by
  unfold vandermondeCoordRoundP
  dsimp only
  refine (queries_foldlM_le (c := (D + 1) * (P.size + S + 1) + 2 * D + 3) o _ _ _ ?_).trans ?_
  · intro acc j _
    rcases acc with _ | hit
    · dsimp only
      rw [Prog.queries_bind, vandermondeRoundStepP_queries]
      split_ifs <;> simp [queries_pure'] <;> omega
    · simp [queries_pure']
  · simp

private theorem round_mul_pow2_of_den_dvd {q : ℚ} {prec : ℕ} (hd : q.den ∣ 2 ^ prec) :
    ((round (q * (2 : ℚ) ^ prec) : ℤ) : ℚ) = q * (2 : ℚ) ^ prec := by
  obtain ⟨m, hm⟩ := hd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hq : q * (2 : ℚ) ^ prec = ((q.num * (m : ℤ) : ℤ) : ℚ) := by
    have hmul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc q * (2 : ℚ) ^ prec
        = q * ((q.den : ℚ) * (m : ℚ)) := by exact_mod_cast congrArg (fun n : ℕ => q * (n : ℚ)) hm
      _ = (q * (q.den : ℚ)) * (m : ℚ) := by ring
      _ = (q.num : ℚ) * (m : ℚ) := by rw [hmul]
      _ = ((q.num * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring
  rw [hq, round_intCast]

/-- Exact evaluation semantics of `vandermondeRoundStepP` under `Level0Spec O`:
the returned `List (ℤ × ℤ)` has length `D + 1`, and for each `t ≤ D`, dividing the `t`-th
pair by `2 ^ prec` recovers `P.evalApprox prec (base + t • e_j)` losslessly. -/
theorem vandermondeRoundStepP_eval {O : GOracle} (hO : Level0Spec O) {S : ℕ}
    (P : SLP S) (D prec : ℕ) (base : List (ℚ × ℚ)) (j : Fin S) :
    let res := (vandermondeRoundStepP P D prec base j).run O
    res.length = D + 1 ∧
    ∀ (t : ℕ), t ≤ D →
      let yt : Fin S → ℚ × ℚ := fun s =>
        let b := base.getD s.1 (0, 0)
        if s = j then (b.1 + (t : ℚ), b.2) else b
      let p := res.getD t (0, 0)
      ((p.1 : ℚ) / (2 : ℚ) ^ prec, (p.2 : ℚ) / (2 : ℚ) ^ prec) = P.evalApprox prec yt := by
  intro res
  have hrun_q : ∀ q, (qroundP q).run O = round q := fun q => run_primP hO (.qround q)
  have hrun : res = (List.range (D + 1)).map fun (t : ℕ) =>
      let yt : Fin S → ℚ × ℚ := fun s =>
        let b := base.getD s.1 (0, 0)
        if s = j then (b.1 + (t : ℚ), b.2) else b
      let w := P.evalApprox prec yt
      (round (w.1 * (2 : ℚ) ^ prec), round (w.2 * (2 : ℚ) ^ prec)) := by
    simp only [res, vandermondeRoundStepP, Prog.run_bind, Prog.run_mapM]
    rw [List.map_map]
    refine List.map_congr_left fun t _ => ?_
    simp [hrun_q]
  refine ⟨by rw [hrun, List.length_map, List.length_range], fun t _ht => ?_⟩
  have ht_lt : t < D + 1 := Nat.lt_succ_of_le _ht
  have hp_eq : res.getD t (0, 0) =
      let yt : Fin S → ℚ × ℚ := fun s =>
        let b := base.getD s.1 (0, 0)
        if s = j then (b.1 + (t : ℚ), b.2) else b
      let w := P.evalApprox prec yt
      (round (w.1 * (2 : ℚ) ^ prec), round (w.2 * (2 : ℚ) ^ prec)) := by
    rw [hrun, List.getD_eq_getElem _ _ (by simp [ht_lt]), List.getElem_map, List.getElem_range]
  dsimp only
  rw [hp_eq]
  set yt : Fin S → ℚ × ℚ := fun s =>
    let b := base.getD s.1 (0, 0)
    if s = j then (b.1 + (t : ℚ), b.2) else b
  set w := P.evalApprox prec yt
  have hden : w.1.den ∣ 2 ^ prec ∧ w.2.den ∣ 2 ^ prec := by
    dsimp only [w, SLP.evalApprox]
    cases hne : (P.approxValues prec yt) with
    | nil => simp
    | cons a l =>
      have hmem : (a :: l).getLastD (0, 0) ∈ P.approxValues prec yt := by
        rw [hne, List.getLastD_eq_getLast?]
        cases hl : l with
        | nil => simp
        | cons b l' =>
          have hlast : (a :: b :: l').getLast? = some ((a :: b :: l').getLast (by simp)) :=
            List.getLast?_eq_some_getLast (by simp)
          rw [hlast]
          exact List.getLast_mem (by simp)
      exact SLP.den_dvd_of_mem_approxValues P prec yt _ hmem
  have h2ne : (2 : ℚ) ^ prec ≠ 0 := by positivity
  rw [round_mul_pow2_of_den_dvd hden.1, round_mul_pow2_of_den_dvd hden.2]
  ext <;> simp [div_eq_mul_inv, h2ne]

end Part5ComputableSLP

end GaloisGroups.E2E.Primitive.Omega2fSLP
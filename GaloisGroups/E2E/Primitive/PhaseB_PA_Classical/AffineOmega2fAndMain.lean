import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineHeringBridge
import GaloisGroups.E2E.Primitive.CyclotomicSLP.AffineK0
import GaloisGroups.E2E.Primitive.OuterShared.Tschirnhaus
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Bridge
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Primitive.RelNF

set_option autoImplicit false

/-!
# Affine Even-`q` `PΩ` Tschirnhaus Rounding and the Affine `HA` Branch
(`PhaseB_PA_Classical.AffineOmega2fAndMain`)

* `paAffineOmega2fGuard`: the `m ^ 10` cutoff dimension guard for affine even-`q`
  `PΩ^{ε}_{2m₀}(2^f)` components (`9 ≤ d = 2 m₀`, `5 ≤ m₀`).
* `paAffineOmega2fMProjP`: the affine even-`q` `PΩ` Tschirnhaus-rounding engine, gated by the
  dimension guard and reusing `OuterShared.Tschirnhaus.mProjTschirnhausP` (QRH-free).
* `paAffineStage2ZRelP`: the stage-2 `ℤ`-relation recognition wrapper around
  `RelNF.landauLabRelP` at the anchored field `K₀`, with soundness and cost bounds.
* `paAffineHAProg`: the QRH-free affine `HA` branch program (poly-order Landau route, then the
  complex-label bridge) and `paAffineHAProg_isHABranchQRHFreeAlg`, its `IsHABranchQRHFreeAlg`
  packaging on `IsPAAffineQRHFreeB`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.ComplexA4Bridge
open GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: the dimension guard and the `mProj` engine -/

section MProj

variable {O : GOracle}

/-- **Affine even-`q` `PΩ` dimension guard**: `9 ≤ d`, `d = 2 m₀` and `5 ≤ m₀`. -/
def paAffineOmega2fGuard (d m0 : ℕ) : Bool :=
  decide (9 ≤ d ∧ d = 2 * m0 ∧ 5 ≤ m0)

/-- Characterization of the guard. -/
theorem paAffineOmega2fGuard_eq_true {d m0 : ℕ} :
    paAffineOmega2fGuard d m0 = true ↔ 9 ≤ d ∧ d = 2 * m0 ∧ 5 ≤ m0 := by
  simp [paAffineOmega2fGuard]

/-- **Affine even-`q` `PΩ` Tschirnhaus rounding (`paAffineOmega2fMProjP`)**: when the `m ^{10}`
cutoff dimension guard holds, runs `OuterShared.Tschirnhaus.mProjTschirnhausP` on the coordinate
points; otherwise fails.

Uncharged local steps: the guard evaluation and packing (charged via `stepsLinP`). -/
def paAffineOmega2fMProjP (_f : ℤ[X]) (_a : List (ℚ × ℚ)) (d₀ dS S : ℕ) (ψ : List ℤ)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) {n : ℕ}
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ) :
    GProg (Option (List ℤ × List (SLP n))) := do
  if paAffineOmega2fGuard (d₀ + dS) m0 then
    let r ← OuterShared.mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec
    stepsLinP 1
    pure (some r)
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineOmega2fGuard
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineOmega2fMProjP

/-- Run equation of `paAffineOmega2fMProjP` when the guard holds. -/
theorem paAffineOmega2fMProjP_run_some (f : ℤ[X]) (a : List (ℚ × ℚ)) (d₀ dS S : ℕ)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) {n : ℕ}
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ)
    (hg : paAffineOmega2fGuard (d₀ + dS) m0 = true) {O : GOracle} :
    (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O =
      some ((OuterShared.mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O) := by
  unfold paAffineOmega2fMProjP
  simp only [hg, ↓reduceIte, Prog.run_bind, Prog.run_pure']

/-- Run equation of `paAffineOmega2fMProjP` when the guard fails. -/
theorem paAffineOmega2fMProjP_run_none (f : ℤ[X]) (a : List (ℚ × ℚ)) (d₀ dS S : ℕ)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) {n : ℕ}
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ)
    (hg : paAffineOmega2fGuard (d₀ + dS) m0 = false) {O : GOracle} :
    (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O = none := by
  unfold paAffineOmega2fMProjP
  simp only [hg, Bool.false_eq_true, ↓reduceIte, Prog.run_pure']

/-- Completeness of `paAffineOmega2fMProjP` under the guard. -/
theorem paAffineOmega2fMProjP_complete (f : ℤ[X]) (a : List (ℚ × ℚ)) (d₀ dS S : ℕ)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) {n : ℕ}
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ)
    (hg : paAffineOmega2fGuard (d₀ + dS) m0 = true) (O : GOracle) :
    ∃ r, (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O = some r :=
  ⟨_, paAffineOmega2fMProjP_run_some f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0 hg⟩

/-- **The dimension guard is implied by the `m ^{10}` cutoff**: an affine even-`q` `PΩ_{2m₀}`
component of order exceeding the `10`-th power of its singular-point count has `9 ≤ 2 m₀` and
`5 ≤ m₀`, so `paAffineOmega2fGuard` holds. -/
theorem paAffineOmega2fGuard_of_card {p e m0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hm0 : 2 ≤ m0)
    (Q : QuadraticForm (GaloisField p e) (Fin (2 * m0) → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin (2 * m0) → GaloisField p e))))
    (hH : H ≤ PGammaO (GaloisField p e) (Fin (2 * m0) → GaloisField p e) Q) {k : ℕ} (hk : k ≤ 6)
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin (2 * m0) → GaloisField p e) //
      Q P.rep = 0} ^ 10 < k * Nat.card H) :
    paAffineOmega2fGuard (2 * m0) m0 = true := by
  refine paAffineOmega2fGuard_eq_true.2 ⟨?_, rfl, ?_⟩
  · exact d_ge_nine_of_card_orth_gt_pow10 he (by omega) Q hQ H hH hk hcard
  · exact m0_ge_five_of_card_orth_gt_pow10 he hm0 Q hQ H hH hk hcard

/-- **Exact evaluation of the affine even-`q` `PΩ` Tschirnhaus engine**: `∑_{j < r} F_j(x) α^j`
is the determinant of the `mProj` matrix evaluated at the rounded Tschirnhaus vector. -/
theorem paAffineOmega2fMProjP_eval {n : ℕ} {R : Type*} [CommRing R] (O : GOracle) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (d₀ dS S : ℕ) (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ))
    (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = d₀ + dS)
    (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (pts : List (SLP n)) (z₀ : List ℤ)
    (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ) (hg : paAffineOmega2fGuard (d₀ + dS) m0 = true)
    (α : R) (hα : Polynomial.aeval α (OuterShared.monicPolyOfList ψ) = 0) {res}
    (hrun : (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O =
      some res) :
    res.1.length = S ∧ res.2.length = ψ.length ∧
      ∀ x : Fin n → R, ∑ j : Fin ψ.length, ((res.2.getD j.1 ⟨[]⟩).eval x) * α ^ j.1 =
        (mProjMatrix (OuterShared.mProjB1Mat (d₀ + dS) S B₁)
          (OuterShared.mProjWθMat ψ.length d₀ S Wθ α) (OuterShared.mProjVSMat dS S VS)
          (fun s => ∑ k : Fin S, (res.1.getD k.1 0 : R) *
            ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1)).det := by
  rw [paAffineOmega2fMProjP_run_some f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0 hg,
    Option.some.injEq] at hrun
  subst hrun
  have h := OuterShared.mProjTschirnhausP_eval (K := R) (S := S) O ψ hψ B₁ Wθ VS hB₁ hWθ hVS pts z₀
    yApprox prec α hα
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **`Ω`-invariance of the affine even-`q` `PΩ` Tschirnhaus components**: every returned SLP is
invariant under the block-relabelling pair `(π_n, π_S)` when the `mProj` matrices transform
`Ω`-compatibly. -/
theorem paAffineOmega2fMProjP_invariant (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d₀ dS S : ℕ) (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ))
    (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁_len : B₁.length = d₀ + dS)
    (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS) {n : ℕ} (pts : List (SLP n))
    (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ)
    (hg : paAffineOmega2fGuard (d₀ + dS) m0 = true)
    (α : ℂ) (hα : Polynomial.aeval α (OuterShared.monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin S))
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ)
    (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, OuterShared.mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) =
      (L * OuterShared.mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ r t, OuterShared.mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α r (π_S⁻¹ t) =
      (Q * OuterShared.mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α) r t)
    (hVS : ∀ r t, OuterShared.mProjVSMat (K := ℂ) dS S VS r (π_S⁻¹ t) =
      (R * OuterShared.mProjVSMat (K := ℂ) dS S VS) r t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) {res}
    (hrun : (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O =
      some res) :
    ∀ F ∈ res.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K),
      F.eval (fun i => x (π_n i)) = F.eval x := by
  rw [paAffineOmega2fMProjP_run_some f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0 hg,
    Option.some.injEq] at hrun
  subst hrun
  exact OuterShared.mProjTschirnhausP_invariant O ψ hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len pts z₀
    yApprox prec α hα hlin π_n π_S hpts_eqv L Q R hB₁ hWθ hVS hS_even hQ_one

/-- **`O \ Ω`-anti-invariance of the affine even-`q` `PΩ` Tschirnhaus components**: every returned
SLP changes sign under the block-relabelling pair `(π_n, π_S)` when the `mProj` matrices transform
`O \ Ω`-compatibly. -/
theorem paAffineOmega2fMProjP_antiinvariant (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (d₀ dS S : ℕ) (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ))
    (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁_len : B₁.length = d₀ + dS)
    (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS) {n : ℕ} (pts : List (SLP n))
    (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ)
    (hg : paAffineOmega2fGuard (d₀ + dS) m0 = true)
    (α : ℂ) (hα : Polynomial.aeval α (OuterShared.monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin S))
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ)
    (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, OuterShared.mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) =
      (L * OuterShared.mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ r t, OuterShared.mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α r (π_S⁻¹ t) =
      (Q * OuterShared.mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α) r t)
    (hVS : ∀ r t, OuterShared.mProjVSMat (K := ℂ) dS S VS r (π_S⁻¹ t) =
      (R * OuterShared.mProjVSMat (K := ℂ) dS S VS) r t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) {res}
    (hrun : (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).run O =
      some res) :
    ∀ F ∈ res.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K),
      F.eval (fun i => x (π_n i)) = -F.eval x := by
  rw [paAffineOmega2fMProjP_run_some f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0 hg,
    Option.some.injEq] at hrun
  subst hrun
  exact OuterShared.mProjTschirnhausP_antiinvariant O ψ hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len pts z₀
    yApprox prec α hα hlin π_n π_S hpts_eqv L Q R hB₁ hWθ hVS hS_even hQ_neg

/-- Uniform `PolyB` cost bound for `paAffineOmega2fMProjP`. -/
theorem paAffineOmega2fMProjP_cost (hO : Level0Spec O)
    {B_d0 B_dS B_S B_r B_mat B_pts B_z B_y B_p : ℕ → ℕ}
    (hd0 : PolyB B_d0) (hdS : PolyB B_dS) (hS : PolyB B_S) (hr : PolyB B_r)
    (hmat : PolyB B_mat) (hpts : PolyB B_pts) (hz : PolyB B_z) (hy : PolyB B_y)
    (hp : PolyB B_p) :
    ∃ K : ℕ, ∀ (X n d₀ dS S : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ψ : List ℤ)
      (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
      (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec m0 : ℕ),
      1 ≤ ψ.length → B₁.length = d₀ + dS → Wθ.length = d₀ → VS.length = dS →
      d₀ ≤ B_d0 X → dS ≤ B_dS X → S ≤ B_S X → ψ.length ≤ B_r X →
      (ψ.map bitLen).foldr max 2 ≤ B_mat X →
      OuterShared.ringEntryConstBits (OuterShared.mProjRingEntries ψ.length S B₁ Wθ VS) ≤ B_mat X →
      (pts.map SLP.size).sum ≤ B_pts X → (z₀.map bitLen).foldr max 1 ≤ B_z X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X → prec ≤ B_p X →
      (paAffineOmega2fMProjP f a d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec m0).cost O ≤
        K * (X + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  obtain ⟨Km, hKm⟩ := OuterShared.mProjTschirnhausP_cost (O := O) hO hd0 hdS hS hr hmat hpts hz hy hp
  let G : ℕ → ℕ := fun X => Km * (X + 2) ^ Km + (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun X n d₀ dS S f a ψ B₁ Wθ VS pts z₀ yApprox prec m0 hψ hB₁ hWθ hVS hd0X hdSX hSX
    hrX hψX hcbX hptsX hzX hyX hpX => ?_⟩
  have hguard : paAffineOmega2fGuard (d₀ + dS) m0 = true ∨
      paAffineOmega2fGuard (d₀ + dS) m0 = false := by
    cases paAffineOmega2fGuard (d₀ + dS) m0 <;> simp
  rcases hguard with hg | hg
  · unfold paAffineOmega2fMProjP
    simp only [hg, ↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hm := hKm X n d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec hψ hB₁ hWθ hVS hd0X hdSX hSX hrX
      hψX hcbX hptsX hzX hyX hpX
    have hs : (stepsLinP 1).cost O ≤ K0 * 3 ^ K0 := by
      refine (cost_stepsLinP (O := O) hK0 1).trans ?_
      simp
    have hG := hK X
    dsimp only [G] at hG
    omega
  · unfold paAffineOmega2fMProjP
    simp only [hg, Bool.false_eq_true, ↓reduceIte, Prog.cost_pure']
    exact Nat.zero_le _

end MProj

/-! ## Section 2: stage-2 `ℤ`-relation recognition -/

section Stage2ZRel

variable {O : GOracle}

/-- **Stage-2 `ℤ`-relation recognition (`paAffineStage2ZRelP`)**: charges the field/polynomial data
sizes and runs `RelNF.landauLabRelP` at the anchored field `K₀` with relation bound `zRel`. -/
def paAffineStage2ZRelP (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (zRel : ℕ) :
    GProg (Option (List (Perm (Fin a.length)))) := do
  stepsP (K.size + g.size + approxListSize a + zRel + 1)
  landauLabRelP K g a zRel

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineStage2ZRelP

/-- Run equation of `paAffineStage2ZRelP`. -/
theorem paAffineStage2ZRelP_run (K : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (zRel : ℕ)
    {O : GOracle} :
    (paAffineStage2ZRelP K g a zRel).run O = (landauLabRelP K g a zRel).run O := by
  simp only [paAffineStage2ZRelP, Prog.run_bind]

/-- Soundness and exact failure characterization of `paAffineStage2ZRelP`. -/
theorem paAffineStage2ZRelP_spec (hO : Level0Spec O) {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {zRel : ℕ} {e : Fin a.length ≃ (g.toK K).rootSet ℂ}
    (hK : K.Valid) (hsep : (g.toK K).Separable) (hl : LabelledBy (g.toK K) a e)
    (hb : 1 ≤ zRel) :
    (Nat.card (g.toK K).Gal ≤ zRel →
      ∃ gens, (paAffineStage2ZRelP K g a zRel).run O = some gens ∧
        genGroup gens = galPermGroup (g.toK K) ℂ e) ∧
    (zRel < Nat.card (g.toK K).Gal → (paAffineStage2ZRelP K g a zRel).run O = none) := by
  rw [paAffineStage2ZRelP_run]
  exact landauLabRel_spec (O := O) hO hK hsep hl hb

/-- The stage-2 `ℤ`-relation bound: `zRel = (m ^ 2 + 1) (|K₀| + |g| + 7)`. -/
def paAffineStage2ZRelBound (K : NFData) (g : NFPoly) (m : ℕ) : ℕ :=
  (m ^ 2 + 1) * (K.size + g.size + 7)

/-- The stage-2 relation bound is positive. -/
theorem paAffineStage2ZRelBound_pos (K : NFData) (g : NFPoly) (m : ℕ) :
    1 ≤ paAffineStage2ZRelBound K g m := by
  unfold paAffineStage2ZRelBound
  have hpos : 0 < (m ^ 2 + 1) * (K.size + g.size + 7) :=
    Nat.mul_pos (by omega) (by omega)
  omega

/-- Completeness of `paAffineStage2ZRelP` at the polynomial relation bound `zRel`. -/
theorem paAffineStage2ZRelP_complete (hO : Level0Spec O) {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {m : ℕ} {e : Fin a.length ≃ (g.toK K).rootSet ℂ}
    (hK : K.Valid) (hsep : (g.toK K).Separable) (hl : LabelledBy (g.toK K) a e)
    (hcard : Nat.card (g.toK K).Gal ≤ paAffineStage2ZRelBound K g m) :
    ∃ gens, (paAffineStage2ZRelP K g a (paAffineStage2ZRelBound K g m)).run O = some gens ∧
      genGroup gens = galPermGroup (g.toK K) ℂ e :=
  (paAffineStage2ZRelP_spec (O := O) hO hK hsep hl
    (paAffineStage2ZRelBound_pos K g m)).1 hcard

/-- Failure of `paAffineStage2ZRelP` above the polynomial relation bound `zRel`. -/
theorem paAffineStage2ZRelP_none (hO : Level0Spec O) {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {m : ℕ} {e : Fin a.length ≃ (g.toK K).rootSet ℂ}
    (hK : K.Valid) (hsep : (g.toK K).Separable) (hl : LabelledBy (g.toK K) a e)
    (hcard : paAffineStage2ZRelBound K g m < Nat.card (g.toK K).Gal) :
    (paAffineStage2ZRelP K g a (paAffineStage2ZRelBound K g m)).run O = none :=
  (paAffineStage2ZRelP_spec (O := O) hO hK hsep hl
    (paAffineStage2ZRelBound_pos K g m)).2 hcard

/-- Uniform `PolyB` cost bound for `paAffineStage2ZRelP`. -/
theorem paAffineStage2ZRelP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (K₀ : NFData) (g : NFPoly) (a : List (ℚ × ℚ)) (zRel : ℕ),
      (paAffineStage2ZRelP K₀ g a zRel).cost O ≤
        K * ((g.size + approxListSize a + K₀.size + zRel + 2) + 2) ^ K := by
  obtain ⟨C, hC⟩ := landauLabRel_cost (O := O) hO hA
  obtain ⟨K0, hK0⟩ := hO.cost
  let G : ℕ → ℕ := fun X => C * (X + X + X + 2) ^ C + X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun K₀ g a zRel => ?_⟩
  rw [paAffineStage2ZRelP, Prog.cost_bind]
  set Xm := g.size + approxListSize a + K₀.size + zRel + 2 with hXm
  have hstep : (stepsP (K₀.size + g.size + approxListSize a + zRel + 1)).cost O ≤
      Xm * (K0 * 3 ^ K0) := by
    refine (cost_stepsP hK0 _).trans (Nat.mul_le_mul_right _ ?_)
    omega
  have hlandau := hC K₀ g a zRel
  have hbase : (zRel + K₀.size + g.size + approxListSize a + 2) = Xm := by
    rw [hXm]
    omega
  rw [hbase] at hlandau
  have hmono : Xm ^ C ≤ (Xm + Xm + Xm + 2) ^ C := Nat.pow_le_pow_left (by omega) C
  have hmul : C * Xm ^ C ≤ C * (Xm + Xm + Xm + 2) ^ C := Nat.mul_le_mul_left C hmono
  have hG := hK Xm
  dsimp only [G] at hG
  refine (Nat.add_le_add hstep hlandau).trans ?_
  omega

end Stage2ZRel

/-! ## Section 3: the affine `HA` branch program -/

section HABranch

variable {O : GOracle}

/-- The degree of a GoodInput polynomial is positive. -/
private lemma natDegree_pos_of_good {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 0 < f.natDegree := by
  have hpos : 0 < (fQ f).natDegree :=
    (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
  rwa [natDegree_fQ] at hpos

/-- **Affine `HA` branch program (`paAffineHAProg`)**: poly-order Landau recognition at `n ^ 9`
first (matching `fha_prime_of_aschbacher`'s `|G₀| ≤ n^8` ⇒ `|G| ≤ n^9` bound and closing
`(n^8, n^9]`), then the QRH-free complex-label bridge. -/
def paAffineHAProg (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  if f.natDegree = 0 then pure none
  else
    match ← landauLabP f a (f.natDegree ^ 9) with
    | some gens => pure (some gens)
    | none => complexA4BridgeAffQRHFreeP f a

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paAffineHAProg

/-- Run equation of `paAffineHAProg` in the zero-degree branch. -/
theorem paAffineHAProg_run_zero (f : ℤ[X]) (a : List (ℚ × ℚ)) (h0 : f.natDegree = 0)
    {O : GOracle} : (paAffineHAProg f a).run O = none := by
  unfold paAffineHAProg
  simp only [h0, ↓reduceIte, Prog.run_pure']

/-- Run equation of `paAffineHAProg` when the Landau route succeeds. -/
theorem paAffineHAProg_run_landau (f : ℤ[X]) (a : List (ℚ × ℚ)) (h0 : f.natDegree ≠ 0)
    {O : GOracle} {gens : List (Perm (Fin f.natDegree))}
    (hl : (landauLabP f a (f.natDegree ^ 9)).run O = some gens) :
    (paAffineHAProg f a).run O = some gens := by
  unfold paAffineHAProg
  simp only [h0, ↓reduceIte, Prog.run_bind, hl, Prog.run_pure']

/-- Run equation of `paAffineHAProg` when the Landau route fails. -/
theorem paAffineHAProg_run_bridge (f : ℤ[X]) (a : List (ℚ × ℚ)) (h0 : f.natDegree ≠ 0)
    {O : GOracle} (hl : (landauLabP f a (f.natDegree ^ 9)).run O = none) :
    (paAffineHAProg f a).run O = (complexA4BridgeAffQRHFreeP f a).run O := by
  unfold paAffineHAProg
  simp only [h0, ↓reduceIte, Prog.run_bind, hl]

/-- Soundness of `paAffineHAProg` on any `GoodInput`. -/
theorem paAffineHAProg_sound (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {gens : List (Perm (Fin f.natDegree))} (hrun : (paAffineHAProg f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  by_cases h0 : f.natDegree = 0
  · rw [paAffineHAProg_run_zero f a h0] at hrun
    cases hrun
  · cases hl : (landauLabP f a (f.natDegree ^ 9)).run O with
    | some gens' =>
      rw [paAffineHAProg_run_landau f a h0 hl, Option.some.injEq] at hrun
      subst hrun
      have hpos : 1 ≤ f.natDegree ^ 9 := Nat.one_le_pow 9 _ (Nat.pos_of_ne_zero h0)
      have hspec := (landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 9) hg hpos
      have hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 := by
        by_contra hle
        rw [hspec.2 (not_le.1 hle)] at hl
        cases hl
      obtain ⟨gs, hl', hgen⟩ := hspec.1 hle
      rw [hl'] at hl
      rw [Option.some.injEq] at hl
      subst hl
      exact hgen
    | none =>
      rw [paAffineHAProg_run_bridge f a h0 hl] at hrun
      exact complexA4BridgeAffQRHFreeP_sound hO hLit hg hrun

/-- The QRH-free affine subfamily of `paAffineHAProg` (now including `(n^8, n^9]`). -/
def IsPAAffineQRHFreeB (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9 ∨
    (IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 2 ∧
      ¬ IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3 ∧
      (f.natDegree ≤ 3481 ∨ Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
        ¬ ∃ (p e d : ℕ) (_ : Fact p.Prime), 1 ≤ e ∧ 3 ≤ d ∧
          ∃ ψ : Fin f.natDegree ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e),
            PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ (GalLab f ℓ) ∧
            tr ψ (GalLab f ℓ) ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)))

/-- Backward compatibility: `|G| ≤ n^8` lies in `IsPAAffineQRHFreeB`. -/
theorem isPAAffineQRHFreeB_of_card_le_pow_eight {f : ℤ[X]} {ℓ : Labelling f}
    (hn : 1 ≤ f.natDegree) (h8 : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8) :
    IsPAAffineQRHFreeB f ℓ :=
  Or.inl (h8.trans (Nat.pow_le_pow_right hn (by omega)))

/-- Completeness of `paAffineHAProg` on the QRH-free affine subfamily `IsPAAffineQRHFreeB`. -/
theorem paAffineHAProg_complete (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hP : IsPAAffineQRHFreeB f ℓ) :
    ∃ gens, (paAffineHAProg f a).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  have hdeg : 0 < f.natDegree := natDegree_pos_of_good hg
  have hpos : 1 ≤ f.natDegree ^ 9 := Nat.one_le_pow 9 _ hdeg
  rcases hP with hcard | ⟨h2tr, h3tr, hnotP⟩
  · obtain ⟨gens, hrun, hgen⟩ :=
      ((landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 9) hg hpos).1 hcard
    exact ⟨gens, paAffineHAProg_run_landau f a hdeg.ne' hrun, hgen⟩
  · by_cases hcard : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 9
    · obtain ⟨gens, hrun, hgen⟩ :=
        ((landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 9) hg hpos).1 hcard
      exact ⟨gens, paAffineHAProg_run_landau f a hdeg.ne' hrun, hgen⟩
    · have hnone : (landauLabP f a (f.natDegree ^ 9)).run O = none :=
        ((landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 9) hg hpos).2
          (not_le.1 hcard)
      obtain ⟨gens, hrun, hgen⟩ :=
        complexA4BridgeAffQRHFreeP_complete (O := O) hO hLit hg hdeg h2tr h3tr hnotP
      exact ⟨gens, by rw [paAffineHAProg_run_bridge f a hdeg.ne' hnone]; exact hrun, hgen⟩

/-- **`IsHABranchQRHFreeAlg` packaging of `paAffineHAProg`** on the QRH-free affine subfamily
`IsPAAffineQRHFreeB` (poly-order `n ^ 9` closing `(n^8, n^9]`, or the QRH-free two-transitive
complex bridge). -/
theorem paAffineHAProg_isHABranchQRHFreeAlg :
    IsHABranchQRHFreeAlg IsPAAffineQRHFreeB paAffineHAProg := by
  intro O hO
  refine ⟨?_, ?_⟩
  · intro hLit hPrimLit f a ℓ hg hprim
    refine ⟨fun gens hrun => paAffineHAProg_sound hO hLit hg hrun, fun haff hP => ?_⟩
    obtain ⟨gens, hrun, -⟩ := paAffineHAProg_complete hO hLit hg hP
    exact ⟨gens, hrun⟩
  · intro hA
    obtain ⟨KL, hL⟩ := (landauLabP_isLandauLabAlg O hO).2 hA
    obtain ⟨KB, hB⟩ := complexA4BridgeAffQRHFreeP_cost (O := O) hO hA
    let G : ℕ → ℕ := fun X => KL * (X ^ 9 + X + 2) ^ KL + KB * (X + 2) ^ KB
    obtain ⟨K, hK⟩ : PolyB G := by
      dsimp only [G]
      polyB_auto
    refine ⟨K, fun f a => ?_⟩
    by_cases h0 : f.natDegree = 0
    · unfold paAffineHAProg
      simp only [h0, ↓reduceIte, Prog.cost_pure']
      exact Nat.zero_le _
    · have hX : f.natDegree ≤ inSize f a :=
        (natDegree_le_polySize f).trans (by simp [inSize])
      have hexp : f.natDegree ^ 9 + inSize f a + 2 ≤ inSize f a ^ 9 + inSize f a + 2 := by
        have h := Nat.pow_le_pow_left hX 9
        omega
      unfold paAffineHAProg
      simp only [h0, ↓reduceIte, Prog.cost_bind]
      cases hl : (landauLabP f a (f.natDegree ^ 9)).run O with
      | some gens =>
        simp only [Prog.cost_pure', add_zero]
        have hc := hL f a (f.natDegree ^ 9)
        refine (hc.trans (Nat.mul_le_mul_left KL (Nat.pow_le_pow_left hexp KL))).trans ?_
        have hG := hK (inSize f a)
        dsimp only [G] at hG
        omega
      | none =>
        simp only []
        have hc1 := hL f a (f.natDegree ^ 9)
        have hc2 := hB f a
        refine (Nat.add_le_add
          (hc1.trans (Nat.mul_le_mul_left KL (Nat.pow_le_pow_left hexp KL))) hc2).trans ?_
        have hG := hK (inSize f a)
        dsimp only [G] at hG
        omega

end HABranch

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

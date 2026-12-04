import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.OuterShared.Tschirnhaus
import GaloisGroups.E2E.Primitive.Omega2fSLP.BoseMesner
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus
import GaloisGroups.E2E.Primitive.Omega2fSLP.MProjSLP

set_option autoImplicit false

/-!
# Even-Characteristic Orthogonal `PΩ^ε_{2m₀}(2^f)` `M_proj` Setup (`PhaseB_PA_Classical.POmega2fSetup`)

Tier 0 setup for `PA` projective even-characteristic orthogonal components `PΩ^ε_{2m₀}(2^f)`
(`m₀ ≥ 5`, guaranteed by `SetupCore.d_ge_nine_of_card_gt_pow10`, excluding `PΩ_8^+(2^f)` triality):
1. Computable assembly and validation of `POmega2fMProjData` (`paPOmega2fMProjDataP`) verifying
   `5 ≤ m₀`, exact Bose–Mesner dimensions `d₀, d_S, |S|`, odd Dickson rank `D(t) = 1` via
   `Omega2fSLP.o6mDicksonRank2Mod2P`, and exact working precision `paPOmega2fPrecBound` via
   `OuterShared.mProjTschirnhausPrecBound`.
2. Direct delegation `paPOmega2fDicksonSLPP` to `OuterShared.Tschirnhaus.mProjTschirnhausP`.
3. `Ω`-invariance, `O \ Ω` transvection anti-invariance (via `wtheta_trace_and_odd_mult`),
   dyadic non-vanishing, explicit SLP measure bounds, and uniform `PolyB` cost as direct
   corollaries of `OuterShared.Tschirnhaus.mProjTschirnhausP_*`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv Matrix Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.OuterShared GaloisGroups.E2E.Primitive.Omega2fSLP

open scoped LinearAlgebra.Projectivization

/-! ## Section 1: Computable Definitions -/

section ComputableDefs

/-- Assembled and validated `M_proj` data package on singular points `S_c` for
`PΩ^ε_{2m₀}(2^f)` (`m₀ ≥ 5`). -/
structure POmega2fMProjData (n : ℕ) where
  m₀ : ℕ
  q : ℕ
  ε : ℤ
  d₀ : ℕ
  dS : ℕ
  S : ℕ
  ψ : List ℤ
  B₁ : List (List ℤ)
  Wθ : List (List (List ℤ))
  VS : List (List ℤ)
  pts : List (SLP n)
  z₀ : List ℤ
  yApprox : List (ℚ × ℚ)
  M_bits : ℕ
  prec : ℕ
  dicksonOdd : Bool

/-- Closed-form sufficient working precision for `mProjTschirnhausP` computed via
`OuterShared.mProjTschirnhausPrecBound` and the explicit measure bounds on
`buildVandermondeEvalSLP S G` (`G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ...)`). -/
def paPOmega2fPrecBound (d₀ dS S M_bits : ℕ) (ψ : List ℤ)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) : ℕ :=
  let D := d₀ + dS
  let rr := ψ.length
  let Bψ := (ψ.map bitLen).foldr max 2
  let cb := ringEntryConstBits (mProjRingEntries rr S B₁ Wθ VS)
  let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
  let P_depth_ub := 1 + S * (S * (2 * S + 3) + 1) + Gbase + 1
  let P_size_ub := 3 + S * (S * (2 * S + 3) + 1) + S * (2 * S + 1) + (Gbase + cb + Bψ * Gbase) + 2
  let P_deg_ub := max (2 * S + 3) (((D + 1) ^ 2 * (2 + S + 3 * rr + D + 6) + 2) * (2 * S + 4))
  mProjTschirnhausPrecBound D S M_bits P_size_ub P_deg_ub P_depth_ub

/-- Assemble and validate `POmega2fMProjData` on singular points `S_c` for `PΩ^ε_{2m₀}(2^f)`:
checks `5 ≤ m₀` (excluding `PΩ_8^+(2^f)` triality), even `q ≥ 2`, `ε ∈ {1, -1}`, exact
Bose–Mesner dimensions `d₀, d_S, |S|`, basis row counts, odd Dickson rank `D(t) = 1` via
`Omega2fSLP.o6mDicksonRank2Mod2P`, and computes `prec` via `OuterShared.mProjTschirnhausPrecBound`.
Uncharged local steps: dimension checks and `ringEntryConstBits` scan (charged via `stepsP`). -/
def paPOmega2fMProjDataP {n : ℕ} (m₀ q : ℕ) (ε : ℤ)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (transvMat : List (List Bool)) : GProg (Option (POmega2fMProjData n)) := do
  let dim := 2 * m₀
  let dicksonOdd ← o6mDicksonRank2Mod2P dim transvMat
  let d₀ := (orthD0 m₀ q ε).toNat
  let dS := (orthDS m₀ q ε).toNat
  let S := (orthSCard m₀ q ε).toNat
  let cb := ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS)
  let prec := paPOmega2fPrecBound d₀ dS S M_bits ψ B₁ Wθ VS
  stepsP (ψ.length + B₁.length + Wθ.length + VS.length + S + cb + 1)
  if 5 ≤ m₀ && 2 ≤ q && q % 2 == 0 && (ε == 1 || ε == -1) &&
      1 ≤ ψ.length && B₁.length == d₀ + dS && Wθ.length == d₀ && VS.length == dS &&
      dicksonOdd then
    pure (some ⟨m₀, q, ε, d₀, dS, S, ψ, B₁, Wθ, VS, pts, z₀, yApprox, M_bits, prec, dicksonOdd⟩)
  else
    pure none

/-- Compute the `PΩ^ε_{2m₀}(2^f)` Dickson-invariant / `O \ Ω`-anti-invariant SLP family
`(t, F_0, ..., F_{r-1})` by invoking `OuterShared.Tschirnhaus.mProjTschirnhausP` directly with
working precision `data.prec` (`OuterShared.mProjTschirnhausPrecBound`). -/
def paPOmega2fDicksonSLPP {n : ℕ} (data : POmega2fMProjData n) :
    GProg (List ℤ × List (SLP n)) :=
  mProjTschirnhausP data.d₀ data.dS data.S data.ψ data.B₁ data.Wθ data.VS
    data.pts data.z₀ data.yApprox data.prec

section ComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fPrecBound
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fMProjDataP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fDicksonSLPP
end ComputabilityChecks

end ComputableDefs

/-! ## Section 2: Working Precision Monotonicity, Sufficiency, and `PolyB` Bounds -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section PrecisionBounds

/-- Monotonicity of `mProjTschirnhausPrecBound` in `(P_size, P_deg, P_depth)`. -/
theorem mProjTschirnhausPrecBound_mono {D S M_bits s₁ s₂ d₁ d₂ h₁ h₂ : ℕ}
    (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) (hh : h₁ ≤ h₂) :
    mProjTschirnhausPrecBound D S M_bits s₁ d₁ h₁ ≤
      mProjTschirnhausPrecBound D S M_bits s₂ d₂ h₂ := by
  unfold mProjTschirnhausPrecBound
  have h1 : d₁ * (s₁ + 1 + M_bits + D) ≤ d₂ * (s₂ + 1 + M_bits + D) :=
    Nat.mul_le_mul hd (by omega)
  have h2 : h₁ * (2 + d₁ * (s₁ + 1 + M_bits + D)) ≤ h₂ * (2 + d₂ * (s₂ + 1 + M_bits + D)) :=
    Nat.mul_le_mul hh (by omega)
  omega

/-- `paPOmega2fPrecBound` dominates `mProjTschirnhausPrecBound` on every Vandermonde-composed
Berkowitz determinant SLP `buildVandermondeEvalSLP S G`. -/
theorem paPOmega2fPrecBound_ge {d₀ dS S M_bits : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) :
    ∀ G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS),
      let P := buildVandermondeEvalSLP S G
      mProjTschirnhausPrecBound (d₀ + dS) S M_bits P.size P.deg P.depth ≤
        paPOmega2fPrecBound d₀ dS S M_bits ψ B₁ Wθ VS := by
  intro G hG P
  obtain ⟨hrows, hcols, hel, hterms⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  obtain ⟨hGg, _, hGd, hGs⟩ := ringSLPBerkowitzDet_measure_le (maxTerms := S) ψ hψ
    (mProjRingEntries ψ.length S B₁ Wθ VS) (by rw [hrows, hB₁])
    (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel
    (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl)) G hG
  obtain ⟨hPg, hPs, hPd⟩ := buildVandermondeEvalSLP_measure_le S G
  have hPdepth : P.depth ≤ 1 + S * (S * (2 * S + 3) + 1) +
      ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
        (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) + 1 :=
    (depth_le_length P).trans (hPg.trans (by omega))
  have hGs' : G.size ≤ ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
      (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) +
      ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) +
      ((ψ.map bitLen).foldr max 2) *
        ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
          (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) := hGs
  have hPsize : P.size ≤ 3 + S * (S * (2 * S + 3) + 1) + S * (2 * S + 1) +
      (((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
        (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) +
        ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) +
        ((ψ.map bitLen).foldr max 2) *
          ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
            (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4)) + 2 :=
    hPs.trans (by omega)
  have hPdeg : P.deg ≤ max (2 * S + 3)
      ((((d₀ + dS) + 1) ^ 2 * (2 + S + 3 * ψ.length + (d₀ + dS) + 6) + 2) * (2 * S + 4)) :=
    hPd.trans (max_le_max_left (2 * S + 3) (Nat.mul_le_mul_right (2 * S + 4) hGd))
  exact mProjTschirnhausPrecBound_mono hPsize hPdeg hPdepth

/-- `paPOmega2fPrecBound` is bounded by a uniform `PolyB` function of the input size bounds. -/
theorem paPOmega2fPrecBound_polyB
    {B_d₀ B_dS B_S B_M B_r B_mat : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S)
    (hM : PolyB B_M) (hr : PolyB B_r) (hmat : PolyB B_mat) :
    ∃ B_p : ℕ → ℕ, PolyB B_p ∧ ∀ (X d₀ dS S M_bits : ℕ) (ψ : List ℤ)
      (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)),
      d₀ ≤ B_d₀ X → dS ≤ B_dS X → S ≤ B_S X → M_bits ≤ B_M X → ψ.length ≤ B_r X →
      (ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) ≤ B_mat X →
      paPOmega2fPrecBound d₀ dS S M_bits ψ B₁ Wθ VS ≤ B_p X := by
  let BD : ℕ → ℕ := fun X => B_d₀ X + B_dS X
  let BGb : ℕ → ℕ := fun X =>
    BD X ^ 2 * B_r X + 4 * BD X ^ 2 * B_r X * B_S X +
      (BD X + 1) ^ 4 * (22 * B_r X ^ 2 + 12) + B_r X + 4
  let BDep : ℕ → ℕ := fun X => 1 + B_S X * (B_S X * (2 * B_S X + 3) + 1) + BGb X + 1
  let BSz : ℕ → ℕ := fun X =>
    3 + B_S X * (B_S X * (2 * B_S X + 3) + 1) + B_S X * (2 * B_S X + 1) +
      (BGb X + B_mat X + B_mat X * BGb X) + 2
  let BDeg : ℕ → ℕ := fun X =>
    (2 * B_S X + 3) + ((BD X + 1) ^ 2 * (2 + B_S X + 3 * B_r X + BD X + 6) + 2) * (2 * B_S X + 4)
  let B_p : ℕ → ℕ := fun X =>
    3 + B_S X * (2 + BD X + BD X * (B_M X + BD X + 1)) +
      BDep X * (2 + BDeg X * (BSz X + 1 + B_M X + BD X))
  have hBD : PolyB BD := polyB_add hd₀ hdS
  have hBGb : PolyB BGb :=
    polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_pow hBD 2) hr)
      (polyB_mul (polyB_mul (polyB_mul (polyB_const 4) (polyB_pow hBD 2)) hr) hS))
      (polyB_mul (polyB_pow (polyB_add hBD (polyB_const 1)) 4)
        (polyB_add (polyB_mul (polyB_const 22) (polyB_pow hr 2)) (polyB_const 12))))
      hr) (polyB_const 4)
  have hS3B : PolyB (fun X => B_S X * (B_S X * (2 * B_S X + 3) + 1)) :=
    polyB_mul hS (polyB_add (polyB_mul hS (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 3))) (polyB_const 1))
  have hBDep : PolyB BDep := polyB_add (polyB_add (polyB_add (polyB_const 1) hS3B) hBGb) (polyB_const 1)
  have hBSz : PolyB BSz :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_const 3) hS3B)
      (polyB_mul hS (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 1))))
      (polyB_add (polyB_add hBGb hmat) (polyB_mul hmat hBGb))) (polyB_const 2)
  have hBDeg : PolyB BDeg :=
    polyB_add (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 3))
      (polyB_mul (polyB_add (polyB_mul (polyB_pow (polyB_add hBD (polyB_const 1)) 2)
        (polyB_add (polyB_add (polyB_add (polyB_add (polyB_const 2) hS) (polyB_mul (polyB_const 3) hr)) hBD) (polyB_const 6)))
        (polyB_const 2)) (polyB_add (polyB_mul (polyB_const 2) hS) (polyB_const 4)))
  have hBp : PolyB B_p :=
    polyB_add (polyB_add (polyB_const 3)
      (polyB_mul hS (polyB_add (polyB_add (polyB_const 2) hBD)
        (polyB_mul hBD (polyB_add (polyB_add hM hBD) (polyB_const 1))))))
      (polyB_mul hBDep (polyB_add (polyB_const 2)
        (polyB_mul hBDeg (polyB_add (polyB_add (polyB_add hBSz (polyB_const 1)) hM) hBD))))
  refine ⟨B_p, hBp, fun X d₀ dS S M_bits ψ B₁ Wθ VS hd0X hdSX hSX hMX hrX hψX hcbX => ?_⟩
  unfold paPOmega2fPrecBound mProjTschirnhausPrecBound
  dsimp only
  have hD : d₀ + dS ≤ BD X := by dsimp only [BD]; omega
  have hGb : (d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
      (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4 ≤ BGb X := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) hrX
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hD 2)) hrX) hSX
    have h3 := Nat.mul_le_mul (Nat.pow_le_pow_left (show d₀ + dS + 1 ≤ BD X + 1 by omega) 4)
      (show 22 * ψ.length ^ 2 + 12 ≤ 22 * B_r X ^ 2 + 12 by have := Nat.pow_le_pow_left hrX 2; omega)
    dsimp only [BGb]; omega
  have hS3 : S * (S * (2 * S + 3) + 1) ≤ B_S X * (B_S X * (2 * B_S X + 3) + 1) :=
    Nat.mul_le_mul hSX (by have := Nat.mul_le_mul hSX (show 2 * S + 3 ≤ 2 * B_S X + 3 by omega); omega)
  have hS2 : S * (2 * S + 1) ≤ B_S X * (2 * B_S X + 1) :=
    Nat.mul_le_mul hSX (by omega)
  have hDep : 1 + S * (S * (2 * S + 3) + 1) +
      ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
        (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) + 1 ≤ BDep X := by
    dsimp only [BDep]; omega
  have hSz : 3 + S * (S * (2 * S + 3) + 1) + S * (2 * S + 1) +
      (((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
        (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) +
        ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) +
        (ψ.map bitLen).foldr max 2 *
          ((d₀ + dS) ^ 2 * ψ.length + 4 * (d₀ + dS) ^ 2 * ψ.length * S +
            (d₀ + dS + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4)) + 2 ≤ BSz X := by
    have := Nat.mul_le_mul hψX hGb; dsimp only [BSz]; omega
  have hDeg : max (2 * S + 3) (((d₀ + dS + 1) ^ 2 * (2 + S + 3 * ψ.length + (d₀ + dS) + 6) + 2) * (2 * S + 4)) ≤
      BDeg X := by
    have h1 := Nat.mul_le_mul (Nat.pow_le_pow_left (show d₀ + dS + 1 ≤ BD X + 1 by omega) 2)
      (show 2 + S + 3 * ψ.length + (d₀ + dS) + 6 ≤ 2 + B_S X + 3 * B_r X + BD X + 6 by omega)
    have h2 := Nat.mul_le_mul (Nat.add_le_add_right h1 2) (show 2 * S + 4 ≤ 2 * B_S X + 4 by omega)
    exact max_le (by dsimp only [BDeg]; omega) (by dsimp only [BDeg]; omega)
  have ht1 := Nat.mul_le_mul hSX (show 2 + (d₀ + dS) + (d₀ + dS) * (M_bits + (d₀ + dS) + 1) ≤
      2 + BD X + BD X * (B_M X + BD X + 1) by have := Nat.mul_le_mul hD (show M_bits + (d₀ + dS) + 1 ≤ B_M X + BD X + 1 by omega); omega)
  have hSzAdd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hSz 1) hMX) hD
  have ht2 := Nat.mul_le_mul hDep (Nat.add_le_add_left (Nat.mul_le_mul hDeg hSzAdd) 2)
  dsimp only [B_p]; omega

end PrecisionBounds

/-! ## Section 3: Bose–Mesner Identities, Involution Sign, and `paPOmega2fMProjDataP` Specs -/

section BoseMesnerAndData

/-- Nonnegativity and natural-number Bose–Mesner dimension identities for `PΩ^ε_{2m₀}(q)`
(`m₀ ≥ 5`, `q ≥ 2`, `ε ∈ {1, -1}`): `D = d₀ + d_S` and `2 * d_S + d₀ = |S|`. -/
theorem orth_dim_nonneg_and_nat_identities {m₀ q : ℕ} {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hm : 5 ≤ m₀) (hq : 2 ≤ q) :
    0 ≤ orthD0 m₀ q ε ∧ 0 ≤ orthDS m₀ q ε ∧ 0 ≤ orthSCard m₀ q ε ∧ 0 ≤ orthD m₀ q ∧
    (orthD m₀ q).toNat = (orthD0 m₀ q ε).toNat + (orthDS m₀ q ε).toNat ∧
    2 * (orthDS m₀ q ε).toNat + (orthD0 m₀ q ε).toNat = (orthSCard m₀ q ε).toNat := by
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by omega
  have hq1_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have hq_add_pos : (0 : ℤ) < (q : ℤ) + 1 := by omega
  have hq2_pos : (0 : ℤ) < (q : ℤ) ^ 2 - 1 := by nlinarith
  have hpow_ge : ∀ k : ℕ, 1 ≤ k → (2 : ℤ) ≤ (q : ℤ) ^ k := fun k hk => by
    calc (2 : ℤ) = 2 ^ 1 := by ring
      _ ≤ (q : ℤ) ^ 1 := by simp [hq2]
      _ ≤ (q : ℤ) ^ k := pow_le_pow_right₀ (by omega) hk
  have h1 : 0 ≤ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) - ε) := by
    have ha := hpow_ge m₀ (by omega); have hb := hpow_ge (m₀ - 1) (by omega)
    rcases hε with rfl | rfl <;> exact mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (q : ℤ) * ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) := by
    have ha := hpow_ge m₀ (by omega); have hb := hpow_ge (m₀ - 2) (by omega)
    rcases hε with rfl | rfl <;> exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
  have h3 : 0 ≤ ((q : ℤ) ^ m₀ - ε) * ((q : ℤ) ^ (m₀ - 1) + ε) := by
    have ha := hpow_ge m₀ (by omega); have hb := hpow_ge (m₀ - 1) (by omega)
    rcases hε with rfl | rfl <;> exact mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (q : ℤ) ^ (2 * m₀) - 1 := by have := hpow_ge (2 * m₀) (by omega); omega
  have hd0_nn : 0 ≤ orthD0 m₀ q ε := Int.ediv_nonneg h1 hq_add_pos.le
  have hds_nn : 0 ≤ orthDS m₀ q ε := Int.ediv_nonneg h2 hq2_pos.le
  have hS_nn : 0 ≤ orthSCard m₀ q ε := Int.ediv_nonneg h3 hq1_pos.le
  have hD_nn : 0 ≤ orthD m₀ q := Int.ediv_nonneg h4 hq2_pos.le
  obtain ⟨hid1, hid2⟩ := orth_dim_identities m₀ q ε hε (by omega) hq
  refine ⟨hd0_nn, hds_nn, hS_nn, hD_nn, ?_, ?_⟩ <;> omega

/-- **Involution determinant from trace via idempotent splitting**:
if `Q : Matrix (Fin d₀) (Fin d₀) ℂ` satisfies `Q * Q = 1` and `Q.trace = (trW : ℂ)` where
`2 ∣ (d₀ - trW)` and `((d₀ - trW) / 2) % 2 = 1`, then `Q.det = -1`. -/
theorem involution_det_eq_neg_one_of_trace {d₀ : ℕ} (Q : Matrix (Fin d₀) (Fin d₀) ℂ)
    (hinv : Q * Q = 1) {trW : ℤ} (htr : Q.trace = (trW : ℂ))
    (hdvd : (2 : ℤ) ∣ ((d₀ : ℤ) - trW)) (hodd : (((d₀ : ℤ) - trW) / 2) % 2 = 1) :
    Q.det = -1 := by
  classical
  let T : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) := Matrix.toLin' Q
  let Pplus : Matrix (Fin d₀) (Fin d₀) ℂ := ((1 / 2 : ℂ) • (1 + Q))
  let Pminus : Matrix (Fin d₀) (Fin d₀) ℂ := ((1 / 2 : ℂ) • (1 - Q))
  have hsum : Pplus + Pminus = 1 := by
    simp only [Pplus, Pminus, ← smul_add, add_add_sub_cancel, ← two_smul ℂ (1 : Matrix (Fin d₀) (Fin d₀) ℂ),
      smul_smul]; norm_num
  have hpp : Pplus * Pplus = Pplus := by
    dsimp only [Pplus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hinv]
    rw [show (1 : Matrix (Fin d₀) (Fin d₀) ℂ) + Q + (Q + 1) = (2 : ℂ) • (1 + Q) by
      ext i j; simp; ring, smul_smul]; norm_num
  have hpm : Pplus * Pminus = 0 := by
    dsimp only [Pplus, Pminus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hinv]
    rw [show (1 : Matrix (Fin d₀) (Fin d₀) ℂ) - Q + (Q - 1) = 0 by ext i j; simp, smul_zero]
  have hQp : Q * Pplus = Pplus := by
    simp only [Pplus, Matrix.mul_smul, mul_add, mul_one, hinv, add_comm]
  have hQm : Q * Pminus = -Pminus := by
    simp only [Pminus, Matrix.mul_smul, mul_sub, mul_one, hinv, ← smul_neg, neg_sub]
  let Vp : Submodule ℂ (Fin d₀ → ℂ) := LinearMap.range (Matrix.toLin' Pplus)
  let Vm : Submodule ℂ (Fin d₀ → ℂ) := LinearMap.range (Matrix.toLin' Pminus)
  have hcompl : IsCompl Vp Vm := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun v ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · rw [Submodule.mem_bot ℂ]
      have h1 : Matrix.toLin' Pplus v = v := by
        rw [← hu]; change (Pplus *ᵥ (Pplus *ᵥ u)) = Pplus *ᵥ u; rw [Matrix.mulVec_mulVec, hpp]
      have h2 : Matrix.toLin' Pplus v = 0 := by
        rw [← hw]; change (Pplus *ᵥ (Pminus *ᵥ w)) = 0; rw [Matrix.mulVec_mulVec, hpm, Matrix.zero_mulVec]
      exact h1.symm.trans h2
    · exact Submodule.mem_sup.2 ⟨Matrix.toLin' Pplus v, ⟨v, rfl⟩, Matrix.toLin' Pminus v, ⟨v, rfl⟩, by
        change Pplus *ᵥ v + Pminus *ᵥ v = v; rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]⟩
  let eCompl : (Vp × Vm) ≃ₗ[ℂ] (Fin d₀ → ℂ) := Submodule.prodEquivOfIsCompl Vp Vm hcompl
  let b := ((Module.finBasis ℂ Vp).prod (Module.finBasis ℂ Vm)).map eCompl
  have hT_inl : ∀ i : Fin (Module.finrank ℂ Vp), T (b (Sum.inl i)) = b (Sum.inl i) := fun i => by
    have hmem : b (Sum.inl i) ∈ Vp := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply]
      change ((Module.finBasis ℂ Vp i : Fin d₀ → ℂ) + 0) ∈ Vp; rw [add_zero]
      exact (Module.finBasis ℂ Vp i).2
    obtain ⟨u, hu⟩ := hmem
    change Q *ᵥ (b (Sum.inl i)) = b (Sum.inl i)
    rw [← hu]; change Q *ᵥ (Pplus *ᵥ u) = Pplus *ᵥ u; rw [Matrix.mulVec_mulVec, hQp]
  have hT_inr : ∀ j : Fin (Module.finrank ℂ Vm), T (b (Sum.inr j)) = -b (Sum.inr j) := fun j => by
    have hmem : b (Sum.inr j) ∈ Vm := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
      change ((0 : Fin d₀ → ℂ) + (Module.finBasis ℂ Vm j : Fin d₀ → ℂ)) ∈ Vm; rw [zero_add]
      exact (Module.finBasis ℂ Vm j).2
    obtain ⟨w, hw⟩ := hmem
    change Q *ᵥ (b (Sum.inr j)) = -(b (Sum.inr j))
    rw [← hw]; change Q *ᵥ (Pminus *ᵥ w) = -(Pminus *ᵥ w); rw [Matrix.mulVec_mulVec, hQm, Matrix.neg_mulVec]
  let diagVals : Fin (Module.finrank ℂ Vp) ⊕ Fin (Module.finrank ℂ Vm) → ℂ :=
    Sum.elim (fun _ => 1) (fun _ => -1)
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal diagVals := by
    ext r s
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases s with
    | inl i =>
      rw [hT_inl i, b.repr_self]
      by_cases hrs : r = Sum.inl i
      · subst hrs; simp [diagVals]
      · simp [hrs]
    | inr j =>
      rw [hT_inr j, map_neg, b.repr_self, Finsupp.neg_apply]
      by_cases hrs : r = Sum.inr j
      · subst hrs; simp [diagVals]
      · simp [hrs]
  have hdim_sum : Module.finrank ℂ Vp + Module.finrank ℂ Vm = d₀ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h.symm
  have htr_eq : Q.trace = (Module.finrank ℂ Vp : ℂ) - (Module.finrank ℂ Vm : ℂ) := by
    have h1 : Q.trace = LinearMap.trace ℂ (Fin d₀ → ℂ) T := (Matrix.trace_toLin'_eq Q).symm
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ b T, hmat, Matrix.trace_diagonal, Fintype.sum_sum_type]
    simp [diagVals, sub_eq_add_neg]
  have hdet_eq : Q.det = (-1 : ℂ) ^ Module.finrank ℂ Vm := by
    have h1 : Q.det = LinearMap.det T := (LinearMap.det_toLin' Q).symm
    rw [h1, ← LinearMap.det_toMatrix b T, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [diagVals]
  have hvm_z : (2 : ℤ) * (Module.finrank ℂ Vm : ℤ) = (d₀ : ℤ) - trW := by
    have hC : ((2 * Module.finrank ℂ Vm : ℤ) : ℂ) = (((d₀ : ℤ) - trW : ℤ) : ℂ) := by
      push_cast; have hdC : (Module.finrank ℂ Vp : ℂ) + (Module.finrank ℂ Vm : ℂ) = (d₀ : ℂ) := by exact_mod_cast hdim_sum
      rw [← htr, htr_eq, ← hdC]; ring
    exact Int.cast_injective hC
  have hvm_eq : Module.finrank ℂ Vm = (((d₀ : ℤ) - trW) / 2).toNat := by omega
  rw [hdet_eq, hvm_eq]
  exact neg_one_pow_toNat_of_mod_two_eq_one (by omega) hodd

/-- **Combined Tier 0 `PΩ^ε_{2m₀}(2^f)` setup theorem**:
`|S_pts|^10 < k * |H|` (`k ≤ 6`) with `H ≤ PΓO(𝔽_{2^f}^{2m₀}, Q)` forces `5 ≤ m₀`
(ruling out `PΩ_8^+(2^f)` triality), gives exact Bose–Mesner dimension identities, even
transvection cycle parity on `S`, and odd `(-1)`-eigenvalue multiplicity (`Q.det = -1`) on `W_θ`. -/
theorem paPOmega2f_m0_ge_five_and_boseMesner {f m₀ : ℕ} (hf : 1 ≤ f) (hm : 2 ≤ m₀)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (Q : QuadraticForm (GaloisField 2 f) (Fin (2 * m₀) → GaloisField 2 f))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField 2 f) (Fin (2 * m₀) → GaloisField 2 f))))
    (hH : H ≤ PGammaO (GaloisField 2 f) (Fin (2 * m₀) → GaloisField 2 f) Q)
    {k : ℕ} (hk : k ≤ 6)
    (hcard : Nat.card {P : ℙ (GaloisField 2 f) (Fin (2 * m₀) → GaloisField 2 f) //
        Q P.rep = 0} ^ 10 < k * Nat.card H) :
    let q := 2 ^ f
    let d0 := orthD0 m₀ q ε
    let trW : ℤ := ((q : ℤ) ^ (2 * m₀ - 2) - 1) / ((q : ℤ) + 1)
    5 ≤ m₀ ∧
    (orthD m₀ q).toNat = d0.toNat + (orthDS m₀ q ε).toNat ∧
    2 * (orthDS m₀ q ε).toNat + d0.toNat = (orthSCard m₀ q ε).toNat ∧
    (4 : ℤ) ∣ (q : ℤ) ^ (m₀ - 1) * ((q : ℤ) ^ (m₀ - 1) + ε) ∧
    (2 : ℤ) ∣ (d0 - trW) ∧ ((d0 - trW) / 2) % 2 = 1 ∧
    ∀ (M_W : Matrix (Fin d0.toNat) (Fin d0.toNat) ℂ),
      M_W * M_W = 1 → M_W.trace = (trW : ℂ) → M_W.det = -1 := by
  intro q d0 trW
  have hm5 : 5 ≤ m₀ := m0_ge_five_of_card_orth_gt_pow10 hf hm Q hQ H hH hk hcard
  have hq2 : 2 ≤ q := by simpa [q] using Nat.le_self_pow (by omega : f ≠ 0) 2
  have hq_dvd : 2 ∣ q := dvd_pow_self 2 (by omega : f ≠ 0)
  obtain ⟨hd0_nn, -, -, -, hD_nat, hS_nat⟩ := orth_dim_nonneg_and_nat_identities hε hm5 hq2
  have heven := transvection_on_S_even_cycles (m₀ := m₀) (q := q) ε hε hq_dvd (Or.inl (by omega))
  obtain ⟨-, hdvd, -, hodd⟩ := wtheta_trace_and_odd_mult m₀ q ε hε hq_dvd (Or.inl (by omega))
  have hd0_cast : (d0.toNat : ℤ) = d0 := Int.toNat_of_nonneg hd0_nn
  refine ⟨hm5, hD_nat, hS_nat, heven, hdvd, hodd, fun M_W hinv htr =>
    involution_det_eq_neg_one_of_trace M_W hinv htr (by rwa [hd0_cast]) (by rwa [hd0_cast])⟩

/-- Soundness of `paPOmega2fMProjDataP`: `some data` certifies all structural dimensions,
`5 ≤ data.m₀`, `data.prec = paPOmega2fPrecBound ...`, odd Dickson rank `rank_2(I + M) % 2 = 1`,
and the Bose–Mesner odd `(-1)`-multiplicity on `W_θ`. -/
theorem paPOmega2fMProjDataP_sound (O : GOracle) {n m₀ q : ℕ} {ε : ℤ}
    {ψ : List ℤ} {B₁ : List (List ℤ)} {Wθ : List (List (List ℤ))} {VS : List (List ℤ)}
    {pts : List (SLP n)} {z₀ : List ℤ} {yApprox : List (ℚ × ℚ)} {M_bits : ℕ}
    {transvMat : List (List Bool)} {data : POmega2fMProjData n}
    (hrun : (paPOmega2fMProjDataP m₀ q ε ψ B₁ Wθ VS pts z₀ yApprox M_bits transvMat).run O = some data) :
    data.m₀ = m₀ ∧ data.q = q ∧ data.ε = ε ∧
    5 ≤ data.m₀ ∧ 2 ≤ data.q ∧ 2 ∣ data.q ∧ (data.ε = 1 ∨ data.ε = -1) ∧
    1 ≤ data.ψ.length ∧ data.B₁.length = data.d₀ + data.dS ∧
    data.Wθ.length = data.d₀ ∧ data.VS.length = data.dS ∧
    data.d₀ = (orthD0 data.m₀ data.q data.ε).toNat ∧
    data.dS = (orthDS data.m₀ data.q data.ε).toNat ∧
    data.S = (orthSCard data.m₀ data.q data.ε).toNat ∧
    data.prec = paPOmega2fPrecBound data.d₀ data.dS data.S data.M_bits data.ψ data.B₁ data.Wθ data.VS ∧
    (transvMat.length = 2 * m₀ → (∀ r ∈ transvMat, r.length = 2 * m₀) →
      let M : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) (ZMod 2) :=
        fun i j => if (transvMat.getD i.1 []).getD j.1 false then 1 else 0
      ((1 + M).rank : ℕ) % 2 = 1) := by
  unfold paPOmega2fMProjDataP at hrun
  simp only [Prog.run_bind] at hrun
  split_ifs at hrun with hcond
  · simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm5, hq2⟩, hqeven⟩, hε⟩, hψ1⟩, hB1⟩, hWθ⟩, hVS⟩, hDodd⟩ := hcond
    refine ⟨rfl, rfl, rfl, hm5, hq2, Nat.dvd_of_mod_eq_zero hqeven, hε, hψ1, hB1, hWθ, hVS,
      rfl, rfl, rfl, rfl, fun hrows hcols => ?_⟩
    have hev := o6mDicksonRank2Mod2P_eval O (2 * m₀) transvMat hrows hcols
    rw [hDodd] at hev; exact of_decide_eq_true hev.symm
  · simp at hrun

/-- Completeness of `paPOmega2fMProjDataP`: valid `PΩ^ε_{2m₀}(2^f)` data (`m₀ ≥ 5`) with an odd
Dickson-rank witness matrix `transvMat` always returns `some data`. -/
theorem paPOmega2fMProjDataP_complete (O : GOracle) {n m₀ q : ℕ} {ε : ℤ}
    (hm5 : 5 ≤ m₀) (hq2 : 2 ≤ q) (hqeven : 2 ∣ q) (hε : ε = 1 ∨ ε = -1)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = (orthD0 m₀ q ε).toNat + (orthDS m₀ q ε).toNat)
    (hWθ : Wθ.length = (orthD0 m₀ q ε).toNat) (hVS : VS.length = (orthDS m₀ q ε).toNat)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (transvMat : List (List Bool)) (hrows : transvMat.length = 2 * m₀)
    (hcols : ∀ r ∈ transvMat, r.length = 2 * m₀)
    (hodd : let M : Matrix (Fin (2 * m₀)) (Fin (2 * m₀)) (ZMod 2) :=
      fun i j => if (transvMat.getD i.1 []).getD j.1 false then 1 else 0
      ((1 + M).rank : ℕ) % 2 = 1) :
    ∃ data, (paPOmega2fMProjDataP m₀ q ε ψ B₁ Wθ VS pts z₀ yApprox M_bits transvMat).run O = some data := by
  have hdick : (o6mDicksonRank2Mod2P (2 * m₀) transvMat).run O = true := by
    rw [o6mDicksonRank2Mod2P_eval O (2 * m₀) transvMat hrows hcols, decide_eq_true hodd]
  unfold paPOmega2fMProjDataP; simp only [Prog.run_bind, hdick]
  have hcond : (decide (5 ≤ m₀) && decide (2 ≤ q) && (q % 2 == 0) && (ε == 1 || ε == -1) &&
      decide (1 ≤ ψ.length) && (B₁.length == (orthD0 m₀ q ε).toNat + (orthDS m₀ q ε).toNat) &&
      (Wθ.length == (orthD0 m₀ q ε).toNat) && (VS.length == (orthDS m₀ q ε).toNat) && true) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, and_true]
    exact ⟨⟨⟨⟨⟨⟨⟨hm5, hq2⟩, Nat.mod_eq_zero_of_dvd hqeven⟩, hε⟩, hψ⟩, hB₁⟩, hWθ⟩, hVS⟩
  simp only [hcond, ↓reduceIte, Prog.run_pure']; exact ⟨_, rfl⟩

/-- Uniform `PolyB` cost bound for `paPOmega2fMProjDataP`. -/
theorem paPOmega2fMProjDataP_cost {O : GOracle} (hO : Level0Spec O)
    {B_m₀ B_S B_r B_mat : ℕ → ℕ}
    (hm₀ : PolyB B_m₀) (hS : PolyB B_S) (hr : PolyB B_r) (hmat : PolyB B_mat) :
    ∃ K : ℕ, ∀ (X n m₀ q : ℕ) (ε : ℤ) (ψ : List ℤ)
      (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
      (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
      (transvMat : List (List Bool)),
      m₀ ≤ B_m₀ X → (orthSCard m₀ q ε).toNat ≤ B_S X →
      ψ.length ≤ B_r X → B₁.length ≤ B_S X → Wθ.length ≤ B_S X → VS.length ≤ B_S X →
      ringEntryConstBits (mProjRingEntries ψ.length (orthSCard m₀ q ε).toNat B₁ Wθ VS) ≤ B_mat X →
      (paPOmega2fMProjDataP m₀ q ε ψ B₁ Wθ VS pts z₀ yApprox M_bits transvMat).cost O ≤
        K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := by
    have := hK₀ (.prim .step); simpa [Query.size, PrimOp.size] using this
  let G : ℕ → ℕ := fun X =>
    ((2 * B_m₀ X) ^ 3 + 1) * (K₀ * 3 ^ K₀) +
      (B_r X + 4 * B_S X + B_mat X + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB G := by dsimp only [G]; polyB_auto
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun X n m₀ q ε ψ B₁ Wθ VS pts z₀ yApprox M_bits transvMat hmX hSX hrX hB1X hWθX hVSX hcbX => ?_⟩
  unfold paPOmega2fMProjDataP; dsimp only; rw [Prog.cost_bind, Prog.cost_bind]
  have hc1 : (o6mDicksonRank2Mod2P (2 * m₀) transvMat).cost O ≤ ((2 * B_m₀ X) ^ 3 + 1) * (K₀ * 3 ^ K₀) :=
    (o6mDicksonRank2Mod2P_cost O (2 * m₀) transvMat).trans
      (Nat.mul_le_mul (by have := Nat.pow_le_pow_left (show 2 * m₀ ≤ 2 * B_m₀ X by omega) 3; omega) hstep)
  have hc2 : (stepsP (ψ.length + B₁.length + Wθ.length + VS.length + (orthSCard m₀ q ε).toNat +
      ringEntryConstBits (mProjRingEntries ψ.length (orthSCard m₀ q ε).toNat B₁ Wθ VS) + 1)).cost O ≤
      (B_r X + 4 * B_S X + B_mat X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  split_ifs <;> simp only [Prog.cost_pure', add_zero] <;> exact (Nat.add_le_add hc1 hc2).trans (hK X)

end BoseMesnerAndData

/-! ## Section 4: Direct Corollaries of `OuterShared.Tschirnhaus.mProjTschirnhausP_*` -/

section DicksonSLPCorollaries

/-- **`PΩ^ε_{2m₀}(2^f)`-invariance** of every component SLP produced by `paPOmega2fDicksonSLPP`
(direct corollary of `OuterShared.Tschirnhaus.mProjTschirnhausP_invariant`). -/
theorem paPOmega2fDicksonSLPP_invariant {n : ℕ} (O : GOracle) (data : POmega2fMProjData n)
    (hψ : 1 ≤ data.ψ.length) (hB₁_len : data.B₁.length = data.d₀ + data.dS)
    (hWθ_len : data.Wθ.length = data.d₀) (hVS_len : data.VS.length = data.dS)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (data.pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (data.pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ : ∀ a t, mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α a (π_S⁻¹ t) =
      (Q * mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α) a t)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    ∀ F ∈ (paPOmega2fDicksonSLPP data).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x :=
  mProjTschirnhausP_invariant O data.ψ hψ data.B₁ data.Wθ data.VS hB₁_len hWθ_len hVS_len
    data.pts data.z₀ data.yApprox data.prec α hα hlin π_n π_S hpts_eqv L Q R hB₁ hWθ hVS hS_even hQ_one

/-- **`O^ε_{2m₀}(2^f) \ Ω^ε_{2m₀}(2^f)`-anti-invariance** of every component SLP produced by
`paPOmega2fDicksonSLPP` (direct corollary of `OuterShared.Tschirnhaus.mProjTschirnhausP_antiinvariant`). -/
theorem paPOmega2fDicksonSLPP_antiinvariant {n : ℕ} (O : GOracle) (data : POmega2fMProjData n)
    (hψ : 1 ≤ data.ψ.length) (hB₁_len : data.B₁.length = data.d₀ + data.dS)
    (hWθ_len : data.Wθ.length = data.d₀) (hVS_len : data.VS.length = data.dS)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (data.pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (data.pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ : ∀ a t, mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α a (π_S⁻¹ t) =
      (Q * mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α) a t)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    ∀ F ∈ (paPOmega2fDicksonSLPP data).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x :=
  mProjTschirnhausP_antiinvariant O data.ψ hψ data.B₁ data.Wθ data.VS hB₁_len hWθ_len hVS_len
    data.pts data.z₀ data.yApprox data.prec α hα hlin π_n π_S hpts_eqv L Q R hB₁ hWθ hVS hS_even hQ_neg

/-- **Transvection anti-invariance via `wtheta_trace_and_odd_mult`**: for `data` validated by
`paPOmega2fMProjDataP`, any involution `Q` on `W_θ` with spherical trace
`((q^(2m₀ - 2) - 1) / (q + 1))` automatically satisfies `Q.det = -1`, making every component SLP
in `(paPOmega2fDicksonSLPP data).run O |>.2` anti-invariant. -/
theorem paPOmega2fDicksonSLPP_transvection_antiinvariant {n : ℕ} (O : GOracle)
    (data : POmega2fMProjData n)
    (hm5 : 5 ≤ data.m₀) (hq2 : 2 ≤ data.q) (hqeven : 2 ∣ data.q) (hε : data.ε = 1 ∨ data.ε = -1)
    (hd0_eq : data.d₀ = (orthD0 data.m₀ data.q data.ε).toNat)
    (hψ : 1 ≤ data.ψ.length) (hB₁_len : data.B₁.length = data.d₀ + data.dS)
    (hWθ_len : data.Wθ.length = data.d₀) (hVS_len : data.VS.length = data.dS)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (data.pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (data.pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ : ∀ a t, mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α a (π_S⁻¹ t) =
      (Q * mProjWθMat (K := ℂ) data.ψ.length data.d₀ data.S data.Wθ α) a t)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_inv : Q * Q = 1)
    (hQ_tr : Q.trace = ((((data.q : ℤ) ^ (2 * data.m₀ - 2) - 1) / ((data.q : ℤ) + 1) : ℤ) : ℂ)) :
    ∀ F ∈ (paPOmega2fDicksonSLPP data).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x := by
  obtain ⟨hd0_nn, -, -, -, -, -⟩ := orth_dim_nonneg_and_nat_identities hε hm5 hq2
  obtain ⟨-, hdvd, -, hodd⟩ := wtheta_trace_and_odd_mult data.m₀ data.q data.ε hε hqeven (Or.inl (by omega))
  have hd0_cast : (data.d₀ : ℤ) = orthD0 data.m₀ data.q data.ε := by rw [hd0_eq, Int.toNat_of_nonneg hd0_nn]
  have hQ_neg : Q.det = -1 :=
    involution_det_eq_neg_one_of_trace Q hQ_inv hQ_tr (hd0_cast ▸ hdvd) (hd0_cast ▸ hodd)
  exact paPOmega2fDicksonSLPP_antiinvariant O data hψ hB₁_len hWθ_len hVS_len α hα hlin
    π_n π_S hpts_eqv L Q R hB₁ hWθ hVS hS_even hQ_neg

/-- **Dyadic non-vanishing** of `paPOmega2fDicksonSLPP` (direct corollary of
`OuterShared.Tschirnhaus.mProjTschirnhausP_nonvanishing_dyadic`, automatically discharging the
working-precision condition from `paPOmega2fPrecBound_ge`). -/
theorem paPOmega2fDicksonSLPP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (data : POmega2fMProjData n)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (hprec : paPOmega2fPrecBound data.d₀ data.dS data.S data.M_bits data.ψ data.B₁ data.Wθ data.VS ≤ data.prec)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList data.ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjMatrix (mProjB1Mat (data.d₀ + data.dS) data.S data.B₁)
      (mProjWθMat data.ψ.length data.d₀ data.S data.Wθ α)
      (mProjVSMat data.dS data.S data.VS) (fun s => (data.z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin data.S, u ≠ v →
      toC (data.yApprox.getD u.1 (0, 0)) ≠ toC (data.yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin data.S, ‖toC ((lagrangeCoeffsQ
      ((List.range data.S).map fun s => data.yApprox.getD s (0, 0))
      ((List.range data.S).map fun s => data.z₀.getD s 0)).getD k.1 (0, 0))‖ ≤ (2 : ℝ) ^ data.M_bits)
    (hy_norm : ∀ s : Fin data.S, ‖toC (data.yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ data.M_bits)
    (hy_ex_norm : ∀ s : Fin data.S, ‖(data.pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ data.M_bits)
    (hy_approx : ∀ s : Fin data.S,
      ‖toC (data.yApprox.getD s.1 (0, 0)) - (data.pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ (-(data.prec : ℤ))) :
    let res := (paPOmega2fDicksonSLPP data).run O
    res.1.length = data.S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (data.d₀ + data.dS : ℤ)) ∧
      ∃ j < data.ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 :=
  mProjTschirnhausP_nonvanishing_dyadic hO data.ψ hψ data.B₁ data.Wθ data.VS hB₁ hWθ hVS
    data.pts data.z₀ data.yApprox data.prec data.M_bits α hα hirr ℓ hz₀ hdist hc_norm hy_norm
    hy_ex_norm hy_approx fun G hG =>
      (paPOmega2fPrecBound_ge data.ψ hψ data.B₁ data.Wθ data.VS hB₁ hWθ hVS G hG).trans hprec

/-- **Explicit polynomial SLP measure bounds** for every `F ∈ (paPOmega2fDicksonSLPP data).run O |>.2`
(direct corollary of `OuterShared.Tschirnhaus.mProjTschirnhausP_measure_le`). -/
theorem paPOmega2fDicksonSLPP_measure_le {n : ℕ} (O : GOracle) (data : POmega2fMProjData n)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS) :
    let D := data.d₀ + data.dS; let rr := data.ψ.length; let Bψ := (data.ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * data.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range data.S).map fun s => (data.pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range data.S).map fun s => ((data.pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range data.S).map fun s => (data.pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := data.S * (2 * data.S + 3) + 1; let Dz := (2 * data.S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + data.S * (hG + 2)) + Gbase + 1
    ∀ F ∈ (paPOmega2fDicksonSLPP data).run O |>.2,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + data.S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + data.S * (hG + 2)) + (ptsCB + data.S * (data.S * bitLen (D : ℤ) + 2 * data.S + 6)) +
        (Gbase + ringEntryConstBits (mProjRingEntries rr data.S data.B₁ data.Wθ data.VS) + Bψ * Gbase) + 2 :=
  mProjTschirnhausP_measure_le O data.ψ hψ data.B₁ data.Wθ data.VS hB₁ hWθ hVS
    data.pts data.z₀ data.yApprox data.prec

/-- **Uniform `PolyB` cost bound** for `paPOmega2fDicksonSLPP` (direct corollary of
`OuterShared.Tschirnhaus.mProjTschirnhausP_cost` combined with `paPOmega2fPrecBound_polyB`). -/
theorem paPOmega2fDicksonSLPP_cost {O : GOracle} (hO : Level0Spec O)
    {B_d₀ B_dS B_S B_M B_r B_mat B_pts B_z B_y : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S) (hM : PolyB B_M) (hr : PolyB B_r)
    (hmat : PolyB B_mat) (hpts : PolyB B_pts) (hz : PolyB B_z) (hy : PolyB B_y) :
    ∃ K : ℕ, ∀ (X n : ℕ) (data : POmega2fMProjData n),
      1 ≤ data.ψ.length → data.B₁.length = data.d₀ + data.dS →
      data.Wθ.length = data.d₀ → data.VS.length = data.dS →
      data.prec ≤ paPOmega2fPrecBound data.d₀ data.dS data.S data.M_bits data.ψ data.B₁ data.Wθ data.VS →
      data.d₀ ≤ B_d₀ X → data.dS ≤ B_dS X → data.S ≤ B_S X → data.M_bits ≤ B_M X →
      data.ψ.length ≤ B_r X → (data.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjRingEntries data.ψ.length data.S data.B₁ data.Wθ data.VS) ≤ B_mat X →
      (data.pts.map SLP.size).sum ≤ B_pts X →
      (data.z₀.map bitLen).foldr max 1 ≤ B_z X →
      (data.yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (paPOmega2fDicksonSLPP data).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨B_p, hBp, hBp_le⟩ := paPOmega2fPrecBound_polyB hd₀ hdS hS hM hr hmat
  obtain ⟨K, hK⟩ := mProjTschirnhausP_cost hO hd₀ hdS hS hr hmat hpts hz hy hBp
  exact ⟨K, fun X n data hψ hB₁ hWθ hVS hprec hd0X hdSX hSX hMX hrX hψX hcbX hptsX hzX hyX =>
    hK X n data.d₀ data.dS data.S data.ψ data.B₁ data.Wθ data.VS data.pts data.z₀ data.yApprox
      data.prec hψ hB₁ hWθ hVS hd0X hdSX hSX hrX hψX hcbX hptsX hzX hyX
      (hprec.trans (hBp_le X data.d₀ data.dS data.S data.M_bits data.ψ data.B₁ data.Wθ data.VS
        hd0X hdSX hSX hMX hrX hψX hcbX))⟩

end DicksonSLPCorollaries

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

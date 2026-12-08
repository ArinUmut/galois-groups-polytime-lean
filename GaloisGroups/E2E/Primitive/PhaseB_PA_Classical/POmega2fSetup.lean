import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.OuterShared.Tschirnhaus
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Bridge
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
2. Direct delegation `paPOmega2fDicksonSLPP` to `OuterShared.Tschirnhaus.mProjTschirnhausP`,
   together with its compatibility shadow `POmega2fMProjData.toOrth2fKSNData`.
3. Direct hook to the verified `K_{SN}`-coupled `OuterShared.Orth2fKSN.Bridge` API:
   * `paPOmega2fKSNBuildP` (`orth2fKSNBuildP` with `5 ≤ m₀` guard),
   * `paPOmega2fKSNDicksonSLPP` (`orth2fKSNDicksonSLPP`), with `_eval`, `_invariant`,
     `_antiinvariant`, `_nonvanishing_dyadic`, `_measure_le`, and `_cost`,
   * `O6mBaseData` / `O4mGramData` / inductive reduction wrappers from `Orth2fKSN.{Bridge,Induction}`.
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

/-- The `Orth2fKSN` shadow of a `POmega2fMProjData`: the shared even-characteristic orthogonal
bridge data (`OuterShared.Orth2fKSN.Defs`) carrying the same Bose–Mesner dimensions
`d₀, d_S, |S|`, the same cyclotomic modulus `ψ`, the same `M_proj` blocks `B₁, Wθ, VS` and the same
Tschirnhaus point `z₀`. The `K_{SN}` coupling is trivial here (`N₁ = 1`, identity transversal
action); the plain `M_proj` circuit of `paPOmega2fDicksonSLPP` is not the `K_{SN}`-coupled one, see
`ksnCoeff_one_trivial` and `paPOmega2fDicksonSLPP_migration_obstruction`. -/
def POmega2fMProjData.toOrth2fKSNData {n : ℕ} (data : POmega2fMProjData n) :
    OuterShared.Orth2fKSN.Orth2fKSNData where
  m₀ := data.m₀
  q := data.q
  ε := data.ε
  d₀ := data.d₀
  dS := data.dS
  S := data.S
  N₁ := 1
  n1Vecs := []
  transvAct := fun _ s => s
  ψ := data.ψ
  B₁ := data.B₁
  Wθ := data.Wθ
  VS := data.VS
  z₀ := data.z₀

section ComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fPrecBound
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fMProjDataP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fDicksonSLPP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.POmega2fMProjData.toOrth2fKSNData
end ComputabilityChecks

end ComputableDefs

/-! ## Section 2: Working Precision Monotonicity, Sufficiency, and `PolyB` Bounds -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section PrecisionBounds

/-- Monotonicity of `mProjTschirnhausPrecBound` in `(P_size, P_deg, P_depth)`.

Re-export of `OuterShared.Orth2fKSN.mProjTschirnhausPrecBound_mono`; the proof lives in
`Orth2fKSN/BoseMesner.lean` and the name is kept for the `PA` precision-bound API. -/
theorem mProjTschirnhausPrecBound_mono {D S M_bits s₁ s₂ d₁ d₂ h₁ h₂ : ℕ}
    (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) (hh : h₁ ≤ h₂) :
    mProjTschirnhausPrecBound D S M_bits s₁ d₁ h₁ ≤
      mProjTschirnhausPrecBound D S M_bits s₂ d₂ h₂ :=
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.mProjTschirnhausPrecBound_mono hs hd hh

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
`2 ∣ (d₀ - trW)` and `((d₀ - trW) / 2) % 2 = 1`, then `Q.det = -1`.

Re-export of `OuterShared.Orth2fKSN.involution_det_eq_neg_one_of_trace`; the idempotent-splitting
proof lives in `Orth2fKSN/BoseMesner.lean` and the name is kept for the `PA` `W_θ` API. -/
theorem involution_det_eq_neg_one_of_trace {d₀ : ℕ} (Q : Matrix (Fin d₀) (Fin d₀) ℂ)
    (hinv : Q * Q = 1) {trW : ℤ} (htr : Q.trace = (trW : ℂ))
    (hdvd : (2 : ℤ) ∣ ((d₀ : ℤ) - trW)) (hodd : (((d₀ : ℤ) - trW) / 2) % 2 = 1) :
    Q.det = -1 :=
  GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.involution_det_eq_neg_one_of_trace
    Q hinv htr hdvd hodd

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

/-! ## Section 6: Bridge to the shared `Orth2fKSN` data (`OuterShared.Orth2fKSN.Defs`) -/
section Orth2fKSNBridge

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_m0 {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.m₀ = data.m₀ := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_q {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.q = data.q := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_d0 {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.d₀ = data.d₀ := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_dS {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.dS = data.dS := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_S {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.S = data.S := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_psi {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.ψ = data.ψ := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_N1 {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.N₁ = 1 := rfl

@[simp] theorem POmega2fMProjData.toOrth2fKSNData_z0 {n : ℕ} (data : POmega2fMProjData n) :
    data.toOrth2fKSNData.z₀ = data.z₀ := rfl

/-- **`K_{SN}` coefficient at the trivial coupling**: with `N₁ = 1` and the identity transversal
action, the transvection-averaged coefficient `ksnCoeff` is the single product
`rowB s * rowW 0 m`. -/
theorem ksnCoeff_one_trivial {S : ℕ} (rowB : List ℤ) (rowW : List (List ℤ)) (s : Fin S) (m : ℕ) :
    OuterShared.ksnCoeff (fun (_ : Fin 1) (s' : Fin S) => s') rowB rowW s m =
      rowB.getD s.1 0 * (rowW.getD 0 []).getD m 0 := by
  unfold OuterShared.ksnCoeff
  rw [show (1 : ℕ) = 0 + 1 from rfl, List.finRange_succ, List.finRange_zero, List.map_nil]
  simp

/-- **Migration obstruction of the Dickson path.** The plain `M_proj` circuit used by
`paPOmega2fDicksonSLPP` reads its `W_θ`-row at the *coordinate* index `s`
(`mProjRingEntries`: `rowB s * (Wθ ++ VS) s m`), whereas the `K_{SN}`-coupled circuit of
`OuterShared.orth2fKSNDicksonSLPP` reads it at the *transvection* index
(`ksnCoeff_one_trivial`: `rowB s * Wθ 0 m`) and sums over all `N₁` transvections. The two programs
therefore compute different SLP families (`mProjTschirnhausP` vs `mProjKSNTschirnhausP`) with
different charging and precision bounds, so `paPOmega2fDicksonSLPP` cannot be definitionally
identified with `orth2fKSNDicksonSLPP`; this lemma is the exact interface where they diverge. -/
theorem paPOmega2fDicksonSLPP_migration_obstruction {n : ℕ} (data : POmega2fMProjData n)
    (s : Fin data.S) (m : ℕ) (rowB : List ℤ) (rowW : List (List ℤ)) :
    OuterShared.ksnCoeff (fun (_ : Fin 1) (s' : Fin data.S) => s') rowB rowW s m =
        rowB.getD s.1 0 * (rowW.getD 0 []).getD m 0 ∧
      (mProjRingEntries data.ψ.length data.S data.B₁ data.Wθ data.VS).length =
        data.B₁.length :=
  ⟨ksnCoeff_one_trivial rowB rowW s m, by simp [mProjRingEntries]⟩

end Orth2fKSNBridge

end Proofs

/-! ## Section 7: Direct Hook to `OuterShared.Orth2fKSN.Bridge` (`K_{SN}`-Coupled Path) -/

section Orth2fKSNDirect

open OuterShared.Orth2fKSN

/-- Validating builder for `PA PΩ^ε_{2m₀}(2^f)` (`m₀ ≥ 5`) delegating directly to
`OuterShared.Orth2fKSN.orth2fKSNBuildP`. Enforces `5 ≤ inp.m₀` in addition to the shared
`3 ≤ m₀`, even `q ≥ 2`, `ε ∈ {1, -1}`, non-empty modulus `ψ`, and matching Bose–Mesner block
dimensions. -/
def paPOmega2fKSNBuildP (inp : Orth2fInput) : GProg (Option Orth2fKSNData) := do
  if decide (5 ≤ inp.m₀) then
    orth2fKSNBuildP inp
  else
    pure none

/-- The `K_{SN}`-coupled Dickson-SLP circuit for `PA PΩ^ε_{2m₀}(2^f)`, delegating directly to
`OuterShared.Orth2fKSN.orth2fKSNDicksonSLPP`. -/
def paPOmega2fKSNDicksonSLPP {n : ℕ} (data : Orth2fKSNData) (pts : List (SLP n))
    (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) : GProg (List ℤ × List (SLP n)) :=
  orth2fKSNDicksonSLPP data pts yApprox M_bits

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fKSNBuildP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPOmega2fKSNDicksonSLPP

noncomputable section KSNBridgeProofs

/-- Soundness of `paPOmega2fKSNBuildP`: certifies `5 ≤ inp.m₀` together with all validated
`Orth2fKSNData` fields from `orth2fKSNBuildP_sound`. -/
theorem paPOmega2fKSNBuildP_sound {O : GOracle} {inp : Orth2fInput} {data : Orth2fKSNData}
    (hrun : (paPOmega2fKSNBuildP inp).run O = some data) :
    5 ≤ inp.m₀ ∧ data = orth2fKSNDataOf inp ∧ 3 ≤ inp.m₀ ∧ 2 ≤ inp.q ∧ 2 ∣ inp.q ∧
      (inp.ε = 1 ∨ inp.ε = -1) ∧ 1 ≤ inp.ψ.length ∧
      inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat ∧
      inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat := by
  unfold paPOmega2fKSNBuildP at hrun
  split_ifs at hrun with hm5
  · exact ⟨of_decide_eq_true hm5, orth2fKSNBuildP_sound hrun⟩
  · simp [Prog.run_pure'] at hrun

/-- Completeness of `paPOmega2fKSNBuildP` for `5 ≤ inp.m₀` and valid Bose–Mesner block dims. -/
theorem paPOmega2fKSNBuildP_complete {O : GOracle} (inp : Orth2fInput) (hm : 5 ≤ inp.m₀)
    (hq : 2 ≤ inp.q) (hqeven : 2 ∣ inp.q) (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hψ : 1 ≤ inp.ψ.length)
    (hB₁ : inp.B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
    (hWθ : inp.Wθ.length = (orthD0 inp.m₀ inp.q inp.ε).toNat)
    (hVS : inp.VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat) :
    ∃ data, (paPOmega2fKSNBuildP inp).run O = some data ∧ data = orth2fKSNDataOf inp := by
  obtain ⟨data, hrun⟩ :=
    orth2fKSNBuildP_complete inp (by omega) hq hqeven hε hψ hB₁ hWθ hVS
  have h5 : decide (5 ≤ inp.m₀) = true := decide_eq_true hm
  have hsound := orth2fKSNBuildP_sound hrun
  refine ⟨data, ?_, hsound.1⟩
  unfold paPOmega2fKSNBuildP
  rwa [ite_eq_left h5]

/-- Uniform `PolyB` cost bound for `paPOmega2fKSNBuildP`, wrapping `orth2fKSNBuildP_cost`. -/
theorem paPOmega2fKSNBuildP_cost {O : GOracle} (hO : Level0Spec O)
    {B_m₀ B_S B_r B_mat B_N1 : ℕ → ℕ}
    (hm₀ : PolyB B_m₀) (hS : PolyB B_S) (hr : PolyB B_r) (hmat : PolyB B_mat)
    (hN1 : PolyB B_N1) :
    ∃ K : ℕ, ∀ (X : ℕ) (inp : Orth2fInput),
      inp.m₀ ≤ B_m₀ X → (orthSCard inp.m₀ inp.q inp.ε).toNat ≤ B_S X →
      inp.ψ.length ≤ B_r X → inp.B₁.length ≤ B_S X → inp.Wθ.length ≤ B_S X →
      inp.VS.length ≤ B_S X →
      (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      ringEntryConstBits (mProjKSNRingEntries inp.ψ.length
        (orthSCard inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        inp.B₁ inp.Wθ inp.VS) ≤ B_mat X →
      (paPOmega2fKSNBuildP inp).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K, hK⟩ := orth2fKSNBuildP_cost hO hm₀ hS hr hmat hN1
  refine ⟨K, fun X inp hm0X hSX hrX hB1X hWthX hVSX hN1X hcbX => ?_⟩
  unfold paPOmega2fKSNBuildP
  split_ifs
  · exact hK X inp hm0X hSX hrX hB1X hWthX hVSX hN1X hcbX
  · simp [Prog.cost_pure']

/-- Uniform `PolyB` precision bound for the `K_{SN}`-coupled Dickson SLP. -/
theorem paPOmega2fKSNPrecBound_polyB
    {B_d₀ B_dS B_S B_N1 B_M B_r B_mat : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S)
    (hN1 : PolyB B_N1) (hM : PolyB B_M) (hr : PolyB B_r) (hmat : PolyB B_mat) :
    ∃ B_p : ℕ → ℕ, PolyB B_p ∧ ∀ (X : ℕ) (d : Orth2fKSNData) (M_bits : ℕ),
      d.d₀ ≤ B_d₀ X → d.dS ≤ B_dS X → d.S ≤ B_S X → d.N₁ ≤ B_N1 X →
      M_bits ≤ B_M X → d.ψ.length ≤ B_r X →
      (d.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS) ≤
        B_mat X →
      orth2fKSNPrecBound d M_bits ≤ B_p X :=
  orth2fKSNPrecBound_polyB hd₀ hdS hS hN1 hM hr hmat

/-- Exact evaluation of `paPOmega2fKSNDicksonSLPP` via `orth2fKSNDicksonSLPP_eval`. -/
theorem paPOmega2fKSNDicksonSLPP_eval {n : ℕ} (O : GOracle) (d : Orth2fKSNData)
    (hψ : 1 ≤ d.ψ.length) (hB₁ : d.B₁.length = d.d₀ + d.dS) (hWθ : d.Wθ.length = d.d₀)
    (hVS : d.VS.length = d.dS) (hinv : ∀ w s, d.transvAct w (d.transvAct w s) = s)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ) (α : ℂ)
    (hα : Polynomial.aeval α (monicPolyOfList d.ψ) = 0) :
    let res := (paPOmega2fKSNDicksonSLPP d pts yApprox M_bits).run O
    res.1.length = d.S ∧ res.2.length = d.ψ.length ∧
      ∀ x : Fin n → ℂ, ∑ j : Fin d.ψ.length, ((res.2.getD j.1 ⟨[]⟩).eval x) * α ^ j.1 =
        (mProjKSNMatrix d.transvAct (mProjB1Mat (d.d₀ + d.dS) d.S d.B₁)
          (mProjKSNWθMat d.ψ.length d.d₀ d.N₁ d.Wθ α) (mProjVSMat d.dS d.S d.VS)
          (fun s => ∑ k : Fin d.S, (res.1.getD k.1 0 : ℂ) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1)).det :=
  orth2fKSNDicksonSLPP_eval O d hψ hB₁ hWθ hVS hinv pts yApprox M_bits α hα

/-- `Ω^ε_{2m₀}(2^f)` invariance of `paPOmega2fKSNDicksonSLPP` via `orth2fKSNDicksonSLPP_invariant`. -/
theorem paPOmega2fKSNDicksonSLPP_invariant {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S)) (π_N : Perm (Fin data.N₁))
    (hact : ∀ w s, π_S (data.transvAct w s) = data.transvAct (π_N w) (π_S s))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
        (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁_ev : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ_ev : ∀ a u, mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α a
        (π_N⁻¹ u) =
      (Q * mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α) a u)
    (hVS_ev : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    ∀ F ∈ (paPOmega2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x :=
  orth2fKSNDicksonSLPP_invariant O data hinv hψ hB₁ hWθ hVS pts yApprox M_bits α hα hlin
    π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_one

/-- `O^ε_{2m₀}(2^f) \ Ω^ε_{2m₀}(2^f)` anti-invariance of `paPOmega2fKSNDicksonSLPP` via
`orth2fKSNDicksonSLPP_antiinvariant`. -/
theorem paPOmega2fKSNDicksonSLPP_antiinvariant {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin data.ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin data.S)) (π_N : Perm (Fin data.N₁))
    (hact : ∀ w s, π_S (data.transvAct w s) = data.transvAct (π_N w) (π_S s))
    (hpts_eqv : ∀ (s : Fin data.S) (x : Fin n → ℤ),
      (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) =
        (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (data.d₀ + data.dS)) (Fin (data.d₀ + data.dS)) ℂ)
    (Q : Matrix (Fin data.d₀) (Fin data.d₀) ℂ) (R : Matrix (Fin data.dS) (Fin data.dS) ℂ)
    (hB₁_ev : ∀ r t, mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁ r (π_S⁻¹ t) =
      (L * mProjB1Mat (K := ℂ) (data.d₀ + data.dS) data.S data.B₁) r t)
    (hWθ_ev : ∀ a u, mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α a
        (π_N⁻¹ u) =
      (Q * mProjKSNWθMat (K := ℂ) data.ψ.length data.d₀ data.N₁ data.Wθ α) a u)
    (hVS_ev : ∀ b t, mProjVSMat (K := ℂ) data.dS data.S data.VS b (π_S⁻¹ t) =
      (R * mProjVSMat (K := ℂ) data.dS data.S data.VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    ∀ F ∈ (paPOmega2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x :=
  orth2fKSNDicksonSLPP_antiinvariant O data hinv hψ hB₁ hWθ hVS pts yApprox M_bits α hα hlin
    π_n π_S π_N hact hpts_eqv L Q R hB₁_ev hWθ_ev hVS_ev hS_even hQ_neg

/-- Dyadic non-vanishing of `paPOmega2fKSNDicksonSLPP` via
`orth2fKSNDicksonSLPP_nonvanishing_dyadic`. -/
theorem paPOmega2fKSNDicksonSLPP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O)
    {n : ℕ} (data : Orth2fKSNData)
    (hinv : ∀ w s, data.transvAct w (data.transvAct w s) = s)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList data.ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList data.ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjKSNMatrix data.transvAct (mProjB1Mat (data.d₀ + data.dS) data.S data.B₁)
      (mProjKSNWθMat data.ψ.length data.d₀ data.N₁ data.Wθ α)
      (mProjVSMat data.dS data.S data.VS) (fun s => (data.z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin data.S, u ≠ v →
      toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin data.S, ‖toC ((lagrangeCoeffsQ
      ((List.range data.S).map fun s => yApprox.getD s (0, 0))
      ((List.range data.S).map fun s => data.z₀.getD s 0)).getD k.1 (0, 0))‖ ≤
        (2 : ℝ) ^ M_bits)
    (hy_norm : ∀ s : Fin data.S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_ex_norm : ∀ s : Fin data.S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤
      (2 : ℝ) ^ M_bits)
    (hy_approx : ∀ s : Fin data.S,
      ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤
        (2 : ℝ) ^ (-(orth2fKSNPrecBound data M_bits : ℤ))) :
    let res := (paPOmega2fKSNDicksonSLPP data pts yApprox M_bits).run O
    res.1.length = data.S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (data.d₀ + data.dS : ℤ)) ∧
      ∃ j < data.ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 :=
  orth2fKSNDicksonSLPP_nonvanishing_dyadic hO data hinv hψ hB₁ hWθ hVS pts yApprox M_bits
    α hα hirr ℓ hz₀ hdist hc_norm hy_norm hy_ex_norm hy_approx

/-- Polynomial SLP measure bounds for `paPOmega2fKSNDicksonSLPP` via
`orth2fKSNDicksonSLPP_measure_le`. -/
theorem paPOmega2fKSNDicksonSLPP_measure_le {n : ℕ} (O : GOracle) (data : Orth2fKSNData)
    (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ)
    (hψ : 1 ≤ data.ψ.length) (hB₁ : data.B₁.length = data.d₀ + data.dS)
    (hWθ : data.Wθ.length = data.d₀) (hVS : data.VS.length = data.dS) :
    let D := data.d₀ + data.dS; let rr := data.ψ.length
    let Bψ := (data.ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * data.S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range data.S).map fun s =>
      ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range data.S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := data.S * (2 * data.S + 3) + 1; let Dz := (2 * data.S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + data.S * (hG + 2)) + Gbase + 1
    ∀ F ∈ (paPOmega2fKSNDicksonSLPP data pts yApprox M_bits).run O |>.2,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + data.S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + data.S * (hG + 2)) +
        (ptsCB + data.S * (data.S * bitLen (D : ℤ) + 2 * data.S + 6)) +
        (Gbase + ringEntryConstBits (mProjKSNRingEntries rr data.S data.N₁ data.transvAct
          data.B₁ data.Wθ data.VS) + Bψ * Gbase) + 2 :=
  orth2fKSNDicksonSLPP_measure_le O data pts yApprox M_bits hψ hB₁ hWθ hVS

/-- Uniform `PolyB` cost bound for `paPOmega2fKSNDicksonSLPP` via
`orth2fKSNDicksonSLPP_cost`. -/
theorem paPOmega2fKSNDicksonSLPP_cost {O : GOracle} (hO : Level0Spec O)
    {B_d₀ B_dS B_S B_N1 B_M B_r B_mat B_pts B_z B_y : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S) (hN1 : PolyB B_N1)
    (hM : PolyB B_M) (hr : PolyB B_r) (hmat : PolyB B_mat) (hpts : PolyB B_pts)
    (hz : PolyB B_z) (hy : PolyB B_y) :
    ∃ K : ℕ, ∀ (X n : ℕ) (data : Orth2fKSNData)
      (pts : List (SLP n)) (yApprox : List (ℚ × ℚ)) (M_bits : ℕ),
      1 ≤ data.ψ.length → data.B₁.length = data.d₀ + data.dS →
      data.Wθ.length = data.d₀ → data.VS.length = data.dS →
      data.d₀ ≤ B_d₀ X → data.dS ≤ B_dS X → data.S ≤ B_S X → data.N₁ ≤ B_N1 X →
      M_bits ≤ B_M X → data.ψ.length ≤ B_r X →
      (data.ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjKSNRingEntries data.ψ.length data.S data.N₁ data.transvAct
        data.B₁ data.Wθ data.VS) ≤ B_mat X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (data.z₀.map bitLen).foldr max 1 ≤ B_z X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X →
      (paPOmega2fKSNDicksonSLPP data pts yApprox M_bits).cost O ≤ K * (X + 2) ^ K :=
  orth2fKSNDicksonSLPP_cost hO hd₀ hdS hS hN1 hM hr hmat hpts hz hy

/-- Bounded `O⁻_6(2^f)` non-vanishing witness exported into `PhaseB_PA_Classical`. -/
theorem paPOmega2f_o6m_base_witness_bounded (D : O6mBaseData) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ D.q ^ 4 ∧ D.Mpoly.det.eval (t : ℂ) ≠ 0 :=
  o6m_base_witness_bounded D

/-- Standard `O⁻_4(q)` Gram-block invertibility exported into `PhaseB_PA_Classical`. -/
theorem paPOmega2f_o4m_standard_det_ne_zero (q : ℕ) (hq : 2 ≤ q) :
    (O4mGramData.standard q).Gsub.det ≠ 0 :=
  o4m_standard_det_ne_zero q hq

/-- Inductive `O⁺_{2m₀}(2^f)` non-vanishing reduction exported into `PhaseB_PA_Classical`. -/
theorem paPOmega2f_oPlus_witness_of_base_and_step (P : ℕ → Prop) (hbase : P 1)
    (hstep : ∀ m, 1 ≤ m → P m → P (m + 1)) :
    ∀ m, 1 ≤ m → P m :=
  oPlus_witness_of_base_and_step P hbase hstep

/-- Inductive `O⁻_{2m₀}(2^f)` non-vanishing reduction exported into `PhaseB_PA_Classical`. -/
theorem paPOmega2f_oMinus_witness_of_base_and_step (P : ℕ → Prop) (hbase : P 3)
    (hstep : ∀ m, 3 ≤ m → P m → P (m + 1)) :
    ∀ m, 3 ≤ m → P m :=
  oMinus_witness_of_base_and_step P hbase hstep

end KSNBridgeProofs

end Orth2fKSNDirect

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

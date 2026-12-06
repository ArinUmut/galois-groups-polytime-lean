import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomE1
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundMain
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCost
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Recog
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterSep
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterSepMain
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.OuterHelpers

/-!
# Family `G3` QRH-Free Outer Solver & Branch (`PhaseD_AS.G3Flag.OuterQRHFree`)

Computable QRH-free solver for Family `G3` (`PSL_d(q) ≤ G ≤ PΓL_d(q).⟨γ⟩`, `G ≰ PΓL_d(q)`,
with `|G| ≤ n^8` or `gcd(d, q - 1) ≤ 2`) using:
* `FrontEnd.frontEndP` (handles all `3 ≤ d ≤ 8` and `|G| ≤ n^8`);
* `symOrbitalGraphsP` + `tryG3GraphP` (reconstructs `G3Model`);
* `findSubsetC0P` + `g3BaseSLPs` (`dualityPowerDiffE`, `crossRatioE`, `vandermondePGE`);
* 1-parameter `ComplexA4Bridge.p1VandermondeSepP` (`vdmBoxScanP`, NOT 3-var `p1CurveBoxSearchP`);
* `ComplexA4Bridge.p1OuterP` to recover exact generators of `GalLab f ℓ`.

Exports `g3OuterQRHFreeP`, `g3BranchQRHFreeP : BranchProg`, and
`g3BranchQRHFreeP_isASBranchQRHFreeAlg : IsASBranchQRHFreeAlg IsG3FlagQRHFree g3BranchQRHFreeP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr permCongr_mem_tr)

/-! ## 1. Computable QRH-Free Outer & Branch Programs (outside `noncomputable section`) -/

/-- QRH-free outer solver for a verified `G3Model` when `gcd(d, q - 1) ≤ 2`:
finds separating `c₀`, builds `T`-invariant `g3BaseSLPs`, scans the 1-parameter Vandermonde curve
via `ComplexA4Bridge.p1VandermondeSepP` (`vdmBoxScanP`), and solves `G / T` via
`ComplexA4Bridge.p1OuterP`.

Uncharged local steps: size-guard arithmetic and assembling `g3Cosets` / `g3BaseSLPs`. -/
def g3OuterQRHFreeP (f : ℤ[X]) (a : List (ℚ × ℚ)) (m : G3Model f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let n := f.natDegree
  let g := Nat.gcd (m.kd + 3) (m.q - 1)
  if g ≤ 2 && 3 * m.M ≤ n && 1 ≤ m.e && m.e ≤ n && m.q ≤ n && m.tGens.length ≤ n ^ 3 then
    match ← findSubsetC0P f a (2 * m.M) m.B_all with
    | none => pure none
    | some c₀ =>
      let cosets := g3Cosets m
      let yBase := g3BaseSLPs m (c₀ : ℤ)
      let B := cosets.length ^ 2 * yBase.length
      match ← ComplexA4Bridge.p1VandermondeSepP f a yBase cosets B with
      | none => pure none
      | some theta =>
        if theta.size + theta.deg ≤ vdmThetaCap yBase B then
          ComplexA4Bridge.p1OuterP f a m.tGens cosets theta
        else pure none
  else
    pure none

/-- Scan orbital graphs `gs`, invoking `tryG3GraphP` followed by `g3OuterQRHFreeP` on each.
Uncharged local steps: list traversal and `Option` branching. -/
def g3BranchQRHFreeLoopP (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    List GraphData → GProg (Option (List (Perm (Fin f.natDegree))))
  | [] => pure none
  | Γ :: rest => do
    match ← tryG3GraphP f a Γ with
    | none => g3BranchQRHFreeLoopP f a rest
    | some m =>
      match ← g3OuterQRHFreeP f a m with
      | some gens => pure (some gens)
      | none => g3BranchQRHFreeLoopP f a rest

/-- Full computable QRH-free Family `G3` branch (`BranchProg`):
runs `FrontEnd.frontEndP` first, then scans `symOrbitalGraphsP` with `tryG3GraphP` +
`g3OuterQRHFreeP`.

Uncharged local steps: branching on `frontEndP` output and loop dispatch. -/
def g3BranchQRHFreeP : BranchProg := fun f a => do
  match ← frontEndP f a with
  | some gens => pure (some gens)
  | none =>
    let graphs ← symOrbitalGraphsP f a
    g3BranchQRHFreeLoopP f a graphs

/-! ## 2. Soundness, Completeness, and Cost Proofs -/

noncomputable section OuterQRHFreeProofs

/-- Valid `G3Model` parameter bounds `m.e ≤ m.q ≤ m.M ≤ f.natDegree`. -/
private theorem g3Model_valid_param_bounds {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    m.e ≤ f.natDegree ∧ m.q ≤ f.natDegree := by
  have hp2 : 2 ≤ m.p := (Fact.out : m.p.Prime).two_le
  have he_q : m.e ≤ m.q := by
    rw [← V.hq]
    calc m.e ≤ 2 ^ m.e := (Nat.lt_two_pow_self (n := m.e)).le
      _ ≤ m.p ^ m.e := Nat.pow_le_pow_left hp2 m.e
  have hq_M : m.q ≤ m.M := by
    let _ : Fintype (GaloisField m.p m.e) := Fintype.ofFinite _
    have hcard := Nat.card_congr ι
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom,
      Fintype.card_eq_nat_card, GaloisField.card m.p m.e (by have := V.he; omega), V.hq, qBinom_one_eq_sum] at hcard
    rw [hcard]
    have h1 : 1 ∈ Finset.range (m.kd + 3) := Finset.mem_range.2 (by have := V.hd9; omega)
    have hle := Finset.single_le_sum (f := fun j => m.q ^ j) (fun _ _ => Nat.zero_le _) h1
    simpa using hle
  have h3M := V.h3M
  exact ⟨by omega, by omega⟩

/-- Soundness of `g3OuterQRHFreeP` on any valid `G3Model`. -/
theorem g3OuterQRHFreeP_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {m : G3Model f.natDegree} (hV : G3Model.Valid ℓ m)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (g3OuterQRHFreeP f a m).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, σ, ι, ιStar, V⟩ := hV
  letI : Fact m.p.Prime := hFact
  unfold g3OuterQRHFreeP at hrun
  dsimp only at hrun
  split_ifs at hrun with hguard
  · simp only [Prog.run_bind] at hrun
    rcases hc0 : (findSubsetC0P f a (2 * m.M) m.B_all).run O with _ | c₀
    · rw [hc0] at hrun; simp at hrun
    · rw [hc0] at hrun; dsimp only at hrun
      simp only [Prog.run_bind] at hrun
      rcases hsep : (ComplexA4Bridge.p1VandermondeSepP f a (g3BaseSLPs m (c₀ : ℤ))
          (g3Cosets m) ((g3Cosets m).length ^ 2 * (g3BaseSLPs m (c₀ : ℤ)).length)).run O with _ | theta
      · rw [hsep] at hrun; simp at hrun
      · rw [hsep] at hrun; dsimp only at hrun
        split_ifs at hrun with hcap
        swap
        · simp at hrun
        obtain ⟨-, -, -, htheta_inj, htheta_inv⟩ :=
          ComplexA4Bridge.p1VandermondeSepP_sound hO hg (genGroup m.tGens) (genGroup m.aGens)
            V.hG_le_A (g3Cosets m) (g3Cosets_cover V) (g3Cosets_uniq V)
            (g3BaseSLPs m (c₀ : ℤ)) (g3BaseSLPs_inv V (c₀ : ℤ)) _ theta hsep
        obtain ⟨gens', houter, hgen_eq, -⟩ :=
          ComplexA4Bridge.p1OuterP_spec hO hg (genGroup m.tGens) (genGroup m.aGens)
            rfl V.hT_le_G V.hG_le_A (g3_T_normal_A V) (g3Cosets m)
            (g3Cosets_mem_A V) (one_mem_g3Cosets V) (g3Cosets_cover V) (g3Cosets_uniq V)
            theta htheta_inv htheta_inj
        rw [houter] at hrun
        obtain ⟨rfl⟩ := Option.some.inj hrun
        exact hgen_eq
  · simp at hrun

/-- Completeness of `g3OuterQRHFreeP` on a valid `G3Model` with `gcd(d, q - 1) ≤ 2` and `tGens.length ≤ n^3`. -/
theorem g3OuterQRHFreeP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {m : G3Model f.natDegree} (hV : G3Model.Valid ℓ m)
    (hg2 : Nat.gcd (m.kd + 3) (m.q - 1) ≤ 2)
    (htLen : m.tGens.length ≤ f.natDegree ^ 3) :
    ∃ gens, (g3OuterQRHFreeP f a m).run O = some gens := by
  obtain ⟨hFact, σ, ι, ιStar, V⟩ := hV
  letI : Fact m.p.Prime := hFact
  obtain ⟨he_n, hq_n⟩ := g3Model_valid_param_bounds V
  have hguard : (Nat.gcd (m.kd + 3) (m.q - 1) ≤ 2 && 3 * m.M ≤ f.natDegree &&
      1 ≤ m.e && m.e ≤ f.natDegree && m.q ≤ f.natDegree && m.tGens.length ≤ f.natDegree ^ 3) = true := by
    simp [hg2, V.h3M, V.he, he_n, hq_n, htLen]
  unfold g3OuterQRHFreeP
  dsimp only
  rw [hguard, if_pos rfl, Prog.run_bind]
  obtain ⟨c₀, hc0⟩ := findSubsetC0P_complete hO hg (2 * m.M) m.B_all V.hB_sub
  obtain ⟨-, hc0_inj⟩ := findSubsetC0P_sound hO hg (2 * m.M) m.B_all V.hB_sub hc0
  rw [hc0]; dsimp only
  rw [Prog.run_bind]
  obtain ⟨theta, hsep⟩ :=
    ComplexA4Bridge.p1VandermondeSepP_complete hO hg (genGroup m.tGens) (genGroup m.aGens)
      V.hG_le_A (g3Cosets m) (g3Cosets_cover V) (g3Cosets_uniq V)
      (g3BaseSLPs m (c₀ : ℤ)) (g3BaseSLPs_inv V (c₀ : ℤ))
      (g3BaseSLPs_sep V hg2 hc0_inj) le_rfl
  obtain ⟨-, -, -, htheta_inj, htheta_inv⟩ :=
    ComplexA4Bridge.p1VandermondeSepP_sound hO hg (genGroup m.tGens) (genGroup m.aGens)
      V.hG_le_A (g3Cosets m) (g3Cosets_cover V) (g3Cosets_uniq V)
      (g3BaseSLPs m (c₀ : ℤ)) (g3BaseSLPs_inv V (c₀ : ℤ)) _ theta hsep
  obtain ⟨u, hu, hθ_eq, -⟩ :=
    ComplexA4Bridge.p1VandermondeSepP_sound hO hg (genGroup m.tGens) (genGroup m.aGens)
      V.hG_le_A (g3Cosets m) (g3Cosets_cover V) (g3Cosets_uniq V)
      (g3BaseSLPs m (c₀ : ℤ)) (g3BaseSLPs_inv V (c₀ : ℤ)) _ theta hsep
  have hcap : theta.size + theta.deg ≤ vdmThetaCap (g3BaseSLPs m (c₀ : ℤ))
      ((g3Cosets m).length ^ 2 * (g3BaseSLPs m (c₀ : ℤ)).length) := by
    rw [hθ_eq]; exact vdmThetaCap_ge _ hu
  obtain ⟨gens, houter, -, -⟩ :=
    ComplexA4Bridge.p1OuterP_spec hO hg (genGroup m.tGens) (genGroup m.aGens)
      rfl V.hT_le_G V.hG_le_A (g3_T_normal_A V) (g3Cosets m)
      (g3Cosets_mem_A V) (one_mem_g3Cosets V) (g3Cosets_cover V) (g3Cosets_uniq V)
      theta htheta_inv htheta_inj
  rw [hsep]; dsimp only; rw [if_pos hcap]; exact ⟨gens, houter⟩

/-- Unconditional polynomial oracle cost bound for `g3OuterQRHFreeP` (valid for ALL `f, a, m`). -/
theorem g3OuterQRHFreeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (m : G3Model f.natDegree),
      (g3OuterQRHFreeP f a m).cost O ≤ K * (f.natDegree + inSize f a + 2) ^ K := by
  obtain ⟨Kc0, hKc0⟩ := findSubsetC0P_cost hO hA
  obtain ⟨Kv, hKv⟩ := ComplexA4Bridge.p1VandermondeSepP_cost hO hA
  obtain ⟨Ko, hKo⟩ := ComplexA4Bridge.p1OuterP_cost hO hA
  -- Polynomial upper-bound helpers in `X := f.natDegree + inSize f a`
  let L_y : ℕ → ℕ := fun X => X ^ 4 + 2 * X + 1
  let B_c0 : ℕ → ℕ := fun X => X ^ 3 + 4
  let S_y : ℕ → ℕ := fun X => L_y X * (100 * (X + 2) ^ 7 * (B_c0 X + 2))
  let D_y : ℕ → ℕ := fun X => 100 * (X + 2) ^ 5
  let B_scan : ℕ → ℕ := fun X => (4 * X) ^ 2 * L_y X
  let Y_v : ℕ → ℕ := fun X => B_scan X + X + X + 4 * X + S_y X + D_y X + L_y X
  let M_th : ℕ → ℕ := fun X =>
    S_y X + L_y X * (L_y X * (B_scan X + 4) + 8 + 4) + 6 + (D_y X + L_y X + 4)
  let G : ℕ → ℕ := fun X =>
    Kc0 * (X + X + X + 2) ^ Kc0 +
    Kv * (Y_v X + 2) ^ Kv +
    Ko * (X + X + X ^ 3 + 4 * X + M_th X + 2) ^ Ko
  have hLy : PolyB L_y := polyB_add (polyB_add (polyB_pow polyB_id 4) (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 1)
  have hBc0 : PolyB B_c0 := polyB_add (polyB_pow polyB_id 3) (polyB_const 4)
  have hSy : PolyB S_y := polyB_mul hLy (polyB_mul (polyB_mul (polyB_const 100)
    (polyB_pow (polyB_add polyB_id (polyB_const 2)) 7)) (polyB_add hBc0 (polyB_const 2)))
  have hDy : PolyB D_y := polyB_mul (polyB_const 100) (polyB_pow (polyB_add polyB_id (polyB_const 2)) 5)
  have hBscan : PolyB B_scan := polyB_mul (polyB_pow (polyB_mul (polyB_const 4) polyB_id) 2) hLy
  have hYv : PolyB Y_v :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hBscan polyB_id) polyB_id)
      (polyB_mul (polyB_const 4) polyB_id)) hSy) hDy) hLy
  have hMth : PolyB M_th :=
    polyB_add (polyB_add (polyB_add hSy
      (polyB_mul hLy (polyB_add (polyB_add (polyB_mul hLy (polyB_add hBscan (polyB_const 4))) (polyB_const 8)) (polyB_const 4))))
      (polyB_const 6)) (polyB_add (polyB_add hDy hLy) (polyB_const 4))
  have hG : PolyB G :=
    polyB_add (polyB_add
      (polyB_mul (polyB_const Kc0) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id) (polyB_const 2)) Kc0))
      (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add hYv (polyB_const 2)) Kv)))
      (polyB_mul (polyB_const Ko) (polyB_pow
        (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) (polyB_pow polyB_id 3))
          (polyB_mul (polyB_const 4) polyB_id)) hMth) (polyB_const 2)) Ko))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a m => (?_ : (g3OuterQRHFreeP f a m).cost O ≤ G (f.natDegree + inSize f a)).trans (hK _)⟩
  set X := f.natDegree + inSize f a
  unfold g3OuterQRHFreeP; dsimp only
  split_ifs with hguard
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    obtain ⟨⟨⟨⟨⟨hg2, h3M⟩, he1⟩, hen⟩, hqn⟩, htLen⟩ := hguard
    have h2MX : 2 * m.M ≤ X := by omega
    rw [Prog.cost_bind]
    have hc1 : (findSubsetC0P f a (2 * m.M) m.B_all).cost O ≤ Kc0 * (X + X + X + 2) ^ Kc0 :=
      (hKc0 f a (2 * m.M) m.B_all).trans (Nat.mul_le_mul_left Kc0 (Nat.pow_le_pow_left (by omega) Kc0))
    cases hc0 : (findSubsetC0P f a (2 * m.M) m.B_all).run O with
    | none => simp only [Prog.cost_pure, add_zero]; exact hc1.trans (by dsimp only [G]; omega)
    | some c₀ =>
      dsimp only; rw [Prog.cost_bind]
      have hc0_lt : c₀ < (2 * m.M) * (2 * m.M) * f.natDegree + 1 :=
        findSubsetC0P_lt f a (2 * m.M) m.B_all hc0
      have hc0_le : c₀ ≤ X ^ 3 := by
        have h1 : 2 * m.M ≤ X := by omega
        have h2 : (2 * m.M) * (2 * m.M) ≤ X * X := Nat.mul_le_mul h1 h1
        have h3 : (2 * m.M) * (2 * m.M) * f.natDegree ≤ X * X * X := Nat.mul_le_mul h2 (by omega)
        have h4 : X * X * X = X ^ 3 := by ring
        omega
      have hbit_c0 : bitLen (c₀ : ℤ) ≤ B_c0 X := by
        have h1 := bitLen_le_natAbs_add_one (c₀ : ℤ); simp at h1; dsimp only [B_c0]; omega
      set cosets := g3Cosets m
      set yBase := g3BaseSLPs m (c₀ : ℤ)
      set B := cosets.length ^ 2 * yBase.length
      have hcos_le : cosets.length ≤ 4 * X := by
        rw [show cosets = g3Cosets m from rfl, length_g3Cosets]
        calc 2 * m.e * Nat.gcd (m.kd + 3) (m.q - 1) ≤ 2 * X * 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) hg2
          _ = 4 * X := by ring
      obtain ⟨hy_len, hy_bd⟩ := g3BaseSLPs_bounds m (c₀ : ℤ) h3M
      have hy_lenX : yBase.length ≤ L_y X := by
        have h4 : f.natDegree ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have hyl : yBase.length ≤ f.natDegree ^ 4 + 2 * f.natDegree + 1 := hy_len
        dsimp only [L_y]; omega
      have hB_le : B ≤ B_scan X :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hcos_le 2) hy_lenX
      have hy_sum : (yBase.map SLP.size).sum ≤ S_y X := by
        have hle : ∀ (l : List (SLP f.natDegree)) (M : ℕ), (∀ P ∈ l, P.size ≤ M) → (l.map SLP.size).sum ≤ l.length * M := by
          intro l M; induction l with
          | nil => intro _; simp
          | cons P rest ih =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := h P List.mem_cons_self
            have h2 := ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))
            nlinarith
        have hM : ∀ P ∈ yBase, P.size ≤ 100 * (X + 2) ^ 7 * (B_c0 X + 2) := fun P hP =>
          (hy_bd P hP).1.trans (Nat.mul_le_mul
            (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 7)) (by omega))
        exact (hle yBase _ hM).trans (Nat.mul_le_mul_right _ hy_lenX)
      have hy_deg : (yBase.map SLP.deg).foldr max 0 ≤ D_y X := by
        have hle : ∀ (l : List (SLP f.natDegree)) (M : ℕ), (∀ P ∈ l, P.deg ≤ M) → (l.map SLP.deg).foldr max 0 ≤ M := by
          intro l M; induction l with
          | nil => intro _; simp
          | cons P rest ih =>
            intro h; simp only [List.map_cons, List.foldr_cons]
            exact max_le (h P List.mem_cons_self) (ih (fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)))
        exact hle yBase _ fun P hP => (hy_bd P hP).2.trans
          (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (by omega) 5))
      have hc2 : (ComplexA4Bridge.p1VandermondeSepP f a yBase cosets B).cost O ≤ Kv * (Y_v X + 2) ^ Kv :=
        (hKv f a yBase cosets B).trans (Nat.mul_le_mul_left Kv (Nat.pow_le_pow_left
          (by dsimp only [Y_v]; omega) Kv))
      cases hsep : (ComplexA4Bridge.p1VandermondeSepP f a yBase cosets B).run O with
      | none =>
        simp only [Prog.cost_pure, add_zero]
        exact (Nat.add_le_add hc1 hc2).trans (by dsimp only [G]; omega)
      | some theta =>
        dsimp only
        split_ifs with hcap
        · have hth_meas : slpMeasure theta ≤ M_th X := by
            refine hcap.trans ?_
            dsimp only [M_th, vdmThetaCap]
            have h1 : yBase.length * (8 + yBase.length * (B + 3) + 1) ≤
                L_y X * (L_y X * (B_scan X + 4) + 8 + 4) :=
              Nat.mul_le_mul hy_lenX (by
                have h7 : yBase.length * (B + 3) ≤ L_y X * (B_scan X + 4) :=
                  Nat.mul_le_mul hy_lenX (by omega)
                omega)
            omega
          have htX3 : m.tGens.length ≤ X ^ 3 := htLen.trans (Nat.pow_le_pow_left (by omega) 3)
          have hc3 : (ComplexA4Bridge.p1OuterP f a m.tGens cosets theta).cost O ≤
              Ko * (X + X + X ^ 3 + 4 * X + M_th X + 2) ^ Ko :=
            (hKo f a m.tGens cosets _).trans (Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left (by omega) Ko))
          exact (Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)).trans (by dsimp only [G]; omega)
        · simp only [Prog.cost_pure', add_zero]
          exact (Nat.add_le_add hc1 hc2).trans (by dsimp only [G]; omega)
  · simp only [Prog.cost_pure']; exact Nat.zero_le _

/-- Unconditional QRH-free soundness of `g3BranchQRHFreeP`. -/
theorem g3BranchQRHFreeP_sound {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (g3BranchQRHFreeP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  simp only [g3BranchQRHFreeP, Prog.run_bind] at hrun
  rcases hfe : (frontEndP f a).run O with _ | gfe
  · rw [hfe] at hrun; dsimp only at hrun
    have hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hle; push Not at hle
      obtain ⟨g, hfg⟩ := frontEndP_complete_of_card_le hO hg hle
      rw [hfe] at hfg; cases hfg
    obtain ⟨hspec, -⟩ := symOrbitalGraphsP_spec hO hg
    have hloop : ∀ (gs : List GraphData),
        (∀ Γ ∈ gs, Γ ∈ (symOrbitalGraphsP f a).run O) →
        (g3BranchQRHFreeLoopP f a gs).run O = some gens → genGroup gens = GalLab f ℓ := by
      intro gs; induction gs with
      | nil => intro _ h; simp [g3BranchQRHFreeLoopP] at h
      | cons Γ rest ih =>
        intro hgs h
        simp only [g3BranchQRHFreeLoopP, Prog.run_bind] at h
        rcases ht : (tryG3GraphP f a Γ).run O with _ | m
        · rw [ht] at h; exact ih (fun G hG => hgs G (List.mem_cons_of_mem _ hG)) h
        · rw [ht] at h; dsimp only at h; simp only [Prog.run_bind] at h
          rcases ho : (g3OuterQRHFreeP f a m).run O with _ | g'
          · rw [ho] at h; exact ih (fun G hG => hgs G (List.mem_cons_of_mem _ hG)) h
          · rw [ho] at h; simp only [Prog.run_pure', Option.some.injEq] at h; subst h
            obtain ⟨hN, hsym, hirr, hinv, -⟩ := hspec Γ (hgs Γ List.mem_cons_self)
            have hV : G3Model.Valid ℓ m := by
              refine tryG3GraphP_sound hO hLit hPrimLit hg hcard_gt hN
                (fun u v => hsym _ _) (fun u => hirr _) (fun g hgG u v => ?_) ht
              have hto := hinv g hgG u v
              simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsym, or_self, ne_eq,
                finCongr_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq] at hto
              by_cases huv : u = v
              · subst huv; simp [hirr]
              · rw [Bool.eq_iff_iff]; exact (and_congr_right_iff.1 hto) huv
            exact g3OuterQRHFreeP_sound hO hg hV ho
    simp only [Prog.run_bind] at hrun
    exact hloop _ (fun _ h => h) hrun
  · rw [hfe] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun; exact frontEndP_sound hO hLit hg hfe

set_option maxHeartbeats 1000000 in
/-- Completeness of `g3BranchQRHFreeP` on every `IsG3FlagQRHFree f ℓ` input. -/
theorem g3BranchQRHFreeP_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hG : IsG3FlagQRHFree f ℓ) :
    ∃ gens, (g3BranchQRHFreeP f a).run O = some gens := by
  obtain ⟨p, e, d, k, hp, hd0, isAnti, eF, he, hd, hk, h2k, hS, hA, hN, hQRH⟩ := hG
  let _ : Fact p.Prime := hp
  let _ : NeZero d := hd0
  simp only [g3BranchQRHFreeP, Prog.run_bind]
  rcases hfe : (frontEndP f a).run O with _ | gfe
  · have hcard_gt : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
      by_contra hle; push Not at hle
      obtain ⟨g, hfg⟩ := frontEndP_complete_of_card_le hO hg hle
      rw [hfe] at hfg; cases hfg
    have hgcd2 : Nat.gcd d (p ^ e - 1) ≤ 2 := hQRH.resolve_left (by omega)
    have hd9 : 9 ≤ d := by
      by_contra hd9'
      have hd8 : d ≤ 8 := by omega
      have hcard : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
        have h1 : Nat.card (GalLab f ℓ) = Nat.card (tr eF (GalLab f ℓ)) :=
          Nat.card_congr { toFun := fun g => ⟨eF.permCongr g.1, permCongr_mem_tr g.2⟩
                           invFun := fun g => ⟨eF.symm.permCongr g.1,
                              (mem_tr (ι := eF) (G := GalLab f ℓ)).1 g.2⟩
                           left_inv := fun g => Subtype.ext (by
                             change eF.symm.permCongr (eF.permCongr (g : Perm _)) = (g : Perm _)
                             rw [← Equiv.permCongr_symm]
                             exact Equiv.symm_apply_apply _ _)
                           right_inv := fun g => Subtype.ext (by
                             change eF.permCongr (eF.symm.permCongr (g : Perm _)) = (g : Perm _)
                             rw [← Equiv.permCongr_symm]
                             exact Equiv.apply_symm_apply _ _) }
        have h2 : Nat.card (tr eF (GalLab f ℓ)) ≤ Nat.card (FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti) :=
          Subgroup.card_le_of_le hA
        have h3 := card_flagPGammaLGamma_le_pow_eight_of_le_eight p he hd hd8 hk h2k isAnti
        have h4 : Nat.card (FlagGeom (GaloisField p e) d k isAnti) = f.natDegree := by
          have := Nat.card_congr eF; rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; exact this.symm
        rw [h4] at h3; omega
      omega
    obtain ⟨hspec, -⟩ := symOrbitalGraphsP_spec hO hg
    obtain ⟨Γ, hΓ_mem, hGN, hΓ_iff⟩ := g3_exists_e1Graph hO hg hd9 hk h2k eF hS hA hN
    obtain ⟨m0, hm0, -, -, hmq, hmd, htLen, -, -, -⟩ :=
      tryG3GraphP_complete hO hg he hd9 hk h2k eF hS hA hN Γ hGN hΓ_iff
    obtain ⟨hN', hsym', hirr', hinv', -⟩ := hspec Γ hΓ_mem
    have hV0 : G3Model.Valid ℓ m0 := by
      refine tryG3GraphP_sound hO hLit hPrimLit hg hcard_gt hN'
        (fun u v => hsym' _ _) (fun u => hirr' _) (fun g hgG u v => ?_) hm0
      have hto := hinv' g hgG u v
      simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsym', or_self, ne_eq,
        finCongr_apply, Fin.cast_inj, Equiv.apply_eq_iff_eq] at hto
      by_cases huv : u = v
      · subst huv; simp [hirr']
      · rw [Bool.eq_iff_iff]; exact (and_congr_right_iff.1 hto) huv
    obtain ⟨gens0, hgens0⟩ :=
      g3OuterQRHFreeP_complete hO hg hV0 (by rw [hmd, hmq]; exact hgcd2) htLen
    have hloop : ∀ gs : List GraphData, Γ ∈ gs →
        ∃ gens, (g3BranchQRHFreeLoopP f a gs).run O = some gens := by
      intro gs; induction gs with
      | nil => intro h; cases h
      | cons G rest ih =>
        intro hmem; simp only [g3BranchQRHFreeLoopP, Prog.run_bind]
        rcases ht : (tryG3GraphP f a G).run O with _ | m'
        · rcases List.mem_cons.1 hmem with rfl | hrest
          · rw [hm0] at ht; cases ht
          · exact ih hrest
        · dsimp only; simp only [Prog.run_bind]
          rcases ho : (g3OuterQRHFreeP f a m').run O with _ | gens'
          · rcases List.mem_cons.1 hmem with rfl | hrest
            · rw [hm0] at ht; obtain ⟨rfl⟩ := Option.some.inj ht; rw [hgens0] at ho; cases ho
            · exact ih hrest
          · exact ⟨gens', by simp [Prog.run_pure']⟩
    dsimp only; simp only [Prog.run_bind]; exact hloop _ hΓ_mem
  · exact ⟨gfe, by simp [Prog.run_pure']⟩

/-- Polynomial oracle cost bound for `g3BranchQRHFreeP`. -/
theorem g3BranchQRHFreeP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (g3BranchQRHFreeP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfe, hKfe⟩ := frontEndP_cost hO hA
  obtain ⟨Korb, hKorb⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨Ksz, hKsz⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Ktry, hKtry⟩ := tryG3GraphP_cost hO hA
  obtain ⟨Kout, hKout⟩ := g3OuterQRHFreeP_cost hO hA
  let B : ℕ → ℕ := fun X =>
    Kfe * (X + 2) ^ Kfe +
    Korb * (X ^ 2 + X + 2) ^ Korb +
    (Ksz * (X ^ 2 + X + 2) ^ Ksz) * (Ktry * (X + 2) ^ Ktry + Kout * (X + X + 2) ^ Kout)
  have hB : PolyB B :=
    polyB_add
      (polyB_add
        (polyB_mul (polyB_const Kfe) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kfe))
        (polyB_mul (polyB_const Korb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Korb)))
      (polyB_mul
        (polyB_mul (polyB_const Ksz) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ksz))
        (polyB_add
          (polyB_mul (polyB_const Ktry) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ktry))
          (polyB_mul (polyB_const Kout) (polyB_pow (polyB_add (polyB_add polyB_id polyB_id) (polyB_const 2)) Kout))))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => (?_ : (g3BranchQRHFreeP f a).cost O ≤ B (inSize f a)).trans (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (by have := inSize_ge f a; omega)
  unfold g3BranchQRHFreeP
  rw [Prog.cost_bind]
  have hc_fe : (frontEndP f a).cost O ≤ Kfe * (X + 2) ^ Kfe := hKfe f a
  cases hfe : (frontEndP f a).run O with
  | some gens => simp only [Prog.cost_pure', add_zero]; exact hc_fe.trans (by dsimp only [B]; omega)
  | none =>
    rw [Prog.cost_bind]
    have hc_orb : (symOrbitalGraphsP f a).cost O ≤ Korb * (X ^ 2 + X + 2) ^ Korb :=
      (hKorb f a).trans (Nat.mul_le_mul_left Korb (Nat.pow_le_pow_left
        (by have := Nat.pow_le_pow_left hdeg 2; omega) Korb))
    set Cstep := Ktry * (X + 2) ^ Ktry + Kout * (X + X + 2) ^ Kout
    have hloop_cost : ∀ gs : List GraphData, (g3BranchQRHFreeLoopP f a gs).cost O ≤ gs.length * Cstep := by
      intro gs; induction gs with
      | nil => simp [g3BranchQRHFreeLoopP]
      | cons Γ rest ih =>
        simp only [g3BranchQRHFreeLoopP, Prog.cost_bind, List.length_cons]
        have h1 : (tryG3GraphP f a Γ).cost O ≤ Ktry * (X + 2) ^ Ktry := hKtry f a Γ
        cases ht : (tryG3GraphP f a Γ).run O with
        | none =>
          calc (tryG3GraphP f a Γ).cost O + (g3BranchQRHFreeLoopP f a rest).cost O
              ≤ Cstep + rest.length * Cstep := Nat.add_le_add (h1.trans (by dsimp only [Cstep]; omega)) ih
            _ = (rest.length + 1) * Cstep := by ring
        | some m =>
          dsimp only; rw [Prog.cost_bind]
          have h2 : (g3OuterQRHFreeP f a m).cost O ≤ Kout * (X + X + 2) ^ Kout :=
            (hKout f a m).trans (Nat.mul_le_mul_left Kout (Nat.pow_le_pow_left (by omega) Kout))
          cases ho : (g3OuterQRHFreeP f a m).run O with
          | some gens =>
            simp only [Prog.cost_pure, add_zero]
            calc (tryG3GraphP f a Γ).cost O + (g3OuterQRHFreeP f a m).cost O
                ≤ Cstep := Nat.add_le_add h1 h2
              _ ≤ (rest.length + 1) * Cstep := Nat.le_mul_of_pos_left _ (by omega)
          | none =>
            calc (tryG3GraphP f a Γ).cost O + ((g3OuterQRHFreeP f a m).cost O + (g3BranchQRHFreeLoopP f a rest).cost O)
                = ((tryG3GraphP f a Γ).cost O + (g3OuterQRHFreeP f a m).cost O) + (g3BranchQRHFreeLoopP f a rest).cost O := by omega
              _ ≤ Cstep + rest.length * Cstep := Nat.add_le_add (Nat.add_le_add h1 h2) ih
              _ = (rest.length + 1) * Cstep := by ring
    have hgs_len : ((symOrbitalGraphsP f a).run O).length ≤ Ksz * (X ^ 2 + X + 2) ^ Ksz := by
      simp only [symOrbitalGraphsP, Prog.run_bind, run_stepsLinP, Prog.run_pure', List.length_map]
      exact (length_filterMap_head_le_sum _).trans ((hKsz f a).trans (Nat.mul_le_mul_left Ksz
        (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdeg 2; omega) Ksz)))
    have hc_loop := (hloop_cost _).trans (Nat.mul_le_mul_right _ hgs_len)
    exact (Nat.add_le_add hc_fe (Nat.add_le_add hc_orb hc_loop)).trans (by dsimp only [B, Cstep]; omega)

/-- **Top-level QRH-free `Spec.lean` contract for Family `G3`** (NO `SymplecticTransvectionsGenerate`). -/
theorem g3BranchQRHFreeP_isASBranchQRHFreeAlg :
    IsASBranchQRHFreeAlg IsG3FlagQRHFree g3BranchQRHFreeP := by
  intro O hO
  refine ⟨fun _hAut hLit hPrimLit f a ℓ hg _hPrim => ?_, fun hA => g3BranchQRHFreeP_cost hO hA⟩
  exact ⟨fun gens hrun => g3BranchQRHFreeP_sound hO hLit hPrimLit hg hrun,
    fun _hAS hG3 => g3BranchQRHFreeP_complete hO hLit hPrimLit hg hG3⟩

end OuterQRHFreeProofs

end GaloisGroups.E2E.Primitive

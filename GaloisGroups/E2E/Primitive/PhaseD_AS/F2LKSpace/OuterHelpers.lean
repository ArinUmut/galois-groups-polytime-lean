import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexHit
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Family `F2.L`: QRH-Free Outer Helpers — Frobenius & Prime-Power Divisors

Provides computable outer separator builders (all outside `noncomputable section`, verified
`#assert_computable`) and their soundness, completeness, and unconditional polynomial cost proofs:
1. `buildFrobSepP`: `PGL_d(q)`-invariant Frobenius separator `J_frob` built via
   `multilinearSepFamilyP` on `frobQuadFam` (for `S.e ≥ 2`; constant `0` when `S.e ≤ 1`).
2. `findSimplexSepP`: `N_m = K_m ⋊ ⟨φ⟩`-invariant simplex separator `Q_m` for prime powers
   `m = ℓ^r ≥ 3` dividing `gcd(d, q - 1)`, built via `vdmBoxScanP` on `simplexP1SLP`.
3. `buildDivSepsP`: collects `deltaPGSLP` for `m = 2` and `findSimplexSepP` for `m ≥ 3` across
   all prime-power Hall divisors `m ∈ primePowDivs (gcd d (q - 1))`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable outer separator builders -/

/-- All distinct ordered pairs `(frobQuadSet S hM c₁, frobQuadSet S hM c₂)` with `c₁ ≠ c₂`
and `c₁, c₂ ≠ S.zeroQ`. -/
def frobQuadPairs {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) :
    List (List (Fin 4 → Fin M) × List (Fin 4 → Fin M)) :=
  let nonzero := (List.finRange S.q).filter fun c => decide (c ≠ S.zeroQ)
  nonzero.flatMap fun c₁ =>
    (nonzero.filter fun c₂ => decide (c₁ ≠ c₂)).map fun c₂ =>
      (frobQuadSet S hM c₁, frobQuadSet S hM c₂)

/-- Explicit polynomial upper bound on `slpMeasure (simplexP1SLP ...)` matching
`slpMeasure_simplexP1SLP_le` over the box `t₀ ≤ m^3, u, w ≤ m^3 * Nc * M, t ≤ m^3 * Nc`. -/
def simplexMeasureCap (M q m Nc : ℕ) : ℕ :=
  let Bu := m ^ 3 * Nc * M
  let Bt := m ^ 3 * Nc
  let Qm := (q - 1) ^ (m - 1)
  let B := 2 * Bu + Bt + m ^ 3 + 10
  let Sx := M * (M + 3) + M * (8 + M * B + B) + 6
  let Sf := Qm * Sx + Qm * (9 + 3 * Qm) + 6
  let Df := 2 * M + Qm + 8
  let Sc := Nc * (m * (Sf + 4) + m * (2 * m + 3)) + 12
  let Dc := Nc * (Df + m + 3) + 3
  (m ^ 3 + 1) + m * Sc + 2 * m + m ^ 2 * (2 + m * (5 + m * (m + (m + 1) * (m + 2)))) +
    8 * (m + 1) ^ 4 + 2 * m + 16 + (2 * m ^ 2 + 4) * (Dc + m + m + 5)

/-- Explicit upper bound on `slpMeasure (vdmCurveAt yBase u 0 0)` for `u ≤ B`. -/
def vdmThetaCap {M : ℕ} (yBase : List (SLP M)) (B : ℕ) : ℕ :=
  let L := yBase.length
  (yBase.map SLP.size).sum + L * (8 + L * (B + 3) + 1) + 6 +
    ((yBase.map SLP.deg).foldr max 0 + L + 4)

/-- Build the `PGL_d(q)`-invariant Frobenius separator `J_frob` via `multilinearSepFamilyP` on
`frobQuadPairs S hM`. When `S.e ≤ 1` (`PΓL = PGL`), returns the constant `0` SLP. -/
def buildFrobSepP (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
    (hM : 0 < h.natDegree) (prim : Fin S.q) : GProg (Option (SLP h.natDegree)) := do
  if S.e ≤ 1 then pure (some ⟨[.const 0]⟩)
  else
    let pairs := frobQuadPairs S hM
    match (← multilinearSepFamilyP h b 4 S.q pairs) with
    | none => pure none
    | some ws =>
      if ws.length ≤ pairs.length && ws.all fun p => decide (p.1.natAbs ≤ pairs.length) then
        pure (some (comboMultilinearSLP h.natDegree 4 ws (frobQuadSet S hM prim)))
      else pure none

/-- Search the polynomial box `t₀ ≤ m^3`, `(u, w, t) ∈ [0..Bu] × [0..Bw] × [0..Bt]` for an
`N_m`-invariant separator `Q_m` separating the `m` cosets `[1, δ, …, δ^{m-1}]`. -/
def findSimplexSepP (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
    (hM : 0 < h.natDegree) (prim : Fin S.q) (m : ℕ) : GProg (Option (SLP h.natDegree)) := do
  let simplices := enumSimplices S m
  let Nc := simplices.length
  let δ := diagGenPerm S hM prim
  let cosM := (List.range m).map (δ ^ ·)
  let Bu := m ^ 3 * Nc * h.natDegree
  let Bw := m ^ 3 * Nc * h.natDegree
  let Bt := m ^ 3 * Nc
  let cap := simplexMeasureCap h.natDegree S.q m Nc
  firstSomeM (fun t₀ : ℕ => do
    match (← ComplexA4Bridge.vdmBoxScanP h b cosM
        (simplexP1SLP S hM prim m simplices (t₀ : ℤ)) Bu Bw Bt) with
    | none => pure none
    | some Q =>
      if Q.size + Q.deg ≤ cap then pure (some Q) else pure none)
    (List.range (m ^ 3 + 1))

/-- Build one `PSL`-invariant separator `Q_m` for each prime-power Hall divisor `m ∈ ms`
(`deltaPGSLP` when `m = 2`, `findSimplexSepP` when `m ≥ 3`). -/
def buildDivSepsP (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
    (hM : 0 < h.natDegree) (prim : Fin S.q) : List ℕ → GProg (Option (List (SLP h.natDegree)))
  | [] => pure (some [])
  | m :: ms =>
    (if m = 2 then pure (some (deltaPGSLP h.natDegree))
     else findSimplexSepP h b S hM prim m) >>= fun head? =>
      match head? with
      | none => pure none
      | some Q =>
        buildDivSepsP h b S hM prim ms >>= fun rest? =>
          match rest? with
          | none => pure none
          | some rest => pure (some (Q :: rest))

#assert_computable frobQuadPairs simplexMeasureCap vdmThetaCap buildFrobSepP findSimplexSepP
  buildDivSepsP

/-! ## 2. Unconditional combinatorial & SLP measure bounds -/

noncomputable section OuterHelpersProofs

private lemma flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a List.mem_cons_self
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
    nlinarith

theorem length_frobQuadSet_le {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (c : Fin S.q) :
    (frobQuadSet S hM c).length ≤ M * M * S.q := by
  unfold frobQuadSet
  refine (flatMap_length_le _ _ (M * S.q) fun u _ => ?_).trans (by simp [Nat.mul_assoc])
  refine (flatMap_length_le _ _ S.q fun v _ => ?_).trans (Nat.mul_le_mul_right S.q
    ((List.length_filter_le _ _).trans (by simp)))
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem length_frobQuadPairs_le {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) :
    (frobQuadPairs S hM).length ≤ S.q * S.q := by
  unfold frobQuadPairs
  dsimp only
  refine (flatMap_length_le _ _ S.q fun c₁ _ => ?_).trans
    (Nat.mul_le_mul_right S.q ((List.length_filter_le _ _).trans (by simp)))
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans ((List.length_filter_le _ _).trans (by simp))

theorem maxPairLen_frobQuadPairs_le {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) :
    maxPairLen (frobQuadPairs S hM) ≤ M * M * S.q := by
  have hgen : ∀ (l : List (List (Fin 4 → Fin M) × List (Fin 4 → Fin M))) (m₀ : ℕ),
      m₀ ≤ M * M * S.q →
      (∀ p ∈ l, p.1.length ≤ M * M * S.q ∧ p.2.length ≤ M * M * S.q) →
      l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ M * M * S.q := by
    intro l
    induction l with
    | nil => intro m₀ hm₀ _; exact hm₀
    | cons x t ih =>
      intro m₀ hm₀ hall
      rw [List.foldl_cons]
      have hx := hall x List.mem_cons_self
      exact ih _ (max_le hm₀ (max_le hx.1 hx.2)) fun p hp => hall p (List.mem_cons_of_mem _ hp)
  refine hgen _ 0 (Nat.zero_le _) fun p hp => ?_
  unfold frobQuadPairs at hp
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map] at hp
  obtain ⟨c₁, _, c₂, _, rfl⟩ := hp
  exact ⟨length_frobQuadSet_le S hM c₁, length_frobQuadSet_le S hM c₂⟩

theorem mem_frobQuadPairs_iff {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M)
    (p : List (Fin 4 → Fin M) × List (Fin 4 → Fin M)) :
    p ∈ frobQuadPairs S hM ↔
      ∃ c₁ c₂ : Fin S.q, c₁ ≠ S.zeroQ ∧ c₂ ≠ S.zeroQ ∧ c₁ ≠ c₂ ∧
        p = (frobQuadSet S hM c₁, frobQuadSet S hM c₂) := by
  unfold frobQuadPairs
  simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    List.mem_map]
  constructor
  · rintro ⟨c₁, hc₁, c₂, ⟨hc₂, hne⟩, rfl⟩
    exact ⟨c₁, c₂, hc₁, hc₂, hne, rfl⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, hne, rfl⟩
    exact ⟨c₁, hc₁, c₂, ⟨hc₂, hne⟩, rfl⟩

theorem simplexMeasureCap_ge {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M)
    (prim : Fin S.q) (m : ℕ) (hm : 1 ≤ m) (simplices : List (List (Fin M)))
    (hsimp_len : ∀ C ∈ simplices, C.length = m) {t₀ u w t : ℕ}
    (ht₀ : t₀ ≤ m ^ 3) (hu : u ≤ m ^ 3 * simplices.length * M)
    (hw : w ≤ m ^ 3 * simplices.length * M) (ht : t ≤ m ^ 3 * simplices.length) :
    slpMeasure (simplexP1SLP S hM prim m simplices (t₀ : ℤ) (u : ℤ) (w : ℤ) (t : ℤ)) ≤
      simplexMeasureCap M S.q m simplices.length := by
  have h1 := slpMeasure_simplexP1SLP_le S hM prim m hm simplices hsimp_len t₀ u w t
  dsimp only at h1
  unfold simplexMeasureCap
  dsimp only
  have hbu : bitLen (u : ℤ) ≤ m ^ 3 * simplices.length * M + 1 :=
    (bitLen_le_natAbs_add_one (u : ℤ)).trans (by simpa using Nat.add_le_add_right hu 1)
  have hbw : bitLen (w : ℤ) ≤ m ^ 3 * simplices.length * M + 1 :=
    (bitLen_le_natAbs_add_one (w : ℤ)).trans (by simpa using Nat.add_le_add_right hw 1)
  have hbt : bitLen (t : ℤ) ≤ m ^ 3 * simplices.length + 1 :=
    (bitLen_le_natAbs_add_one (t : ℤ)).trans (by simpa using Nat.add_le_add_right ht 1)
  have hbt₀ : bitLen (t₀ : ℤ) ≤ m ^ 3 + 1 :=
    (bitLen_le_natAbs_add_one (t₀ : ℤ)).trans (by simpa using Nat.add_le_add_right ht₀ 1)
  set B₁ := bitLen (u : ℤ) + bitLen (w : ℤ) + bitLen (t : ℤ) + bitLen (t₀ : ℤ) + 2
  set B₂ := 2 * (m ^ 3 * simplices.length * M) + m ^ 3 * simplices.length + m ^ 3 + 10
  have hB : B₁ ≤ B₂ := by omega
  have hSx : M * (M + 3) + M * (8 + M * B₁ + B₁) + 6 ≤
      M * (M + 3) + M * (8 + M * B₂ + B₂) + 6 := by gcongr
  have hSf : (S.q - 1) ^ (m - 1) * (M * (M + 3) + M * (8 + M * B₁ + B₁) + 6) +
      (S.q - 1) ^ (m - 1) * (9 + 3 * (S.q - 1) ^ (m - 1)) + 6 ≤
      (S.q - 1) ^ (m - 1) * (M * (M + 3) + M * (8 + M * B₂ + B₂) + 6) +
      (S.q - 1) ^ (m - 1) * (9 + 3 * (S.q - 1) ^ (m - 1)) + 6 := by gcongr
  have hSc : simplices.length * (m * ((S.q - 1) ^ (m - 1) * (M * (M + 3) + M * (8 + M * B₁ + B₁) + 6) +
      (S.q - 1) ^ (m - 1) * (9 + 3 * (S.q - 1) ^ (m - 1)) + 6 + 4) + m * (2 * m + 3)) + 12 ≤
      simplices.length * (m * ((S.q - 1) ^ (m - 1) * (M * (M + 3) + M * (8 + M * B₂ + B₂) + 6) +
      (S.q - 1) ^ (m - 1) * (9 + 3 * (S.q - 1) ^ (m - 1)) + 6 + 4) + m * (2 * m + 3)) + 12 := by gcongr
  have hmSc := Nat.mul_le_mul_left m hSc
  exact h1.trans (by omega)

theorem vdmThetaCap_ge {M : ℕ} (yBase : List (SLP M)) {u B : ℕ} (hu : u ≤ B) :
    slpMeasure (ComplexA4Bridge.vdmCurveAt yBase (u : ℤ) 0 0) ≤ vdmThetaCap yBase B := by
  have h1 := ComplexA4Bridge.slpMeasure_vdmCurveAt_le yBase (u : ℤ) 0 0
  have hbu : bitLen (u : ℤ) ≤ B + 2 :=
    (bitLen_le_natAbs_add_one (u : ℤ)).trans (by have : (u : ℤ).natAbs = u := Int.natAbs_natCast u; omega)
  have hb0 : bitLen 0 = 1 := by simp [bitLen]
  rw [hb0] at h1
  unfold vdmThetaCap
  dsimp only
  have hbu1 : bitLen (u : ℤ) + 1 ≤ B + 3 := by omega
  have hmul : yBase.length * (8 + yBase.length * (bitLen (u : ℤ) + 1) + 1) ≤
      yBase.length * (8 + yBase.length * (B + 3) + 1) := by gcongr
  omega

/-! ## 3. Frobenius separator `buildFrobSepP`: measure, soundness, completeness, cost -/

theorem buildFrobSepP_measure_le {O : GOracle} {h : ℤ[X]} {b : List (ℚ × ℚ)}
    {S : ProjSpaceData h.natDegree} (hM : 0 < h.natDegree) (prim : Fin S.q)
    {J : SLP h.natDegree} (hrun : (buildFrobSepP h b S hM prim).run O = some J) :
    slpMeasure J ≤
      (S.q * S.q) * ((h.natDegree * h.natDegree * S.q) * (4 * (2 * h.natDegree + 4) + 5) +
        S.q * S.q + 7) + 2 +
      (4 * (h.natDegree + 1) + h.natDegree * h.natDegree * S.q + S.q * S.q + 4) := by
  unfold buildFrobSepP at hrun
  split_ifs at hrun with he
  · simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    have hsz : (⟨[.const 0]⟩ : SLP h.natDegree).size = 2 := by simp [SLP.size, SLPGate.constBits, bitLen]
    have hdg : (⟨[.const 0]⟩ : SLP h.natDegree).deg = 1 := rfl
    unfold slpMeasure; omega
  · rw [Prog.run_bind] at hrun
    cases hms : (multilinearSepFamilyP h b 4 S.q (frobQuadPairs S hM)).run O with
    | none => rw [hms] at hrun; simp [Prog.run_pure'] at hrun
    | some ws =>
      rw [hms] at hrun
      dsimp only at hrun
      split_ifs at hrun with hok
      · simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
        obtain ⟨hws_len, hws_w⟩ := hok
        have hplen : (frobQuadPairs S hM).length ≤ S.q * S.q := length_frobQuadPairs_le S hM
        have hflen : (frobQuadSet S hM prim).length ≤ h.natDegree * h.natDegree * S.q :=
          length_frobQuadSet_le S hM prim
        have hsz := size_comboMultilinearSLP_le ws (frobQuadSet S hM prim) (S.q * S.q)
          (fun p hp => (hws_w p hp).trans hplen)
        have hdg := deg_comboMultilinearSLP_le ws (frobQuadSet S hM prim)
        have hws_le : ws.length ≤ S.q * S.q := hws_len.trans hplen
        unfold slpMeasure
        have hsz' : (comboMultilinearSLP h.natDegree 4 ws (frobQuadSet S hM prim)).size ≤
            (S.q * S.q) * ((h.natDegree * h.natDegree * S.q) * (4 * (2 * h.natDegree + 4) + 5) +
              S.q * S.q + 7) + 2 := hsz.trans (by gcongr)
        have hdg' : (comboMultilinearSLP h.natDegree 4 ws (frobQuadSet S hM prim)).deg ≤
            4 * (h.natDegree + 1) + h.natDegree * h.natDegree * S.q + S.q * S.q + 4 := by omega
        omega
      · simp [Prog.run_pure'] at hrun

private lemma eval_relabel_comboMultilinear_map {M d : ℕ}
    (ws : List (ℤ × (Fin d → Fin M))) {S₁ S₂ : List (Fin d → Fin M)}
    (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup) (π : Perm (Fin M))
    (hmap : ∀ u : Fin d → Fin M, u ∈ S₁ ↔ (fun j => π (u j)) ∈ S₂) (x : Fin M → ℂ) :
    ((comboMultilinearSLP M d ws S₁).relabel π).eval x =
      (comboMultilinearSLP M d ws S₂).eval x := by
  rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup ws hnd₁, eval_comboMultilinearSLP_nodup ws hnd₂]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let eπ : (Fin d → Fin M) ≃ (Fin d → Fin M) :=
    ⟨fun u j => π (u j), fun u j => π⁻¹ (u j),
      fun u => funext fun j => π.symm_apply_apply (u j),
      fun u => funext fun j => π.apply_symm_apply (u j)⟩
  refine Finset.sum_bij (fun u _ => eπ u) ?_ (fun _ _ _ _ h => eπ.injective h) ?_ (fun _ _ => rfl)
  · intro u hu; rw [List.mem_toFinset] at hu ⊢; exact (hmap u).1 hu
  · intro v hv
    rw [List.mem_toFinset] at hv
    refine ⟨eπ.symm v, List.mem_toFinset.2 ?_, eπ.apply_symm_apply v⟩
    have h2 := (hmap (eπ.symm v)).2
    have heq : (fun j => π (eπ.symm v j)) = v := funext fun j => π.apply_symm_apply (v j)
    rw [heq] at h2
    exact h2 hv

private lemma frobQuadSet_pgammaL_mem_iff {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} [Fact S.p.Prime] [Nonempty (Fin S.d)]
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (c : Fin S.q)
    (γ : GammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) :
    let K := GaloisField S.p S.e
    let g : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K) γ)
    let σ : RingAut K := gammaSigma K (Fin S.d → K) γ
    ∀ u : Fin 4 → Fin M, u ∈ frobQuadSet S hM c ↔
      (fun j => g (u j)) ∈ frobQuadSet S hM (G.eK.symm (σ (G.eK c))) := by
  let K := GaloisField S.p S.e
  let g : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K) γ)
  let σ : RingAut K := gammaSigma K (Fin S.d → K) γ
  have hspec := gammaSigma_spec γ
  have hadd : ∀ x y : Fin S.d → K, γ.1 (x + y) = γ.1 x + γ.1 y := by
    obtain ⟨σ', hadd', _⟩ := γ.2; exact hadd'
  have himg := frobQuadSet_pgammaL_map G hM c (g := g) (h := projHom K (Fin S.d → K) γ) rfl
    (σ := σ) (fV := γ.1) hadd hspec (fun v hv => GaloisGroups.E2E.projPerm_mk γ v hv _)
  dsimp only
  intro u
  have hmem : (fun j => g (u j)) ∈ (frobQuadSet S hM (G.eK.symm (σ (G.eK c)))).toFinset ↔
      (fun j => g (u j)) ∈ (frobQuadSet S hM c).toFinset.image (fun t : Fin 4 → Fin M => g ∘ t) := by
    rw [himg]
  rw [← List.mem_toFinset, ← List.mem_toFinset, hmem, Finset.mem_image]
  constructor
  · intro hu; exact ⟨u, hu, rfl⟩
  · rintro ⟨t, ht, hteq⟩
    have htu : t = u := funext fun j => g.injective (congrFun hteq j)
    rwa [← htu]

theorem buildFrobSepP_sound {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    {J : SLP h.natDegree}
    (hrun : (buildFrobSepP h b S hM (findPrimElemFin S)).run O = some J) :
    have := G.hp
    have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    (∀ s ∈ (PGL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom,
      ∀ x : Fin h.natDegree → ℂ, (J.relabel s).eval x = J.eval x) ∧
    (∀ γ₁ γ₂ : GammaL K (Fin S.d → K),
      gammaSigma K (Fin S.d → K) γ₁ ≠ gammaSigma K (Fin S.d → K) γ₂ →
      slpVal ℓ (J.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁))) ≠
        slpVal ℓ (J.relabel (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)))) := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let : Fintype K := Fintype.ofFinite K
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hprim_gen : Subgroup.zpowers primU = ⊤ :=
    Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])
  unfold buildFrobSepP at hrun
  split_ifs at hrun with he
  · simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    refine ⟨fun s _ x => rfl, ?_⟩
    intro γ₁ γ₂ hne
    exfalso
    have he1 : S.e = 1 := by have := G.he; omega
    have hcard_p : Fintype.card K = S.p := by
      rw [← Nat.card_eq_fintype_card, hcardK, ← G.hq, he1, pow_one]
    have hfrob_id : frobAut K S.p = 1 := by
      apply RingEquiv.ext; intro x
      have h1 : (frobAut K S.p) x = x ^ S.p := by simpa using frobAut_pow_apply (K := K) S.p 1 x
      rw [h1]
      have hpx : x ^ S.p = x ^ Fintype.card K := congrArg (x ^ ·) hcard_p.symm
      rw [hpx]
      exact FiniteField.pow_card x
    have htriv : ∀ σ : RingAut K, σ = 1 := fun σ => by
      obtain ⟨j, hj⟩ := ringAut_pow_frob K S.p σ
      have hσF : σ = frobAut K S.p ^ j := RingEquiv.ext fun x => (hj x).trans (frobAut_pow_apply S.p j x).symm
      rw [hσF, hfrob_id, one_pow]
    exact hne ((htriv _).trans (htriv _).symm)
  · rw [Prog.run_bind] at hrun
    cases hms : (multilinearSepFamilyP h b 4 S.q (frobQuadPairs S hM)).run O with
    | none => rw [hms] at hrun; simp [Prog.run_pure'] at hrun
    | some ws =>
      rw [hms] at hrun; dsimp only at hrun
      split_ifs at hrun with hok
      · simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        have hsound := multilinearSepFamilyP_sound hO hg 4 S.q (frobQuadPairs S hM) ws hms
        constructor
        · rintro _ ⟨π, hπ, rfl⟩ x
          rw [PGL_eq_map] at hπ
          obtain ⟨γ, hγL, rfl⟩ := hπ
          have hσ1 : gammaSigma K (Fin S.d → K) γ = 1 :=
            MonoidHom.mem_ker.1 ((mem_ker_gammaSigma γ).2 hγL)
          have hmap := frobQuadSet_pgammaL_mem_iff G hM prim γ
          dsimp only at hmap
          rw [hσ1] at hmap
          have hfixed : G.eK.symm ((1 : RingAut K) (G.eK prim)) = prim := by simp
          rw [hfixed] at hmap
          exact eval_relabel_comboMultilinear_map ws (frobQuadSet_nodup_and_len G hM prim).1
            (frobQuadSet_nodup_and_len G hM prim).1 _ hmap x
        · intro γ₁ γ₂ hne
          set σ₁ := gammaSigma K (Fin S.d → K) γ₁
          set σ₂ := gammaSigma K (Fin S.d → K) γ₂
          set c₁ := G.eK.symm (σ₁ (G.eK prim))
          set c₂ := G.eK.symm (σ₂ (G.eK prim))
          have hc₁_nz : c₁ ≠ S.zeroQ := fun h0 => hprim.1 (by
            have := congrArg G.eK h0
            rw [G.eK.apply_symm_apply, G.eK_zero] at this
            exact σ₁.injective (this.trans (map_zero σ₁).symm))
          have hc₂_nz : c₂ ≠ S.zeroQ := fun h0 => hprim.1 (by
            have := congrArg G.eK h0
            rw [G.eK.apply_symm_apply, G.eK_zero] at this
            exact σ₂.injective (this.trans (map_zero σ₂).symm))
          have hc_ne : c₁ ≠ c₂ := fun heq => hne (by
            have hpeq : σ₁ (G.eK prim) = σ₂ (G.eK prim) := by
              have := congrArg G.eK heq
              simpa [c₁, c₂] using this
            apply RingEquiv.ext; intro x
            by_cases hx0 : x = 0
            · rw [hx0, map_zero, map_zero]
            · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top (Units.mk0 x hx0))
              have hx_eq : x = (G.eK prim) ^ k := by
                have := congrArg Units.val hk
                simpa [primU] using this.symm
              rw [hx_eq, map_zpow₀, map_zpow₀, hpeq])
          have hmem_pair : (frobQuadSet S hM c₁, frobQuadSet S hM c₂) ∈ frobQuadPairs S hM :=
            (mem_frobQuadPairs_iff S hM _).2 ⟨c₁, c₂, hc₁_nz, hc₂_nz, hc_ne, rfl⟩
          have hsep := hsound.2.2 _ hmem_pair
          have hev₁ := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
            (frobQuadSet_nodup_and_len G hM prim).1 (frobQuadSet_nodup_and_len G hM c₁).1
            (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₁)) (frobQuadSet_pgammaL_mem_iff G hM prim γ₁)
          have hev₂ := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
            (frobQuadSet_nodup_and_len G hM prim).1 (frobQuadSet_nodup_and_len G hM c₂).1
            (permCongr G.ι.symm (projHom K (Fin S.d → K) γ₂)) (frobQuadSet_pgammaL_mem_iff G hM prim γ₂)
          rw [hev₁, hev₂]
          exact hsep
      · simp [Prog.run_pure'] at hrun

theorem buildFrobSepP_complete {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    (hGA : have := G.hp; GalLab h ℓ ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom) :
    ∃ J, (buildFrobSepP h b S hM (findPrimElemFin S)).run O = some J := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  unfold buildFrobSepP
  split_ifs with he
  · exact ⟨⟨[.const 0]⟩, by simp⟩
  · have he2 : 2 ≤ S.e := by omega
    have hq4 : 4 ≤ S.q := by
      have hp2 : 2 ≤ S.p := G.hp.out.two_le
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ S.p ^ S.e := (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) he2)
        _ = S.q := G.hq
    have hfam_len : (frobQuadFam S hM).length ≤ S.q := by
      unfold frobQuadFam
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hfam_nd : ∀ T ∈ frobQuadFam S hM, T.Nodup := by
      intro T hT
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hT
      exact (frobQuadSet_nodup_and_len G hM c).1
    have hfam_le : ∀ T ∈ frobQuadFam S hM, T.length ≤ maxPairLen (frobQuadPairs S hM) := by
      intro T hT
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 hT
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc₁
      have hex_c₂ : ∃ c₂ : Fin S.q, c₂ ≠ S.zeroQ ∧ c₁ ≠ c₂ := by
        let filt := (List.finRange S.q).filter fun c => decide (c ≠ S.zeroQ ∧ c ≠ c₁)
        have hsub : (Finset.univ.filter fun c : Fin S.q => c ≠ S.zeroQ ∧ c ≠ c₁).Nonempty := by
          have hcard : 1 ≤ (Finset.univ.filter fun c : Fin S.q => c ≠ S.zeroQ ∧ c ≠ c₁).card := by
            have hc1 : ((Finset.univ : Finset (Fin S.q)).erase S.zeroQ |>.erase c₁).card ≥ S.q - 2 := by
              have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin S.q))) (a := S.zeroQ)
              have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin S.q)).erase S.zeroQ) (a := c₁)
              simp only [Finset.card_univ, Fintype.card_fin] at h1
              omega
            have hle : ((Finset.univ : Finset (Fin S.q)).erase S.zeroQ |>.erase c₁) ⊆
                Finset.univ.filter fun c : Fin S.q => c ≠ S.zeroQ ∧ c ≠ c₁ := by
              intro c hc
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
              exact Finset.mem_filter.2 ⟨Finset.mem_univ c, hc.2, hc.1⟩
            have := Finset.card_le_card hle
            omega
          exact Finset.card_pos.1 (by omega)
        obtain ⟨c₂, hc₂⟩ := hsub
        have h2 := (Finset.mem_filter.1 hc₂).2
        exact ⟨c₂, h2.1, h2.2.symm⟩
      obtain ⟨c₂, hc₂, hne⟩ := hex_c₂
      have hmem := (mem_frobQuadPairs_iff S hM _).2 ⟨c₁, c₂, hc₁, hc₂, hne, rfl⟩
      exact (maxPairLen_spec (frobQuadPairs S hM) _ hmem).1
    have hpairs_mem : ∀ p ∈ frobQuadPairs S hM, p.1 ∈ frobQuadFam S hM ∧ p.2 ∈ frobQuadFam S hM := by
      intro p hp
      obtain ⟨c₁, c₂, hc₁, hc₂, _, rfl⟩ := (mem_frobQuadPairs_iff S hM p).1 hp
      exact ⟨List.mem_map.2 ⟨c₁, List.mem_filter.2 ⟨List.mem_finRange c₁, decide_eq_true hc₁⟩, rfl⟩,
        List.mem_map.2 ⟨c₂, List.mem_filter.2 ⟨List.mem_finRange c₂, decide_eq_true hc₂⟩, rfl⟩⟩
    have hne : ∀ p ∈ frobQuadPairs S hM, p.1.toFinset ≠ p.2.toFinset := by
      intro p hp heq
      obtain ⟨c₁, c₂, _, _, hne_c, rfl⟩ := (mem_frobQuadPairs_iff S hM p).1 hp
      exact hne_c (frobQuadSet_inj G hM heq)
    have hgal : ∀ π ∈ GalLab h ℓ, TupleFamilyStable (frobQuadFam S hM) π := by
      intro π hπ T hT
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hT
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc
      obtain ⟨gP, hgP, rfl⟩ := hGA hπ
      rw [PGammaL_eq_range] at hgP
      obtain ⟨γ, rfl⟩ := hgP
      set σ := gammaSigma K (Fin S.d → K) γ
      set c' := G.eK.symm (σ (G.eK c))
      have hc' : c' ≠ S.zeroQ := fun h0 => hc (G.eK.injective (by
        have h1 := congrArg G.eK h0
        rw [G.eK.apply_symm_apply, G.eK_zero] at h1
        exact (σ.injective (h1.trans (map_zero σ).symm)).trans G.eK_zero.symm))
      refine ⟨frobQuadSet S hM c', List.mem_map.2 ⟨c', List.mem_filter.2 ⟨List.mem_finRange c',
        decide_eq_true hc'⟩, rfl⟩, frobQuadSet_pgammaL_mem_iff G hM c γ⟩
    obtain ⟨ws, hws, hlen, hw, _⟩ := multilinearSepFamilyP_complete hO hg 4 S.q (frobQuadFam S hM)
      (frobQuadPairs S hM) hfam_len hfam_nd hfam_le hpairs_mem hne hgal
    rw [Prog.run_bind, hws]
    dsimp only
    have hchk : (ws.length ≤ (frobQuadPairs S hM).length &&
        ws.all fun p => decide (p.1.natAbs ≤ (frobQuadPairs S hM).length)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨hlen.le, hw⟩
    simp only [hchk, ↓reduceIte, Prog.run_pure']
    exact ⟨_, rfl⟩

theorem buildFrobSepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
      (hM : 0 < h.natDegree) (prim : Fin S.q),
      (buildFrobSepP h b S hM prim).cost O ≤ K * (inSize h b + h.natDegree + S.q + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := cost_multilinearSepFamilyP hO hA
  let Bfn : ℕ → ℕ := fun Y => Km * (Y + Y ^ 4 + Y * Y + Y * Y * Y + 4 + Y + 2) ^ Km
  have hB : PolyB Bfn := polyB_mul (polyB_const Km) (polyB_pow (polyB_add (polyB_add (polyB_add
    (polyB_add (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 4))
      (polyB_mul polyB_id polyB_id)) (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id))
      (polyB_const 4)) polyB_id) (polyB_const 2)) Km)
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun h b S hM prim => le_trans ?_ (hK _)⟩
  set Y := inSize h b + h.natDegree + S.q
  unfold buildFrobSepP
  split_ifs with he
  · simp
  · rw [Prog.cost_bind]
    have htail : ∀ opt : Option (List (ℤ × (Fin 4 → Fin h.natDegree))),
        (match opt with
        | none => pure none
        | some ws =>
          if ws.length ≤ (frobQuadPairs S hM).length &&
              ws.all fun p => decide (p.1.natAbs ≤ (frobQuadPairs S hM).length) then
            pure (some (comboMultilinearSLP h.natDegree 4 ws (frobQuadSet S hM prim)))
          else pure none : GProg (Option (SLP h.natDegree))).cost O = 0 := by
      intro opt; cases opt with
      | none => simp
      | some ws =>
        by_cases hc : (ws.length ≤ (frobQuadPairs S hM).length &&
            ws.all fun p => decide (p.1.natAbs ≤ (frobQuadPairs S hM).length)) = true <;> simp [hc]
    rw [htail, add_zero]
    refine (hKm h b 4 S.q (frobQuadPairs S hM)).trans ?_
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Km)
    have h1 : h.natDegree ^ 4 ≤ Y ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h2 : (frobQuadPairs S hM).length ≤ Y * Y :=
      (length_frobQuadPairs_le S hM).trans (Nat.mul_le_mul (by omega) (by omega))
    have h3 : maxPairLen (frobQuadPairs S hM) ≤ Y * Y * Y :=
      (maxPairLen_frobQuadPairs_le S hM).trans (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
    omega

/-! ## 4. Subgroup `N_m = K_m ⋊ ⟨φ⟩` and simplex separator `findSimplexSepP` -/

/-- The subgroup `N_m = K_m ⋊ ⟨φ⟩ ≤ tr G.ι.symm PΓL_d(K)` consisting of all projective semilinear
maps `proj(L) * φ^s` with `det L ∈ (Kˣ)^m`. -/
def nmSubgroup {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (m : ℕ) : Subgroup (Perm (Fin M)) where
  carrier :=
    haveI := G.hp
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    { g : Perm (Fin M) |
      ∃ (L : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)) (s : ℕ),
        (∃ a : Kˣ, LinearEquiv.det L = a ^ m) ∧
        g = permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) *
            (permCongr G.ι.symm (projHom K (Fin S.d → K)
              ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)) ^ s }
  one_mem' := by
    have := G.hp
    have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    refine ⟨LinearEquiv.refl _ _, 0, ⟨1, by simp⟩, ?_⟩
    simp only [pow_zero, mul_one]
    change (1 : Perm (Fin M)) = permCongrHom G.ι.symm (projHom K (Fin S.d → K) 1)
    rw [map_one, map_one]
  mul_mem' := by
    have := G.hp
    have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
    rintro _ _ ⟨L₁, s₁, ⟨a₁, ha₁⟩, rfl⟩ ⟨L₂, s₂, ⟨a₂, ha₂⟩, rfl⟩
    let σ : K ≃+* K := (frobAut K S.p) ^ s₁
    have hφ_pow : (φ_g.1 ^ s₁) = coordAut S.d σ := (coordAut_pow (frobAut K S.p) s₁).symm
    let L₂' : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
      { toEquiv := (coordAut S.d σ) * linearToPerm _ _ L₂ * (coordAut S.d σ)⁻¹
        map_add' := fun v w => by
          change (coordAut S.d σ) (L₂ ((coordAut S.d σ)⁻¹ (v + w))) =
            (coordAut S.d σ) (L₂ ((coordAut S.d σ)⁻¹ v)) + (coordAut S.d σ) (L₂ ((coordAut S.d σ)⁻¹ w))
          have hi : (coordAut S.d σ)⁻¹ (v + w) = (coordAut S.d σ)⁻¹ v + (coordAut S.d σ)⁻¹ w :=
            funext fun j => map_add σ.symm (v j) (w j)
          rw [hi, map_add]
          funext j; exact map_add σ _ _
        map_smul' := fun c v => by
          change (coordAut S.d σ) (L₂ ((coordAut S.d σ)⁻¹ (c • v))) = c • (coordAut S.d σ) (L₂ ((coordAut S.d σ)⁻¹ v))
          have hi : (coordAut S.d σ)⁻¹ (c • v) = σ.symm c • (coordAut S.d σ)⁻¹ v :=
            funext fun j => map_mul σ.symm c (v j)
          rw [hi, map_smul]
          funext j; change σ (σ.symm c * L₂ ((coordAut S.d σ)⁻¹ v) j) = c * σ (L₂ ((coordAut S.d σ)⁻¹ v) j)
          rw [map_mul, σ.apply_symm_apply] }
    have hdet' : LinearEquiv.det L₂' = Units.map σ.toRingHom.toMonoidHom (LinearEquiv.det L₂) := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.coe_map, LinearEquiv.coe_det]
      let B := Pi.basisFun K (Fin S.d)
      rw [← LinearMap.det_toMatrix B, ← LinearMap.det_toMatrix B]
      change ((LinearMap.toMatrix B B) ↑L₂').det = σ.toRingHom ((LinearMap.toMatrix B B) ↑L₂).det
      rw [RingHom.map_det]
      congr 1
      ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      change σ (L₂ ((coordAut S.d σ)⁻¹ (B j)) i) = σ (L₂ (B j) i)
      have hBj : (coordAut S.d σ)⁻¹ (B j) = B j := by
        funext r
        change σ.symm (B j r) = B j r
        rw [show B j = Pi.single j (1 : K) from Pi.basisFun_apply K (Fin S.d) j]
        by_cases hr : r = j
        · subst hr; simp
        · simp [Pi.single_eq_of_ne hr]
      rw [hBj]
    refine ⟨L₁ * L₂', s₁ + s₂, ⟨a₁ * Units.map σ.toRingHom.toMonoidHom a₂, ?_⟩, ?_⟩
    · rw [map_mul, ha₁, hdet', ha₂, map_pow, mul_pow]
    · change permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₁, _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ s₁ *
          (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L₂, _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ s₂) =
          permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ (L₁ * L₂'), _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ (s₁ + s₂)
      simp only [← map_pow, ← map_mul]
      congr 2; apply Subtype.ext
      change linearToPerm _ _ L₁ * φ_g.1 ^ s₁ * (linearToPerm _ _ L₂ * φ_g.1 ^ s₂) =
        linearToPerm _ _ (L₁ * L₂') * φ_g.1 ^ (s₁ + s₂)
      rw [map_mul, pow_add]
      have hL2' : linearToPerm _ _ L₂' = φ_g.1 ^ s₁ * linearToPerm _ _ L₂ * (φ_g.1 ^ s₁)⁻¹ := by
        rw [hφ_pow]; rfl
      rw [hL2']; group
  inv_mem' := by
    have := G.hp
    have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let : Fintype K := Fintype.ofFinite K
    let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
    rintro _ ⟨L, s, ⟨a, ha⟩, rfl⟩
    have hφ_ord : φ_g.1 ^ S.e = 1 := by
      rw [← coordAut_pow]
      have hfe : (frobAut K S.p) ^ S.e = 1 := by
        apply RingEquiv.ext; intro x
        rw [frobAut_pow_apply]
        change x ^ (S.p ^ S.e) = x
        have hcard : Fintype.card K = S.p ^ S.e := by
          rw [← Nat.card_eq_fintype_card]; exact GaloisField.card S.p S.e (by have := G.he; omega)
        rw [← hcard]; exact FiniteField.pow_card x
      rw [hfe]; ext v j; rfl
    let t : ℕ := S.e - s % S.e
    have hφ_inv : (φ_g.1 ^ s)⁻¹ = φ_g.1 ^ t := by
      have hdiv := Nat.div_add_mod s S.e
      have hmod : s % S.e < S.e := Nat.mod_lt s (by have := G.he; omega)
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add]
      have hst : s + t = S.e * (s / S.e) + S.e := by dsimp only [t]; omega
      rw [hst, ← mul_add_one, pow_mul, hφ_ord, one_pow]
    let σ : K ≃+* K := (frobAut K S.p) ^ t
    have hφ_pow : (φ_g.1 ^ t) = coordAut S.d σ := (coordAut_pow (frobAut K S.p) t).symm
    let Linv' : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
      { toEquiv := (coordAut S.d σ) * linearToPerm _ _ L⁻¹ * (coordAut S.d σ)⁻¹
        map_add' := fun v w => by
          change (coordAut S.d σ) (L⁻¹ ((coordAut S.d σ)⁻¹ (v + w))) =
            (coordAut S.d σ) (L⁻¹ ((coordAut S.d σ)⁻¹ v)) + (coordAut S.d σ) (L⁻¹ ((coordAut S.d σ)⁻¹ w))
          have hi : (coordAut S.d σ)⁻¹ (v + w) = (coordAut S.d σ)⁻¹ v + (coordAut S.d σ)⁻¹ w :=
            funext fun j => map_add σ.symm (v j) (w j)
          rw [hi, map_add]; funext j; exact map_add σ _ _
        map_smul' := fun c v => by
          change (coordAut S.d σ) (L⁻¹ ((coordAut S.d σ)⁻¹ (c • v))) = c • (coordAut S.d σ) (L⁻¹ ((coordAut S.d σ)⁻¹ v))
          have hi : (coordAut S.d σ)⁻¹ (c • v) = σ.symm c • (coordAut S.d σ)⁻¹ v :=
            funext fun j => map_mul σ.symm c (v j)
          rw [hi, map_smul]; funext j
          change σ (σ.symm c * L⁻¹ ((coordAut S.d σ)⁻¹ v) j) = c * σ (L⁻¹ ((coordAut S.d σ)⁻¹ v) j)
          rw [map_mul, σ.apply_symm_apply] }
    have hdet' : LinearEquiv.det Linv' = Units.map σ.toRingHom.toMonoidHom (LinearEquiv.det L⁻¹) := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.coe_map, LinearEquiv.coe_det]
      let B := Pi.basisFun K (Fin S.d)
      rw [← LinearMap.det_toMatrix B, ← LinearMap.det_toMatrix B]
      change ((LinearMap.toMatrix B B) ↑Linv').det = σ.toRingHom ((LinearMap.toMatrix B B) ↑L⁻¹).det
      rw [RingHom.map_det]
      congr 1; ext i j
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      change σ (L⁻¹ ((coordAut S.d σ)⁻¹ (B j)) i) = σ (L⁻¹ (B j) i)
      have hBj : (coordAut S.d σ)⁻¹ (B j) = B j := by
        funext r; change σ.symm (B j r) = B j r
        rw [show B j = Pi.single j (1 : K) from Pi.basisFun_apply K (Fin S.d) j]
        by_cases hr : r = j
        · subst hr; simp
        · simp [Pi.single_eq_of_ne hr]
      rw [hBj]
    refine ⟨Linv', t, ⟨Units.map σ.toRingHom.toMonoidHom a⁻¹, ?_⟩, ?_⟩
    · rw [hdet', map_inv, ha, map_inv, map_pow, ← inv_pow, ← map_inv]
    · change (permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L, _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ s)⁻¹ =
          permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ Linv', _⟩) *
          (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ t
      simp only [← map_pow, ← map_mul, ← map_inv]
      congr 2; apply Subtype.ext
      change (linearToPerm _ _ L * φ_g.1 ^ s)⁻¹ = linearToPerm _ _ Linv' * φ_g.1 ^ t
      have hL' : linearToPerm _ _ Linv' = φ_g.1 ^ t * linearToPerm _ _ L⁻¹ * (φ_g.1 ^ t)⁻¹ := by
        rw [hφ_pow]; rfl
      rw [hL', mul_inv_rev, hφ_inv, map_inv]
      group

theorem nmSubgroup_le_pgammaL {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (m : ℕ) :
    have := G.hp
    nmSubgroup G m ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  dsimp only
  intro g hg
  obtain ⟨L, s, _, rfl⟩ := hg
  have h1 : permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) ∈
      (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom :=
    ⟨_, by rw [PGammaL_eq_range]; exact ⟨_, rfl⟩, rfl⟩
  have h2 : permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩) ∈
      (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom :=
    ⟨_, by rw [PGammaL_eq_range]; exact ⟨_, rfl⟩, rfl⟩
  exact Subgroup.mul_mem _ h1 (Subgroup.pow_mem _ h2 s)

theorem psl_le_nmSubgroup {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (m : ℕ) :
    have := G.hp
    (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom ≤ nmSubgroup G m := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  dsimp only
  intro g hg
  obtain ⟨π, hπ, rfl⟩ := hg
  rw [PSL_eq_map] at hπ
  obtain ⟨γ, hγSL, rfl⟩ := hπ
  obtain ⟨L, hLdet, hLperm⟩ := hγSL
  refine ⟨L, 0, ⟨1, by rw [one_pow]; exact hLdet⟩, ?_⟩
  rw [pow_zero, mul_one]
  change permCongr G.ι.symm (projHom K (Fin S.d → K) γ) =
    permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
  congr 2; apply Subtype.ext; exact hLperm.symm

theorem nmSubgroup_coset_spec {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ∣ S.d)
    (hmq : m ∣ S.q - 1) :
    have := G.hp
    let K := GaloisField S.p S.e
    let δ := diagGenPerm S hM (findPrimElemFin S)
    let cosM := (List.range m).map (δ ^ ·)
    (∀ a ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom,
      ∀ j : Fin cosM.length, ∃ j' : Fin cosM.length, ∃ s ∈ nmSubgroup G m,
        a * cosM.get j = cosM.get j' * s) ∧
    (∀ j₁ j₂ : Fin cosM.length, ∀ s ∈ nmSubgroup G m,
      cosM.get j₁ = cosM.get j₂ * s → j₁ = j₂) := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  have : NeZero S.d := ⟨by have := G.hd9; omega⟩
  let K := GaloisField S.p S.e
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  set δ := diagGenPerm S hM prim
  set cosM := (List.range m).map (δ ^ ·)
  have hlen : cosM.length = m := by simp [cosM]
  have hget : ∀ j : Fin cosM.length, cosM.get j = δ ^ j.1 := fun j => by
    simp [cosM, List.get_eq_getElem]
  have hd_ge : m ≤ S.d := Nat.le_of_dvd (by have := G.hd9; omega) hmd
  have hδ_mem : δ ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom := by
    change diagGenPerm S hM (findPrimElemFin S) ∈ _
    rw [diagGenPerm_spec G hM]
    exact ⟨_, by rw [PGammaL_eq_range]; exact ⟨_, rfl⟩, rfl⟩
  dsimp only
  constructor
  · intro a ha j
    have haj : a * cosM.get j ∈ (PGammaL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom := by
      rw [hget j]; exact Subgroup.mul_mem _ ha (Subgroup.pow_mem _ hδ_mem j.1)
    obtain ⟨r, s, _, L, hLdet, heq⟩ := pgammaL_coset_decomp_nm G hM m hm hd_ge hmq 0 0 0 0 haj
    refine ⟨⟨r.1, by rw [hlen]; exact r.2⟩,
      permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) *
        (permCongr G.ι.symm (projHom K (Fin S.d → K)
          ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)) ^ s,
      ⟨L, s, hLdet, rfl⟩, ?_⟩
    rw [hget ⟨r.1, _⟩, ← mul_assoc]
    exact heq
  · intro j₁ j₂ s hs heq
    rw [hget j₁, hget j₂] at heq
    obtain ⟨L, k, ⟨a, ha⟩, rfl⟩ := hs
    let D₁ : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ j₁.1)
    let D₂ : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ j₂.1)
    have hδp : ∀ r : ℕ, δ ^ r = permCongr G.ι.symm (projHom K (Fin S.d → K)
        ⟨linearToPerm _ _ (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r)),
          GLV_le_GammaL _ _ ⟨_, rfl⟩⟩) := fun r => by
      dsimp only [δ]
      rw [diagGenPerm_spec G hM]
      change (permCongrHom G.ι.symm (projHom K (Fin S.d → K) _)) ^ r =
        permCongrHom G.ι.symm (projHom K (Fin S.d → K) _)
      rw [← map_pow, ← map_pow]
      congr 2; apply Subtype.ext
      change (linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU)) ^ r =
        linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r))
      rw [← map_pow, dgLin_pow]
    rw [hδp j₁.1, hδp j₂.1] at heq
    let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
    have hproj_eq : projHom K (Fin S.d → K) ⟨linearToPerm _ _ D₁, GLV_le_GammaL _ _ ⟨D₁, rfl⟩⟩ =
        projHom K (Fin S.d → K) (⟨linearToPerm _ _ D₂, GLV_le_GammaL _ _ ⟨D₂, rfl⟩⟩ *
          ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩ * φ_g ^ k) := by
      apply (permCongrHom G.ι.symm).injective
      simp only [map_mul, map_pow]
      rw [mul_assoc]
      exact heq
    have hker : (⟨linearToPerm _ _ D₁, GLV_le_GammaL _ _ ⟨D₁, rfl⟩⟩ : GammaL K (Fin S.d → K))⁻¹ *
        (⟨linearToPerm _ _ D₂, GLV_le_GammaL _ _ ⟨D₂, rfl⟩⟩ *
          ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩ * φ_g ^ k) ∈
        (projHom K (Fin S.d → K)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hproj_eq, inv_mul_cancel]
    have hker_eq := gammaL_ker_projHom_eq_scalars (K := K) (V := Fin S.d → K)
      (by rw [Module.finrank_fin_fun]; have := G.hd9; omega)
    rw [hker_eq] at hker
    obtain ⟨c, hc_sc⟩ := hker
    have hc : (⟨linearToPerm _ _ D₁, GLV_le_GammaL _ _ ⟨D₁, rfl⟩⟩ : GammaL K (Fin S.d → K))⁻¹ *
        (⟨linearToPerm _ _ D₂, GLV_le_GammaL _ _ ⟨D₂, rfl⟩⟩ *
          ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩ * φ_g ^ k) =
        ⟨linearToPerm _ _ (LinearEquiv.smulOfUnit c), GLV_le_GammaL _ _ ⟨_, rfl⟩⟩ := hc_sc.symm
    have hsig := congrArg (gammaSigma K (Fin S.d → K)) hc
    have hsig_lin : ∀ E : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K),
        gammaSigma K (Fin S.d → K) ⟨linearToPerm _ _ E, GLV_le_GammaL _ _ ⟨E, rfl⟩⟩ = 1 :=
      fun E => MonoidHom.mem_ker.1 ((mem_ker_gammaSigma _).2 ⟨E, rfl⟩)
    have hL1 : gammaSigma K (Fin S.d → K) ⟨linearToPerm (GaloisField S.p S.e) (Fin S.d → K) L,
        GLV_le_GammaL _ _ ⟨L, rfl⟩⟩ = 1 := hsig_lin L
    simp only [map_mul, map_inv, map_pow, hsig_lin, hL1, inv_one, one_mul] at hsig
    have hφk1 : φ_g ^ k = 1 := by
      apply Subtype.ext
      have h1 : (φ_g ^ k).1 = coordAut S.d ((frobAut K S.p) ^ k) := by
        change φ_g.1 ^ k = _; exact (coordAut_pow (frobAut K S.p) k).symm
      rw [h1]
      have hsig_φ : gammaSigma K (Fin S.d → K) φ_g = frobAut K S.p := gammaSigma_coordAut (frobAut K S.p)
      rw [hsig_φ] at hsig
      rw [hsig]; ext v l; rfl
    rw [hφk1, mul_one] at hc
    have hlin_eq : D₁⁻¹ * (D₂ * L) = LinearEquiv.smulOfUnit c := by
      have hv := congrArg Subtype.val hc
      apply LinearEquiv.ext; intro v
      exact congrArg (fun p : Perm (Fin S.d → K) => p v) hv
    have hdet_eq := congrArg LinearEquiv.det hlin_eq
    rw [map_mul, map_inv, map_mul, det_dgLin, det_dgLin, ha] at hdet_eq
    have hdet_sc : LinearEquiv.det (LinearEquiv.smulOfUnit c : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)) = c ^ S.d := by
      apply Units.ext
      rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
      have hsm : (LinearEquiv.smulOfUnit c : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K)).toLinearMap =
          (c : K) • LinearMap.id := by apply LinearMap.ext; intro v; rfl
      rw [hsm, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    rw [hdet_sc] at hdet_eq
    obtain ⟨kd, hkd⟩ := hmd
    have hpow_m : (primU : Kˣ) ^ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) = (a * c⁻¹ ^ kd) ^ m := by
      have h1 : (primU ^ j₁.1)⁻¹ * (primU ^ j₂.1 * a ^ m) = c ^ S.d := hdet_eq
      have h2 : primU ^ j₁.1 = primU ^ j₂.1 * a ^ m * (c ^ S.d)⁻¹ := by
        rw [← h1]; group
      have h3 : primU ^ j₂.1 * a ^ m * (c ^ S.d)⁻¹ * (primU ^ j₂.1)⁻¹ = a ^ m * (c ^ S.d)⁻¹ := by
        rw [mul_assoc, mul_comm (primU ^ j₂.1), mul_assoc, mul_comm (c ^ S.d)⁻¹, mul_inv_cancel_left]
      rw [zpow_sub, zpow_natCast, zpow_natCast, h2, h3, hkd, mul_comm m kd, pow_mul, ← inv_pow, ← inv_pow, mul_pow]
    obtain ⟨kq, hkq⟩ := hmq
    have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
    have hord : orderOf primU = S.q - 1 := hprim.2
    have hord_pow : ((primU : Kˣ) ^ ((j₁.1 : ℤ) - (j₂.1 : ℤ))) ^ kq = 1 := by
      rw [hpow_m, ← pow_mul, ← hkq, ← hord]
      have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
      rw [hord, ← hcardU, Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [← zpow_natCast, ← zpow_mul] at hord_pow
    have hdvd := orderOf_dvd_iff_zpow_eq_one.2 hord_pow
    rw [hord, hkq] at hdvd
    have hkq_pos : 0 < kq := by
      have hq2 : 2 ≤ S.q := by
        have hp2 : 2 ≤ S.p := G.hp.out.two_le
        rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
      have hq1 : 1 ≤ S.q - 1 := by omega
      nlinarith
    have hmdvd_sub : (m : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ) := by
      obtain ⟨z, hz⟩ := hdvd
      refine ⟨z, ?_⟩
      have hne0 : (kq : ℤ) ≠ 0 := by omega
      have : ((j₁.1 : ℤ) - (j₂.1 : ℤ)) * (kq : ℤ) = (m : ℤ) * z * (kq : ℤ) := by
        calc _ = ((m * kq : ℕ) : ℤ) * z := hz
          _ = (m : ℤ) * z * (kq : ℤ) := by push_cast; ring
      exact mul_right_cancel₀ hne0 this
    obtain ⟨z, hz⟩ := hmdvd_sub
    have h1lt : j₁.1 < m := by simpa [cosM] using j₁.2
    have h2lt : j₂.1 < m := by simpa [cosM] using j₂.2
    have hz0 : z = 0 := by nlinarith
    rw [hz0, mul_zero] at hz
    exact Fin.ext (by omega)

theorem simplexP1_nm_inv {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ S.d)
    (hmq : m ∣ S.q - 1) (t₀ u w t : ℤ) {s : Perm (Fin M)} (hs : s ∈ nmSubgroup G m)
    (x : Fin M → ℂ) :
    ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).relabel s).eval x =
      (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).eval x := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  obtain ⟨L, k, hLdet, rfl⟩ := hs
  let P := simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t
  let gL := permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
  let φ := permCongr G.ι.symm (projHom K (Fin S.d → K)
    ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)
  have hφ_pow : ∀ (r : ℕ) (z : Fin M → ℂ), (P.relabel (φ ^ r)).eval z = P.eval z := by
    intro r; induction r with
    | zero => intro z; simp [SLP.eval_relabel]
    | succ r ih =>
      intro z
      rw [pow_succ', SLP.eval_relabel]
      have h1 : (P.relabel (φ * φ ^ r)).eval z = (P.relabel (φ ^ r)).eval (z ∘ φ) := by
        simp [SLP.eval_relabel, Function.comp_def]
      rw [← SLP.eval_relabel, h1, ih (z ∘ φ), ← SLP.eval_relabel]
      exact simplexP1_frob_inv G hM m hm hmq t₀ u w t z
  have h1 : (P.relabel (gL * φ ^ k)).eval x = (P.relabel (φ ^ k)).eval (x ∘ gL) := by
    simp [SLP.eval_relabel, Function.comp_def]
  rw [h1, hφ_pow k (x ∘ gL), ← SLP.eval_relabel]
  exact simplexP1_km_inv G hM m hm hmd hmq t₀ u w t L hLdet x

theorem findSimplexSepP_measure_le {O : GOracle} {h : ℤ[X]} {b : List (ℚ × ℚ)}
    {S : ProjSpaceData h.natDegree} (hM : 0 < h.natDegree) (prim : Fin S.q) (m : ℕ)
    {Q : SLP h.natDegree} (hrun : (findSimplexSepP h b S hM prim m).run O = some Q) :
    slpMeasure Q ≤ simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length := by
  unfold findSimplexSepP at hrun
  obtain ⟨t₀, _, ht₀⟩ := firstSomeM_eq_some hrun
  rw [Prog.run_bind] at ht₀
  cases hv : (ComplexA4Bridge.vdmBoxScanP h b _ _ _ _ _).run O with
  | none => rw [hv] at ht₀; simp [Prog.run_pure'] at ht₀
  | some Q' =>
    rw [hv] at ht₀; dsimp only at ht₀
    split_ifs at ht₀ with hcap
    · simp only [Prog.run_pure', Option.some.injEq] at ht₀
      subst ht₀; exact hcap
    · simp [Prog.run_pure'] at ht₀

theorem findSimplexSepP_sound {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    (hGA : have := G.hp; GalLab h ℓ ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    {m : ℕ} (hm : 2 ≤ m) (hmd : m ∣ S.d) (hmq : m ∣ S.q - 1)
    {Q : SLP h.natDegree}
    (hrun : (findSimplexSepP h b S hM (findPrimElemFin S) m).run O = some Q) :
    (∀ s ∈ nmSubgroup G m, ∀ x : Fin h.natDegree → ℂ, (Q.relabel s).eval x = Q.eval x) ∧
    Function.Injective (fun j : Fin m =>
      slpVal ℓ (Q.relabel ⇑((diagGenPerm S hM (findPrimElemFin S)) ^ j.1))) := by
  have := G.hp
  have hd_ge : m ≤ S.d := Nat.le_of_dvd (by have := G.hd9; omega) hmd
  obtain ⟨hcos, hcos_uniq⟩ := nmSubgroup_coset_spec G hM m hm hmd hmq
  unfold findSimplexSepP at hrun
  obtain ⟨t₀, _, ht₀⟩ := firstSomeM_eq_some hrun
  rw [Prog.run_bind] at ht₀
  cases hv : (ComplexA4Bridge.vdmBoxScanP h b ((List.range m).map (diagGenPerm S hM (findPrimElemFin S) ^ ·))
      (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ))
      (m ^ 3 * (enumSimplices S m).length * h.natDegree)
      (m ^ 3 * (enumSimplices S m).length * h.natDegree)
      (m ^ 3 * (enumSimplices S m).length)).run O with
  | none => rw [hv] at ht₀; simp [Prog.run_pure'] at ht₀
  | some Q' =>
    rw [hv] at ht₀; dsimp only at ht₀
    split_ifs at ht₀ with hcap
    · simp only [Prog.run_pure', Option.some.injEq] at ht₀
      subst ht₀
      obtain ⟨u, w, t, _, _, _, rfl, hinj⟩ := ComplexA4Bridge.vdmBoxScanP_sound hO hg
        (nmSubgroup G m) _ hGA _ hcos hcos_uniq
        (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ))
        (fun tr s hs x => simplexP1_nm_inv G hM m hm hd_ge hmq t₀ tr.1 tr.2.1 tr.2.2 hs x)
        _ _ _ _ hv
      refine ⟨fun s hs x => simplexP1_nm_inv G hM m hm hd_ge hmq t₀ u w t hs x, ?_⟩
      intro j₁ j₂ heq
      set cosM := (List.range m).map (diagGenPerm S hM (findPrimElemFin S) ^ ·)
      have hlen : cosM.length = m := by simp [cosM]
      have hget : ∀ j : Fin m, cosM.get ⟨j.1, by rw [hlen]; exact j.2⟩ =
          diagGenPerm S hM (findPrimElemFin S) ^ j.1 := fun j => by
        simp [cosM, List.get_eq_getElem]
      have heq' : (fun j : Fin cosM.length =>
            slpVal ℓ ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ) u w t).relabel
              (cosM.get j))) ⟨j₁.1, by rw [hlen]; exact j₁.2⟩ =
          (fun j : Fin cosM.length =>
            slpVal ℓ ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ) u w t).relabel
              (cosM.get j))) ⟨j₂.1, by rw [hlen]; exact j₂.2⟩ := by
        dsimp only; rw [hget j₁, hget j₂]; dsimp only at heq; exact heq
      have hinj' : (⟨j₁.1, by rw [hlen]; exact j₁.2⟩ : Fin cosM.length) = ⟨j₂.1, by rw [hlen]; exact j₂.2⟩ :=
        hinj heq'
      exact Fin.ext (Fin.mk.inj hinj')
    · simp [Prog.run_pure'] at ht₀

theorem findSimplexSepP_complete {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    (hGA : have := G.hp; GalLab h ℓ ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    {pL r : ℕ} (hpL : pL.Prime) (hm3 : 3 ≤ pL ^ r) (hmd : pL ^ r ∣ S.d) (hmq : pL ^ r ∣ S.q - 1) :
    ∃ Q, (findSimplexSepP h b S hM (findPrimElemFin S) (pL ^ r)).run O = some Q := by
  have := G.hp
  set m := pL ^ r
  have hm2 : 2 ≤ m := by omega
  have hd_ge : m ≤ S.d := Nat.le_of_dvd (by have := G.hd9; omega) hmd
  have hℓv_inj : Function.Injective (fun i : Fin h.natDegree => (ℓ i : ℂ)) :=
    fun i j hij => ℓ.injective (Subtype.ext hij)
  obtain ⟨t₀, u, w, t, ht₀, hu, hw, ht, hhit⟩ :=
    simplexP1_box_hit G hM hpL hm3 hmd hmq (fun i => (ℓ i : ℂ)) hℓv_inj
  obtain ⟨hcos, hcos_uniq⟩ := nmSubgroup_coset_spec G hM m hm2 hmd hmq
  set cosM := (List.range m).map (diagGenPerm S hM (findPrimElemFin S) ^ ·)
  have hlen : cosM.length = m := by simp [cosM]
  have hv_comp := ComplexA4Bridge.vdmBoxScanP_complete hO hg (nmSubgroup G m) _ hGA cosM hcos hcos_uniq
    (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ))
    (fun tr s hs x => simplexP1_nm_inv G hM m hm2 hd_ge hmq t₀ tr.1 tr.2.1 tr.2.2 hs x)
    (m ^ 3 * (enumSimplices S m).length * h.natDegree)
    (m ^ 3 * (enumSimplices S m).length * h.natDegree)
    (m ^ 3 * (enumSimplices S m).length)
    ⟨u, w, t, hu, hw, ht, fun j₁ j₂ heq => by
      have hget : ∀ j : Fin cosM.length, cosM.get j = diagGenPerm S hM (findPrimElemFin S) ^ j.1 := fun j => by
        simp [cosM, List.get_eq_getElem]
      dsimp only at heq
      rw [hget j₁, hget j₂] at heq
      have h1 := hhit (a₁ := ⟨j₁.1, by simpa [cosM, m] using j₁.2⟩) (a₂ := ⟨j₂.1, by simpa [cosM, m] using j₂.2⟩) heq
      exact Fin.ext (Fin.mk.inj h1)⟩
  obtain ⟨Q, hQ⟩ := hv_comp
  obtain ⟨u', w', t', hu', hw', ht', rfl, _⟩ := ComplexA4Bridge.vdmBoxScanP_sound hO hg
    (nmSubgroup G m) _ hGA cosM hcos hcos_uniq
    (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ))
    (fun tr s hs x => simplexP1_nm_inv G hM m hm2 hd_ge hmq t₀ tr.1 tr.2.1 tr.2.2 hs x)
    _ _ _ Q hQ
  have hcap : slpMeasure (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ) u' w' t') ≤
      simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length :=
    simplexMeasureCap_ge S hM (findPrimElemFin S) m (by omega) (enumSimplices S m)
      (fun C hC => ((enumSimplices_spec G m).2.2 C |>.1 hC).1) ht₀ hu' hw' ht'
  unfold findSimplexSepP
  have ht₀_mem : t₀ ∈ List.range (m ^ 3 + 1) := List.mem_range.2 (Nat.lt_succ_of_le ht₀)
  have hne : ((do match (← ComplexA4Bridge.vdmBoxScanP h b cosM
      (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ))
      (m ^ 3 * (enumSimplices S m).length * h.natDegree)
      (m ^ 3 * (enumSimplices S m).length * h.natDegree)
      (m ^ 3 * (enumSimplices S m).length)) with
      | none => pure none
      | some Q' => if Q'.size + Q'.deg ≤ simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length
          then pure (some Q') else pure none) : GProg (Option (SLP h.natDegree))).run O =
      some (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) (t₀ : ℤ) u' w' t') := by
    rw [Prog.run_bind, hQ]
    dsimp only
    unfold slpMeasure at hcap
    simp only [hcap, ↓reduceIte, Prog.run_pure']
  exact firstSomeM_isSome ht₀_mem hne

theorem findSimplexSepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
      (hM : 0 < h.natDegree) (prim : Fin S.q) (m : ℕ), 1 ≤ m →
      (findSimplexSepP h b S hM prim m).cost O ≤
        K * (inSize h b + h.natDegree + m + S.q + (enumSimplices S m).length +
          (S.q - 1) ^ (m - 1) + 2) ^ K := by
  obtain ⟨Kv, hKv⟩ := ComplexA4Bridge.vdmBoxScanP_cost hO hA
  let Bbox : ℕ → ℕ := fun Y => (Y ^ 3 * Y * Y + 1) * (Y ^ 3 * Y * Y + 1) * (Y ^ 3 * Y + 1)
  let Bcap : ℕ → ℕ := fun Y =>
    let Bu := Y ^ 3 * Y * Y
    let Bt := Y ^ 3 * Y
    let B := 2 * Bu + Bt + Y ^ 3 + 10
    let Sx := Y * (Y + 3) + Y * (8 + Y * B + B) + 6
    let Sf := Y * Sx + Y * (9 + 3 * Y) + 6
    let Df := 2 * Y + Y + 8
    let Sc := Y * (Y * (Sf + 4) + Y * (2 * Y + 3)) + 12
    let Dc := Y * (Df + Y + 3) + 3
    (Y ^ 3 + 1) + Y * Sc + 2 * Y + Y ^ 2 * (2 + Y * (5 + Y * (Y + (Y + 1) * (Y + 2)))) +
      8 * (Y + 1) ^ 4 + 2 * Y + 16 + (2 * Y ^ 2 + 4) * (Dc + Y + Y + 5)
  let Gfn : ℕ → ℕ := fun Y => (Y ^ 3 + 1) * (Kv * (Bbox Y + Y + Y + Y + Bcap Y + 2) ^ Kv)
  have hBbox : PolyB Bbox :=
    polyB_mul (polyB_mul (polyB_add (polyB_mul (polyB_mul (polyB_pow polyB_id 3) polyB_id) polyB_id) (polyB_const 1))
      (polyB_add (polyB_mul (polyB_mul (polyB_pow polyB_id 3) polyB_id) polyB_id) (polyB_const 1)))
      (polyB_add (polyB_mul (polyB_pow polyB_id 3) polyB_id) (polyB_const 1))
  have hBcap : PolyB Bcap := by
    let pBu : ℕ → ℕ := fun Y => Y ^ 3 * Y * Y
    let pBt : ℕ → ℕ := fun Y => Y ^ 3 * Y
    let pB : ℕ → ℕ := fun Y => 2 * pBu Y + pBt Y + Y ^ 3 + 10
    let pSx : ℕ → ℕ := fun Y => Y * (Y + 3) + Y * (8 + Y * pB Y + pB Y) + 6
    let pSf : ℕ → ℕ := fun Y => Y * pSx Y + Y * (9 + 3 * Y) + 6
    let pDf : ℕ → ℕ := fun Y => 2 * Y + Y + 8
    let pSc : ℕ → ℕ := fun Y => Y * (Y * (pSf Y + 4) + Y * (2 * Y + 3)) + 12
    let pDc : ℕ → ℕ := fun Y => Y * (pDf Y + Y + 3) + 3
    have h1 : PolyB pBu := polyB_mul (polyB_mul (polyB_pow polyB_id 3) polyB_id) polyB_id
    have h2 : PolyB pBt := polyB_mul (polyB_pow polyB_id 3) polyB_id
    have h3 : PolyB pB := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) h1) h2) (polyB_pow polyB_id 3)) (polyB_const 10)
    have h4 : PolyB pSx := polyB_add (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 3)))
      (polyB_mul polyB_id (polyB_add (polyB_add (polyB_const 8) (polyB_mul polyB_id h3)) h3))) (polyB_const 6)
    have h5 : PolyB pSf := polyB_add (polyB_add (polyB_mul polyB_id h4)
      (polyB_mul polyB_id (polyB_add (polyB_const 9) (polyB_mul (polyB_const 3) polyB_id)))) (polyB_const 6)
    have h6 : PolyB pDf := polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) polyB_id) (polyB_const 8)
    have h7 : PolyB pSc := polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add h5 (polyB_const 4)))
      (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 3))))) (polyB_const 12)
    have h8 : PolyB pDc := polyB_add (polyB_mul polyB_id (polyB_add (polyB_add h6 polyB_id) (polyB_const 3))) (polyB_const 3)
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_pow polyB_id 3) (polyB_const 1)) (polyB_mul polyB_id h7))
      (polyB_mul (polyB_const 2) polyB_id))
      (polyB_mul (polyB_pow polyB_id 2) (polyB_add (polyB_const 2) (polyB_mul polyB_id
        (polyB_add (polyB_const 5) (polyB_mul polyB_id (polyB_add polyB_id
          (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add polyB_id (polyB_const 2))))))))))
      (polyB_mul (polyB_const 8) (polyB_pow (polyB_add polyB_id (polyB_const 1)) 4)))
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 16))
      (polyB_mul (polyB_add (polyB_mul (polyB_const 2) (polyB_pow polyB_id 2)) (polyB_const 4))
        (polyB_add (polyB_add (polyB_add h8 polyB_id) polyB_id) (polyB_const 5)))
  have hG : PolyB Gfn := polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))
    (polyB_mul (polyB_const Kv) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      hBbox polyB_id) polyB_id) polyB_id) hBcap) (polyB_const 2)) Kv))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun h b S hM prim m hm => le_trans ?_ (hK _)⟩
  set Y := inSize h b + h.natDegree + m + S.q + (enumSimplices S m).length + (S.q - 1) ^ (m - 1)
  have hcap_le : simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length ≤ Bcap Y := by
    unfold simplexMeasureCap
    dsimp only [Bcap]
    have hM_Y : h.natDegree ≤ Y := by omega
    have hm_Y : m ≤ Y := by omega
    have hNc_Y : (enumSimplices S m).length ≤ Y := by omega
    have hQm_Y : (S.q - 1) ^ (m - 1) ≤ Y := by omega
    gcongr
  unfold findSimplexSepP
  dsimp only
  refine (cost_firstSomeM_le O _ (List.range (m ^ 3 + 1))
    (c := Kv * (Bbox Y + Y + Y + Y + Bcap Y + 2) ^ Kv) fun t₀ ht₀ => ?_).trans ?_
  · rw [Prog.cost_bind]
    have htail : ∀ opt : Option (SLP h.natDegree),
        (match opt with
        | none => pure none
        | some Q => if Q.size + Q.deg ≤ simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length
            then pure (some Q) else pure none : GProg (Option (SLP h.natDegree))).cost O = 0 := by
      intro opt; cases opt with
      | none => simp
      | some Q =>
        dsimp only
        by_cases hc : Q.size + Q.deg ≤ simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length <;>
          simp [hc]
    rw [htail, add_zero]
    have hsimp_len : ∀ C ∈ enumSimplices S m, C.length = m := fun C hC =>
      ((enumIncTuples_spec h.natDegree m 0).2.2 C |>.1 (List.mem_filter.1 hC).1).1
    have ht₀_le : t₀ ≤ m ^ 3 := by have := List.mem_range.1 ht₀; omega
    have hm_bd : ∀ tr ∈ ComplexA4Bridge.vdmBoxTriples
        (m ^ 3 * (enumSimplices S m).length * h.natDegree)
        (m ^ 3 * (enumSimplices S m).length * h.natDegree)
        (m ^ 3 * (enumSimplices S m).length),
        slpMeasure (simplexP1SLP S hM prim m (enumSimplices S m) (t₀ : ℤ) tr.1 tr.2.1 tr.2.2) ≤ Bcap Y := by
      intro tr htr
      obtain ⟨⟨hu0, huB⟩, ⟨hw0, hwB⟩, ⟨ht0, htB⟩⟩ := ComplexA4Bridge.mem_vdmBoxTriples.1 htr
      lift tr.1 to ℕ using hu0 with un
      lift tr.2.1 to ℕ using hw0 with wn
      lift tr.2.2 to ℕ using ht0 with tn
      exact (simplexMeasureCap_ge S hM prim m hm (enumSimplices S m) hsimp_len ht₀_le
        (by exact_mod_cast huB) (by exact_mod_cast hwB) (by exact_mod_cast htB)).trans hcap_le
    refine (hKv h b _ _ _ _ _ (Bcap Y) hm_bd).trans ?_
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kv)
    have hbox : (m ^ 3 * (enumSimplices S m).length * h.natDegree + 1) *
        (m ^ 3 * (enumSimplices S m).length * h.natDegree + 1) *
        (m ^ 3 * (enumSimplices S m).length + 1) ≤ Bbox Y := by
      dsimp only [Bbox]
      have hM_Y : h.natDegree ≤ Y := by omega
      have hm_Y : m ≤ Y := by omega
      have hNc_Y : (enumSimplices S m).length ≤ Y := by omega
      gcongr
    have hclen : ((List.range m).map (diagGenPerm S hM prim ^ ·)).length = m := by simp
    rw [hclen]; omega
  · rw [List.length_range]
    refine Nat.mul_le_mul_right _ ?_
    have hm_Y : m ≤ Y := by omega
    gcongr

/-! ## 5. Prime-power divisor list builder `buildDivSepsP` -/

theorem buildDivSepsP_measure_le {O : GOracle} {h : ℤ[X]} {b : List (ℚ × ℚ)}
    {S : ProjSpaceData h.natDegree} (hM : 0 < h.natDegree) (prim : Fin S.q)
    {ms : List ℕ} {Qs : List (SLP h.natDegree)}
    (hrun : (buildDivSepsP h b S hM prim ms).run O = some Qs) :
    ∃ hlen : Qs.length = ms.length,
    ∀ (i : Fin ms.length),
      slpMeasure (Qs.get ⟨i.1, hlen.symm ▸ i.2⟩) ≤
        if ms.get i = 2 then 30 * h.natDegree ^ 2 + 20
        else simplexMeasureCap h.natDegree S.q (ms.get i) (enumSimplices S (ms.get i)).length := by
  induction ms generalizing Qs with
  | nil =>
    simp only [buildDivSepsP, Prog.run_pure', Option.some.injEq] at hrun
    subst hrun; exact ⟨rfl, fun i => i.elim0⟩
  | cons m rest ih =>
    simp only [buildDivSepsP, Prog.run_bind] at hrun
    cases hhead : (if m = 2 then pure (some (deltaPGSLP h.natDegree))
        else findSimplexSepP h b S hM prim m).run O with
    | none => rw [hhead] at hrun; simp [Prog.run_pure'] at hrun
    | some Q =>
      rw [hhead] at hrun; dsimp only at hrun
      rw [Prog.run_bind] at hrun
      cases htail : (buildDivSepsP h b S hM prim rest).run O with
      | none => rw [htail] at hrun; simp [Prog.run_pure'] at hrun
      | some Qrest =>
        rw [htail] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        obtain ⟨hlen, hrest⟩ := ih htail
        refine ⟨by simp [hlen], fun i => ?_⟩
        cases i using Fin.cases with
        | zero =>
          change slpMeasure Q ≤ if m = 2 then 30 * h.natDegree ^ 2 + 20
            else simplexMeasureCap h.natDegree S.q m (enumSimplices S m).length
          split_ifs at hhead ⊢ with hm2
          · simp only [Prog.run_pure', Option.some.injEq] at hhead
            subst hhead; exact slpMeasure_deltaPGSLP_le h.natDegree
          · exact findSimplexSepP_measure_le hM prim m hhead
        | succ j => exact hrest j

theorem buildDivSepsP_sound {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    (hGA : have := G.hp; GalLab h ℓ ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    {ms : List ℕ} (hms : ∀ m ∈ ms, 2 ≤ m ∧ m ∣ S.d ∧ m ∣ S.q - 1)
    {Qs : List (SLP h.natDegree)}
    (hrun : (buildDivSepsP h b S hM (findPrimElemFin S) ms).run O = some Qs) :
    have := G.hp
    ∃ hlen : Qs.length = ms.length,
    (∀ Q ∈ Qs, ∀ s ∈ (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
        (permCongrHom G.ι.symm).toMonoidHom,
      ∀ x : Fin h.natDegree → ℂ, (Q.relabel s).eval x = Q.eval x) ∧
    (∀ i : Fin ms.length,
      let m := ms.get i
      let Q := Qs.get ⟨i.1, hlen.symm ▸ i.2⟩
      (m = 2 → Q = deltaPGSLP h.natDegree) ∧
      (m ≠ 2 →
        (∀ s ∈ nmSubgroup G m, ∀ x : Fin h.natDegree → ℂ, (Q.relabel s).eval x = Q.eval x) ∧
        Function.Injective (fun j : Fin m =>
          slpVal ℓ (Q.relabel ⇑((diagGenPerm S hM (findPrimElemFin S)) ^ j.1))))) := by
  have := G.hp
  let K := GaloisField S.p S.e
  let : DecidableEq (ℙ K (Fin S.d → K)) := Classical.decEq _
  let : Fintype (ℙ K (Fin S.d → K)) := Fintype.ofFinite _
  dsimp only
  induction ms generalizing Qs with
  | nil =>
    simp only [buildDivSepsP, Prog.run_pure', Option.some.injEq] at hrun
    subst hrun; exact ⟨rfl, (fun _ h => nomatch h), fun i => i.elim0⟩
  | cons m rest ih =>
    simp only [buildDivSepsP, Prog.run_bind] at hrun
    cases hhead : (if m = 2 then pure (some (deltaPGSLP h.natDegree))
        else findSimplexSepP h b S hM (findPrimElemFin S) m).run O with
    | none => rw [hhead] at hrun; simp [Prog.run_pure'] at hrun
    | some Q =>
      rw [hhead] at hrun; dsimp only at hrun
      rw [Prog.run_bind] at hrun
      cases htail : (buildDivSepsP h b S hM (findPrimElemFin S) rest).run O with
      | none => rw [htail] at hrun; simp [Prog.run_pure'] at hrun
      | some Qrest =>
        rw [htail] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        obtain ⟨hm2, hmd, hmq⟩ := hms m List.mem_cons_self
        obtain ⟨hlen, hpsl_rest, hspec_rest⟩ := ih (fun x hx => hms x (List.mem_cons_of_mem _ hx)) htail
        have hQ_psl : ∀ s ∈ (PSL K (Fin S.d → K)).map (permCongrHom G.ι.symm).toMonoidHom,
            ∀ x : Fin h.natDegree → ℂ, (Q.relabel s).eval x = Q.eval x := by
          split_ifs at hhead with heq2
          · simp only [Prog.run_pure', Option.some.injEq] at hhead
            subst hhead; subst heq2
            rintro _ ⟨π, hπ, rfl⟩ x
            rw [eval_deltaPGSLP_relabel]
            have hp_odd : Odd S.p := by
              have hq_odd : Odd S.q := by
                have hq2 : 2 ≤ S.q := by
                  have hp2 : 2 ≤ S.p := G.hp.out.two_le
                  rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
                obtain ⟨t, ht⟩ := hmq
                exact ⟨t, by omega⟩
              rw [← G.hq] at hq_odd
              rcases Nat.even_or_odd S.p with ⟨t, ht⟩ | hodd
              · exfalso
                have hev : Even (S.p ^ S.e) := by
                  rw [ht, ← two_mul, mul_pow]
                  have he1 : 1 ≤ S.e := G.he
                  rw [show S.e = (S.e - 1) + 1 by omega, pow_succ, mul_assoc]
                  exact ⟨2 ^ (S.e - 1) * t ^ ((S.e - 1) + 1), by ring⟩
                exact (Nat.not_even_iff_odd.2 hq_odd) hev
              · exact hodd
            have hsgn : Perm.sign ((permCongrHom G.ι.symm).toMonoidHom π) = 1 := by
              change Perm.sign (permCongr G.ι.symm π) = 1
              rw [Perm.sign_permCongr]
              exact perm_sign_psl_eq_one (by have := G.hd9; omega) hp_odd hπ
            rw [hsgn]; simp
          · intro s hs x
            have hsnd := findSimplexSepP_sound hO hg G hM hGA hm2 hmd hmq hhead
            exact hsnd.1 s (psl_le_nmSubgroup G m hs) x
        refine ⟨by simp [hlen], fun Q' hQ' s hs x => ?_, fun i => ?_⟩
        · rcases List.mem_cons.1 hQ' with rfl | hQ'
          · exact hQ_psl s hs x
          · exact hpsl_rest Q' hQ' s hs x
        · cases i using Fin.cases with
          | zero =>
            dsimp only [List.get_eq_getElem, List.getElem_cons_zero]
            constructor
            · intro hm2'; change m = 2 at hm2'; rw [ite_eq_left hm2'] at hhead
              simp only [Prog.run_pure', Option.some.injEq] at hhead; exact hhead.symm
            · intro hne2; change m ≠ 2 at hne2; rw [ite_eq_right hne2] at hhead
              exact findSimplexSepP_sound hO hg G hM hGA hm2 hmd hmq hhead
          | succ j => exact hspec_rest j

theorem buildDivSepsP_complete {O : GOracle} (hO : Level0Spec O)
    {h : ℤ[X]} {b : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h b ℓ)
    {n : ℕ} {Lb : Fin h.natDegree → Fin h.natDegree → Fin h.natDegree → Bool}
    {S : ProjSpaceData h.natDegree} (G : VerifiedProjGeom n Lb S) (hM : 0 < h.natDegree)
    (hGA : have := G.hp; GalLab h ℓ ≤ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom)
    {ms : List ℕ}
    (hms : ∀ m ∈ ms, ∃ pL r : ℕ, pL.Prime ∧ m = pL ^ r ∧ 2 ≤ m ∧ m ∣ S.d ∧ m ∣ S.q - 1) :
    ∃ Qs, (buildDivSepsP h b S hM (findPrimElemFin S) ms).run O = some Qs := by
  induction ms with
  | nil => exact ⟨[], by simp [buildDivSepsP]⟩
  | cons m rest ih =>
    obtain ⟨pL, r, hpL, rfl, hm2, hmd, hmq⟩ := hms m List.mem_cons_self
    obtain ⟨Qrest, hrest⟩ := ih fun x hx => hms x (List.mem_cons_of_mem _ hx)
    simp only [buildDivSepsP, Prog.run_bind]
    by_cases heq2 : pL ^ r = 2
    · rw [ite_eq_left heq2, Prog.run_pure']
      dsimp only; rw [Prog.run_bind, hrest]; exact ⟨_, Prog.run_pure' _ _⟩
    · rw [ite_eq_right heq2]
      obtain ⟨Q, hQ⟩ := findSimplexSepP_complete hO hg G hM hGA hpL (by omega) hmd hmq
      rw [hQ]; dsimp only; rw [Prog.run_bind, hrest]; exact ⟨_, Prog.run_pure' _ _⟩

theorem buildDivSepsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (h : ℤ[X]) (b : List (ℚ × ℚ)) (S : ProjSpaceData h.natDegree)
      (hM : 0 < h.natDegree) (prim : Fin S.q) (ms : List ℕ) (B_m B_nc B_q : ℕ),
      (∀ m ∈ ms, 1 ≤ m ∧ m ≤ B_m ∧ (enumSimplices S m).length ≤ B_nc ∧ (S.q - 1) ^ (m - 1) ≤ B_q) →
      (buildDivSepsP h b S hM prim ms).cost O ≤
        K * (ms.length + inSize h b + h.natDegree + B_m + S.q + B_nc + B_q + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := findSimplexSepP_cost hO hA
  let Gfn : ℕ → ℕ := fun Y => Y * (Ks * (Y + 2) ^ Ks)
  have hG : PolyB Gfn := polyB_mul polyB_id (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ks))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun h b S hM prim ms B_m B_nc B_q hms => le_trans ?_ (hK _)⟩
  set Y := ms.length + inSize h b + h.natDegree + B_m + S.q + B_nc + B_q
  have haux : ∀ l : List ℕ,
      (∀ m ∈ l, 1 ≤ m ∧ m ≤ B_m ∧ (enumSimplices S m).length ≤ B_nc ∧ (S.q - 1) ^ (m - 1) ≤ B_q) →
      (buildDivSepsP h b S hM prim l).cost O ≤ l.length * (Ks * (Y + 2) ^ Ks) := by
    intro l
    induction l with
    | nil => intro _; simp [buildDivSepsP]
    | cons m rest ih =>
      intro hl
      obtain ⟨hm1, hmB, hncB, hqB⟩ := hl m List.mem_cons_self
      have hih := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [buildDivSepsP, Prog.cost_bind, List.length_cons]
      have hhead : (if m = 2 then pure (some (deltaPGSLP h.natDegree))
          else findSimplexSepP h b S hM prim m).cost O ≤ Ks * (Y + 2) ^ Ks := by
        split_ifs
        · simp
        · refine (hKs h b S hM prim m hm1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Ks))
          omega
      have htail : (match (if m = 2 then pure (some (deltaPGSLP h.natDegree))
            else findSimplexSepP h b S hM prim m).run O with
          | none => pure none
          | some Q =>
            buildDivSepsP h b S hM prim rest >>= fun rest? =>
              match rest? with
              | none => pure none
              | some r => pure (some (Q :: r)) : GProg (Option (List (SLP h.natDegree)))).cost O ≤
          rest.length * (Ks * (Y + 2) ^ Ks) := by
        cases (if m = 2 then pure (some (deltaPGSLP h.natDegree))
            else findSimplexSepP h b S hM prim m).run O with
        | none => simp
        | some Q =>
          rw [Prog.cost_bind]
          have h2 : (match (buildDivSepsP h b S hM prim rest).run O with
              | none => pure none
              | some r => pure (some (Q :: r)) : GProg (Option (List (SLP h.natDegree)))).cost O = 0 := by
            cases (buildDivSepsP h b S hM prim rest).run O <;> simp
          rw [h2, add_zero]; exact hih
      calc _ ≤ Ks * (Y + 2) ^ Ks + rest.length * (Ks * (Y + 2) ^ Ks) := Nat.add_le_add hhead htail
        _ = (rest.length + 1) * (Ks * (Y + 2) ^ Ks) := by ring
  exact (haux ms hms).trans (Nat.mul_le_mul_right _ (by omega))

end OuterHelpersProofs

end GaloisGroups.E2E.Primitive

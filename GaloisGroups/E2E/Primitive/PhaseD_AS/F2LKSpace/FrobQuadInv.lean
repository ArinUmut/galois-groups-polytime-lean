import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.Recog
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.PhiGL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL

/-!
# Family `F2.L`: QRH-Free Outer Invariants — Prime-Power Divisors, `Δ_PG`, and `frobQuadSet`

Provides computable builders (all verified `#assert_computable`) and proofs for the non-simplex
components of the QRH-free outer solver on `PG(d - 1, q)` (`d ≥ 9`):
1. `primePowDivs`: prime-power Hall divisors `m = ℓ^r || g` via `ComplexA4Bridge.ppowPart`.
2. `deltaPGSLP`: `∏_{i < j} (X_i - X_j)` via `cyclicPolyProdSLP 1`, with `Perm.sign = 1` on
   `PSL_d(q)` (odd `q`) and `Perm.sign δ = -1` via `Omega2fSLP.pgl_sgn_diag_neg_one`.
3. `frobQuadSet` / `frobQuadFam`: `PGL_d(q)`-invariant collinear cross-ratio 4-tuples separating
   all Frobenius cosets in `PΓL_d(q)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable builders -/

/-- Prime-power Hall divisors `m = ℓ^r || g` (`m ≥ 2`) computed via `ComplexA4Bridge.ppowPart`. -/
def primePowDivs (g : ℕ) : List ℕ :=
  (Nat.primeFactorsList g).dedup.map (ComplexA4Bridge.ppowPart g)

/-- Vandermonde discriminant `∏_{0 ≤ i < j < M} (X_i - X_j)` as an `SLP M`, built via
`ComplexA4Bridge.cyclicPolyProdSLP 1`. -/
def deltaPGSLP (M : ℕ) : SLP M :=
  let factors : List (List (SLP M)) :=
    (List.finRange M).flatMap fun i =>
      ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j =>
        ([⟨[.var i, .var j, .sub 0 1]⟩] : List (SLP M))
  (ComplexA4Bridge.cyclicPolyProdSLP 1 factors).getD 0 ⟨[.const 0]⟩

/-- Collinear ordered 4-tuples `(u, v, [u + t v], [u + (c t) v])` (`u ≠ v`, `t ≠ 0`) in
`PG(d - 1, q)` with projective cross-ratio `c`. -/
def frobQuadSet {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (c : Fin S.q) :
    List (Fin 4 → Fin M) :=
  (List.finRange M).flatMap fun u =>
    ((List.finRange M).filter fun v => decide (u ≠ v)).flatMap fun v =>
      ((List.finRange S.q).filter fun t => decide (t ≠ S.zeroQ)).map fun t =>
        let p2 := findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT t (S.cvec v j))) hM
        let p3 := findPointOfVecFin S
          (fun j => S.addT (S.cvec u j) (S.mulT (S.mulT c t) (S.cvec v j))) hM
        ![u, v, p2, p3]

/-- Family of all nonzero cross-ratio 4-tuple sets `frobQuadSet S hM c` (`c ≠ 0`). -/
def frobQuadFam {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) : List (List (Fin 4 → Fin M)) :=
  ((List.finRange S.q).filter fun c => decide (c ≠ S.zeroQ)).map (frobQuadSet S hM)

#assert_computable primePowDivs deltaPGSLP frobQuadSet frobQuadFam

/-! ## 2. Proofs for `primePowDivs`, `deltaPGSLP`, and `frobQuadSet` -/

noncomputable section FrobQuadInvProofs

theorem mem_primePowDivs_iff {g : ℕ} (hg : g ≠ 0) (m : ℕ) :
    m ∈ primePowDivs g ↔ ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ g ∧ m = ℓ ^ g.factorization ℓ := by
  unfold primePowDivs
  simp only [List.mem_map, List.mem_dedup, Nat.mem_primeFactorsList hg]
  constructor
  · rintro ⟨ℓ, ⟨hℓ, hdvd⟩, rfl⟩
    exact ⟨ℓ, hℓ, hdvd, ComplexA4Bridge.ppowPart_eq_pow_factorization hℓ hg⟩
  · rintro ⟨ℓ, hℓ, hdvd, rfl⟩
    exact ⟨ℓ, ⟨hℓ, hdvd⟩, ComplexA4Bridge.ppowPart_eq_pow_factorization hℓ hg⟩

theorem primePowDivs_props {g : ℕ} (hg : 0 < g) :
    (primePowDivs g).length ≤ g ∧
    ∀ m ∈ primePowDivs g, 2 ≤ m ∧ m ∣ g ∧ m ≤ ComplexA4Bridge.MaxPrimePowDiv g ∧ m ≤ g := by
  have hg0 : g ≠ 0 := by omega
  constructor
  · unfold primePowDivs
    rw [List.length_map]
    have hnd : (Nat.primeFactorsList g).dedup.Nodup := List.nodup_dedup _
    have hcard : (Nat.primeFactorsList g).dedup.toFinset.card ≤ (Finset.Icc 1 g).card := by
      refine Finset.card_le_card fun x hx => ?_
      have hx' := (Nat.mem_primeFactorsList hg0).1 (List.mem_dedup.1 (List.mem_toFinset.1 hx))
      exact Finset.mem_Icc.2 ⟨hx'.1.one_lt.le, Nat.le_of_dvd hg hx'.2⟩
    rw [List.toFinset_card_of_nodup hnd, Nat.card_Icc] at hcard
    omega
  · intro m hm
    obtain ⟨ℓ, hℓ, hdvd, rfl⟩ := (mem_primePowDivs_iff hg0 m).1 hm
    have hfac1 : 1 ≤ g.factorization ℓ := (hℓ.dvd_iff_one_le_factorization hg0).1 hdvd
    have h2 : 2 ≤ ℓ ^ g.factorization ℓ :=
      hℓ.two_le.trans (Nat.le_self_pow (by omega) ℓ)
    have hd : ℓ ^ g.factorization ℓ ∣ g := by
      rw [← ComplexA4Bridge.ppowPart_eq_pow_factorization hℓ hg0]
      exact ComplexA4Bridge.ppowPart_dvd g ℓ
    have hmax := ComplexA4Bridge.pow_factorization_le_maxPrimePowDiv hℓ hg0
    exact ⟨h2, hd, hmax, Nat.le_of_dvd hg hd⟩

private lemma pair_list_props (M : ℕ) :
    let ps := (List.finRange M).flatMap fun i =>
      ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)
    ps.Nodup ∧ ps.length ≤ M * M ∧ ∀ p, p ∈ ps ↔ p.1.1 < p.2.1 := by
  intro ps
  have hmem : ∀ p : Fin M × Fin M, p ∈ ps ↔ p.1.1 < p.2.1 := fun ⟨i, j⟩ => by
    simp only [ps, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_filter,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, hlt, rfl, rfl⟩; exact hlt
    · intro hlt; exact ⟨i, j, hlt, rfl, rfl⟩
  have hnd : ps.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact ((List.nodup_finRange M).filter _).map fun a b h => (Prod.mk.inj h).2
    · refine (List.nodup_finRange M).imp_of_mem fun {i₁ i₂} _ _ hne p hp1 hp2 => ?_
      simp only [List.mem_map, List.mem_filter] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  have hlen : ps.length ≤ M * M := by
    have hcard : ps.toFinset.card ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
      Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
    exact hcard
  exact ⟨hnd, hlen, hmem⟩

theorem eval_deltaPGSLP (M : ℕ) (x : Fin M → ℂ) :
    (deltaPGSLP M).eval x =
      ∏ p ∈ (Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1), (x p.1 - x p.2) := by
  unfold deltaPGSLP
  set ps := (List.finRange M).flatMap fun i =>
    ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)
  have hfac_eq : ((List.finRange M).flatMap fun i =>
      ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j =>
        ([⟨[.var i, .var j, .sub 0 1]⟩] : List (SLP M))) =
      ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)) := by
    simp only [ps, List.map_flatMap, List.map_map]; rfl
  rw [hfac_eq]
  have hcyc := ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by norm_num : 0 < 1))
    (ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M))) x (ζ := 1) (by simp)
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one, List.map_map] at hcyc
  rw [hcyc]
  have hterm : (ps.map fun p => (([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)).getD 0 ⟨[.const 0]⟩).eval x) =
      ps.map fun p => x p.1 - x p.2 := by
    refine List.map_congr_left fun p _ => ?_
    simp [SLP.eval, SLP.values, SLPGate.eval, slpScan_cons, slpScan_nil]
  dsimp only [Function.comp_def]
  rw [hterm]
  obtain ⟨hnd, _, hmem⟩ := pair_list_props M
  have hset : ps.toFinset = Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1 := by
    ext p; rw [List.mem_toFinset, Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_univ _, (hmem p).1 h⟩, fun h => (hmem p).2 h.2⟩
  rw [← hset, List.prod_toFinset _ hnd]

theorem eval_deltaPGSLP_relabel (M : ℕ) (π : Perm (Fin M)) (x : Fin M → ℂ) :
    ((deltaPGSLP M).relabel π).eval x = (Perm.sign π : ℂ) * (deltaPGSLP M).eval x := by
  rw [SLP.eval_relabel, eval_deltaPGSLP, eval_deltaPGSLP]
  have hvdm : ∀ (y : Fin M → ℂ),
      (∏ p ∈ (Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1), (y p.1 - y p.2)) =
      (-1 : ℂ) ^ ((Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1).card) *
        (Matrix.vandermonde y).det := by
    intro y
    rw [Matrix.det_vandermonde]
    have hprod : (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (y j - y i)) =
        ∏ p ∈ (Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1), (y p.2 - y p.1) := by
      rw [Finset.prod_sigma' Finset.univ (fun i : Fin M => Finset.Ioi i) (fun i j => y j - y i)]
      refine Finset.prod_bij (fun s _ => (s.1, s.2))
        (fun s hs => by
          rw [Finset.mem_sigma] at hs
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.1 (Finset.mem_Ioi.1 hs.2)⟩)
        (fun s₁ _ s₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
        (fun p hp => ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
          Finset.mem_Ioi.2 (Finset.mem_filter.1 hp).2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hprod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  change (∏ p ∈ (Finset.univ.filter fun p : Fin M × Fin M => p.1.1 < p.2.1), (x (π p.1) - x (π p.2))) = _
  rw [hvdm (fun i => x (π i)), hvdm x]
  have hmat : Matrix.vandermonde (fun i => x (π i)) = (Matrix.vandermonde x).submatrix π id := by
    ext i j; simp [Matrix.vandermonde]
  rw [hmat, Matrix.det_permute]
  ring

theorem slpMeasure_deltaPGSLP_le (M : ℕ) :
    slpMeasure (deltaPGSLP M) ≤ 30 * M ^ 2 + 20 := by
  unfold deltaPGSLP
  set ps := (List.finRange M).flatMap fun i =>
    ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)
  have hfac_eq : ((List.finRange M).flatMap fun i =>
      ((List.finRange M).filter fun j => decide (i.1 < j.1)).map fun j =>
        ([⟨[.var i, .var j, .sub 0 1]⟩] : List (SLP M))) =
      ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)) := by
    simp only [ps, List.map_flatMap, List.map_map]; rfl
  rw [hfac_eq]
  have hlen := (pair_list_props M).2.1
  have hclen : (ComplexA4Bridge.cyclicPolyProdSLP 1
      (ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)))).length = 1 :=
    ComplexA4Bridge.cyclicPolyProdSLP_length (by norm_num) _
  have hmem : (ComplexA4Bridge.cyclicPolyProdSLP 1
      (ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)))).getD 0 ⟨[.const 0]⟩ ∈
      ComplexA4Bridge.cyclicPolyProdSLP 1
        (ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M))) := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
  have hsd := ComplexA4Bridge.cyclicPolyProdSLP_size_deg_le (hm := (by norm_num : 0 < 1))
    (ps.map fun p => ([⟨[.var p.1, .var p.2, .sub 0 1]⟩] : List (SLP M)))
    (S := 6) (D := 2)
    (fun F hF P hP => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hF
      rw [List.mem_singleton.1 hP]
      simp [SLP.size, SLPGate.constBits])
    (fun F hF P hP => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 hF
      rw [List.mem_singleton.1 hP]
      simp [SLP.deg, SLP.degs, SLPGate.deg, slpScan_cons, slpScan_nil])
    _ hmem
  rw [List.length_map] at hsd
  unfold slpMeasure
  dsimp only
  have hsq : ps.length ≤ M ^ 2 := by rw [sq]; exact hlen
  omega

section SignLemmas
open Classical

/-- Every element of `PSL_d(K)` (`d ≥ 3`, odd characteristic `p`) acts as an even permutation
on `ℙ K (Fin d → K)`. -/
theorem perm_sign_psl_eq_one {K : Type} [Field K] [Finite K] {d p : ℕ}
    [Fact p.Prime] [CharP K p] (hd : 3 ≤ d) (hp_odd : Odd p)
    {π : Perm (ℙ K (Fin d → K))} (hπ : π ∈ PSL K (Fin d → K)) :
    letI := Fintype.ofFinite (ℙ K (Fin d → K))
    Perm.sign π = 1 := by
  let _ := Fintype.ofFinite (ℙ K (Fin d → K))
  let _ : Nontrivial (Fin d → K) :=
    ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hmem : π ∈ Subgroup.closure (projGen (K := K) (elemTransvections K d)) := by
    rw [PSL_eq_map] at hπ
    rw [← map_proj_closure (SLV_le_GLV K _ |>.trans (GLV_le_GammaL K _))
      (fun g hg => transvections_subset_SLV K _ (elemTransvections_subset K d hg))
      (SLV_eq_closure_elemTransvections (by omega))]
    exact hπ
  clear hπ
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, ⟨i, j, hij, t, rfl⟩, rfl⟩ := hx
    have hpow : (projHom K (Fin d → K) ⟨elemTransv K d hij t, hg⟩) ^ p = 1 := by
      rw [← map_pow]
      have h1 : (⟨elemTransv K d hij t, hg⟩ : GammaL K (Fin d → K)) ^ p = 1 := by
        apply Subtype.ext
        simpa using ComplexA4Bridge.elemTransv_pow_char (K := K) p hij t
      rw [h1, map_one]
    have hs : Perm.sign (projHom K (Fin d → K) ⟨elemTransv K d hij t, hg⟩) ^ p = 1 := by
      rw [← map_pow, hpow, map_one]
    rcases Int.units_eq_one_or (Perm.sign (projHom K (Fin d → K) ⟨elemTransv K d hij t, hg⟩)) with h1 | hneg
    · exact h1
    · exfalso
      rw [hneg] at hs
      have hodd : (-1 : ℤˣ) ^ p = -1 := by
        obtain ⟨k, rfl⟩ := hp_odd
        rw [pow_add, pow_mul]; norm_num
      rw [hodd] at hs
      exact absurd (congrArg Units.val hs) (by decide)
  | one => simp
  | mul x y _ _ ihx ihy => rw [map_mul, ihx, ihy, mul_one]
  | inv x _ ihx => rw [map_inv, ihx, inv_one]

/-- For even `d ≥ 2`, odd `q ≥ 3`, and a generator `primU` of `Kˣ`, the diagonal map
`δ = projHom (dgPerm 0 primU)` has `Perm.sign δ = -1` on `ℙ K (Fin d → K)` (via
`Omega2fSLP.pgl_sgn_diag_neg_one`). -/
theorem perm_sign_diag_eq_neg_one {K : Type} [Field K] [Finite K] {d : ℕ}
    (hd : 2 ≤ d) (hde : Even d) (hq_odd : Odd (Nat.card K)) (hq3 : 3 ≤ Nat.card K)
    (primU : Kˣ) (hprim : orderOf primU = Nat.card K - 1) :
    letI := Fintype.ofFinite (ℙ K (Fin d → K))
    letI : Nontrivial (Fin d → K) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    Perm.sign (projHom K (Fin d → K) ⟨dgPerm (K := K) (d := d) ⟨0, by omega⟩ primU,
      GLV_le_GammaL K _ ⟨dgLin ⟨0, by omega⟩ primU, rfl⟩⟩) = -1 := by
  classical
  let _ : Nontrivial (Fin d → K) :=
    ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite (ℙ K (Fin d → K))
  let _ := Fintype.ofFinite (ℙ K (Fin (d - 1) → K))
  set q := Nat.card K
  have hcardK : Fintype.card K = q := (Nat.card_eq_fintype_card).symm
  have hcardU : Fintype.card Kˣ = q - 1 := by rw [Fintype.card_units, hcardK]
  have hqm1_pos : 0 < q - 1 := by omega
  let δ : Perm (ℙ K (Fin d → K)) :=
    projHom K (Fin d → K) ⟨dgPerm (K := K) (d := d) ⟨0, by omega⟩ primU,
      GLV_le_GammaL K _ ⟨dgLin ⟨0, by omega⟩ primU, rfl⟩⟩
  have hδ_mk : ∀ (v : Fin d → K) (hv : v ≠ 0),
      δ (Projectivization.mk K v hv) =
        Projectivization.mk K (dgLin ⟨0, by omega⟩ primU v)
          (fun h => hv ((dgLin ⟨0, by omega⟩ primU).injective (by simpa using h))) := fun v hv =>
    GaloisGroups.E2E.projPerm_mk _ v hv _
  let H₀ := { P : ℙ K (Fin d → K) // P.rep ⟨0, by omega⟩ = 0 }
  let P₀ : ℙ K (Fin d → K) := Projectivization.mk K (Pi.single ⟨0, by omega⟩ 1) (by
    intro h; have h0 := congrFun h ⟨0, by omega⟩; simp at h0)
  let eU : Fin (q - 1) ≃ Kˣ :=
    Equiv.ofBijective (fun r : Fin (q - 1) => primU⁻¹ ^ r.1)
      (by
        rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcardU]
        refine ⟨fun a b hab => ?_, rfl⟩
        have hord : orderOf primU⁻¹ = q - 1 := by rw [orderOf_inv, hprim]
        have h1 : (primU⁻¹) ^ (a.1 : ℤ) = (primU⁻¹) ^ (b.1 : ℤ) := by simpa using hab
        have h2 : (primU⁻¹) ^ ((a.1 : ℤ) - (b.1 : ℤ)) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
        have hdvd := orderOf_dvd_iff_zpow_eq_one.2 h2
        rw [hord] at hdvd
        have ha := a.2; have hb := b.2
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 := by nlinarith
        subst hk0; simp at hk
        exact Fin.ext (by omega))
  let toPt : H₀ ⊕ Unit ⊕ (ℙ K (Fin (d - 1) → K) × Fin (q - 1)) → ℙ K (Fin d → K) := fun s =>
    match s with
    | Sum.inl p => p.1
    | Sum.inr (Sum.inl ()) => P₀
    | Sum.inr (Sum.inr (y, r)) =>
      let w : Fin d → K := fun j =>
        if hj : j.1 = 0 then 1 else ((eU r : Kˣ) : K) * y.rep ⟨j.1 - 1, by have := j.2; omega⟩
      Projectivization.mk K w (fun h => one_ne_zero (α := K) (by simpa [w] using congrFun h ⟨0, by omega⟩))
  have htoPt_bij : Function.Bijective toPt := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro s₁ s₂ heq
      cases s₁ with
      | inl p₁ =>
        cases s₂ with
        | inl p₂ => exact congrArg Sum.inl (Subtype.ext heq)
        | inr s₂ =>
          exfalso
          have hp0 : p₁.1.rep ⟨0, by omega⟩ = 0 := p₁.2
          cases s₂ with
          | inl u =>
            cases u
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep p₁.1 |>.trans heq)
            have h0 := congrFun hc ⟨0, by omega⟩
            simp [hp0, Units.smul_def] at h0
          | inr yr =>
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep p₁.1 |>.trans heq)
            have h0 := congrFun hc ⟨0, by omega⟩
            simp [hp0, Units.smul_def] at h0
      | inr s₁ =>
        cases s₂ with
        | inl p₂ =>
          exfalso
          have hp0 : p₂.1.rep ⟨0, by omega⟩ = 0 := p₂.2
          cases s₁ with
          | inl u =>
            cases u
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep p₂.1 |>.trans heq.symm)
            have h0 := congrFun hc ⟨0, by omega⟩
            simp [hp0, Units.smul_def] at h0
          | inr yr =>
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep p₂.1 |>.trans heq.symm)
            have h0 := congrFun hc ⟨0, by omega⟩
            simp [hp0, Units.smul_def] at h0
        | inr s₂ =>
          cases s₁ with
          | inl u₁ =>
            cases s₂ with
            | inl u₂ => cases u₁; cases u₂; rfl
            | inr yr =>
              exfalso
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 heq
              have hne : ∃ j : Fin (d - 1), yr.1.rep j ≠ 0 := by
                by_contra hall; push Not at hall
                exact yr.1.rep_ne_zero (funext hall)
              obtain ⟨j, hj⟩ := hne
              have hj1 := congrFun hc ⟨j.1 + 1, by omega⟩
              have hne0 : (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne0,
                show (j.1 + 1 : ℕ) ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hj1
              exact mul_ne_zero c.ne_zero (mul_ne_zero (eU yr.2).ne_zero hj) hj1
          | inr yr₁ =>
            cases s₂ with
            | inl u₂ =>
              exfalso
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 heq.symm
              have hne : ∃ j : Fin (d - 1), yr₁.1.rep j ≠ 0 := by
                by_contra hall; push Not at hall
                exact yr₁.1.rep_ne_zero (funext hall)
              obtain ⟨j, hj⟩ := hne
              have hj1 := congrFun hc ⟨j.1 + 1, by omega⟩
              have hne0 : (⟨j.1 + 1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne0,
                show (j.1 + 1 : ℕ) ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hj1
              exact mul_ne_zero c.ne_zero (mul_ne_zero (eU yr₁.2).ne_zero hj) hj1
            | inr yr₂ =>
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 heq
              have hc1 : (c : K) = 1 := by
                have h0 := congrFun hc ⟨0, by omega⟩
                simpa [Units.smul_def] using h0
              have htail : ∀ j : Fin (d - 1), ((eU yr₂.2 : Kˣ) : K) * yr₂.1.rep j =
                  ((eU yr₁.2 : Kˣ) : K) * yr₁.1.rep j := fun j => by
                have hj := congrFun hc ⟨j.1 + 1, by omega⟩
                simp only [Units.smul_def, hc1, one_smul, show (j.1 + 1 : ℕ) ≠ 0 by omega,
                  ↓reduceDIte, Nat.add_sub_cancel] at hj
                exact hj
              have hy_eq : yr₁.1 = yr₂.1 := by
                rw [← Projectivization.mk_rep yr₁.1, ← Projectivization.mk_rep yr₂.1, Projectivization.mk_eq_mk_iff]
                refine ⟨(eU yr₁.2)⁻¹ * eU yr₂.2, funext fun j => ?_⟩
                simp only [Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, Pi.smul_apply,
                  smul_eq_mul, mul_assoc, htail j, inv_mul_cancel_left₀ (eU yr₁.2).ne_zero]
              have hr_eq : yr₁.2 = yr₂.2 := by
                apply eU.injective; apply Units.ext
                have hne : ∃ j : Fin (d - 1), yr₁.1.rep j ≠ 0 := by
                  by_contra hall; push Not at hall; exact yr₁.1.rep_ne_zero (funext hall)
                obtain ⟨j, hj⟩ := hne
                have h1 := htail j
                rw [← hy_eq] at h1
                exact (mul_right_cancel₀ hj h1).symm
              exact congrArg (fun x => Sum.inr (Sum.inr x)) (Prod.ext hy_eq hr_eq)
    · have hcardH0 : Fintype.card H₀ = qBinom q (d - 1) 1 := by
        let eH : H₀ ≃ ℙ K (Fin (d - 1) → K) :=
          { toFun := fun p => Projectivization.mk K (fun j => p.1.rep ⟨j.1 + 1, by omega⟩) (by
              intro h; apply p.1.rep_ne_zero; funext i
              by_cases hi : i.1 = 0
              · have : i = ⟨0, by omega⟩ := Fin.ext hi; rw [this, p.2]; rfl
              · have : i = ⟨(i.1 - 1) + 1, by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
                rw [this]; exact congrFun h ⟨i.1 - 1, by have := i.2; omega⟩)
            invFun := fun y =>
              let w : Fin d → K := fun i =>
                if hi : i.1 = 0 then 0 else y.rep ⟨i.1 - 1, by have := i.2; omega⟩
              have hw : w ≠ 0 := fun h => y.rep_ne_zero (funext fun j => by
                have := congrFun h ⟨j.1 + 1, by omega⟩
                simpa [w, show j.1 + 1 ≠ 0 by omega] using this)
              ⟨Projectivization.mk K w hw, by
                obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ w _ hw).1
                  (Projectivization.mk_rep (Projectivization.mk K w hw))
                have h0 := congrFun hc ⟨0, by omega⟩
                simpa [w, Units.smul_def] using h0.symm⟩
            left_inv := fun ⟨p, hp⟩ => by
              apply Subtype.ext; dsimp only
              let qv : Fin (d - 1) → K := fun j => p.rep ⟨j.1 + 1, by omega⟩
              have hqv : qv ≠ 0 := fun h => p.rep_ne_zero (funext fun i => by
                by_cases hi : i.1 = 0
                · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, hp]; rfl
                · rw [show i = ⟨(i.1 - 1) + 1, by have := i.2; omega⟩ from Fin.ext (by dsimp; omega)]
                  exact congrFun h ⟨i.1 - 1, by have := i.2; omega⟩)
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ qv _ hqv).1
                (Projectivization.mk_rep (Projectivization.mk K qv hqv))
              conv_rhs => rw [← Projectivization.mk_rep p]
              refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, funext fun i => ?_⟩
              by_cases hi : i.1 = 0
              · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
                rw [dite_eq_left hi, hi0]; simp [hp]
              · have hj := congrFun hc ⟨i.1 - 1, by have := i.2; omega⟩
                have hi1 : (⟨(i.1 - 1) + 1, by have := i.2; omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
                simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hi, ↓reduceDIte]
                simpa [qv, Units.smul_def, hi1] using hj
            right_inv := fun y => by
              dsimp only
              let w : Fin d → K := fun i =>
                if hi : i.1 = 0 then 0 else y.rep ⟨i.1 - 1, by have := i.2; omega⟩
              have hw : w ≠ 0 := fun h => y.rep_ne_zero (funext fun j => by
                have := congrFun h ⟨j.1 + 1, by omega⟩
                simpa [w, show j.1 + 1 ≠ 0 by omega] using this)
              obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ w _ hw).1
                (Projectivization.mk_rep (Projectivization.mk K w hw))
              conv_rhs => rw [← Projectivization.mk_rep y]
              refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, funext fun j => ?_⟩
              have hj := congrFun hc ⟨j.1 + 1, by omega⟩
              simpa [w, Units.smul_def, show j.1 + 1 ≠ 0 by omega] using hj }
        rw [Fintype.card_congr eH, Fintype.card_eq_nat_card, card_PG_eq_qBinom_one]
      have hcardPG1 : Fintype.card (ℙ K (Fin (d - 1) → K)) = qBinom q (d - 1) 1 := by
        rw [Fintype.card_eq_nat_card, card_PG_eq_qBinom_one]
      have hcardPG : Fintype.card (ℙ K (Fin d → K)) = qBinom q d 1 := by
        rw [Fintype.card_eq_nat_card, card_PG_eq_qBinom_one]
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin,
        hcardH0, hcardPG1, hcardPG]
      have hmul : (q - 1) * qBinom q (d - 1) 1 = q ^ (d - 1) - 1 := mul_qBinom_one q (d - 1) (by omega)
      have hstep : qBinom q d 1 = qBinom q (d - 1) 1 + q ^ (d - 1) := by
        rw [qBinom_one_eq, qBinom_one_eq, ← Finset.sum_range_succ, show d - 1 + 1 = d by omega]
      have hpow1 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      rw [hstep, mul_comm (qBinom q (d - 1) 1), hmul]; omega
  let e := Equiv.ofBijective toPt htoPt_bij
  let rot : Perm (Fin (q - 1)) := finRotate (q - 1)
  let σ : Perm (H₀ ⊕ Unit ⊕ (ℙ K (Fin (d - 1) → K) × Fin (q - 1))) :=
    Equiv.sumCongr (Equiv.refl H₀) (Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodCongr (Equiv.refl _) rot))
  have hconj : e.permCongr σ = δ := by
    apply Equiv.ext; intro P
    have heP : P = e (e.symm P) := (e.apply_symm_apply P).symm
    conv_lhs => rw [heP]
    conv_rhs => rw [heP]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    generalize e.symm P = s
    change toPt (σ s) = δ (toPt s)
    cases s with
    | inl p =>
      dsimp only [σ, toPt, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      conv_rhs => rw [← Projectivization.mk_rep p.1]
      rw [hδ_mk]
      have hfix : dgLin ⟨0, by omega⟩ primU p.1.rep = p.1.rep := by
        ext j; rw [dgLin_apply]; split_ifs with hj
        · subst hj; simp [p.2]
        · rfl
      simp [hfix]
    | inr s =>
      cases s with
      | inl u =>
        cases u
        dsimp only [σ, toPt, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply, P₀]
        rw [hδ_mk]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨primU⁻¹, funext fun j => ?_⟩
        rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, dgLin_apply]
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · simp [hj]
      | inr yr =>
        rcases yr with ⟨y, r⟩
        dsimp only [σ, toPt, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply]
        rw [hδ_mk]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨primU⁻¹, funext fun j => ?_⟩
        rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, dgLin_apply]
        by_cases hj : j = ⟨0, by omega⟩
        · subst hj; simp
        · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
          simp only [hj, ↓reduceIte, hj0, ↓reduceDIte]
          have hrot : ((eU (rot r) : Kˣ) : K) = (primU⁻¹ : Kˣ) * ((eU r : Kˣ) : K) := by
            have hval : (rot r).1 = (r.1 + 1) % (q - 1) := by
              change (finRotate (q - 1) r).1 = _
              have : NeZero (q - 1) := ⟨by omega⟩
              rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < q - 1)]
            have hpow : (primU⁻¹) ^ ((r.1 + 1) % (q - 1)) = primU⁻¹ ^ (r.1 + 1) := by
              have hord : orderOf primU⁻¹ = q - 1 := by rw [orderOf_inv, hprim]
              have h1 := pow_mod_orderOf primU⁻¹ (r.1 + 1)
              rw [hord] at h1
              exact h1
            change ((primU⁻¹ ^ (rot r).1 : Kˣ) : K) = _
            rw [hval, hpow, pow_succ', Units.val_mul]
            rfl
          dsimp only [Equiv.refl_apply]
          rw [hrot]; ring
  have hres : Perm.sign δ = -1 := by
    rw [← hconj, Equiv.Perm.sign_permCongr]
    have hsign_prod : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (g : Perm β), Perm.sign (Equiv.prodCongr (Equiv.refl α) g) = Perm.sign g ^ Fintype.card α := by
      intro α β _ _ _ _ g
      let fiber (a : α) : Perm (α × β) :=
        { toFun := fun p => if p.1 = a then (p.1, g p.2) else p
          invFun := fun p => if p.1 = a then (p.1, g⁻¹ p.2) else p
          left_inv := fun ⟨x, y⟩ => by dsimp only; split_ifs with h <;> simp_all
          right_inv := fun ⟨x, y⟩ => by dsimp only; split_ifs with h <;> simp_all }
      have hfib1 : ∀ a (p : α × β), (fiber a p).1 = p.1 := fun a ⟨x, y⟩ => by
        change (if x = a then (x, g y) else (x, y)).1 = x
        split_ifs <;> rfl
      have hfib2 : ∀ a (p : α × β), (fiber a p).2 = if p.1 = a then g p.2 else p.2 := fun a ⟨x, y⟩ => by
        change (if x = a then (x, g y) else (x, y)).2 = if x = a then g y else y
        split_ifs <;> rfl
      have hcomm : ∀ a b : α, Commute (fiber a) (fiber b) := fun a b => by
        ext ⟨x, y⟩
        · simp only [Perm.mul_apply, hfib1]
        · simp only [Perm.mul_apply, hfib2, hfib1]
          split_ifs <;> rfl
      have hpw : ∀ S : Finset α, (S : Set α).Pairwise (Function.onFun Commute fiber) :=
        fun _ a _ b _ _ => hcomm a b
      have hprod_eq : Equiv.prodCongr (Equiv.refl α) g =
          (Finset.univ : Finset α).noncommProd fiber (hpw Finset.univ) := by
        have hS : ∀ (S : Finset α) (p : α × β),
            (S.noncommProd fiber (hpw S)) p = if p.1 ∈ S then (p.1, g p.2) else p := by
          intro S
          induction S using Finset.induction with
          | empty => intro p; simp [Finset.noncommProd_empty]
          | @insert a S ha ih =>
            intro ⟨x, y⟩
            rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Perm.mul_apply, ih]
            by_cases hxa : x = a
            · subst hxa; simp [ha, fiber]
            · by_cases hxS : x ∈ S <;> simp [hxa, hxS, fiber]
        ext ⟨x, y⟩
        · simp [hS Finset.univ (x, y)]
        · simp [hS Finset.univ (x, y)]
      have hsign_fiber : ∀ a : α, Perm.sign (fiber a) = Perm.sign g := fun a => by
        let eF : (β ⊕ { p : α × β // p.1 ≠ a }) ≃ α × β :=
          { toFun := fun s => match s with | Sum.inl b => (a, b) | Sum.inr p => p.1
            invFun := fun p => if h : p.1 = a then Sum.inl p.2 else Sum.inr ⟨p, h⟩
            left_inv := fun s => by cases s with | inl b => simp | inr p => simp [p.2]
            right_inv := fun ⟨x, y⟩ => by
              dsimp only; split_ifs with h
              · subst h; rfl
              · rfl }
        have hcf : eF.permCongr (Equiv.sumCongr g 1) = fiber a := by
          apply Equiv.ext; intro p
          have hp : p = eF (eF.symm p) := (eF.apply_symm_apply p).symm
          conv_lhs => rw [hp]
          conv_rhs => rw [hp]
          simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
          cases eF.symm p with
          | inl b => simp [eF, fiber]
          | inr q => simp [eF, fiber, q.2]
        rw [← hcf, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]; simp
      rw [hprod_eq, map_noncommProd, Finset.noncommProd_eq_prod]
      simp [hsign_fiber]
    rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_sumCongr, hsign_prod,
      Equiv.Perm.sign_refl, Equiv.Perm.sign_refl, one_mul, one_mul]
    have hrot_sign : Perm.sign rot = (-1 : ℤˣ) ^ (q - 2) := by
      rw [show rot = finRotate (q - 1) from rfl, sign_finRotate, show q - 1 - 1 = q - 2 by omega]
    rw [hrot_sign, ← pow_mul, mul_comm (q - 2)]
    have hcardPG1 : Fintype.card (ℙ K (Fin (d - 1) → K)) = ∑ j ∈ Finset.range (d - 1), q ^ j := by
      rw [Fintype.card_eq_nat_card, card_PG_eq_qBinom_one, qBinom_one_eq]
    rw [hcardPG1]
    have hsgnC := (Omega2fSLP.pgl_sgn_diag_neg_one hd hde hq_odd hq3).2.2
    apply Units.ext
    have hcast : ((((-1 : ℤˣ) ^ ((∑ j ∈ Finset.range (d - 1), q ^ j) * (q - 2)) : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) := by
      push_cast; exact hsgnC
    exact Int.cast_injective (α := ℂ) (by simpa using hcast)
  exact hres

end SignLemmas

/-! ### `frobQuadSet` invariance and Frobenius separation -/

theorem frobQuadSet_nodup_and_len {M : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    {n : ℕ} (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (c : Fin S.q) :
    (frobQuadSet S hM c).Nodup ∧ (frobQuadSet S hM c).length ≤ M * M * S.q := by
  have := G.hp
  let K := GaloisField S.p S.e
  have hp2_inj : ∀ (u v : Fin M), u ≠ v →
      Function.Injective fun (t : { t : Fin S.q // t ≠ S.zeroQ }) =>
        findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT t.1 (S.cvec v j))) hM := by
    intro u v huv ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq
    apply Subtype.ext
    have hli : LinearIndependent K ![fun j => G.eK (S.cvec u j), fun j => G.eK (S.cvec v j)] := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      have ha' : a 0 • (fun j => G.eK (S.cvec u j)) + a 1 • (fun j => G.eK (S.cvec v j)) = 0 := by
        simpa [Fin.sum_univ_two] using ha
      have h0 : a 0 = 0 := by
        by_contra ha0
        have ha1 : a 1 ≠ 0 := fun h1 => by
          rw [h1, zero_smul, add_zero] at ha'
          exact G.hcvec_ne u ((smul_eq_zero.1 ha').resolve_left ha0)
        apply huv; apply G.ι.injective
        rw [G.hι_mk u, G.hι_mk v, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(a 0)⁻¹ * a 1) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero ha0)) ha1), ?_⟩
        have h1 : a 0 • (fun j => G.eK (S.cvec u j)) = -(a 1 • (fun j => G.eK (S.cvec v j))) :=
          eq_neg_of_add_eq_zero_left ha'
        have h2 := congrArg ((a 0)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2
        simpa [Units.smul_def, neg_mul] using h2.symm
      have h1 : a 1 = 0 := by
        rw [h0, zero_smul, zero_add] at ha'
        exact (smul_eq_zero.1 ha').resolve_right (G.hcvec_ne v)
      intro i; fin_cases i <;> assumption
    have hne_comb : ∀ t : Fin S.q, (fun j => G.eK (S.addT (S.cvec u j) (S.mulT t (S.cvec v j)))) ≠ 0 := fun t h0 => by
      have hsum : (1 : K) • (fun j => G.eK (S.cvec u j)) + G.eK t • (fun j => G.eK (S.cvec v j)) = 0 := by
        funext j; have := congrFun h0 j; simpa [G.eK_add, G.eK_mul] using this
      have := Fintype.linearIndependent_iff.1 hli ![1, G.eK t] (by simpa [Fin.sum_univ_two] using hsum) 0
      exact one_ne_zero this
    have hι := congrArg G.ι heq
    rw [findPointOfVecFin_spec G _ (hne_comb t₁) hM, findPointOfVecFin_spec G _ (hne_comb t₂) hM,
      Projectivization.mk_eq_mk_iff] at hι
    obtain ⟨lam, hlam⟩ := hι
    have hcomb : ((lam : K) - 1) • (fun j => G.eK (S.cvec u j)) +
        ((lam : K) * G.eK t₂ - G.eK t₁) • (fun j => G.eK (S.cvec v j)) = 0 := by
      funext j
      have hj := congrFun hlam j
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, G.eK_add, G.eK_mul] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hj
    have hz := Fintype.linearIndependent_iff.1 hli ![(lam : K) - 1, (lam : K) * G.eK t₂ - G.eK t₁]
      (by simpa [Fin.sum_univ_two] using hcomb)
    have hlam1 : (lam : K) = 1 := sub_eq_zero.1 (hz 0)
    have ht_eq : G.eK t₁ = G.eK t₂ := by
      have h1 := hz 1; rw [hlam1, one_mul] at h1; exact (sub_eq_zero.1 h1).symm
    exact G.eK.injective ht_eq
  have hnd : (frobQuadSet S hM c).Nodup := by
    unfold frobQuadSet
    refine List.nodup_flatMap.2 ⟨fun u _ => ?_, ?_⟩
    · refine List.nodup_flatMap.2 ⟨fun v hv => ?_, ?_⟩
      · have huv : u ≠ v := by simpa using (List.mem_filter.1 hv).2
        refine List.Nodup.map_on ?_ ((List.nodup_finRange S.q).filter _)
        intro t₁ ht₁ t₂ ht₂ hq
        have h2 := congrFun hq 2
        have ht₁' : t₁ ≠ S.zeroQ := by simpa using (List.mem_filter.1 ht₁).2
        have ht₂' : t₂ ≠ S.zeroQ := by simpa using (List.mem_filter.1 ht₂).2
        exact congrArg Subtype.val (hp2_inj u v huv (a₁ := ⟨t₁, ht₁'⟩) (a₂ := ⟨t₂, ht₂'⟩) h2)
      · refine ((List.nodup_finRange M).filter _).imp_of_mem fun {v₁ v₂} _ _ hne q hq1 hq2 => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq1
        obtain ⟨_, _, h2⟩ := List.mem_map.1 hq2
        exact hne (by simpa using (congrFun h2 1).symm)
    · refine (List.nodup_finRange M).imp_of_mem fun {u₁ u₂} _ _ hne q hq1 hq2 => ?_
      obtain ⟨_, _, hq1'⟩ := List.mem_flatMap.1 hq1
      obtain ⟨_, _, hq2'⟩ := List.mem_flatMap.1 hq2
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq1'
      obtain ⟨_, _, h2⟩ := List.mem_map.1 hq2'
      exact hne (by simpa using (congrFun h2 0).symm)
  have hlen : (frobQuadSet S hM c).length ≤ M * M * S.q := by
    have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (B : ℕ),
        (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
      intro α β l f B hB; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hB a List.mem_cons_self
        have := ih (fun x hx => hB x (List.mem_cons_of_mem _ hx))
        nlinarith
    unfold frobQuadSet
    refine (hflat (List.finRange M) _ (M * S.q) fun u _ => ?_).trans (by rw [List.length_finRange, Nat.mul_assoc])
    refine (hflat ((List.finRange M).filter fun v => decide (u ≠ v)) _ S.q fun v _ => ?_).trans
      (Nat.mul_le_mul_right S.q ((List.length_filter_le _ _).trans (by simp)))
    rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  exact ⟨hnd, hlen⟩

theorem frobQuadSet_pgammaL_map {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (c : Fin S.q)
    {g : Perm (Fin M)} {h : Perm (ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e))}
    (hg : g = permCongr G.ι.symm h)
    {σ : GaloisField S.p S.e ≃+* GaloisField S.p S.e}
    {fV : (Fin S.d → GaloisField S.p S.e) ≃ (Fin S.d → GaloisField S.p S.e)}
    (hf_add : ∀ x y, fV (x + y) = fV x + fV y)
    (hf_smul : ∀ r x, fV (r • x) = σ r • fV x)
    (hh : ∀ (v : Fin S.d → GaloisField S.p S.e) (hv : v ≠ 0),
      h (Projectivization.mk _ v hv) = Projectivization.mk _ (fV v) (fun h0 => hv (fV.injective (by
        have hf0 : fV 0 = 0 := by simpa using hf_smul 0 0
        exact h0.trans hf0.symm)))) :
    ((frobQuadSet S hM c).toFinset.image (fun t : Fin 4 → Fin M => g ∘ t)) =
      (frobQuadSet S hM (G.eK.symm (σ (G.eK c)))).toFinset := by
  let K := GaloisField S.p S.e
  have hf0 : fV 0 = 0 := by simpa using hf_smul 0 0
  have hsc : ∀ u : Fin M, ∃ lam : Kˣ,
      fV (fun j => G.eK (S.cvec u j)) = (lam : K) • (fun j => G.eK (S.cvec (g u) j)) := fun u => by
    have hmk : Projectivization.mk K (fV (fun j => G.eK (S.cvec u j)))
        (fun h0 => G.hcvec_ne u (fV.injective (h0.trans hf0.symm))) =
        Projectivization.mk K (fun j => G.eK (S.cvec (g u) j)) (G.hcvec_ne (g u)) := by
      rw [← hh _ (G.hcvec_ne u), ← G.hι_mk u, ← G.hι_mk (g u), hg]; simp [permCongr]
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
    exact ⟨lam, hlam.symm⟩
  have hne_comb : ∀ (u v : Fin M), u ≠ v → ∀ t : Fin S.q,
      (fun j => G.eK (S.addT (S.cvec u j) (S.mulT t (S.cvec v j)))) ≠ 0 := fun u v huv t h0 => by
    have hcomb : (fun j => G.eK (S.cvec u j)) = (-(G.eK t)) • (fun j => G.eK (S.cvec v j)) := by
      funext j; have := congrFun h0 j; simp only [G.eK_add, G.eK_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]; linear_combination this
    have ht0 : G.eK t ≠ 0 := fun ht => G.hcvec_ne u (by rw [hcomb, ht, neg_zero, zero_smul])
    apply huv; apply G.ι.injective
    rw [G.hι_mk u, G.hι_mk v, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-(G.eK t)) (neg_ne_zero.2 ht0), by simpa [Units.smul_def] using hcomb.symm⟩
  have hstep : ∀ (u v : Fin M) (huv : u ≠ v) (t : Fin S.q) (ht : t ≠ S.zeroQ),
      ∃ t' : Fin S.q, t' ≠ S.zeroQ ∧
        g (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT t (S.cvec v j))) hM) =
          findPointOfVecFin S (fun j => S.addT (S.cvec (g u) j) (S.mulT t' (S.cvec (g v) j))) hM ∧
        g (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT (S.mulT c t) (S.cvec v j))) hM) =
          findPointOfVecFin S (fun j => S.addT (S.cvec (g u) j)
            (S.mulT (S.mulT (G.eK.symm (σ (G.eK c))) t') (S.cvec (g v) j))) hM := by
    intro u v huv t ht
    obtain ⟨lu, hlu⟩ := hsc u
    obtain ⟨lv, hlv⟩ := hsc v
    have hguv : g u ≠ g v := fun h => huv (g.injective h)
    have hσt : σ (G.eK t) ≠ 0 := fun h0 => ht (G.eK.injective ((σ.injective (h0.trans (map_zero σ).symm)).trans G.eK_zero.symm))
    let t'K : K := (lu : K)⁻¹ * σ (G.eK t) * (lv : K)
    have ht'K : t'K ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero lu.ne_zero) hσt) lv.ne_zero
    let t' : Fin S.q := G.eK.symm t'K
    have ht' : t' ≠ S.zeroQ := fun h0 => ht'K (by
      have := congrArg G.eK h0; rwa [G.eK.apply_symm_apply, G.eK_zero] at this)
    refine ⟨t', ht', ?_, ?_⟩
    · apply G.ι.injective
      have hL : G.ι (g (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT t (S.cvec v j))) hM)) =
          h (G.ι (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT t (S.cvec v j))) hM)) := by
        rw [hg]; simp [permCongr]
      rw [hL, findPointOfVecFin_spec G _ (hne_comb u v huv t) hM, hh,
        findPointOfVecFin_spec G _ (hne_comb (g u) (g v) hguv t') hM, Projectivization.mk_eq_mk_iff]
      refine ⟨lu, ?_⟩
      have hvec : (fun j => G.eK (S.addT (S.cvec u j) (S.mulT t (S.cvec v j)))) =
          (fun j => G.eK (S.cvec u j)) + G.eK t • (fun j => G.eK (S.cvec v j)) :=
        funext fun j => by simp [G.eK_add, G.eK_mul]
      rw [hvec, hf_add, hf_smul, hlu, hlv]
      funext j
      simp only [Units.smul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, G.eK_add, G.eK_mul,
        t', G.eK.apply_symm_apply, t'K]
      have hlu0 : (lu : K) ≠ 0 := lu.ne_zero
      field_simp [hlu0]
    · apply G.ι.injective
      have hL : G.ι (g (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT (S.mulT c t) (S.cvec v j))) hM)) =
          h (G.ι (findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT (S.mulT c t) (S.cvec v j))) hM)) := by
        rw [hg]; simp [permCongr]
      rw [hL, findPointOfVecFin_spec G _ (hne_comb u v huv (S.mulT c t)) hM, hh,
        findPointOfVecFin_spec G _ (hne_comb (g u) (g v) hguv (S.mulT (G.eK.symm (σ (G.eK c))) t')) hM,
        Projectivization.mk_eq_mk_iff]
      refine ⟨lu, ?_⟩
      have hvec : (fun j => G.eK (S.addT (S.cvec u j) (S.mulT (S.mulT c t) (S.cvec v j)))) =
          (fun j => G.eK (S.cvec u j)) + (G.eK c * G.eK t) • (fun j => G.eK (S.cvec v j)) :=
        funext fun j => by simp [G.eK_add, G.eK_mul]
      rw [hvec, hf_add, hf_smul, map_mul, hlu, hlv]
      funext j
      simp only [Units.smul_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, G.eK_add, G.eK_mul,
        t', G.eK.apply_symm_apply, t'K]
      have hlu0 : (lu : K) ≠ 0 := lu.ne_zero
      field_simp [hlu0]
  have hsub : ((frobQuadSet S hM c).toFinset.image (fun t : Fin 4 → Fin M => g ∘ t)) ⊆
      (frobQuadSet S hM (G.eK.symm (σ (G.eK c)))).toFinset := by
    intro q hq
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 hq
    rw [List.mem_toFinset] at hq0 ⊢
    simp only [frobQuadSet, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq, List.mem_map] at hq0 ⊢
    obtain ⟨u, v, huv, t, ht, rfl⟩ := hq0
    obtain ⟨t', ht', hp2, hp3⟩ := hstep u v huv t ht
    refine ⟨g u, g v, fun h' => huv (g.injective h'), t', ht', ?_⟩
    funext i; fin_cases i <;> simp [hp2, hp3]
  apply Finset.eq_of_subset_of_card_le hsub
  have hinj : Function.Injective (fun t : Fin 4 → Fin M => g ∘ t) :=
    fun t₁ t₂ heq => funext fun i => g.injective (congrFun heq i)
  rw [Finset.card_image_of_injective _ hinj,
    List.toFinset_card_of_nodup (frobQuadSet_nodup_and_len G hM c).1,
    List.toFinset_card_of_nodup (frobQuadSet_nodup_and_len G hM _).1]
  have hlen_eq : ∀ c₁ c₂ : Fin S.q, (frobQuadSet S hM c₁).length = (frobQuadSet S hM c₂).length := fun c₁ c₂ => by
    unfold frobQuadSet
    have hfl : ∀ {α β γ : Type} (l : List α) (f₁ : α → List β) (f₂ : α → List γ),
        (∀ x ∈ l, (f₁ x).length = (f₂ x).length) → (l.flatMap f₁).length = (l.flatMap f₂).length := by
      intro α β γ l f₁ f₂ h; induction l with
      | nil => simp
      | cons a t ih => simp [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact hfl (List.finRange M) _ _ fun u _ =>
      hfl ((List.finRange M).filter fun v => decide (u ≠ v)) _ _ fun v _ => by
        rw [List.length_map, List.length_map]
  exact (hlen_eq _ _).le

theorem frobQuadSet_inj {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) {c₁ c₂ : Fin S.q}
    (heq : (frobQuadSet S hM c₁).toFinset = (frobQuadSet S hM c₂).toFinset) : c₁ = c₂ := by
  have := G.hp
  let K := GaloisField S.p S.e
  have hd2 : 2 ≤ S.d := by have := G.hd9; omega
  let e0 : Fin S.d → Fin S.q := fun j => if j.1 = 0 then S.oneQ else S.zeroQ
  let e1 : Fin S.d → Fin S.q := fun j => if j.1 = 1 then S.oneQ else S.zeroQ
  have he0_ne : (fun j => G.eK (e0 j)) ≠ 0 := fun h => by
    have := congrFun h ⟨0, by omega⟩; simp [e0, G.eK_one] at this
  have he1_ne : (fun j => G.eK (e1 j)) ≠ 0 := fun h => by
    have := congrFun h ⟨1, by omega⟩; simp [e1, G.eK_one] at this
  let u := findPointOfVecFin S e0 hM
  let v := findPointOfVecFin S e1 hM
  have huv : u ≠ v := fun h => by
    have hι := congrArg G.ι h
    rw [findPointOfVecFin_spec G e0 he0_ne hM, findPointOfVecFin_spec G e1 he1_ne hM,
      Projectivization.mk_eq_mk_iff] at hι
    obtain ⟨lam, hlam⟩ := hι
    have h0 := congrFun hlam ⟨0, by omega⟩
    simp [e0, e1, G.eK_one, G.eK_zero] at h0
  have h10 : S.oneQ ≠ S.zeroQ := fun h => one_ne_zero (by rw [← G.eK_one, ← G.eK_zero, h])
  let q := ![u, v,
    findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT S.oneQ (S.cvec v j))) hM,
    findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT (S.mulT c₁ S.oneQ) (S.cvec v j))) hM]
  have hq1 : q ∈ (frobQuadSet S hM c₁).toFinset := by
    rw [List.mem_toFinset]
    simp only [frobQuadSet, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq, List.mem_map]
    exact ⟨u, v, huv, S.oneQ, h10, rfl⟩
  rw [heq, List.mem_toFinset] at hq1
  simp only [frobQuadSet, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter,
    decide_eq_true_eq, List.mem_map] at hq1
  obtain ⟨u', v', huv', t', ht', hqt⟩ := hq1
  have hu' : u' = u := by simpa [q] using congrFun hqt 0
  have hv' : v' = v := by simpa [q] using congrFun hqt 1
  subst hu'; subst hv'
  have h2 := congrFun hqt 2
  have h3 := congrFun hqt 3
  have hli : LinearIndependent K ![fun j => G.eK (S.cvec u j), fun j => G.eK (S.cvec v j)] := by
    rw [Fintype.linearIndependent_iff]; intro a ha
    have ha' : a 0 • (fun j => G.eK (S.cvec u j)) + a 1 • (fun j => G.eK (S.cvec v j)) = 0 := by
      simpa [Fin.sum_univ_two] using ha
    have h0 : a 0 = 0 := by
      by_contra ha0
      have ha1 : a 1 ≠ 0 := fun h1 => by
        rw [h1, zero_smul, add_zero] at ha'
        exact G.hcvec_ne u ((smul_eq_zero.1 ha').resolve_left ha0)
      apply huv; apply G.ι.injective
      rw [G.hι_mk u, G.hι_mk v, Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-(a 0)⁻¹ * a 1) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero ha0)) ha1), ?_⟩
      have h1 : a 0 • (fun j => G.eK (S.cvec u j)) = -(a 1 • (fun j => G.eK (S.cvec v j))) :=
        eq_neg_of_add_eq_zero_left ha'
      have h2' := congrArg ((a 0)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ ha0, one_smul, smul_neg, smul_smul, ← neg_smul] at h2'
      simpa [Units.smul_def, neg_mul] using h2'.symm
    have h1 : a 1 = 0 := by
      rw [h0, zero_smul, zero_add] at ha'
      exact (smul_eq_zero.1 ha').resolve_right (G.hcvec_ne v)
    intro i; fin_cases i <;> assumption
  have hinj_t : ∀ a b : Fin S.q,
      findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT a (S.cvec v j))) hM =
      findPointOfVecFin S (fun j => S.addT (S.cvec u j) (S.mulT b (S.cvec v j))) hM → a = b := by
    intro a b hab
    have hne : ∀ t : Fin S.q, (fun j => G.eK (S.addT (S.cvec u j) (S.mulT t (S.cvec v j)))) ≠ 0 := fun t h0 => by
      have hs : (1 : K) • (fun j => G.eK (S.cvec u j)) + G.eK t • (fun j => G.eK (S.cvec v j)) = 0 := by
        funext j; have := congrFun h0 j; simpa [G.eK_add, G.eK_mul] using this
      exact one_ne_zero (Fintype.linearIndependent_iff.1 hli ![1, G.eK t] (by simpa [Fin.sum_univ_two] using hs) 0)
    have hι := congrArg G.ι hab
    rw [findPointOfVecFin_spec G _ (hne a) hM, findPointOfVecFin_spec G _ (hne b) hM,
      Projectivization.mk_eq_mk_iff] at hι
    obtain ⟨lam, hlam⟩ := hι
    have hcomb : ((lam : K) - 1) • (fun j => G.eK (S.cvec u j)) +
        ((lam : K) * G.eK b - G.eK a) • (fun j => G.eK (S.cvec v j)) = 0 := by
      funext j; have hj := congrFun hlam j
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, G.eK_add, G.eK_mul] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination hj
    have hz := Fintype.linearIndependent_iff.1 hli ![(lam : K) - 1, (lam : K) * G.eK b - G.eK a]
      (by simpa [Fin.sum_univ_two] using hcomb)
    have hlam1 : (lam : K) = 1 := sub_eq_zero.1 (hz 0)
    have ha_eq : G.eK a = G.eK b := by have h1 := hz 1; rw [hlam1, one_mul] at h1; exact (sub_eq_zero.1 h1).symm
    exact G.eK.injective ha_eq
  have ht'_eq : t' = S.oneQ := hinj_t t' S.oneQ (by simpa [q] using h2)
  have hc_eq : S.mulT c₂ t' = S.mulT c₁ S.oneQ := hinj_t _ _ (by simpa [q] using h3)
  rw [ht'_eq] at hc_eq
  apply G.eK.injective
  have h1 := congrArg G.eK hc_eq
  simpa [G.eK_mul, G.eK_one] using h1.symm

end FrobQuadInvProofs

end GaloisGroups.E2E.Primitive

import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.FrobSep

/-!
# Shared Secant-Pair Point SLP Builder (`PhaseD_AS.G4Outer.SecantPairs`)

Computable projective point separator `g4SecantPtsP` over `Fin D.N_pg` using pairs of singular
points `Pairs(P) = {(s₀, s₁) ∈ (Fin M)² | s₀ ≠ s₁ ∧ D.linePG s₀ s₁ P}` for `.orth` (`D.p ≠ 2`)
and `.su` (`D.d ≥ 9`).

Exports:
- `secantPairsM`, `castTuples2`, `g4SecantPtsP`
- `secantPairsM_nodup`, `secantPairsM_equivariant`, `secantPairsM_disjoint`
- `g4SecantPtsP_sound`, `g4SecantPtsP_complete`, `g4SecantPtsP_cost`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Secant-Pair Enumeration and Point SLP Builder -/

section ComputableDefs

/-- All ordered distinct pairs `(s₀, s₁) ∈ (Fin M)²` whose projective line contains `P`. -/
def secantPairsM {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (P : Fin D.N_pg) : List (Fin 2 → Fin M) :=
  (List.finRange M).flatMap fun s₀ =>
    ((List.finRange M).filter fun s₁ =>
      s₁ != s₀ &&
      D.linePG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 hM⟩ ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 hM⟩ P).map
      fun s₁ => ![s₀, s₁]

/-- Cast 2-tuples from `Fin M` to `Fin n` along `hdeg : n = M`. -/
def castTuples2 (M n : ℕ) (hdeg : n = M) (L : List (Fin 2 → Fin M)) : List (Fin 2 → Fin n) :=
  L.map fun u j => Fin.cast hdeg.symm (u j)

/-- All ordered pairs `(sets[i], sets[j])` with `i < j < sets.length`. -/
def secantFamilyPairs {n : ℕ} (sets : List (List (Fin 2 → Fin n))) :
    List (List (Fin 2 → Fin n) × List (Fin 2 → Fin n)) :=
  (List.range sets.length).flatMap fun i =>
    ((List.range sets.length).filter fun j => decide (i < j)).map fun j =>
      (sets.getD i [], sets.getD j [])

/-- Computable point-separating SLP list `[y_0, …, y_{N_pg - 1}]` on the singular-point
resolvent `(f, a)` (`f.natDegree = M`), separating all distinct projective points `P ≠ Q`
for `.orth` (`D.p ≠ 2`) and `.su` (`D.d ≥ 9`) and transforming equivariantly under `PΓL`. -/
def g4SecantPtsP (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
    (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M) : GProg (Option (List (SLP f.natDegree))) := do
  let sets := (List.finRange D.N_pg).map fun P =>
    castTuples2 M f.natDegree hdeg (secantPairsM D hM P)
  let pairs := secantFamilyPairs sets
  let setsSum := (sets.map List.length).sum
  stepsLinP (setsSum + pairs.length + D.N_pg + 1)
  match ← multilinearSepFamilyP f a 2 D.N_pg pairs with
  | none => pure none
  | some ws => do
    let ws' := ws.take pairs.length
    stepsLinP (D.N_pg * (ws'.length * (M * M + 1) + 1) + 1)
    pure (some (sets.map fun S => comboMultilinearSLP f.natDegree 2 ws' S))

#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.secantPairsM
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.castTuples2
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.secantFamilyPairs
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4SecantPtsP

end ComputableDefs

/-! ## 2. Basic Properties: Length, Nodup, Equivariance -/

noncomputable section Proofs

local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd | apply polyB_max)

private def coordK_sp {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (s : Fin M) :
    Fin D.d → GaloisField D.p D.e :=
  fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩

private lemma coordK_sp_mk {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (s : Fin M) :
    ∃ hne : coordK_sp G s ≠ 0,
      Projectivization.mk (GaloisField D.p D.e) (coordK_sp G s) hne =
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ :=
  coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩

lemma secantPairsM_nodup {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) (P : Fin D.N_pg) :
    (secantPairsM D hM P).Nodup := by
  unfold secantPairsM
  refine List.nodup_flatMap.2 ⟨fun s₀ _ => ?_, ?_⟩
  · refine ((List.nodup_finRange M).filter _).map fun s₁ s₁' h => by
      have := congrFun h 1; simpa using this
  · apply List.Pairwise.imp _ (List.nodup_finRange M)
    intro s₀ s₀' hne
    refine List.disjoint_left.2 fun u hu hu' => by
      simp only [List.mem_map, List.mem_filter] at hu hu'
      obtain ⟨s₁, _, rfl⟩ := hu
      obtain ⟨s₁', _, h2⟩ := hu'
      exact hne (congrFun h2 0).symm

lemma secantPairsM_length_le {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) (P : Fin D.N_pg) :
    (secantPairsM D hM P).length ≤ M * M := by
  unfold secantPairsM
  have h1 : ∀ s₀ ∈ List.finRange M,
      (((List.finRange M).filter fun s₁ =>
        s₁ != s₀ &&
        D.linePG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 hM⟩ ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 hM⟩ P).map
        fun s₁ => ![s₀, s₁]).length ≤ M := fun s₀ _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hs := List.sum_le_length_nsmul _ M fun l hl => by
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hl; exact h1 s₀ hs₀
  simpa [List.length_flatMap, Function.comp_def, smul_eq_mul] using hs

lemma mem_secantPairsM_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (P : Fin D.N_pg) (u : Fin 2 → Fin M) :
    u ∈ secantPairsM D G.hMleN P ↔
      u 0 ≠ u 1 ∧
      OnLine (G.ιPG ⟨(u 0).1, Nat.lt_of_lt_of_le (u 0).2 G.hMleN⟩)
             (G.ιPG ⟨(u 1).1, Nat.lt_of_lt_of_le (u 1).2 G.hMleN⟩) (G.ιPG P) := by
  unfold secantPairsM
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨s₀, s₁, ⟨hne, hline⟩, rfl⟩
    exact ⟨hne.symm, (G.hline _ _ _).1 hline⟩
  · rintro ⟨hne, hon⟩
    refine ⟨u 0, u 1, ⟨hne.symm, (G.hline _ _ _).2 hon⟩, ?_⟩
    ext j; fin_cases j <;> rfl

lemma secantPairsM_equivariant {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    {τ : Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))}
    (hτ : let _ : NeZero D.d := ⟨by have := G.hd9; omega⟩
          τ ∈ PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (σ_N : Perm (Fin D.N_pg))
    (hN : ∀ P : Fin D.N_pg, τ (G.ιPG P) = G.ιPG (σ_N P))
    (σ_M : Perm (Fin M))
    (hM : ∀ s : Fin M, (σ_M s).1 = (σ_N ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).1)
    (P : Fin D.N_pg) (u : Fin 2 → Fin M) :
    u ∈ secantPairsM D G.hMleN P ↔
      (fun j => σ_M (u j)) ∈ secantPairsM D G.hMleN (σ_N P) := by
  letI := G.hp
  haveI : NeZero D.d := ⟨by have := G.hd9; omega⟩
  rw [PGammaL_eq_range] at hτ
  obtain ⟨g, rfl⟩ := hτ
  obtain ⟨σ, hadd, hsmul⟩ := g.2
  have hon_iff : ∀ A B C : ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e),
      OnLine A B C ↔ OnLine (projHom _ _ g A) (projHom _ _ g B) (projHom _ _ g C) := by
    intro A B C
    constructor
    · intro h; obtain ⟨a, b, hab⟩ := onLine_iff.1 h
      have hga : (g : Perm _) A.rep ≠ 0 := GammaL_apply_ne_zero g A.rep_ne_zero
      have hgb : (g : Perm _) B.rep ≠ 0 := GammaL_apply_ne_zero g B.rep_ne_zero
      have hgc : (g : Perm _) C.rep ≠ 0 := GammaL_apply_ne_zero g C.rep_ne_zero
      have hpA : projHom _ _ g A = Projectivization.mk _ ((g : Perm _) A.rep) hga := by
        calc projHom _ _ g A = projHom _ _ g (Projectivization.mk _ A.rep A.rep_ne_zero) := by rw [A.mk_rep]
          _ = Projectivization.mk _ ((g : Perm _) A.rep) hga := rfl
      have hpB : projHom _ _ g B = Projectivization.mk _ ((g : Perm _) B.rep) hgb := by
        calc projHom _ _ g B = projHom _ _ g (Projectivization.mk _ B.rep B.rep_ne_zero) := by rw [B.mk_rep]
          _ = Projectivization.mk _ ((g : Perm _) B.rep) hgb := rfl
      have hpC : projHom _ _ g C = Projectivization.mk _ ((g : Perm _) C.rep) hgc := by
        calc projHom _ _ g C = projHom _ _ g (Projectivization.mk _ C.rep C.rep_ne_zero) := by rw [C.mk_rep]
          _ = Projectivization.mk _ ((g : Perm _) C.rep) hgc := rfl
      rw [hpA, hpB, hpC, GaloisGroups.onLine_mk_iff]
      exact ⟨σ a, σ b, by rw [← hsmul, ← hsmul, ← hadd, hab]⟩
    · intro h
      have h1 : ∀ X : ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e),
          projHom _ _ g⁻¹ (projHom _ _ g X) = X := fun X => by
        rw [← Perm.mul_apply, ← MonoidHom.map_mul]; simp
      obtain ⟨σ', hadd', hsmul'⟩ := g⁻¹.2
      obtain ⟨a, b, hab⟩ := onLine_iff.1 h
      have hga : (g⁻¹ : Perm _) (projHom _ _ g A).rep ≠ 0 :=
        GammaL_apply_ne_zero g⁻¹ (projHom _ _ g A).rep_ne_zero
      have hgb : (g⁻¹ : Perm _) (projHom _ _ g B).rep ≠ 0 :=
        GammaL_apply_ne_zero g⁻¹ (projHom _ _ g B).rep_ne_zero
      have hgc : (g⁻¹ : Perm _) (projHom _ _ g C).rep ≠ 0 :=
        GammaL_apply_ne_zero g⁻¹ (projHom _ _ g C).rep_ne_zero
      have hpA : A = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g A).rep) hga := by
        calc A = projHom _ _ g⁻¹ (projHom _ _ g A) := (h1 A).symm
          _ = projHom _ _ g⁻¹ (Projectivization.mk _ (projHom _ _ g A).rep (projHom _ _ g A).rep_ne_zero) := by
            rw [(projHom _ _ g A).mk_rep]
          _ = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g A).rep) hga := rfl
      have hpB : B = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g B).rep) hgb := by
        calc B = projHom _ _ g⁻¹ (projHom _ _ g B) := (h1 B).symm
          _ = projHom _ _ g⁻¹ (Projectivization.mk _ (projHom _ _ g B).rep (projHom _ _ g B).rep_ne_zero) := by
            rw [(projHom _ _ g B).mk_rep]
          _ = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g B).rep) hgb := rfl
      have hpC : C = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g C).rep) hgc := by
        calc C = projHom _ _ g⁻¹ (projHom _ _ g C) := (h1 C).symm
          _ = projHom _ _ g⁻¹ (Projectivization.mk _ (projHom _ _ g C).rep (projHom _ _ g C).rep_ne_zero) := by
            rw [(projHom _ _ g C).mk_rep]
          _ = Projectivization.mk _ ((g⁻¹ : Perm _) (projHom _ _ g C).rep) hgc := rfl
      rw [hpA, hpB, hpC, GaloisGroups.onLine_mk_iff]
      simp only [Subgroup.coe_inv] at hadd' hsmul'
      exact ⟨σ' a, σ' b, by rw [← hsmul', ← hsmul', ← hadd', hab]⟩
  rw [mem_secantPairsM_iff G, mem_secantPairsM_iff G]
  have hid : ∀ j : Fin 2,
      G.ιPG ⟨(σ_M (u j)).1, Nat.lt_of_lt_of_le (σ_M (u j)).2 G.hMleN⟩ =
        projHom _ _ g (G.ιPG ⟨(u j).1, Nat.lt_of_lt_of_le (u j).2 G.hMleN⟩) := fun j => by
    rw [hN]; congr 1; exact Fin.ext (hM (u j))
  rw [hid 0, hid 1, ← hN P]
  exact and_congr (σ_M.injective.ne_iff).symm
    (hon_iff (G.ιPG ⟨(u 0).1, _⟩) (G.ιPG ⟨(u 1).1, _⟩) (G.ιPG P))

/-! ## 3. Distinctness of `secantPairsM P` across `Fin D.N_pg` -/

private lemma su_trace_surj {K : Type*} [Field K] [Finite K] (σ : K ≃+* K)
    (hσ2 : ∀ x : K, σ (σ x) = x) (hσne : σ ≠ RingEquiv.refl K)
    (y : K) (hy : σ y = y) : ∃ x : K, x + σ x = y := by
  classical
  have hex : ∃ x₀ : K, x₀ + σ x₀ ≠ 0 := by
    by_cases h2 : (2 : K) = 0
    · obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
        by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
      exact ⟨a, fun h0 => ha (by
        have h1 : a = -σ a := eq_neg_of_add_eq_zero_left h0
        have hneg : ∀ z : K, -z = z := fun z => by
          have h2z : (2 : K) * z = 0 := by rw [h2, zero_mul]
          rw [two_mul] at h2z
          exact (eq_neg_of_add_eq_zero_left h2z).symm
        rw [hneg] at h1; exact h1.symm)⟩
    · exact ⟨1, fun h0 => h2 (by simpa [map_one, one_add_one_eq_two] using h0)⟩
  obtain ⟨x₀, hx₀⟩ := hex
  let t₀ := x₀ + σ x₀
  have ht₀ : σ t₀ = t₀ := by simp only [t₀, map_add, hσ2, add_comm]
  refine ⟨(y * t₀⁻¹) * x₀, ?_⟩
  rw [map_mul, map_mul, map_inv₀, hy, ht₀]
  calc y * t₀⁻¹ * x₀ + y * t₀⁻¹ * σ x₀ = y * t₀⁻¹ * (x₀ + σ x₀) := by ring
    _ = y * (t₀⁻¹ * t₀) := by ring
    _ = y := by rw [inv_mul_cancel₀ hx₀, mul_one]

private lemma su_exists_two_norm_neg_one {p f q q0 : ℕ} [Fact p.Prime]
    (hf : 1 ≤ f) (hq : p ^ (2 * f) = q) (hq0 : p ^ f = q0) {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p (2 * f))
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : ∀ x, σ x = x ^ q0) (hσ2 : ∀ x, σ (σ x) = x) (hσne : σ ≠ RingEquiv.refl _) :
    ∃ ω₀ ω₁ : GaloisField p (2 * f),
      ω₀ ≠ ω₁ ∧ ω₀ * σ ω₀ = -1 ∧ ω₁ * σ ω₁ = -1 := by
  classical
  have h1 := g4_su_norm_surj hf hq hq0 hOps eF σ hσ (-1) (neg_ne_zero.2 one_ne_zero) (by simp)
  let _ := ops.toField hOps
  let K := GaloisField p (2 * f)
  obtain ⟨ω₀_u, hω₀⟩ := h1
  let ω₀ : K := (ω₀_u : K)
  change ω₀ * σ ω₀ = -1 at hω₀
  have hq0_ge : 2 ≤ q0 := by rw [← hq0]; exact le_trans ‹Fact p.Prime›.out.two_le (Nat.le_self_pow (by omega) _)
  -- Norm-1 elements in Kˣ form the kernel of x ↦ x * σ x; its size is ≥ 3 since it is (q0 + 1) ≥ 3
  -- Wait: use trace=0 or g4_su_norm_surj? Let's show ∃ u ≠ 1 with u * σ u = 1!
  have hnorm1 : ∃ u : K, u ≠ 1 ∧ u * σ u = 1 := by
    obtain ⟨a, ha⟩ : ∃ a : K, σ a ≠ a := by
      by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
    by_cases ha0 : a = 0
    · simp [ha0] at ha
    · let u := (σ a) * a⁻¹
      have hu1 : u ≠ 1 := fun h1 => ha (by
        have := congrArg (· * a) h1
        simpa [u, mul_assoc, inv_mul_cancel₀ ha0] using this)
      have hprod : u * σ u = 1 := by
        simp only [u, map_mul, map_inv₀, hσ2]
        have hσa : σ a ≠ 0 := by simpa using ha0
        field_simp [ha0, hσa]
      -- If u = 1? No, u ≠ 1; wait if u = 1 then σ a = a; wait what if u ≠ 1 works for char 2 too!
      exact ⟨u, hu1, hprod⟩
  obtain ⟨u, hu1, hu_n⟩ := hnorm1
  refine ⟨ω₀, u * ω₀, fun h => hu1 ?_, hω₀, ?_⟩
  · have hω0 : ω₀ ≠ 0 := fun h0 => by
      have h00 := hω₀; rw [h0, zero_mul] at h00
      exact one_ne_zero (neg_eq_zero.1 h00.symm)
    exact mul_right_cancel₀ hω0 (by simpa using h.symm)
  · rw [map_mul]; calc u * ω₀ * (σ u * σ ω₀) = (u * σ u) * (ω₀ * σ ω₀) := by ring
      _ = 1 * (-1) := by rw [hu_n, hω₀]
      _ = -1 := one_mul (-1)

private lemma orth_ker_subspace_nonempty_sing {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (hk : D.kind = .orth) (U : Submodule (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hU : 3 ≤ Module.finrank (GaloisField D.p D.e) U) :
    let K := GaloisField D.p D.e
    let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ v : Fin D.d → K, v ∈ U ∧ v ≠ 0 ∧ Q v = 0 := by
  classical
  letI := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  let Q := quadFormOfMat ρ D.formMat
  obtain ⟨b, hb_li⟩ := exists_linearIndependent_of_le_finrank hU
  let rem : List (Fin D.d → Fin D.q) := (List.finRange 3).map fun i => fun k => (G.eF.symm ((b i : Fin D.d → K) k)).1
  have hrem_len : rem.length = 3 := by simp [rem]
  have hrem_eq : ∀ i : Fin 3, (fun k : Fin D.d => ρ ((rem[i.1]'(by simp [rem])) k)) = (b i : Fin D.d → K) := by
    intro i; ext k
    simp only [rem, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    exact G.eF.apply_symm_apply ((b i : Fin D.d → K) k)
  have hLI : LinearIndependent K (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)) := by
    have heq : (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k)) =
        (fun i : Fin 3 => (b i : Fin D.d → K)) ∘ Fin.cast hrem_len := by
      ext i k; have := hrem_eq (Fin.cast hrem_len i); simpa [rem] using congrFun this k
    rw [heq]
    exact (hb_li.map' U.subtype (Submodule.ker_subtype U)).comp (Fin.cast hrem_len) (Fin.cast_injective hrem_len)
  obtain ⟨hsound, h3, -⟩ := findSingularInSpan3?_spec G.hOps G.eF D.formMat rem hLI
  obtain ⟨e, he⟩ := h3 (by omega)
  obtain ⟨heW, he0, heQ⟩ := hsound e he
  have hW_le : Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin D.d => ρ ((rem[i.1]'i.2) k))) ≤ U := by
    refine Submodule.span_le.2 ?_
    rintro v ⟨i, rfl⟩
    have hi : (fun k => ρ ((rem[i.1]'i.2) k)) = (b (Fin.cast hrem_len i) : Fin D.d → K) := by
      ext k; have := hrem_eq (Fin.cast hrem_len i); simpa [rem] using congrFun this k
    change (fun k => ρ ((rem[i.1]'i.2) k)) ∈ U
    rw [hi]; exact (b (Fin.cast hrem_len i)).2
  exact ⟨fun k => ρ (e k), hW_le heW, he0, heQ⟩

private lemma su_ker_subspace_nonempty_sing {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V]
    (σ : K ≃+* K) (hσ2 : ∀ x, σ (σ x) = x) (hσne : σ ≠ RingEquiv.refl K)
    (B : V → V → K) (hBherm : IsHermitianForm σ B)
    (hn : ∀ y : K, σ y = y → ∃ t : K, t * σ t = y)
    (U : Submodule K V) (hU : 2 ≤ Module.finrank K U) :
    ∃ v : V, v ∈ U ∧ v ≠ 0 ∧ B v v = 0 := by
  classical
  have hB_add_r : ∀ x y z, B x (y + z) = B x y + B x z := hBherm.1
  have hB_smul_r : ∀ c x y, B x (c • y) = c * B x y := hBherm.2.1
  have hB_symm : ∀ x y, B x y = σ (B y x) := hBherm.2.2.1
  have hB_smul_l : ∀ c x y, B (c • x) y = σ c * B x y := fun c x y => by
    rw [hB_symm (c • x) y, hB_smul_r, map_mul, ← hB_symm x y]
  have hB_add_l : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z => by
    rw [hB_symm (x + y) z, hB_add_r, map_add, ← hB_symm x z, ← hB_symm y z]
  obtain ⟨b, hb_li⟩ := exists_linearIndependent_of_le_finrank hU
  let v₀ : V := (b 0 : V); let v₁ : V := (b 1 : V)
  have hv0 : v₀ ≠ 0 := fun h0 => by
    have := hb_li.ne_zero 0; apply this; ext; exact h0
  have hv1_ne0 : v₁ ≠ 0 := fun h0 => by
    have := hb_li.ne_zero 1; apply this; ext; exact h0
  by_cases h0 : B v₀ v₀ = 0
  · exact ⟨v₀, (b 0).2, hv0, h0⟩
  · let α := (B v₀ v₁) * (B v₀ v₀)⁻¹
    let w₁ : V := v₁ - α • v₀
    have hw₁_mem : w₁ ∈ U := U.sub_mem (b 1).2 (U.smul_mem α (b 0).2)
    have hw₁_ne0 : w₁ ≠ 0 := fun hw0 => by
      have hdep : v₁ = α • v₀ := sub_eq_zero.1 hw0
      have hli2 : (b 1 : V) - α • (b 0 : V) = 0 := by simpa [v₀, v₁, w₁] using hw0
      have hsub : b 1 - α • b 0 = 0 := Subtype.ext hli2
      have hsum : (-α) • b 0 + (1 : K) • b 1 = 0 := by
        rw [neg_smul, one_smul, add_comm, ← sub_eq_add_neg]; exact hsub
      have := Fintype.linearIndependent_iff.1 hb_li ![-α, 1] (by
        rw [Fin.sum_univ_two]; exact hsum)
      have h1 := this ⟨1, by decide⟩
      dsimp at h1
      exact one_ne_zero h1
    by_cases h1 : B w₁ w₁ = 0
    · exact ⟨w₁, hw₁_mem, hw₁_ne0, h1⟩
    · have hB0w : B v₀ w₁ = 0 := by
        simp only [w₁, sub_eq_add_neg, hB_add_r, ← neg_one_smul K (α • v₀), hB_smul_r, α]
        field_simp [h0]; ring
      have hBw0 : B w₁ v₀ = 0 := by rw [hB_symm, hB0w, map_zero]
      have hfix : ∀ u : V, σ (B u u) = B u u := fun u => (hB_symm u u).symm
      let rhs : K := -(B v₀ v₀) * (B w₁ w₁)⁻¹
      have hrhs_fix : σ rhs = rhs := by
        simp only [rhs, map_mul, map_neg, map_inv₀, hfix]
      obtain ⟨t, ht⟩ := hn rhs hrhs_fix
      refine ⟨v₀ + t • w₁, U.add_mem (b 0).2 (U.smul_mem t hw₁_mem), fun h0' => ?_, ?_⟩
      · have h0'' : (b 0 : V) + t • (w₁) = 0 := h0'
        have hw0 : (b 1 : V) - α • (b 0 : V) = w₁ := rfl
        have hlin : (1 - t * α) • (b 0 : V) + t • (b 1 : V) = 0 := by
          calc (1 - t * α) • (b 0 : V) + t • (b 1 : V)
              = (b 0 : V) + t • ((b 1 : V) - α • (b 0 : V)) := by
                rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
            _ = 0 := h0''
        have h1 := Fintype.linearIndependent_iff.1 hb_li ![1 - t * α, t] (Subtype.ext (by
          rw [Fin.sum_univ_two]; simpa using hlin))
        have ht0 : t = 0 := by have h := h1 ⟨1, by decide⟩; simp at h; exact h
        have h10 : 1 - t * α = 0 := by have h := h1 ⟨0, by decide⟩; simp at h; exact h
        rw [ht0, zero_mul, sub_zero] at h10; exact one_ne_zero h10
      · simp only [hB_add_l, hB_add_r, hB_smul_l, hB_smul_r, hB0w, hBw0,
          mul_zero, zero_mul, map_zero, add_zero, zero_add]
        have hmul : σ t * (t * B w₁ w₁) = -(B v₀ v₀) := by
          calc σ t * (t * B w₁ w₁) = (t * σ t) * B w₁ w₁ := by ring
            _ = rhs * B w₁ w₁ := by rw [ht]
            _ = -(B v₀ v₀) := by simp only [rhs]; field_simp [h1]
        rw [hmul, add_neg_cancel]

private lemma sing_span_top {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hkind : D.kind = .orth ∨ D.kind = .su) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    Submodule.span K (Set.range (coordK_sp G)) = ⊤ := by
  classical
  letI := G.hp
  letI := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  have hd9 := G.hd9
  -- Show any α : V →ₗ[K] K vanishing on range (coordK_sp G) is 0
  rw [Submodule.eq_top_iff']
  have hdual : ∀ α : V →ₗ[K] K, (∀ s : Fin M, α (coordK_sp G s) = 0) → α = 0 := by
    intro α hα
    by_contra hα0
    have hα_nz : ∃ e : V, α e ≠ 0 := by
      by_contra h; push Not at h; exact hα0 (LinearMap.ext h)
    obtain ⟨e, he⟩ := hα_nz
    rcases hkind with hk | hk
    · have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
      obtain ⟨_, _, hQnd, _, _, hQuniq⟩ := hspec
      have hαs : ∀ s : Fin M, α (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep = 0 := fun s => by
        obtain ⟨hu, hm⟩ := coordK_sp_mk G s
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero).1
          (hm.trans (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).mk_rep.symm)
        have hcs : α ((c : K) • (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep) = 0 := by
          rw [Units.smul_def] at hc; rw [hc, hα s]
        rw [map_smul, smul_eq_mul] at hcs
        exact (mul_eq_zero.1 hcs).resolve_left c.ne_zero
      let Q := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
      let Q' : QuadraticForm K V := QuadraticMap.sq.comp α
      have hQ's : ∀ s : Fin M, Q' (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep = 0 := fun s => by
        simp [Q', hαs s]
      obtain ⟨c, hc⟩ := hQuniq Q' hQ's
      have hc0 : c ≠ 0 := fun h0 => by
        have := hc e; simp [Q', h0] at this; exact he this
      have hker_iso : ∀ u ∈ LinearMap.ker α,
          (∀ v ∈ LinearMap.ker α, QuadraticMap.polarBilin Q u v = 0) := by
        intro u hu v hv
        have hQu : Q u = 0 := mul_left_cancel₀ hc0 (by simpa [Q', LinearMap.mem_ker.1 hu] using (hc u).symm)
        have hQv : Q v = 0 := mul_left_cancel₀ hc0 (by simpa [Q', LinearMap.mem_ker.1 hv] using (hc v).symm)
        have huv : u + v ∈ LinearMap.ker α := (LinearMap.ker α).add_mem hu hv
        have hQuv : Q (u + v) = 0 := mul_left_cancel₀ hc0 (by simpa [Q', LinearMap.mem_ker.1 huv] using (hc (u + v)).symm)
        change QuadraticMap.polar Q u v = 0
        simp [QuadraticMap.polar, hQu, hQv, hQuv]
      -- u ↦ polarBilin Q u e is injective on ker α
      let φ : LinearMap.ker α →ₗ[K] K :=
        { toFun := fun u => QuadraticMap.polarBilin Q u.1 e
          map_add' := fun u v => by simp
          map_smul' := fun r u => by simp }
      have hφ_inj : LinearMap.ker φ = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro u v huv
        ext1; apply sub_eq_zero.1 (hQnd.1 (u.1 - v.1) fun w => ?_)
        have hspan : Submodule.span K {e} ⊔ LinearMap.ker α = ⊤ := by
          rw [eq_top_iff]; intro y _
          let r := α y * (α e)⁻¹
          have hy : y - r • e ∈ LinearMap.ker α := by
            simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, r]
            field_simp [he]; ring
          rw [show y = r • e + (y - r • e) by abel]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ r (Submodule.subset_span rfl)))
            (Submodule.mem_sup_right hy)
        have hw : w ∈ Submodule.span K {e} ⊔ LinearMap.ker α := by rw [hspan]; trivial
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hw
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
        have h0e : QuadraticMap.polarBilin Q (u.1 - v.1) e = 0 := by
          have := congrArg (fun z => z) (sub_eq_zero.2 huv)
          simpa [φ] using this
        rw [map_add, map_smul, smul_eq_mul, h0e, mul_zero, zero_add]
        exact (hker_iso _ (Submodule.sub_mem _ u.2 v.2)) x₂ hx₂
      have hfin1 : Module.finrank K (LinearMap.ker α) ≤ 1 := by
        have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hφ_inj)
        simpa using hle
      have hker_ge : D.d - 1 ≤ Module.finrank K (LinearMap.ker α) := by
        have hrk := α.finrank_range_add_finrank_ker
        have hV : Module.finrank K V = D.d := Module.finrank_fin_fun K
        have hrg : Module.finrank K (LinearMap.range α) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range α)
        omega
      omega
    · have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
      obtain ⟨f_su, hf_eq, hf1, hq0_eq, _, σ, hσ_inv, hσne, hσ_frob, hBherm, hSing, _, _⟩ := hspec
      obtain ⟨E, hE⟩ := buildUnitaryBasis?_complete G hk
      obtain ⟨hElen, _, hEgram⟩ := verifyUnitaryBasisB_sound G.hOps D.frob G.eF σ hσ_frob D.formMat E
        (by unfold buildUnitaryBasis? at hE; dsimp only at hE; split_ifs at hE with hvt; · cases Option.some.inj hE; exact hvt)
      have hσσ : ∀ x : K, σ (σ x) = x := fun x => by have := σ.apply_symm_apply x; rwa [hσ_inv] at this
      have hσ_q0 : ∀ x : K, σ x = x ^ D.q0 := fun x => by
        have hpow : σ x = x ^ (D.p ^ f_su) := by
          have hg : ∀ {e0 : ℕ} (he : e0 = 2 * f_su) (σ0 : GaloisField D.p e0 ≃+* GaloisField D.p e0),
              σ0.symm = σ0 → σ0 ≠ RingEquiv.refl _ → ∀ y : GaloisField D.p e0, σ0 y = y ^ (D.p ^ f_su) := by
            intro e0 he σ0 hs2 hsne y; subst he; exact g4_su_sigma_is_q0 hf1 σ0 hs2 hsne y
          exact hg hf_eq σ hσ_inv hσne x
        rw [hpow, hq0_eq]
      have hex_w : ∃ ω₀ ω₁ : K, ω₀ ≠ ω₁ ∧ ω₀ * σ ω₀ = -1 ∧ ω₁ * σ ω₁ = -1 := by
        have hg : ∀ {e0 : ℕ} (he : e0 = 2 * f_su)
            {ops0 : FFOps D.q} (hOps0 : checkFieldOps D.q ops0 = true)
            (hq0 : D.p ^ e0 = D.q)
            (eF0 : let _ : Field (FFCarrier D.q ops0) := ops0.toField hOps0
              FFCarrier D.q ops0 ≃+* GaloisField D.p e0)
            (σ0 : GaloisField D.p e0 ≃+* GaloisField D.p e0),
            (∀ x, σ0 x = x ^ D.q0) → (∀ x, σ0 (σ0 x) = x) → σ0 ≠ RingEquiv.refl _ →
            ∃ ω₀ ω₁ : GaloisField D.p e0, ω₀ ≠ ω₁ ∧ ω₀ * σ0 ω₀ = -1 ∧ ω₁ * σ0 ω₁ = -1 := by
          intro e0 he ops0 hOps0 hq0 eF0 σ0 hs_q hs2 hsne
          subst he
          exact su_exists_two_norm_neg_one hf1 hq0 hq0_eq.symm hOps0 eF0 σ0 hs_q hs2 hsne
        exact hg hf_eq G.hOps G.hq G.eF σ hσ_q0 hσσ hσne
      obtain ⟨ω₀, ω₁, hωne, hω₀, hω₁⟩ := hex_w
      let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
      have hB_add_r : ∀ x y z, B x (y + z) = B x y + B x z := hBherm.1
      have hB_smul_r : ∀ c x y, B x (c • y) = c * B x y := hBherm.2.1
      have hB_symm : ∀ x y, B x y = σ (B y x) := hBherm.2.2.1
      have hB_smul_l : ∀ c x y, B (c • x) y = σ c * B x y := fun c x y => by
        rw [hB_symm (c • x) y, hB_smul_r, map_mul, ← hB_symm x y]
      have hB_add_l : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z => by
        rw [hB_symm (x + y) z, hB_add_r, map_add, ← hB_symm x z, ← hB_symm y z]
      let eVec : Fin D.d → V := fun i k => ρ ((E.getD i.1 (fun _ => D.ops.zero)) k)
      have heG : ∀ i j : Fin D.d, B (eVec i) (eVec j) = if i = j then 1 else 0 := hEgram
      have hv_sing : ∀ (i j : Fin D.d) (ω : K), i ≠ j → ω * σ ω = -1 → B (eVec i + ω • eVec j) (eVec i + ω • eVec j) = 0 := by
        intro i j ω hij hω
        rw [hB_add_l, hB_add_r, hB_add_r, hB_smul_l, hB_smul_r, hB_smul_r, hB_smul_l,
          heG i i, heG i j, heG j i, heG j j]
        simp only [↓reduceIte, hij, hij.symm, mul_zero, mul_one, add_zero, zero_add]
        rw [hω, add_neg_cancel]
      have hv_ne0 : ∀ (i j : Fin D.d) (ω : K), i ≠ j → eVec i + ω • eVec j ≠ 0 := by
        intro i j ω hij h0
        have := congrArg (B (eVec i)) h0
        rw [hB_add_r, hB_smul_r, heG i i, heG i j, if_pos rfl, if_neg hij, mul_zero, add_zero] at this
        exact one_ne_zero (this.trans (by simpa using hB_smul_r 0 (eVec i) 0))
      have hα_sing : ∀ v : V, v ≠ 0 → B v v = 0 → α v = 0 := by
        intro v hv0 hBv
        obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
        have hP_M : P.1 < M := (hSing P).1 (by
          have hmk : Projectivization.mk K (G.ιPG P).rep (G.ιPG P).rep_ne_zero = Projectivization.mk K v hv0 :=
            (G.ιPG P).mk_rep.trans hP
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ hv0).1 hmk
          rw [Units.smul_def] at hc
          change B (G.ιPG P).rep (G.ιPG P).rep = 0
          rw [← hc, hB_smul_l, hB_smul_r, hBv, mul_zero, mul_zero])
        let s : Fin M := ⟨P.1, hP_M⟩
        obtain ⟨hu, hm⟩ := coordK_sp_mk G s
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ v hu hv0).1 (hm.trans hP)
        have hcs : α ((c : K) • v) = 0 := by
          rw [Units.smul_def] at hc; rw [hc, hα s]
        rw [map_smul, smul_eq_mul] at hcs
        exact (mul_eq_zero.1 hcs).resolve_left c.ne_zero
      let i0 : Fin D.d := ⟨0, by omega⟩; let i1 : Fin D.d := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      have hα01 : α (eVec i0 + ω₀ • eVec i1) = 0 :=
        hα_sing _ (hv_ne0 i0 i1 ω₀ hi01) (hv_sing i0 i1 ω₀ hi01 hω₀)
      have hα01' : α (eVec i0 + ω₁ • eVec i1) = 0 :=
        hα_sing _ (hv_ne0 i0 i1 ω₁ hi01) (hv_sing i0 i1 ω₁ hi01 hω₁)
      have hαe1 : α (eVec i1) = 0 := by
        have hsub : (ω₀ - ω₁) * α (eVec i1) = 0 := by
          have := sub_eq_zero.2 (hα01.trans hα01'.symm)
          simp only [map_add, map_smul, smul_eq_mul] at this
          linear_combination this
        exact (mul_eq_zero.1 hsub).resolve_left (sub_ne_zero.2 hωne)
      have hαe0 : α (eVec i0) = 0 := by
        simp only [map_add, map_smul, smul_eq_mul, hαe1, mul_zero, add_zero] at hα01
        exact hα01
      have hαall : ∀ i : Fin D.d, α (eVec i) = 0 := fun i => by
        by_cases hi : i = i0
        · rw [hi]; exact hαe0
        · have h0i := hα_sing _ (hv_ne0 i0 i ω₀ (Ne.symm hi)) (hv_sing i0 i ω₀ (Ne.symm hi) hω₀)
          simp only [map_add, map_smul, smul_eq_mul, hαe0, zero_add] at h0i
          have hω0_nz : ω₀ ≠ 0 := fun h0 => by simp [h0] at hω₀
          exact (mul_eq_zero.1 h0i).resolve_left hω0_nz
      have hspan_e : Submodule.span K (Set.range eVec) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        have hLI_e : LinearIndependent K eVec := by
          rw [Fintype.linearIndependent_iff]; intro f hf i
          have := congrArg (B (eVec i)) hf
          rw [show B (eVec i) 0 = 0 by simpa using hB_smul_r 0 (eVec i) 0] at this
          have hsum : B (eVec i) (∑ j, f j • eVec j) = f i := by
            have hlin : ∀ s : Finset (Fin D.d),
                B (eVec i) (∑ j ∈ s, f j • eVec j) = ∑ j ∈ s, f j * B (eVec i) (eVec j) := fun s => by
              induction s using Finset.induction_on with
              | empty => simp [show B (eVec i) 0 = 0 by simpa using hB_smul_r 0 (eVec i) 0]
              | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB_add_r, hB_smul_r, ih]
            rw [hlin]
            simp only [heG, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          exact hsum.symm.trans this
        rw [finrank_span_eq_card hLI_e, Fintype.card_fin, Module.finrank_fin_fun]
      have he_mem : e ∈ Submodule.span K (Set.range eVec) := by rw [hspan_e]; trivial
      exact he (Submodule.span_induction (p := fun v _ => α v = 0)
        (by rintro _ ⟨i, rfl⟩; exact hαall i) (map_zero α)
        (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
        (fun c _ _ h1 => by rw [map_smul, smul_eq_mul, h1, mul_zero]) he_mem)
  -- Finally any v ∈ V is in span(range(coordK_sp G)) via double dual / ker
  intro v
  by_contra hv
  obtain ⟨φ, hφ_nz, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hv
  exact hφ_nz (by rw [hdual φ fun s => hφ_ker (Submodule.subset_span (Set.mem_range_self s))]; simp)

lemma secantPairsM_disjoint {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    (hkind : (D.kind = .orth ∧ D.p ≠ 2) ∨ D.kind = .su)
    {P Q : Fin D.N_pg} (hPQ : P ≠ Q) :
    (secantPairsM D G.hMleN P).toFinset ≠ (secantPairsM D G.hMleN Q).toFinset := by
  classical
  letI := G.hp
  letI := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  have hd9 := G.hd9
  have hkind' : D.kind = .orth ∨ D.kind = .su := hkind.elim (fun h => Or.inl h.1) Or.inr
  have hspan_top := sing_span_top G hkind'
  let uP := (G.ιPG P).rep
  let uQ := (G.ιPG Q).rep
  have hP_ne_Q : G.ιPG P ≠ G.ιPG Q := fun h => hPQ (G.ιPG.injective h)
  have hLI_PQ : LinearIndependent K ![uP, uQ] := by
    rw [Fintype.linearIndependent_iff]; intro f hf
    by_contra hnz
    have h01 : f 0 ≠ 0 ∨ f 1 ≠ 0 := by
      by_contra h0; push Not at h0; apply hnz; intro j; fin_cases j <;> simp [h0]
    have hsum : f 0 • uP + f 1 • uQ = 0 := by simpa [Fin.sum_univ_two] using hf
    rcases h01 with hf0 | hf1
    · have hf1' : f 1 ≠ 0 := fun h1 => by
        rw [h1, zero_smul, add_zero] at hsum
        exact (G.ιPG P).rep_ne_zero ((smul_eq_zero.1 hsum).resolve_left hf0)
      have hmk : G.ιPG P = G.ιPG Q := by
        rw [← (G.ιPG P).mk_rep, ← (G.ιPG Q).mk_rep, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(f 1) * (f 0)⁻¹) (mul_ne_zero (neg_ne_zero.2 hf1') (inv_ne_zero hf0)), ?_⟩
        calc Units.mk0 (-(f 1) * (f 0)⁻¹) _ • uQ
            = (-(f 1) * (f 0)⁻¹) • uQ := rfl
          _ = (f 0)⁻¹ • (-(f 1 • uQ)) := by rw [neg_mul, neg_smul, smul_neg, mul_comm, mul_smul]
          _ = (f 0)⁻¹ • (f 0 • uP) := by
              have hneg_eq : -(f 1 • uQ) = f 0 • uP :=
                (eq_neg_of_add_eq_zero_left hsum).symm
              rw [hneg_eq]
          _ = uP := by rw [smul_smul, inv_mul_cancel₀ hf0, one_smul]
      exact hP_ne_Q hmk
    · have hf0' : f 0 ≠ 0 := fun h0 => by
        rw [h0, zero_smul, zero_add] at hsum
        exact (G.ιPG Q).rep_ne_zero ((smul_eq_zero.1 hsum).resolve_left hf1)
      have hmk : G.ιPG P = G.ιPG Q := by
        rw [← (G.ιPG P).mk_rep, ← (G.ιPG Q).mk_rep, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (-(f 1) * (f 0)⁻¹) (mul_ne_zero (neg_ne_zero.2 hf1) (inv_ne_zero hf0')), ?_⟩
        calc Units.mk0 (-(f 1) * (f 0)⁻¹) _ • uQ
            = (-(f 1) * (f 0)⁻¹) • uQ := rfl
          _ = (f 0)⁻¹ • (-(f 1 • uQ)) := by rw [neg_mul, neg_smul, smul_neg, mul_comm, mul_smul]
          _ = (f 0)⁻¹ • (f 0 • uP) := by
              have hneg_eq : -(f 1 • uQ) = f 0 • uP :=
                (eq_neg_of_add_eq_zero_left hsum).symm
              rw [hneg_eq]
          _ = uP := by rw [smul_smul, inv_mul_cancel₀ hf0', one_smul]
      exact hP_ne_Q hmk
  have hex_not_onPQ : ∃ s₀ : Fin M, ¬ OnLine (G.ιPG P) (G.ιPG Q) (G.ιPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩) := by
    by_contra hall; push Not at hall
    have hle : Submodule.span K (Set.range (coordK_sp G)) ≤ Submodule.span K {uP, uQ} := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨s, rfl⟩
      obtain ⟨a, b, hab⟩ := onLine_iff.1 (hall s)
      obtain ⟨hu, hm⟩ := coordK_sp_mk G s
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu (G.ιPG _).rep_ne_zero).1
        (hm.trans (G.ιPG _).mk_rep.symm)
      have hcm : coordK_sp G s = ((c : K) * a) • uP + ((c : K) * b) • uQ := by
        rw [← hc, ← hab, Units.smul_def, smul_add, smul_smul, smul_smul]
      rw [hcm]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
    rw [hspan_top] at hle
    have hfin1 : Module.finrank K (⊤ : Submodule K V) ≤ 2 :=
      (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans (by
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact (Finset.card_insert_le _ _).trans (by simp)))
    rw [finrank_top, Module.finrank_fin_fun] at hfin1
    omega
  -- Helper: if P ∈ S then immediate; else find s ∈ S \ (P^⊥ ∪ line(P,Q)) and s₁ ∈ S \ {s} on line(s, P)
  suffices hpair : ∃ u : Fin 2 → Fin M, u ∈ secantPairsM D G.hMleN P ∧ u ∉ secantPairsM D G.hMleN Q by
    obtain ⟨u, huP, huQ⟩ := hpair
    intro heq
    exact huQ (List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 huP))
  by_cases hPM : P.1 < M
  · obtain ⟨s₀, hs₀⟩ := hex_not_onPQ
    let s₁ : Fin M := ⟨P.1, hPM⟩
    have hsne : s₀ ≠ s₁ := fun h => hs₀ (by
      rw [h]; rw [onLine_iff]; exact ⟨1, 0, by simp [s₁]⟩)
    refine ⟨![s₀, s₁], (mem_secantPairsM_iff G P _).2 ⟨hsne, ?_⟩, ?_⟩
    · rw [onLine_iff]; refine ⟨0, 1, by simp [s₁]⟩
    · intro hmem
      obtain ⟨_, honQ⟩ := (mem_secantPairsM_iff G Q ![s₀, s₁]).1 hmem
      obtain ⟨a, b, hab⟩ := onLine_iff.1 honQ
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hab
      have ha0 : a ≠ 0 := fun ha => by
        rw [ha, zero_smul, zero_add] at hab
        have hmk : G.ιPG Q = G.ιPG P := by
          rw [← (G.ιPG Q).mk_rep, ← (G.ιPG P).mk_rep, Projectivization.mk_eq_mk_iff]
          by_cases hb0 : b = 0
          · rw [hb0, zero_smul] at hab; exact absurd hab.symm (G.ιPG Q).rep_ne_zero
          · exact ⟨Units.mk0 b hb0, by simpa [s₁] using hab⟩
        exact hP_ne_Q hmk.symm
      apply hs₀; rw [onLine_iff]
      refine ⟨-(a⁻¹ * b), a⁻¹, ?_⟩
      have hinv := congrArg (a⁻¹ • ·) hab
      simp only [smul_add, smul_smul, inv_mul_cancel₀ ha0, one_smul] at hinv
      have hfin := eq_sub_of_add_eq hinv
      rw [hfin, sub_eq_add_neg]; simp [s₁, neg_smul, add_comm]
  · -- P ∉ S: construct s ∈ S \ P^⊥ not on line(P, Q) and s₁ ∈ S \ {s} on line(s, P)
    rcases hkind with ⟨hk, hp2⟩ | hk
    · have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
      obtain ⟨_, _, hQnd, hSing, _, _⟩ := hspec
      let Qf := quadFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
      let BQf := QuadraticMap.polarBilin Qf
      have hQuP : Qf uP ≠ 0 := fun h0 => hPM ((hSing P).1 h0)
      have he_ex : ∃ e : Fin M, BQf uP (coordK_sp G e) ≠ 0 := by
        by_contra h0; push Not at h0
        have huP_rad : ∀ v : V, BQf uP v = 0 := fun v => by
          have hv : v ∈ Submodule.span K (Set.range (coordK_sp G)) := by rw [hspan_top]; trivial
          exact Submodule.span_induction (p := fun w _ => BQf uP w = 0)
            (by rintro _ ⟨s, rfl⟩; exact h0 s) (by simp)
            (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
            (fun c _ _ h1 => by rw [map_smul, smul_eq_mul, h1, mul_zero]) hv
        exact (G.ιPG P).rep_ne_zero (hQnd.1 uP huP_rad)
      obtain ⟨e, heB⟩ := he_ex
      let ue := coordK_sp G e
      have hue0 : ue ≠ 0 := (coordK_sp_mk G e).1
      have hQue : Qf ue = 0 := by
        obtain ⟨hu, hm⟩ := coordK_sp_mk G e
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu
          (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep_ne_zero).1
          (hm.trans (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).mk_rep.symm)
        have hQe := (hSing ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).2 e.2
        rw [Units.smul_def] at hc
        have hqeq := congrArg Qf hc.symm
        rw [QuadraticMap.map_smul Qf, hQe, smul_zero] at hqeq
        exact hqeq
      have h2ne0 : (2 : K) ≠ 0 := by
        intro h2
        have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h2)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
        · exact G.hp.out.ne_one h1
        · exact hp2 h2'
      have hBQuP : BQf uP uP = 2 * Qf uP := polar_self_eq Qf uP
      have hBQ_nd2 : ∀ a b : K, BQf uP (a • uP + b • ue) = 0 → BQf ue (a • uP + b • ue) = 0 → a = 0 ∧ b = 0 := by
        intro a b h1 h2
        have hBQue : BQf ue ue = 0 := by rw [show BQf ue ue = 2 * Qf ue from polar_self_eq Qf ue, hQue, mul_zero]
        have hBueuP : BQf ue uP = BQf uP ue := QuadraticMap.polar_comm Qf ue uP
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBueuP, hBQue, mul_zero, add_zero] at h2
        have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_right heB
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha0, zero_mul, zero_add] at h1
        exact ⟨ha0, (mul_eq_zero.1 h1).resolve_right heB⟩
      let Wperp : Submodule K V :=
        { carrier := {v | BQf uP v = 0 ∧ BQf ue v = 0}
          zero_mem' := ⟨by simp, by simp⟩
          add_mem' := fun hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, add_zero]⟩
          smul_mem' := fun c _ hx => ⟨by rw [map_smul, smul_eq_mul, hx.1, mul_zero],
            by rw [map_smul, smul_eq_mul, hx.2, mul_zero]⟩ }
      have hWperp_fin : 3 ≤ Module.finrank K Wperp := by
        let fpair : V →ₗ[K] (Fin 2 → K) :=
          { toFun := fun v => ![BQf uP v, BQf ue v]
            map_add' := fun x y => by ext j; fin_cases j <;> simp
            map_smul' := fun c x => by ext j; fin_cases j <;> simp }
        have hker : LinearMap.ker fpair = Wperp := by
          ext v; simp [fpair, Wperp]
        have hrk := fpair.finrank_range_add_finrank_ker
        have hV : Module.finrank K V = D.d := Module.finrank_fin_fun K
        have hrg : Module.finrank K (LinearMap.range fpair) ≤ 2 := by
          have := Submodule.finrank_le (LinearMap.range fpair)
          simpa using this
        rw [← hker]; omega
      obtain ⟨w, hwW, hw0, hQw⟩ := orth_ker_subspace_nonempty_sing G hk Wperp hWperp_fin
      have hwe0 : ue + w ≠ 0 := fun h0 => by
        have := congrArg (BQf uP) h0
        rw [map_add, hwW.1, add_zero, map_zero] at this
        exact heB this
      have hQew : Qf (ue + w) = 0 := by
        have hadd := QuadraticMap.map_add Qf ue w
        have hpol : QuadraticMap.polar Qf ue w = 0 := hwW.2
        rw [hQue, hQw, hpol] at hadd; simpa using hadd
      obtain ⟨P_ew, hPew⟩ := G.ιPG.surjective (Projectivization.mk K (ue + w) hwe0)
      have hPew_M : P_ew.1 < M := (hSing P_ew).1 (by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 (G.ιPG P_ew).rep_ne_zero).1
          (hPew.symm.trans (G.ιPG P_ew).mk_rep.symm)
        have hrep : (G.ιPG P_ew).rep = (c : K)⁻¹ • (ue + w) := by
          rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        rw [hrep, QuadraticMap.map_smul Qf, hQew, smul_zero])
      let ew : Fin M := ⟨P_ew.1, hPew_M⟩
      have hs_pick : ∃ s : Fin M, BQf uP (coordK_sp G s) ≠ 0 ∧ Qf (coordK_sp G s) = 0 ∧
          ¬ OnLine (G.ιPG P) (G.ιPG Q) (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) := by
        by_cases hePQ : OnLine (G.ιPG P) (G.ιPG Q) (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩)
        · refine ⟨ew, ?_, ?_, ?_⟩
          · obtain ⟨hu_ew, hm_ew⟩ := coordK_sp_mk G ew
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 hu_ew).1 (hPew.symm.trans hm_ew.symm)
            have hrep : coordK_sp G ew = (c : K)⁻¹ • (ue + w) := by
              rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
            rw [hrep, map_smul, smul_eq_mul, map_add, hwW.1, add_zero]
            exact mul_ne_zero (inv_ne_zero c.ne_zero) heB
          · obtain ⟨hu_ew, hm_ew⟩ := coordK_sp_mk G ew
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 hu_ew).1 (hPew.symm.trans hm_ew.symm)
            have hrep : coordK_sp G ew = (c : K)⁻¹ • (ue + w) := by
              rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
            rw [hrep, QuadraticMap.map_smul Qf, hQew, smul_zero]
          · intro hewPQ
            obtain ⟨a₁, b₁, hab₁⟩ := onLine_iff.1 hePQ
            obtain ⟨a₂, b₂, hab₂⟩ := onLine_iff.1 hewPQ
            obtain ⟨ce, hce⟩ := (Projectivization.mk_eq_mk_iff K _ _ (coordK_sp_mk G e).1
              (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep_ne_zero).1
              ((coordK_sp_mk G e).2.trans (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).mk_rep.symm)
            obtain ⟨cew, hcew⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 (G.ιPG P_ew).rep_ne_zero).1
              (hPew.symm.trans (G.ιPG P_ew).mk_rep.symm)
            have hw_spanPQ : w ∈ Submodule.span K {uP, uQ} := by
              have h1 : ue ∈ Submodule.span K {uP, uQ} := by
                dsimp only [ue]
                rw [Units.smul_def] at hce
                rw [← hce, ← hab₁, smul_add, smul_smul, smul_smul]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
              have h2 : ue + w ∈ Submodule.span K {uP, uQ} := by
                dsimp only [ue]
                change (cew : K) • (G.ιPG ⟨ew.1, Nat.lt_of_lt_of_le ew.2 G.hMleN⟩).rep = coordK_sp G e + w at hcew
                rw [← hcew, ← hab₂, smul_add, smul_smul, smul_smul]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
              simpa using Submodule.sub_mem _ h2 h1
            have he_ne_P : G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩ ≠ G.ιPG P := fun heq => by
              have hlt : e.1 < M := e.2
              have : P.1 = e.1 := congrArg Fin.val (G.ιPG.injective heq.symm)
              exact hPM (this ▸ hlt)
            have hle_pq : Submodule.span K {uP, uQ} ≤ Submodule.span K {uP, ue} := by
              refine Submodule.span_le.2 ?_
              rintro v (rfl | rfl)
              · exact Submodule.subset_span (Set.mem_insert uP _)
              · have hrep_e : (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep = (ce : K)⁻¹ • ue := by
                  dsimp only [ue]
                  rw [← hce, Units.smul_def, smul_smul, inv_mul_cancel₀ ce.ne_zero, one_smul]
                have hb1 : b₁ ≠ 0 := fun hb => by
                  rw [hb, zero_smul, add_zero] at hab₁
                  apply he_ne_P; rw [← (G.ιPG _).mk_rep, ← (G.ιPG P).mk_rep, Projectivization.mk_eq_mk_iff]
                  exact ⟨Units.mk0 a₁ (fun ha => by rw [ha, zero_smul] at hab₁; exact (G.ιPG _).rep_ne_zero hab₁.symm), hab₁⟩
                have hq_exp : uQ = (b₁⁻¹ * (ce : K)⁻¹) • ue - (b₁⁻¹ * a₁) • uP := by
                  have h' := congrArg (b₁⁻¹ • ·) hab₁
                  simp only [smul_add, smul_smul, inv_mul_cancel₀ hb1, one_smul] at h'
                  dsimp only [uP, uQ]
                  rw [eq_sub_of_add_eq' h', hrep_e, smul_smul]
                rw [hq_exp]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
            obtain ⟨a, z, hz, hwz⟩ := Submodule.mem_span_insert.1 (hle_pq hw_spanPQ)
            obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
            have hw_eq : w = a • uP + b • ue := hwz
            obtain ⟨ha0, hb0⟩ := hBQ_nd2 a b (by rw [← hw_eq]; exact hwW.1) (by rw [← hw_eq]; exact hwW.2)
            rw [ha0, hb0, zero_smul, zero_smul, zero_add] at hw_eq
            exact hw0 hw_eq
        · exact ⟨e, heB, hQue, hePQ⟩
      obtain ⟨s, hsB, hsQ, hs_not_PQ⟩ := hs_pick
      let t : K := -(Qf uP) * (BQf uP (coordK_sp G s))⁻¹
      have ht0 : t ≠ 0 := mul_ne_zero (neg_ne_zero.2 hQuP) (inv_ne_zero hsB)
      let v1 := uP + t • coordK_sp G s
      have hv1_ne0 : v1 ≠ 0 := fun h0 => by
        have : uP = (-t) • coordK_sp G s := (eq_neg_of_add_eq_zero_left h0).trans (by simp [neg_smul])
        have hq := congrArg Qf this
        rw [QuadraticMap.map_smul Qf, hsQ, smul_zero] at hq
        exact hQuP hq
      have hQv1 : Qf v1 = 0 := by
        have hadd := QuadraticMap.map_add Qf uP (t • coordK_sp G s)
        have hpol : QuadraticMap.polar Qf uP (t • coordK_sp G s) = t * BQf uP (coordK_sp G s) := by
          change BQf uP (t • coordK_sp G s) = _; rw [map_smul, smul_eq_mul]
        rw [hpol, QuadraticMap.map_smul Qf, hsQ, smul_zero, add_zero] at hadd
        have htB : t * BQf uP (coordK_sp G s) = -Qf uP := by
          simp only [t]; field_simp [hsB]
        dsimp only [v1]
        rw [hadd, htB, add_neg_cancel]
      obtain ⟨P1, hP1⟩ := G.ιPG.surjective (Projectivization.mk K v1 hv1_ne0)
      have hP1_M : P1.1 < M := (hSing P1).1 (by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv1_ne0 (G.ιPG P1).rep_ne_zero).1
          (hP1.symm.trans (G.ιPG P1).mk_rep.symm)
        have hrep : (G.ιPG P1).rep = (c : K)⁻¹ • v1 := by
          rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        rw [hrep, QuadraticMap.map_smul Qf, hQv1, smul_zero])
      let s₁ : Fin M := ⟨P1.1, hP1_M⟩
      have hsne : s ≠ s₁ := fun heq => by
        obtain ⟨hu, hm⟩ := coordK_sp_mk G s
        have hPP1 : (⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ : Fin D.N_pg) = P1 :=
          Fin.ext (show s.1 = P1.1 from congrArg Fin.val heq)
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu hv1_ne0).1 (hm.trans (by rw [hPP1]; exact hP1))
        have huP_s : uP = ((c : K)⁻¹ - t) • coordK_sp G s := by
          have h1 : (c : K)⁻¹ • coordK_sp G s = uP + t • coordK_sp G s := by
            conv_lhs => rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
          calc uP = (uP + t • coordK_sp G s) - t • coordK_sp G s := by abel
            _ = (c : K)⁻¹ • coordK_sp G s - t • coordK_sp G s := by rw [← h1]
            _ = ((c : K)⁻¹ - t) • coordK_sp G s := (sub_smul _ _ _).symm
        have hq := congrArg Qf huP_s
        rw [QuadraticMap.map_smul Qf, hsQ, smul_zero] at hq; exact hQuP hq
      refine ⟨![s, s₁], (mem_secantPairsM_iff G P _).2 ⟨hsne, ?_⟩, ?_⟩
      · obtain ⟨hus, hms⟩ := coordK_sp_mk G s
        have hp_eq : G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K (coordK_sp G s) hus := hms.symm
        have hp1_eq : G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩ = Projectivization.mk K v1 hv1_ne0 := hP1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hp_eq, hp1_eq, ← (G.ιPG P).mk_rep, GaloisGroups.onLine_mk_iff]
        exact ⟨-t, 1, by dsimp only [v1, uP]; module⟩
      · intro hmem
        obtain ⟨_, honQ⟩ := (mem_secantPairsM_iff G Q ![s, s₁]).1 hmem
        obtain ⟨a, b, hab⟩ := onLine_iff.1 honQ
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hab
        obtain ⟨hus, hms⟩ := coordK_sp_mk G s
        obtain ⟨cs, hcs⟩ := (Projectivization.mk_eq_mk_iff K _ _ hus
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero).1
          (hms.trans (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).mk_rep.symm)
        obtain ⟨c1, hc1⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv1_ne0 (G.ιPG P1).rep_ne_zero).1
          (hP1.symm.trans (G.ιPG P1).mk_rep.symm)
        have hrep_s : (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep = (cs : K)⁻¹ • coordK_sp G s := by
          rw [← hcs, Units.smul_def, smul_smul, inv_mul_cancel₀ cs.ne_zero, one_smul]
        have hrep_s1 : (G.ιPG P1).rep = (c1 : K)⁻¹ • v1 := by
          rw [← hc1, Units.smul_def, smul_smul, inv_mul_cancel₀ c1.ne_zero, one_smul]
        have hq_exp : (a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t) • coordK_sp G s + (b * (c1 : K)⁻¹) • uP = uQ := by
          have h1 : (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩).rep = (G.ιPG P1).rep := rfl
          rw [h1, hrep_s1, hrep_s] at hab; simp only [v1, smul_add, smul_smul] at hab; dsimp only [uQ]; rw [← hab]; module
        have hcs_coeff : a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t ≠ 0 := fun h0 => by
          rw [h0, zero_smul, zero_add] at hq_exp
          apply hP_ne_Q; symm; rw [← (G.ιPG Q).mk_rep, ← (G.ιPG P).mk_rep, Projectivization.mk_eq_mk_iff]
          by_cases hb0 : b * (c1 : K)⁻¹ = 0
          · rw [hb0, zero_smul] at hq_exp; exact absurd hq_exp.symm (G.ιPG Q).rep_ne_zero
          · exact ⟨Units.mk0 (b * (c1 : K)⁻¹) hb0, by rw [Units.smul_def]; exact hq_exp⟩
        apply hs_not_PQ; rw [← hms, ← (G.ιPG P).mk_rep, ← (G.ιPG Q).mk_rep, GaloisGroups.onLine_mk_iff]
        refine ⟨-(a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹ * (b * (c1 : K)⁻¹), (a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹, ?_⟩
        have hinv := congrArg ((a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹ • ·) hq_exp
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hcs_coeff, one_smul] at hinv
        have := eq_sub_of_add_eq hinv; dsimp only [uP, uQ] at this; rw [this, sub_eq_add_neg, add_comm]; simp [neg_smul, mul_comm]
    · -- `.su` case
      have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
      obtain ⟨f_su, hf_eq, hf1, hq0_eq, _, σ, hσ_inv, hσne, _, hBherm, hSing, _, _⟩ := hspec
      let B := hermFormOfMat σ (fun x => G.eF ⟨x⟩) D.formMat
      have hσσ : ∀ x : K, σ (σ x) = x := fun x => by have := σ.apply_symm_apply x; rwa [hσ_inv] at this
      have hσ_q0 : ∀ x : K, σ x = x ^ D.q0 := fun x => by
        have hpow : σ x = x ^ (D.p ^ f_su) := by
          have hg : ∀ {e0 : ℕ} (he : e0 = 2 * f_su) (σ0 : GaloisField D.p e0 ≃+* GaloisField D.p e0),
              σ0.symm = σ0 → σ0 ≠ RingEquiv.refl _ → ∀ y : GaloisField D.p e0, σ0 y = y ^ (D.p ^ f_su) := by
            intro e0 he σ0 hs2 hsne y; subst he; exact g4_su_sigma_is_q0 hf1 σ0 hs2 hsne y
          exact hg hf_eq σ hσ_inv hσne x
        rw [hpow, hq0_eq]
      have hB_add_r : ∀ x y z, B x (y + z) = B x y + B x z := hBherm.1
      have hB_smul_r : ∀ c x y, B x (c • y) = c * B x y := hBherm.2.1
      have hB_symm : ∀ x y, B x y = σ (B y x) := hBherm.2.2.1
      have hB_nd : ∀ x, (∀ y, B x y = 0) → x = 0 := hBherm.2.2.2
      have hB_smul_l : ∀ c x y, B (c • x) y = σ c * B x y := fun c x y => by
        rw [hB_symm (c • x) y, hB_smul_r, map_mul, ← hB_symm x y]
      have hB_add_l : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z => by
        rw [hB_symm (x + y) z, hB_add_r, map_add, ← hB_symm x z, ← hB_symm y z]
      have hBuP : B uP uP ≠ 0 := fun h0 => hPM ((hSing P).1 h0)
      have he_ex : ∃ e : Fin M, B uP (coordK_sp G e) ≠ 0 := by
        by_contra h0; push Not at h0
        have huP_rad : ∀ v : V, B uP v = 0 := fun v => by
          have hv : v ∈ Submodule.span K (Set.range (coordK_sp G)) := by rw [hspan_top]; trivial
          exact Submodule.span_induction (p := fun w _ => B uP w = 0)
            (by rintro _ ⟨s, rfl⟩; exact h0 s) (by simpa using hB_smul_r 0 uP 0)
            (fun _ _ _ _ h1 h2 => by rw [hB_add_r, h1, h2, add_zero])
            (fun c _ _ h1 => by rw [hB_smul_r, h1, mul_zero]) hv
        exact (G.ιPG P).rep_ne_zero (hB_nd uP huP_rad)
      obtain ⟨e, heB⟩ := he_ex
      let ue := coordK_sp G e
      have hBue : B ue ue = 0 := by
        obtain ⟨hu, hm⟩ := coordK_sp_mk G e
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu
          (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep_ne_zero).1
          (hm.trans (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).mk_rep.symm)
        have hBe : B (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep
            (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep = 0 :=
          (hSing ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).2 e.2
        rw [Units.smul_def] at hc
        dsimp only [ue]
        rw [← hc, hB_smul_l, hB_smul_r, hBe, mul_zero, mul_zero]
      have hB_nd2 : ∀ a b : K, B uP (a • uP + b • ue) = 0 → B ue (a • uP + b • ue) = 0 → a = 0 ∧ b = 0 := by
        intro a b h1 h2
        rw [hB_add_r, hB_smul_r, hB_smul_r, hBue, mul_zero, add_zero] at h2
        have hBeuP : B ue uP ≠ 0 := fun h0 => heB (by rw [hB_symm, h0, map_zero])
        have ha0 : a = 0 := (mul_eq_zero.1 h2).resolve_right hBeuP
        rw [hB_add_r, hB_smul_r, hB_smul_r, ha0, zero_mul, zero_add] at h1
        exact ⟨ha0, (mul_eq_zero.1 h1).resolve_right heB⟩
      let Wperp : Submodule K V :=
        { carrier := {v | B uP v = 0 ∧ B ue v = 0}
          zero_mem' := ⟨by simpa using hB_smul_r 0 uP 0, by simpa using hB_smul_r 0 ue 0⟩
          add_mem' := fun hx hy => ⟨by rw [hB_add_r, hx.1, hy.1, add_zero],
            by rw [hB_add_r, hx.2, hy.2, add_zero]⟩
          smul_mem' := fun c _ hx => ⟨by rw [hB_smul_r, hx.1, mul_zero],
            by rw [hB_smul_r, hx.2, mul_zero]⟩ }
      have hWperp_fin : 2 ≤ Module.finrank K Wperp := by
        let fpair : V →ₗ[K] (Fin 2 → K) :=
          { toFun := fun v => ![B uP v, B ue v]
            map_add' := fun x y => by ext j; fin_cases j <;> dsimp <;> rw [hB_add_r]
            map_smul' := fun c x => by ext j; fin_cases j <;> dsimp <;> rw [hB_smul_r] }
        have hker : LinearMap.ker fpair = Wperp := by ext v; simp [fpair, Wperp]
        have hrk := fpair.finrank_range_add_finrank_ker
        have hV : Module.finrank K V = D.d := Module.finrank_fin_fun K
        have hrg : Module.finrank K (LinearMap.range fpair) ≤ 2 := by
          have := Submodule.finrank_le (LinearMap.range fpair); simpa using this
        rw [← hker]; omega
      have hnorm_su : ∀ y : K, σ y = y → ∃ t : K, t * σ t = y := fun y hy => by
        by_cases hy0 : y = 0
        · exact ⟨0, by rw [hy0, map_zero, mul_zero]⟩
        · have hg : ∀ {e0 : ℕ} (he : e0 = 2 * f_su)
              {ops0 : FFOps D.q} (hOps0 : checkFieldOps D.q ops0 = true)
              (hq0 : D.p ^ e0 = D.q)
              (eF0 : let _ : Field (FFCarrier D.q ops0) := ops0.toField hOps0
                FFCarrier D.q ops0 ≃+* GaloisField D.p e0)
              (σ0 : GaloisField D.p e0 ≃+* GaloisField D.p e0),
              (∀ x, σ0 x = x ^ D.q0) → ∀ y0 : GaloisField D.p e0, y0 ≠ 0 → σ0 y0 = y0 →
              ∃ a : GaloisField D.p e0, a * σ0 a = y0 := by
            intro e0 he ops0 hOps0 hq0 eF0 σ0 hs_q y0 hy0' hy'
            subst he
            obtain ⟨a, ha⟩ := g4_su_norm_surj hf1 hq0 hq0_eq.symm hOps0 eF0 σ0 hs_q y0 hy0' hy'
            exact ⟨(a : GaloisField D.p (2 * f_su)), ha⟩
          exact hg hf_eq G.hOps G.hq G.eF σ hσ_q0 y hy0 hy
      obtain ⟨w, hwW, hw0, hBw⟩ := su_ker_subspace_nonempty_sing σ hσσ hσne B hBherm hnorm_su Wperp hWperp_fin
      have hwe0 : ue + w ≠ 0 := fun h0 => by
        have := congrArg (B uP) h0
        rw [hB_add_r, hwW.1, add_zero, show B uP 0 = 0 by simpa using hB_smul_r 0 uP 0] at this
        exact heB this
      have hBew : B (ue + w) (ue + w) = 0 := by
        rw [hB_add_l, hB_add_r, hB_add_r, hBue, hBw, zero_add, add_zero]
        have hBwu : B w ue = 0 := by rw [hB_symm, hwW.2, map_zero]
        rw [hwW.2, hBwu, add_zero]
      obtain ⟨P_ew, hPew⟩ := G.ιPG.surjective (Projectivization.mk K (ue + w) hwe0)
      have hPew_M : P_ew.1 < M := (hSing P_ew).1 (by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 (G.ιPG P_ew).rep_ne_zero).1
          (hPew.symm.trans (G.ιPG P_ew).mk_rep.symm)
        have hrep : (G.ιPG P_ew).rep = (c : K)⁻¹ • (ue + w) := by
          rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        change B (G.ιPG P_ew).rep (G.ιPG P_ew).rep = 0
        rw [hrep, hB_smul_l, hB_smul_r, hBew, mul_zero, mul_zero])
      let ew : Fin M := ⟨P_ew.1, hPew_M⟩
      have hs_pick : ∃ s : Fin M, B uP (coordK_sp G s) ≠ 0 ∧ B (coordK_sp G s) (coordK_sp G s) = 0 ∧
          ¬ OnLine (G.ιPG P) (G.ιPG Q) (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) := by
        by_cases hePQ : OnLine (G.ιPG P) (G.ιPG Q) (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩)
        · refine ⟨ew, ?_, ?_, ?_⟩
          · obtain ⟨hu_ew, hm_ew⟩ := coordK_sp_mk G ew
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 hu_ew).1 (hPew.symm.trans hm_ew.symm)
            have hrep : coordK_sp G ew = (c : K)⁻¹ • (ue + w) := by
              rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
            rw [hrep, hB_smul_r, hB_add_r, hwW.1, add_zero]
            exact mul_ne_zero (inv_ne_zero c.ne_zero) heB
          · obtain ⟨hu_ew, hm_ew⟩ := coordK_sp_mk G ew
            obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 hu_ew).1 (hPew.symm.trans hm_ew.symm)
            have hrep : coordK_sp G ew = (c : K)⁻¹ • (ue + w) := by
              rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
            rw [hrep, hB_smul_l, hB_smul_r, hBew, mul_zero, mul_zero]
          · intro hewPQ
            obtain ⟨a₁, b₁, hab₁⟩ := onLine_iff.1 hePQ
            obtain ⟨a₂, b₂, hab₂⟩ := onLine_iff.1 hewPQ
            obtain ⟨ce, hce⟩ := (Projectivization.mk_eq_mk_iff K _ _ (coordK_sp_mk G e).1
              (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep_ne_zero).1
              ((coordK_sp_mk G e).2.trans (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).mk_rep.symm)
            obtain ⟨cew, hcew⟩ := (Projectivization.mk_eq_mk_iff K _ _ hwe0 (G.ιPG P_ew).rep_ne_zero).1
              (hPew.symm.trans (G.ιPG P_ew).mk_rep.symm)
            have hw_spanPQ : w ∈ Submodule.span K {uP, uQ} := by
              have h1 : ue ∈ Submodule.span K {uP, uQ} := by
                dsimp only [ue]
                rw [Units.smul_def] at hce
                rw [← hce, ← hab₁, smul_add, smul_smul, smul_smul]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
              have h2 : ue + w ∈ Submodule.span K {uP, uQ} := by
                dsimp only [ue]
                change (cew : K) • (G.ιPG ⟨ew.1, Nat.lt_of_lt_of_le ew.2 G.hMleN⟩).rep = coordK_sp G e + w at hcew
                rw [← hcew, ← hab₂, smul_add, smul_smul, smul_smul]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
              simpa using Submodule.sub_mem _ h2 h1
            have he_ne_P : G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩ ≠ G.ιPG P := fun heq => by
              have hlt : e.1 < M := e.2
              have : P.1 = e.1 := congrArg Fin.val (G.ιPG.injective heq.symm)
              exact hPM (this ▸ hlt)
            have hle_pq : Submodule.span K {uP, uQ} ≤ Submodule.span K {uP, ue} := by
              refine Submodule.span_le.2 ?_; rintro v (rfl | rfl)
              · exact Submodule.subset_span (Set.mem_insert uP _)
              · have hrep_e : (G.ιPG ⟨e.1, Nat.lt_of_lt_of_le e.2 G.hMleN⟩).rep = (ce : K)⁻¹ • ue := by
                  dsimp only [ue]
                  rw [← hce, Units.smul_def, smul_smul, inv_mul_cancel₀ ce.ne_zero, one_smul]
                have hb1 : b₁ ≠ 0 := fun hb => by
                  rw [hb, zero_smul, add_zero] at hab₁
                  apply he_ne_P; rw [← (G.ιPG _).mk_rep, ← (G.ιPG P).mk_rep, Projectivization.mk_eq_mk_iff]
                  exact ⟨Units.mk0 a₁ (fun ha => by rw [ha, zero_smul] at hab₁; exact (G.ιPG _).rep_ne_zero hab₁.symm), hab₁⟩
                have hq_exp : uQ = (b₁⁻¹ * (ce : K)⁻¹) • ue - (b₁⁻¹ * a₁) • uP := by
                  have h' := congrArg (b₁⁻¹ • ·) hab₁
                  simp only [smul_add, smul_smul, inv_mul_cancel₀ hb1, one_smul] at h'
                  dsimp only [uP, uQ]
                  rw [eq_sub_of_add_eq' h', hrep_e, smul_smul]
                rw [hq_exp]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem uP rfl)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert uP _)))
            obtain ⟨a, z, hz, hwz⟩ := Submodule.mem_span_insert.1 (hle_pq hw_spanPQ)
            obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
            have hw_eq : w = a • uP + b • ue := hwz
            obtain ⟨ha0, hb0⟩ := hB_nd2 a b (by rw [← hw_eq]; exact hwW.1) (by rw [← hw_eq]; exact hwW.2)
            rw [ha0, hb0, zero_smul, zero_smul, zero_add] at hw_eq
            exact hw0 hw_eq
        · exact ⟨e, heB, hBue, hePQ⟩
      obtain ⟨s, hsB, hs0, hs_not_PQ⟩ := hs_pick
      have hfixP : σ (-(B uP uP)) = -(B uP uP) := by rw [map_neg, ← hB_symm]
      obtain ⟨wtr, hwtr⟩ := su_trace_surj σ hσσ hσne (-(B uP uP)) hfixP
      let t : K := wtr * (B uP (coordK_sp G s))⁻¹
      let v1 := uP + t • coordK_sp G s
      have hv1_ne0 : v1 ≠ 0 := fun h0 => by
        have : uP = (-t) • coordK_sp G s := eq_neg_of_add_eq_zero_left h0 |>.trans (by simp [neg_smul])
        have := congrArg (fun z => B z z) this
        rw [hB_smul_l, hB_smul_r, hs0, mul_zero, mul_zero] at this
        exact hBuP this
      have hBv1 : B v1 v1 = 0 := by
        simp only [v1, hB_add_l, hB_add_r, hB_smul_l, hB_smul_r, hs0, mul_zero, add_zero]
        have hBsu : B (coordK_sp G s) uP = σ (B uP (coordK_sp G s)) := hB_symm _ _
        have hw1 : t * B uP (coordK_sp G s) = wtr := by simp only [t]; field_simp [hsB]
        have hw2 : σ t * B (coordK_sp G s) uP = σ wtr := by
          rw [hBsu, ← map_mul, hw1]
        rw [hw1, hw2, add_assoc, hwtr, add_neg_cancel]
      obtain ⟨P1, hP1⟩ := G.ιPG.surjective (Projectivization.mk K v1 hv1_ne0)
      have hP1_M : P1.1 < M := (hSing P1).1 (by
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv1_ne0 (G.ιPG P1).rep_ne_zero).1
          (hP1.symm.trans (G.ιPG P1).mk_rep.symm)
        have hrep : (G.ιPG P1).rep = (c : K)⁻¹ • v1 := by
          rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        change B (G.ιPG P1).rep (G.ιPG P1).rep = 0
        rw [hrep, hB_smul_l, hB_smul_r, hBv1, mul_zero, mul_zero])
      let s₁ : Fin M := ⟨P1.1, hP1_M⟩
      have hsne : s ≠ s₁ := fun heq => by
        obtain ⟨hu, hm⟩ := coordK_sp_mk G s
        have hPP1 : (⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ : Fin D.N_pg) = P1 :=
          Fin.ext (show s.1 = P1.1 from congrArg Fin.val heq)
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ hu hv1_ne0).1 (hm.trans (by rw [hPP1]; exact hP1))
        have huP_s : uP = ((c : K)⁻¹ - t) • coordK_sp G s := by
          have h1 : (c : K)⁻¹ • coordK_sp G s = uP + t • coordK_sp G s := by
            conv_lhs => rw [← hc, Units.smul_def, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
          calc uP = (uP + t • coordK_sp G s) - t • coordK_sp G s := by abel
            _ = (c : K)⁻¹ • coordK_sp G s - t • coordK_sp G s := by rw [← h1]
            _ = ((c : K)⁻¹ - t) • coordK_sp G s := (sub_smul _ _ _).symm
        have := congrArg (fun z => B z z) huP_s
        rw [hB_smul_l, hB_smul_r, hs0, mul_zero, mul_zero] at this; exact hBuP this
      refine ⟨![s, s₁], (mem_secantPairsM_iff G P _).2 ⟨hsne, ?_⟩, ?_⟩
      · obtain ⟨hus, hms⟩ := coordK_sp_mk G s
        have hp_eq : G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K (coordK_sp G s) hus := hms.symm
        have hp1_eq : G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩ = Projectivization.mk K v1 hv1_ne0 := hP1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hp_eq, hp1_eq, ← (G.ιPG P).mk_rep, GaloisGroups.onLine_mk_iff]
        exact ⟨-t, 1, by dsimp only [v1, uP]; module⟩
      · intro hmem
        obtain ⟨_, honQ⟩ := (mem_secantPairsM_iff G Q ![s, s₁]).1 hmem
        obtain ⟨a, b, hab⟩ := onLine_iff.1 honQ
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hab
        obtain ⟨hus, hms⟩ := coordK_sp_mk G s
        obtain ⟨cs, hcs⟩ := (Projectivization.mk_eq_mk_iff K _ _ hus
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep_ne_zero).1
          (hms.trans (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).mk_rep.symm)
        obtain ⟨c1, hc1⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv1_ne0 (G.ιPG P1).rep_ne_zero).1
          (hP1.symm.trans (G.ιPG P1).mk_rep.symm)
        have hrep_s : (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).rep = (cs : K)⁻¹ • coordK_sp G s := by
          rw [← hcs, Units.smul_def, smul_smul, inv_mul_cancel₀ cs.ne_zero, one_smul]
        have hrep_s1 : (G.ιPG P1).rep = (c1 : K)⁻¹ • v1 := by
          rw [← hc1, Units.smul_def, smul_smul, inv_mul_cancel₀ c1.ne_zero, one_smul]
        have hq_exp : (a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t) • coordK_sp G s + (b * (c1 : K)⁻¹) • uP = uQ := by
          have h1 : (G.ιPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩).rep = (G.ιPG P1).rep := rfl
          rw [h1, hrep_s1, hrep_s] at hab; simp only [v1, smul_add, smul_smul] at hab; dsimp only [uQ]; rw [← hab]; module
        have hcs_coeff : a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t ≠ 0 := fun h0 => by
          rw [h0, zero_smul, zero_add] at hq_exp
          apply hP_ne_Q; symm; rw [← (G.ιPG Q).mk_rep, ← (G.ιPG P).mk_rep, Projectivization.mk_eq_mk_iff]
          by_cases hb0 : b * (c1 : K)⁻¹ = 0
          · rw [hb0, zero_smul] at hq_exp; exact absurd hq_exp.symm (G.ιPG Q).rep_ne_zero
          · exact ⟨Units.mk0 (b * (c1 : K)⁻¹) hb0, by rw [Units.smul_def]; exact hq_exp⟩
        apply hs_not_PQ; rw [← hms, ← (G.ιPG P).mk_rep, ← (G.ιPG Q).mk_rep, GaloisGroups.onLine_mk_iff]
        refine ⟨-(a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹ * (b * (c1 : K)⁻¹), (a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹, ?_⟩
        have hinv := congrArg ((a * (cs : K)⁻¹ + b * (c1 : K)⁻¹ * t)⁻¹ • ·) hq_exp
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hcs_coeff, one_smul] at hinv
        have := eq_sub_of_add_eq hinv; dsimp only [uP, uQ] at this; rw [this, sub_eq_add_neg, add_comm]; simp [neg_smul, mul_comm]

/-! ## 4. Soundness, Completeness, and `PolyB` Cost for `g4SecantPtsP` -/

theorem g4SecantPtsP_sound {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M) {yPts : List (SLP f.natDegree)}
    (hrun : (g4SecantPtsP f a D G.hMleN hdeg).run O = some yPts) :
    let _ : Fact D.p.Prime := G.hp
    let _ : NeZero D.d := ⟨by have := G.hd9; omega⟩
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    yPts.length = D.N_pg ∧
    (∀ P Q : Fin D.N_pg, P ≠ Q →
      slpVal ℓ_M (yPts.getD P.1 ⟨[]⟩) ≠ slpVal ℓ_M (yPts.getD Q.1 ⟨[]⟩)) ∧
    (∀ τ : Perm (ℙ K V), τ ∈ PGammaL K V →
      ∀ (σ_N : Perm (Fin D.N_pg)), (∀ P : Fin D.N_pg, τ (G.ιPG P) = G.ιPG (σ_N P)) →
      ∀ (σ_M : Perm (Fin M)),
        (∀ s : Fin M, (σ_M s).1 = (σ_N ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).1) →
      ∀ (P : Fin D.N_pg) (x : Fin f.natDegree → ℂ),
        ((yPts.getD P.1 ⟨[]⟩).relabel (Equiv.permCongr (finCongr hdeg).symm σ_M)).eval x =
          (yPts.getD (σ_N P).1 ⟨[]⟩).eval x) := by
  letI := G.hp
  haveI : NeZero D.d := ⟨by have := G.hd9; omega⟩
  unfold g4SecantPtsP at hrun
  rw [Prog.run_bind, Prog.run_bind] at hrun
  set sets := (List.finRange D.N_pg).map fun P =>
    castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P)
  set pairs := secantFamilyPairs sets
  cases hm : (multilinearSepFamilyP f a 2 D.N_pg pairs).run O with
  | none => rw [hm] at hrun; simp at hrun
  | some ws =>
    rw [hm] at hrun
    simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 2 D.N_pg pairs ws hm
    have htake : ws.take pairs.length = ws := List.take_of_length_le hws_len.le
    rw [htake]
    have hlen_sets : sets.length = D.N_pg := by simp [sets]
    have hsets_get : ∀ P : Fin D.N_pg,
        sets.getD P.1 [] = castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P) := fun P => by
      have hp : P.1 < sets.length := by simp [sets]
      rw [List.getD_eq_getElem _ _ hp]; simp [sets]
    have hy_get : ∀ P : Fin D.N_pg,
        (sets.map fun S => comboMultilinearSLP f.natDegree 2 ws S).getD P.1 ⟨[]⟩ =
          comboMultilinearSLP f.natDegree 2 ws (sets.getD P.1 []) := fun P => by
      have hp : P.1 < sets.length := by simp [sets]
      rw [List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_map, List.getD_eq_getElem _ _ hp]
    refine ⟨by simp [sets], ?_, ?_⟩
    · intro P Q hPQ
      rw [hy_get P, hy_get Q]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hPQ) with hlt | hgt
      · exact hsep (sets.getD P.1 [], sets.getD Q.1 []) (by
          refine List.mem_flatMap.2 ⟨P.1, List.mem_range.2 (by simp [sets]), List.mem_map.2
            ⟨Q.1, List.mem_filter.2 ⟨List.mem_range.2 (by simp [sets]), by simp [hlt]⟩, rfl⟩⟩)
      · exact (hsep (sets.getD Q.1 [], sets.getD P.1 []) (by
          refine List.mem_flatMap.2 ⟨Q.1, List.mem_range.2 (by simp [sets]), List.mem_map.2
            ⟨P.1, List.mem_filter.2 ⟨List.mem_range.2 (by simp [sets]), by simp [hgt]⟩, rfl⟩⟩)).symm
    · intro τ hτ σ_N hN σ_M hM P x
      rw [hy_get P, hy_get (σ_N P), SLP.eval_relabel]
      set π := Equiv.permCongr (finCongr hdeg).symm σ_M
      have hnd_fn : ∀ Q : Fin D.N_pg, (sets.getD Q.1 []).Nodup := fun Q => by
        rw [hsets_get Q]
        refine (secantPairsM_nodup D G.hMleN Q).map fun u v huv => by
          ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
      have hmap : ∀ u : Fin 2 → Fin f.natDegree,
          u ∈ sets.getD P.1 [] ↔ (fun j => π (u j)) ∈ sets.getD (σ_N P).1 [] := fun u => by
        rw [hsets_get P, hsets_get (σ_N P)]
        simp only [castTuples2, List.mem_map]
        constructor
        · rintro ⟨u', hu', rfl⟩
          exact ⟨fun j => σ_M (u' j), (secantPairsM_equivariant G hτ σ_N hN σ_M hM P u').1 hu',
            by ext j; simp [π, Equiv.permCongr_apply, finCongr]⟩
        · rintro ⟨v', hv', hveq⟩
          let u' : Fin 2 → Fin M := fun j => σ_M⁻¹ (v' j)
          have hu' : u' ∈ secantPairsM D G.hMleN P := by
            rw [secantPairsM_equivariant G hτ σ_N hN σ_M hM P u']
            simpa [u'] using hv'
          refine ⟨u', hu', ?_⟩
          ext j
          have hj := congrFun hveq j
          have h1 : σ_M (Fin.cast hdeg (u j)) = v' j :=
            Fin.ext (by simpa [π, Equiv.permCongr_apply, finCongr] using (congrArg Fin.val hj).symm)
          simpa [u'] using congrArg Fin.val ((σ_M.symm_apply_eq).2 h1.symm)
      let pts := identityVarSLPs f.natDegree
      have hid_get : ∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩) = ⟨[.var i]⟩ := fun i => by
        have hi : i.1 < pts.length := by simp [pts, identityVarSLPs]
        simp [pts, identityVarSLPs, List.getD_eq_getElem _ _ hi]
      have hpts_perm : ∀ i : Fin f.natDegree,
          (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (π i).1 ⟨[]⟩).eval x := fun i => by
        rw [hid_get i, hid_get (π i), eval_var_slp, eval_var_slp]
      have hid_x : (fun i : Fin f.natDegree => (pts.getD i.1 ⟨[]⟩).eval x) = x := by
        ext i; rw [hid_get i, eval_var_slp]
      have hid_px : (fun i : Fin f.natDegree => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k))) =
          (x ∘ ⇑π) := by
        ext i; rw [hid_get i, eval_var_slp]; rfl
      have hc := combo_eval_perm pts ws (hnd_fn P) (hnd_fn (σ_N P)) x π π hpts_perm hmap
      rwa [hid_px, hid_x] at hc

theorem g4SecantPtsP_complete {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    (hkind : (D.kind = .orth ∧ D.p ≠ 2) ∨ D.kind = .su)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M)
    (hM_gal : ∀ σ ∈ GalLab f ℓ_M,
      let _ : Fact D.p.Prime := G.hp
      let _ : NeZero D.d := ⟨by have := G.hd9; omega⟩
      ∃ σ_M ∈ pullbackS G (PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)),
        σ = Equiv.permCongr (finCongr hdeg).symm σ_M) :
    ∃ yPts, (g4SecantPtsP f a D G.hMleN hdeg).run O = some yPts := by
  letI := G.hp
  haveI : NeZero D.d := ⟨by have := G.hd9; omega⟩
  unfold g4SecantPtsP
  set sets := (List.finRange D.N_pg).map fun P =>
    castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P)
  set pairs := secantFamilyPairs sets
  have hsets_len : sets.length = D.N_pg := by simp [sets]
  have hsets_get : ∀ P : Fin D.N_pg,
      sets.getD P.1 [] = castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P) := fun P => by
    have hp : P.1 < sets.length := by simp [sets]
    rw [List.getD_eq_getElem _ _ hp]; simp [sets]
  have hfam_len : sets.length ≤ D.N_pg := hsets_len.le
  have hfam_nd : ∀ S ∈ sets, S.Nodup := fun S hS => by
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hS
    refine (secantPairsM_nodup D G.hMleN P).map fun u v huv => by
      ext j; exact congrArg (Fin.val : Fin f.natDegree → ℕ) (congrFun huv j)
  have hmem_pairs : ∀ p ∈ pairs, p.1 ∈ sets ∧ p.2 ∈ sets := fun p hp => by
    obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp'
    rw [List.mem_range] at hi
    rw [List.mem_filter, List.mem_range] at hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj.1]
    exact ⟨List.getElem_mem hi, List.getElem_mem hj.1⟩
  have hfam_le : ∀ S ∈ sets, S.length ≤ maxPairLen pairs := fun S hS => by
    have h4 : 4 ≤ D.N_pg := G.hM4.trans G.hMleN
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hS
    by_cases hP0 : P.1 = 0
    · let Q : Fin D.N_pg := ⟨1, by omega⟩
      have hp_mem : (sets.getD 0 [], sets.getD 1 []) ∈ pairs := by
        refine List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_map.2
          ⟨1, List.mem_filter.2 ⟨List.mem_range.2 (by omega), by decide⟩, rfl⟩⟩
      have heq : sets.getD 0 [] = castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P) := by
        have := hsets_get ⟨0, by omega⟩
        have hPeq : (⟨0, by omega⟩ : Fin D.N_pg) = P := Fin.ext hP0.symm
        simpa [hPeq] using this
      exact (by rw [← heq]; exact (maxPairLen_spec pairs _ hp_mem).1)
    · let P0 : Fin D.N_pg := ⟨0, by omega⟩
      have hp_mem : (sets.getD 0 [], sets.getD P.1 []) ∈ pairs := by
        refine List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_map.2
          ⟨P.1, List.mem_filter.2 ⟨List.mem_range.2 (by simp [sets]), by simp [Nat.pos_of_ne_zero hP0]⟩, rfl⟩⟩
      have heq : sets.getD P.1 [] = castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P) := hsets_get P
      exact (by rw [← heq]; exact (maxPairLen_spec pairs _ hp_mem).2)
  have hne_pairs : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset := fun p hp => by
    obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp'
    rw [List.mem_range, hsets_len] at hi
    rw [List.mem_filter, List.mem_range, hsets_len] at hj
    have hlt : i < j := of_decide_eq_true hj.2
    let P : Fin D.N_pg := ⟨i, hi⟩
    let Q : Fin D.N_pg := ⟨j, hj.1⟩
    have hPQ : P ≠ Q := fun h => hlt.ne (congrArg Fin.val h)
    rw [hsets_get P, hsets_get Q]
    intro heq
    apply secantPairsM_disjoint G hkind hPQ
    ext u; constructor <;> intro hu
    · have h1 : (fun k => Fin.cast hdeg.symm (u k)) ∈ castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN P) :=
        List.mem_map.2 ⟨u, List.mem_toFinset.1 hu, rfl⟩
      have h2 := List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 h1)
      obtain ⟨v, hv, hveq⟩ := List.mem_map.1 h2
      have : u = v := funext fun k => Fin.ext (congrArg Fin.val (congrFun hveq k)).symm
      exact List.mem_toFinset.2 (this ▸ hv)
    · have h1 : (fun k => Fin.cast hdeg.symm (u k)) ∈ castTuples2 M f.natDegree hdeg (secantPairsM D G.hMleN Q) :=
        List.mem_map.2 ⟨u, List.mem_toFinset.1 hu, rfl⟩
      have h2 := List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 h1)
      obtain ⟨v, hv, hveq⟩ := List.mem_map.1 h2
      have : u = v := funext fun k => Fin.ext (congrArg Fin.val (congrFun hveq k)).symm
      exact List.mem_toFinset.2 (this ▸ hv)
  have hgal_fam : ∀ σ ∈ GalLab f ℓ_M, TupleFamilyStable sets σ := fun σ hσ => by
    obtain ⟨σ_M, ⟨τ, hτ_PG, hm⟩, rfl⟩ := hM_gal σ hσ
    let σ_N : Perm (Fin D.N_pg) := G.ιPG.trans (τ.trans G.ιPG.symm)
    have hN : ∀ P : Fin D.N_pg, τ (G.ιPG P) = G.ιPG (σ_N P) := fun P => by
      simp [σ_N]
    have hM_match : ∀ s : Fin M, (σ_M s).1 = (σ_N ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩).1 := fun s => by
      have h1 := hm s
      rw [hN ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩] at h1
      exact congrArg Fin.val (G.ιPG.injective h1).symm
    intro S hS
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hS
    refine ⟨sets.getD (σ_N P).1 [], by
      have hp : (σ_N P).1 < sets.length := by simp [sets]
      rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp, fun v => ?_⟩
    rw [hsets_get (σ_N P)]
    simp only [castTuples2, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨fun j => σ_M (u j), (secantPairsM_equivariant G hτ_PG σ_N hN σ_M hM_match P u).1 hu,
        by ext j; simp [Equiv.permCongr_apply, finCongr]⟩
    · rintro ⟨w, hw, hweq⟩
      let u : Fin 2 → Fin M := fun j => σ_M⁻¹ (w j)
      have hu : u ∈ secantPairsM D G.hMleN P := by
        rw [secantPairsM_equivariant G hτ_PG σ_N hN σ_M hM_match P u]; simpa [u] using hw
      refine ⟨u, hu, ?_⟩
      ext j
      have hj := congrFun hweq j
      have h1 : σ_M (Fin.cast hdeg (v j)) = w j :=
        Fin.ext (by simpa [Equiv.permCongr_apply, finCongr] using (congrArg Fin.val hj).symm)
      simpa [u] using congrArg Fin.val ((σ_M.symm_apply_eq).2 h1.symm)
  obtain ⟨ws, hws, -⟩ := multilinearSepFamilyP_complete hO hg 2 D.N_pg sets pairs
    hfam_len hfam_nd hfam_le hmem_pairs hne_pairs hgal_fam
  dsimp only [g4SecantPtsP]
  rw [Prog.run_bind, Prog.run_bind, hws]
  dsimp only
  rw [Prog.run_bind, Prog.run_pure']
  exact ⟨_, rfl⟩

theorem g4SecantPtsP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
      (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M), D.N_pg ≤ M * M →
      (g4SecantPtsP f a D hM hdeg).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfam, hKfam⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Gfn : ℕ → ℕ := fun X =>
    (X ^ 2 * X ^ 2 + X ^ 4 + X ^ 2 + 1) * (K₀ * 3 ^ K₀) +
    Kfam * (X + X ^ 2 + X ^ 4 + X ^ 2 + 2 + X ^ 2 + 2) ^ Kfam +
    (X ^ 2 * (X ^ 4 * (X ^ 2 + 1) + 1) + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB Gfn := by dsimp only [Gfn]; polyB_auto
  dsimp only [Gfn] at hK
  refine ⟨K, fun f a M D hM hdeg hN_le => ?_⟩
  set X := inSize f a with hX
  have hdeg_le : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hM_le : M ≤ X := hdeg ▸ hdeg_le
  have hN_X2 : D.N_pg ≤ X ^ 2 := hN_le.trans (by nlinarith)
  have hkb := hK X
  change _ ≤ K * (X + 2) ^ K
  unfold g4SecantPtsP
  set sets := (List.finRange D.N_pg).map fun P =>
    castTuples2 M f.natDegree hdeg (secantPairsM D hM P)
  set pairs := secantFamilyPairs sets
  have hsets_len : sets.length = D.N_pg := by simp [sets]
  have hsets_mem : ∀ S ∈ sets, S.length ≤ X ^ 2 := fun S hS => by
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hS
    simp only [castTuples2, List.length_map]
    exact (secantPairsM_length_le D hM P).trans (by nlinarith)
  have hsets_sum : (sets.map List.length).sum ≤ X ^ 2 * X ^ 2 := by
    have h1 := List.sum_le_length_nsmul (sets.map List.length) (X ^ 2) fun len hlen => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hlen; exact hsets_mem S hS
    rw [List.length_map, hsets_len, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hN_X2)
  have hpairs_len : pairs.length ≤ X ^ 4 := by
    have h1 : ∀ i ∈ List.range sets.length,
        (((List.range sets.length).filter fun j => decide (i < j)).map fun j =>
          (sets.getD i [], sets.getD j [])).length ≤ D.N_pg := fun i _ => by
      rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp [hsets_len])
    have hs := List.sum_le_length_nsmul _ D.N_pg fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl; exact h1 i hi
    have hlen : pairs.length ≤ sets.length * D.N_pg := by
      simpa [pairs, secantFamilyPairs, List.length_flatMap, Function.comp_def, smul_eq_mul] using hs
    rw [hsets_len] at hlen
    exact hlen.trans (by calc D.N_pg * D.N_pg ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul hN_X2 hN_X2
      _ = X ^ 4 := by ring)
  have hmax_le : maxPairLen pairs ≤ X ^ 2 := by
    unfold maxPairLen
    have hgen : ∀ (l : List (List (Fin 2 → Fin f.natDegree) × List (Fin 2 → Fin f.natDegree))) (m₀ : ℕ),
        m₀ ≤ X ^ 2 → (∀ p ∈ l, p.1.length ≤ X ^ 2 ∧ p.2.length ≤ X ^ 2) →
        l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ X ^ 2 := by
      intro l; induction l with
      | nil => intro _ hm₀ _; exact hm₀
      | cons x l ih =>
        intro _ hm₀ hl; rw [List.foldl_cons]
        have hx := hl x List.mem_cons_self
        exact ih _ (max_le hm₀ (max_le hx.1 hx.2)) fun p hp => hl p (List.mem_cons_of_mem _ hp)
    refine hgen pairs 0 (Nat.zero_le _) fun p hp => ?_
    obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp'
    rw [List.mem_range] at hi; rw [List.mem_filter, List.mem_range] at hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj.1]
    exact ⟨hsets_mem _ (List.getElem_mem hi), hsets_mem _ (List.getElem_mem hj.1)⟩
  rw [Prog.cost_bind, Prog.cost_bind]
  have hc1 : (stepsLinP ((sets.map List.length).sum + pairs.length + D.N_pg + 1)).cost O ≤
      (X ^ 2 * X ^ 2 + X ^ 4 + X ^ 2 + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hle_exp : X + f.natDegree ^ 2 + pairs.length + maxPairLen pairs + 2 + D.N_pg + 2 ≤
      X + X ^ 2 + X ^ 4 + X ^ 2 + 2 + X ^ 2 + 2 := by
    have h2 : f.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hdeg_le 2
    omega
  have hc2 : (multilinearSepFamilyP f a 2 D.N_pg pairs).cost O ≤
      Kfam * (X + X ^ 2 + X ^ 4 + X ^ 2 + 2 + X ^ 2 + 2) ^ Kfam :=
    (hKfam f a 2 D.N_pg pairs).trans (Nat.mul_le_mul_left Kfam (Nat.pow_le_pow_left hle_exp Kfam))
  change (multilinearSepFamilyP f a 2 D.N_pg pairs).cost O ≤ _ at hc2
  cases hm : (multilinearSepFamilyP f a 2 D.N_pg pairs).run O with
  | none =>
    simp only [Prog.cost_pure', show secantFamilyPairs sets = pairs from rfl]
    omega
  | some ws =>
    simp only [Prog.cost_bind, Prog.cost_pure', show secantFamilyPairs sets = pairs from rfl]
    have hws_len : (ws.take pairs.length).length ≤ X ^ 4 :=
      (List.length_take_le _ _).trans hpairs_len
    have hM2 : M * M + 1 ≤ X ^ 2 + 1 := by nlinarith
    have hc3_arg : D.N_pg * ((ws.take pairs.length).length * (M * M + 1) + 1) + 1 ≤
        X ^ 2 * (X ^ 4 * (X ^ 2 + 1) + 1) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul hN_X2 (Nat.add_le_add_right
        (Nat.mul_le_mul hws_len hM2) 1)) 1
    have hc3 : (stepsLinP (D.N_pg * ((ws.take pairs.length).length * (M * M + 1) + 1) + 1)).cost O ≤
        (X ^ 2 * (X ^ 4 * (X ^ 2 + 1) + 1) + 1) * (K₀ * 3 ^ K₀) :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ hc3_arg)
    omega

end Proofs

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

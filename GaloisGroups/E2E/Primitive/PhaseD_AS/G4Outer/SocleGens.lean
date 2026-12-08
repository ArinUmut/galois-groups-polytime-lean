import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.BasisComplete3
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Sound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreA
import GaloisGroups.E2E.Primitive.ClassicalCert

/-!
# `G4` Outer Socle Generators & Incidence Lifting (`PhaseD_AS.G4Outer.SocleGens`)

Implements M1 (computing socle generators on `Fin M` for `PSp`, `PSU`, and `PΩ` in both odd
and even characteristic, without `SymplecticTransvectionsGenerate`) together with:
* `ffActionM?` / `ffMatActionM?` / `ffSemilinActionM?` (matrix & semilinear action on `Fin M`),
* `pgammaL_eq_of_eq_on_S` (rigidity on `S` inside `PΓL`),
* `g4_q_lt_M` (`D.q + 1 ≤ M`),
* `g4SocleGensM?_spec` (`genGroup gensM = pullbackS G Socle`),
* `g4LiftGens?_spec` (lifting `Fin M` generators to `Perm (Fin f.natDegree)` via `liftPermViaInc?`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Actions on `Fin M` and `𝔽_p`-Basis Helpers -/

def ffPowIter {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (ffPowIter f k x)

def ffActionM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (fn : (Fin D.d → Fin D.q) → (Fin D.d → Fin D.q)) : Option (Perm (Fin M)) :=
  match (List.finRange M).mapM (fun s => ffFindSing? D hM (fn (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩))) with
  | none => none
  | some imgs =>
    let f : Fin M → Fin M := fun s => imgs.getD s.1 s
    if (List.finRange M).all (fun x => (List.finRange M).all fun y => (f x == f y) == (x == y)) then
      some (permOfFinFun M f)
    else none

def ffMatActionM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (A : Fin D.d → Fin D.d → Fin D.q) : Option (Perm (Fin M)) :=
  ffActionM? D hM (ffMatMulVec D.ops A)

def ffSemilinActionM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (A : Fin D.d → Fin D.d → Fin D.q) (k : ℕ) : Option (Perm (Fin M)) :=
  ffActionM? D hM (fun v => ffMatMulVec D.ops A (fun i => ffPowIter D.frob k (v i)))

/-- Symplectic transvection matrix `x ↦ x + (μ * B x s) • s`. -/
def ffSympTransMat {q d : ℕ} (ops : FFOps q) (aMat : Fin d → Fin d → Fin q)
    (s : Fin d → Fin q) (μ : Fin q) : Fin d → Fin d → Fin q :=
  ffColsMat ops ((List.finRange d).map fun j =>
    let ej := ffStdVec ops d j
    let coeff := ops.mul μ (evalAltMat ops aMat ej s)
    ffVecAdd ops ej (ffVecSmul ops coeff s))

/-- Unitary transvection matrix `x ↦ x + (lam * B s x) • s`. -/
def ffSuTransMat {q d : ℕ} (ops : FFOps q) (frob : Fin q → Fin q)
    (hMat : Fin d → Fin d → Fin q) (s : Fin d → Fin q) (lam : Fin q) : Fin d → Fin d → Fin q :=
  ffColsMat ops ((List.finRange d).map fun j =>
    let ej := ffStdVec ops d j
    let coeff := ops.mul lam (ffHermBilin ops frob hMat s ej)
    ffVecAdd ops ej (ffVecSmul ops coeff s))

/-- Orthogonal Eichler transformation matrix `x ↦ x + (B x w - Q w * B x s) • s - (B x s) • w`. -/
def ffOrthEichlerMat {q d : ℕ} (ops : FFOps q) (qMat : Fin d → Fin d → Fin q)
    (s w : Fin d → Fin q) : Fin d → Fin d → Fin q :=
  let qw := evalQuadMat ops d qMat w
  ffColsMat ops ((List.finRange d).map fun j =>
    let ej := ffStdVec ops d j
    let bxs := evalPolarQuadMat ops qMat ej s
    let bxw := evalPolarQuadMat ops qMat ej w
    let cS := ops.add bxw (ops.neg (ops.mul qw bxs))
    ffVecSub ops (ffVecAdd ops ej (ffVecSmul ops cS s)) (ffVecSmul ops bxs w))

/-- Generators of `v_s^⊥` over `K` using a pivot coordinate where `B(v_s, e_{i₀}) ≠ 0`. -/
def ffOrthPerpGens {q d : ℕ} (ops : FFOps q) (qMat : Fin d → Fin d → Fin q)
    (s : Fin d → Fin q) : List (Fin d → Fin q) :=
  let coeffs : Fin d → Fin q := fun i => evalPolarQuadMat ops qMat s (ffStdVec ops d i)
  match (List.finRange d).find? (fun i => coeffs i != ops.zero) with
  | none => []
  | some i0 =>
    let ci0 := coeffs i0
    ((List.finRange d).filter (fun j => j != i0)).map fun j =>
      ffVecSub ops (ffVecSmul ops ci0 (ffStdVec ops d j)) (ffVecSmul ops (coeffs j) (ffStdVec ops d i0))

/-- Computable `Fin M` socle generators (`PSp`, `PSU`, or `PΩ`). -/
def g4SocleGensM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) :
    Option (List (Perm (Fin M))) :=
  match D.kind with
  | .sp =>
    let fpB := ffFpBasis D.p D.ops (List.finRange D.q)
    let mats := (List.finRange M).flatMap fun s =>
      let vs := D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩
      fpB.map fun μ => ffSympTransMat D.ops D.formMat vs μ
    mats.mapM (ffMatActionM? D hM)
  | .su =>
    match (List.finRange D.q).find? (fun c => c != D.ops.zero && D.ops.add (D.frob c) c == D.ops.zero) with
    | none => none
    | some c0 =>
      let fpB := ffFpBasis D.p D.ops ((List.finRange D.q).filter fun x => D.frob x == x)
      let mats := (List.finRange M).flatMap fun s =>
        let vs := D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩
        fpB.map fun μ => ffSuTransMat D.ops D.frob D.formMat vs (D.ops.mul μ c0)
      mats.mapM (ffMatActionM? D hM)
  | .orth =>
    let fpB := ffFpBasis D.p D.ops (List.finRange D.q)
    let mats := (List.finRange M).flatMap fun s =>
      let vs := D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 hM⟩
      (ffOrthPerpGens D.ops D.formMat vs).flatMap fun u =>
        fpB.map fun μ => ffOrthEichlerMat D.ops D.formMat vs (ffVecSmul D.ops μ u)
    mats.mapM (ffMatActionM? D hM)

/-- Lift `Fin M` permutations to `Perm (Fin n)` along incidence lists. -/
def g4LiftGens? {n M : ℕ} (inc : Fin n → List (Fin M)) (gensM : List (Perm (Fin M))) :
    Option (List (Perm (Fin n))) :=
  gensM.mapM (liftPermViaInc? inc)

#assert_computable ffPowIter ffActionM? ffMatActionM? ffSemilinActionM? ffSympTransMat
  ffSuTransMat ffOrthEichlerMat ffOrthPerpGens g4SocleGensM? g4LiftGens?

/-! ## 2. Projective Point Matching, Pullback Subgroup, and Rigidity on `S` -/

noncomputable section

/-- Pointwise compatibility of `τ ∈ Perm (ℙ K V)` with `σ ∈ Perm (Fin M)` on the `S`-points of `G`. -/
def MatchesOnS {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) :
    let _ : Fact D.p.Prime := G.hp
    Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)) → Perm (Fin M) → Prop :=
  fun τ σ =>
    ∀ s : Fin M, τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
      G.ιPG ⟨(σ s).1, Nat.lt_of_lt_of_le (σ s).2 G.hMleN⟩

theorem matchesOnS_one {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) : MatchesOnS G 1 1 := fun _ => rfl

theorem matchesOnS_mul {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {τ₁ τ₂} {σ₁ σ₂}
    (h₁ : MatchesOnS G τ₁ σ₁) (h₂ : MatchesOnS G τ₂ σ₂) :
    MatchesOnS G (τ₁ * τ₂) (σ₁ * σ₂) := fun s => by
  simp only [Perm.mul_apply, h₂ s, h₁ (σ₂ s)]

theorem matchesOnS_inv {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {τ σ} (h : MatchesOnS G τ σ) :
    MatchesOnS G τ⁻¹ σ⁻¹ := fun s => by
  apply τ.injective
  rw [perm_apply_inv_self, h (σ⁻¹ s)]
  simp only [perm_apply_inv_self]

theorem matchesOnS_inj_perm {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {τ σ₁ σ₂}
    (h₁ : MatchesOnS G τ σ₁) (h₂ : MatchesOnS G τ σ₂) : σ₁ = σ₂ := by
  ext s
  exact congrArg (@Fin.val D.N_pg) (G.ιPG.injective ((h₁ s).symm.trans (h₂ s)))

/-- The subgroup of `Perm (Fin M)` induced by elements of `T ≤ Perm (ℙ K V)` stabilizing `S`. -/
def pullbackS {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) :
    let _ : Fact D.p.Prime := G.hp
    Subgroup (Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))) →
      Subgroup (Perm (Fin M)) :=
  fun T =>
    { carrier := {σ | ∃ τ ∈ T, MatchesOnS G τ σ}
      one_mem' := ⟨1, T.one_mem, matchesOnS_one G⟩
      mul_mem' := by rintro _ _ ⟨τ₁, h₁, hm₁⟩ ⟨τ₂, h₂, hm₂⟩; exact ⟨τ₁ * τ₂, T.mul_mem h₁ h₂, matchesOnS_mul G hm₁ hm₂⟩
      inv_mem' := by rintro _ ⟨τ, h, hm⟩; exact ⟨τ⁻¹, T.inv_mem h, matchesOnS_inv G hm⟩ }

theorem pullbackS_mono {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {T₁ T₂} (h : T₁ ≤ T₂) :
    pullbackS G T₁ ≤ pullbackS G T₂ := by
  rintro σ ⟨τ, hτ, hm⟩; exact ⟨τ, h hτ, hm⟩

/-- Exact equality of `G.ιPG` index coordinates `D.coordPG` and `(G.ιPG P).rep`. -/
theorem coordPG_mk {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (P : Fin D.N_pg) :
    let _ : Fact D.p.Prime := G.hp
    let _ : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    ∃ hv : (fun k => G.eF ⟨D.coordPG P k⟩) ≠ 0,
      Projectivization.mk K (fun k => G.eF ⟨D.coordPG P k⟩) hv = G.ιPG P := by
  letI := G.hp; letI := D.ops.toField G.hOps
  obtain ⟨c, hc⟩ := G.hcvec P
  have hv : (fun k => G.eF ⟨D.coordPG P k⟩) ≠ 0 := fun h0 =>
    (G.ιPG P).rep_ne_zero (by rw [← hc, h0, smul_zero])
  exact ⟨hv, by
    rw [← Projectivization.mk_rep (G.ιPG P)]
    exact ((Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨c, hc⟩).symm⟩

theorem ffColsMat_mul_stdVec {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (cols : List (Fin d → Fin q)) (hlen : cols.length = d)
    (L : (Fin d → GaloisField p fDeg) →ₗ[GaloisField p fDeg] (Fin d → GaloisField p fDeg))
    (hcols : ∀ j : Fin d, ∀ i : Fin d,
      eF ⟨(cols.getD j.1 (fun _ => ops.zero)) i⟩ = L (Pi.single j 1) i)
    (v : Fin d → Fin q) :
    (fun i => eF ⟨ffMatMulVec ops (ffColsMat ops cols) v i⟩) =
      L (fun k => eF ⟨v k⟩) := by
  letI := ops.toField hOps
  let K := GaloisField p fDeg
  let ρ : Fin q → K := fun x => eF ⟨x⟩
  have hv_sum : (fun k => ρ (v k)) = ∑ j : Fin d, ρ (v j) • Pi.single j (1 : K) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  ext i
  rw [ffMatMulVec_eq hOps eF]
  calc ∑ j : Fin d, ρ (ffColsMat ops cols i j) * ρ (v j)
      = ∑ j : Fin d, ρ (v j) * L (Pi.single j 1) i := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hget : ffColsMat ops cols i j = (cols.getD j.1 (fun _ => ops.zero)) i := rfl
        rw [hget]
        change eF ⟨cols.getD j.1 (fun _ => ops.zero) i⟩ * ρ (v j) = ρ (v j) * L (Pi.single j 1) i
        rw [hcols j i, mul_comm]
    _ = L (∑ j : Fin d, ρ (v j) • Pi.single j 1) i := by
        rw [map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    _ = L (fun k => ρ (v k)) i := by rw [← hv_sum]

theorem ffActionM?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (fn : (Fin D.d → Fin D.q) → (Fin D.d → Fin D.q))
    (τ : let _ : Fact D.p.Prime := G.hp
      Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)))
    (hact : ∀ s : Fin M, ∃ (hv : (fun k => G.eF ⟨fn (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) k⟩) ≠ 0),
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        Projectivization.mk _ (fun k => G.eF ⟨fn (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) k⟩) hv)
    (hS : ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩) :
    ∃ σ : Perm (Fin M), ffActionM? D G.hMleN fn = some σ ∧ MatchesOnS G τ σ := by
  haveI : Fact D.p.Prime := G.hp
  haveI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let push := fun s : Fin M => ffFindSing? D G.hMleN (fn (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩))
  have hex : ∀ s : Fin M, ∃ t : Fin M, push s = some t ∧
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun s => by
    obtain ⟨hv, hτ⟩ := hact s
    obtain ⟨t0, ht0⟩ := hS s
    obtain ⟨t, ht_eq⟩ := (ffFindSing?_spec G _).2 hv t0 (ht0.symm.trans hτ)
    obtain ⟨hv', hιt⟩ := (ffFindSing?_spec G _).1 t ht_eq
    refine ⟨t, ht_eq, hτ.trans (by rw [hιt])⟩
  choose f hf_eq hf_τ using hex
  have hmapM : ∀ l : List (Fin M), l.mapM push = some (l.map f) := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.mapM_cons, hf_eq x, ih, List.map_cons]; rfl
  have hbij : (List.finRange M).all (fun x => (List.finRange M).all fun y =>
      (((List.finRange M).map f).getD x.1 x == ((List.finRange M).map f).getD y.1 y) == (x == y)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro x y
    have hfx : ((List.finRange M).map f).getD x.1 x = f x := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      exact congrArg f (Fin.ext rfl)
    have hfy : ((List.finRange M).map f).getD y.1 y = f y := by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
      exact congrArg f (Fin.ext rfl)
    rw [hfx, hfy, beq_iff_eq]
    apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]
    exact ⟨fun h => by
      have heq : τ (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
          τ (G.ιPG ⟨y.1, Nat.lt_of_lt_of_le y.2 G.hMleN⟩) :=
        (hf_τ x).trans (by rw [h]; exact (hf_τ y).symm)
      exact Fin.ext (congrArg (@Fin.val D.N_pg) (G.ιPG.injective (τ.injective heq))),
      fun h => by rw [h]⟩
  have hperm_apply : ∀ x : Fin M, permOfFinFun M (fun s => ((List.finRange M).map f).getD s.1 s) x = f x := fun x => by
    have hinj : Function.Injective (fun s => ((List.finRange M).map f).getD s.1 s) := fun a b h => by
      dsimp only at h
      have ha : ((List.finRange M).map f).getD a.1 a = f a := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
        exact congrArg f (Fin.ext rfl)
      have hb : ((List.finRange M).map f).getD b.1 b = f b := by
        rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
        exact congrArg f (Fin.ext rfl)
      rw [ha, hb] at h
      have heq : τ (G.ιPG ⟨a.1, Nat.lt_of_lt_of_le a.2 G.hMleN⟩) =
          τ (G.ιPG ⟨b.1, Nat.lt_of_lt_of_le b.2 G.hMleN⟩) :=
        (hf_τ a).trans (by rw [h]; exact (hf_τ b).symm)
      exact Fin.ext (congrArg (@Fin.val D.N_pg) (G.ιPG.injective (τ.injective heq)))
    rw [permOfFinFun_apply hinj x]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    exact congrArg f (Fin.ext rfl)
  refine ⟨permOfFinFun M (fun s => ((List.finRange M).map f).getD s.1 s), ?_, fun s => ?_⟩
  · unfold ffActionM?; rw [hmapM (List.finRange M)]; dsimp only; simp only [hbij, ↓reduceIte]
  · have hs := hperm_apply s
    have hfin : (⟨(f s).1, Nat.lt_of_lt_of_le (f s).2 G.hMleN⟩ : Fin D.N_pg) =
        ⟨((permOfFinFun M fun s => ((List.finRange M).map f).getD s.1 s) s).1,
          Nat.lt_of_lt_of_le ((permOfFinFun M fun s => ((List.finRange M).map f).getD s.1 s) s).2 G.hMleN⟩ :=
      Fin.ext (by dsimp only; rw [hs])
    exact (hf_τ s).trans (congrArg G.ιPG hfin)

theorem ffMatActionM?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (A : Fin D.d → Fin D.d → Fin D.q)
    (L : let _ : Fact D.p.Prime := G.hp
      (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e]
        (Fin D.d → GaloisField D.p D.e))
    (hL : let _ : Fact D.p.Prime := G.hp
      ∀ v : Fin D.d → Fin D.q,
        (fun i => G.eF ⟨ffMatMulVec D.ops A v i⟩) = L (fun k => G.eF ⟨v k⟩))
    (hS : let _ : Fact D.p.Prime := G.hp
      let _ : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
      ∀ s : Fin M, ∃ t : Fin M,
        projHom _ _ ⟨L.toEquiv, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
          G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩) :
    let _ : Fact D.p.Prime := G.hp
    let _ : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    ∃ σ : Perm (Fin M), ffMatActionM? D G.hMleN A = some σ ∧
      MatchesOnS G (projHom _ _ ⟨L.toEquiv, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) σ := by
  haveI : Fact D.p.Prime := G.hp
  haveI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  haveI : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let gGL : GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) :=
    ⟨L.toEquiv, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩
  refine ffActionM?_spec G (ffMatMulVec D.ops A) (projHom _ _ gGL) (fun s => ?_) hS
  obtain ⟨hv_c, hι⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
  have hne : L (fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩) ≠ 0 :=
    L.map_ne_zero_iff.2 hv_c
  have hv_act : (fun k => G.eF ⟨ffMatMulVec D.ops A (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) k⟩) ≠ 0 := by
    rw [hL]; exact hne
  refine ⟨hv_act, ?_⟩
  change projPerm gGL _ = _
  rw [← hι, projPerm_mk gGL _ hv_c hne]
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨1, by simp [gGL, hL]⟩

/-- Over any finite field `K` with involutive nontrivial `σ : K ≃+* K`, there exists `ω : K` with `σ ω * ω = -1`. -/
theorem su_exists_norm_neg_one {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K] [CharP K p]
    (σ : K ≃+* K) (hσ2 : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl K) :
    ∃ ω : K, σ ω * ω = -1 := by
  classical
  have hσ_sub : ∀ x : K, σ (σ x) = x := fun x => by have h := σ.symm_apply_apply x; rwa [hσ2] at h
  by_cases hp2 : p = 2
  · have hchar2 : CharP K 2 := by rw [← hp2]; infer_instance
    exact ⟨1, by rw [map_one, one_mul, CharTwo.neg_eq]⟩
  · obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by
      by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
    let u := z - σ z
    have hu0 : u ≠ 0 := sub_ne_zero.2 hz.symm
    have hσu : σ u = -u := by dsimp [u]; rw [map_sub, hσ_sub]; ring
    let F := {x : K | σ x = x}
    letI : Fintype F := inferInstance
    letI : DecidableEq F := Classical.decEq F
    have hsq_card : ∀ (c : F) (hc : c.1 ≠ 0),
        let fn : F → F := fun x => ⟨c.1 * x.1 ^ 2, by rw [Set.mem_setOf_eq, map_mul, map_pow, c.2, x.2]⟩
        Fintype.card F + 1 ≤ 2 * (Finset.univ.image fn).card := by
      intro c hc fn
      let S := Finset.univ.image fn
      have h0_mem : (⟨0, map_zero σ⟩ : F) ∈ S := Finset.mem_image.2 ⟨⟨0, map_zero σ⟩, Finset.mem_univ _, by
        ext; simp [fn]⟩
      have hsum : Fintype.card F = ∑ y ∈ S, (Finset.univ.filter fun x : F => fn x = y).card := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_image_of_mem fn (Finset.mem_univ x))]
      have hfib0 : (Finset.univ.filter fun x : F => fn x = ⟨0, map_zero σ⟩).card ≤ 1 := by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, fn] at ha hb
        have ha0 : a.1 = 0 := by by_contra ha'; exact (mul_ne_zero hc (pow_ne_zero 2 ha')) ha
        have hb0 : b.1 = 0 := by by_contra hb'; exact (mul_ne_zero hc (pow_ne_zero 2 hb')) hb
        exact Subtype.ext (ha0.trans hb0.symm)
      have hfib_nz : ∀ y ∈ S.erase ⟨0, map_zero σ⟩,
          (Finset.univ.filter fun x : F => fn x = y).card ≤ 2 := by
        intro y hy
        obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 (Finset.erase_subset _ _ hy)
        have hsub : (Finset.univ.filter fun x : F => fn x = fn x0) ⊆ {x0, ⟨-x0.1, show σ (-x0.1) = -x0.1 by rw [map_neg, x0.2]⟩} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff, fn] at hx
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 (mul_left_cancel₀ hc hx) with h | h
          · exact Finset.mem_insert_self x0 _ |> fun h0 => by rwa [show x = x0 from Subtype.ext h]
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Subtype.ext h))
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
      have hsplit : ∑ y ∈ S, (Finset.univ.filter fun x : F => fn x = y).card =
          (Finset.univ.filter fun x : F => fn x = ⟨0, map_zero σ⟩).card +
            ∑ y ∈ S.erase ⟨0, map_zero σ⟩, (Finset.univ.filter fun x : F => fn x = y).card :=
        (Finset.add_sum_erase S _ h0_mem).symm
      have hle_sum : ∑ y ∈ S.erase ⟨0, map_zero σ⟩, (Finset.univ.filter fun x : F => fn x = y).card ≤
          2 * (S.erase ⟨0, map_zero σ⟩).card := by
        calc ∑ y ∈ S.erase ⟨0, map_zero σ⟩, _ ≤ ∑ _y ∈ S.erase ⟨0, map_zero σ⟩, 2 :=
              Finset.sum_le_sum fun y hy => hfib_nz y hy
          _ = (S.erase ⟨0, map_zero σ⟩).card * 2 := Finset.sum_const_nat fun _ _ => rfl
          _ = 2 * (S.erase ⟨0, map_zero σ⟩).card := mul_comm _ _
      have hScard_pos : 1 ≤ S.card := Finset.card_pos.2 ⟨_, h0_mem⟩
      have herase : (S.erase ⟨0, map_zero σ⟩).card = S.card - 1 := Finset.card_erase_of_mem h0_mem
      have hcard_le : Fintype.card F ≤ 1 + 2 * (S.card - 1) := by linarith
      have hScard_eq : (Finset.univ.image fn).card = S.card := rfl
      rw [hScard_eq]; omega
    let fn1 : F → F := fun a => ⟨a.1 ^ 2, by rw [Set.mem_setOf_eq, map_pow, a.2]⟩
    let S1 := Finset.univ.image fn1
    let fn2_shift : F → F := fun b =>
      ⟨(-1 : K) + u ^ 2 * b.1 ^ 2, by rw [Set.mem_setOf_eq, map_add, map_neg, map_one, map_mul, map_pow, map_pow, hσu, b.2, neg_sq]⟩
    let S2 := Finset.univ.image fn2_shift
    have hS1 : Fintype.card F + 1 ≤ 2 * S1.card := by
      have := hsq_card ⟨1, map_one σ⟩ one_ne_zero
      simpa [S1, fn1] using this
    have hS2_bij : S2.card = (Finset.univ.image fun b : F =>
        (⟨u ^ 2 * b.1 ^ 2, by rw [Set.mem_setOf_eq, map_mul, map_pow, map_pow, hσu, b.2, neg_sq]⟩ : F)).card := by
      let sh : F → F := fun y => ⟨(-1 : K) + y.1, by rw [Set.mem_setOf_eq, map_add, map_neg, map_one, y.2]⟩
      have hsh_inj : Function.Injective sh := fun x y h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))
      have hS2_eq : S2 = (Finset.univ.image fun b : F =>
          (⟨u ^ 2 * b.1 ^ 2, by rw [Set.mem_setOf_eq, map_mul, map_pow, map_pow, hσu, b.2, neg_sq]⟩ : F)).image sh := by
        rw [Finset.image_image]; rfl
      rw [hS2_eq, Finset.card_image_of_injective _ hsh_inj]
    have hS2 : Fintype.card F + 1 ≤ 2 * S2.card := by
      rw [hS2_bij]
      exact hsq_card ⟨u ^ 2, by rw [Set.mem_setOf_eq, map_pow, hσu, neg_sq]⟩ (pow_ne_zero 2 hu0)
    have hlt : Fintype.card F < S1.card + S2.card := by omega
    have hinter : (S1 ∩ S2).Nonempty := by
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hle := Finset.card_le_univ (S1 ∪ S2)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.2 hdisj)] at hle
      omega
    obtain ⟨y, hy⟩ := hinter
    rw [Finset.mem_inter] at hy
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hy.1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hy.2
    have hab : a.1 ^ 2 = -1 + u ^ 2 * b.1 ^ 2 := (congrArg Subtype.val ha).trans (congrArg Subtype.val hb).symm
    refine ⟨a.1 + b.1 * u, ?_⟩
    rw [map_add, map_mul, a.2, b.2, hσu]
    linear_combination hab

private theorem gammaL_fix_same {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {g : Perm V} (hadd : ∀ x y : V, g (x + y) = g x + g y)
    {u w : V} (hLI : LinearIndependent K ![u, w])
    (hu : ∃ c : K, g u = c • u) (hw : ∃ c : K, g w = c • w)
    (huw : ∃ c : K, g (u + w) = c • (u + w)) :
    ∃ c : K, g u = c • u ∧ g w = c • w := by
  obtain ⟨cu, hcu⟩ := hu
  obtain ⟨cw, hcw⟩ := hw
  obtain ⟨cd, hcd⟩ := huw
  have h1 : cd • u + cd • w = cu • u + cw • w := by rw [← smul_add, ← hcd, hadd, hcu, hcw]
  have hzero : (cd - cu) • u + (cd - cw) • w = 0 := by
    rw [sub_smul, sub_smul]
    rw [show cd • u - cu • u + (cd • w - cw • w) = (cd • u + cd • w) - (cu • u + cw • w) by abel,
      h1, sub_self]
  have hL := Fintype.linearIndependent_iff.1 hLI ![cd - cu, cd - cw] (by rw [Fin.sum_univ_two]; exact hzero)
  have hcu_eq : cd = cu := sub_eq_zero.1 (by simpa using hL 0)
  have hcw_eq : cd = cw := sub_eq_zero.1 (by simpa using hL 1)
  exact ⟨cd, hcu_eq ▸ hcu, hcw_eq ▸ hcw⟩

private theorem gammaL_sigma_id_of_pair {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {g : Perm V} (hgGL : g ∈ GammaL K V) {σg : K ≃+* K}
    (hadd : ∀ x y : V, g (x + y) = g x + g y) (hsmul : ∀ (c : K) (x : V), g (c • x) = σg c • g x)
    {s0 s1 : V} (hLI : LinearIndependent K ![s0, s1])
    (hs0 : ∃ c : K, g s0 = c • s0) (hs1 : ∃ c : K, g s1 = c • s1)
    (hpair : ∀ a : K, ∃ c : K, g (a • s0 + s1) = c • (a • s0 + s1)) :
    σg = RingEquiv.refl K := by
  obtain ⟨scs, hge0, hge1⟩ := gammaL_fix_same hadd hLI hs0 hs1 (by simpa using hpair 1)
  have hscs_nz : scs ≠ 0 := fun h0 =>
    (hLI.ne_zero 0) (g.injective (by change g s0 = g 0; rw [hge0, h0, zero_smul, GammaL_map_zero K V hgGL]))
  ext a
  obtain ⟨μ, hμ⟩ := hpair a
  have h1 : μ • a • s0 + μ • s1 = (σg a * scs) • s0 + scs • s1 := by
    rw [← smul_smul, ← smul_add, ← hμ, hadd, hsmul, hge0, hge1, smul_smul]
  have hzero : (μ * a - σg a * scs) • s0 + (μ - scs) • s1 = 0 := by
    rw [sub_smul, sub_smul, ← smul_smul μ a s0]
    rw [show μ • a • s0 - (σg a * scs) • s0 + (μ • s1 - scs • s1) =
      (μ • a • s0 + μ • s1) - ((σg a * scs) • s0 + scs • s1) by abel, h1, sub_self]
  have hL := Fintype.linearIndependent_iff.1 hLI ![μ * a - σg a * scs, μ - scs] (by
    rw [Fin.sum_univ_two]; exact hzero)
  have hμ_eq : μ = scs := sub_eq_zero.1 (by simpa using hL 1)
  have ha_eq : μ * a = σg a * scs := sub_eq_zero.1 (by simpa using hL 0)
  rw [hμ_eq, mul_comm scs a] at ha_eq
  exact mul_right_cancel₀ hscs_nz ha_eq.symm

private theorem gammaL_col_indep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {u w : V} (hu0 : u ≠ 0) (hcol : ¬∃ c : K, w = c • u) :
    LinearIndependent K ![u, w] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hc' : c 0 • u + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
  by_cases hc1 : c 1 = 0
  · rw [hc1, zero_smul, add_zero] at hc'
    fin_cases i; exact (smul_eq_zero.1 hc').resolve_right hu0; exact hc1
  · exfalso; apply hcol; refine ⟨-(c 1)⁻¹ * c 0, ?_⟩
    have h := congrArg ((c 1)⁻¹ • ·) hc'
    rw [smul_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc1, one_smul] at h
    have h2 : w = -(((c 1)⁻¹ * c 0) • u) := eq_neg_of_add_eq_zero_right h
    rw [h2, ← neg_smul, neg_mul]

private theorem pgammaL_fix_orth_core {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (Q : QuadraticForm K V) (g : Perm V) (hgGL : g ∈ GammaL K V)
    (hfix_s : ∀ v : V, Q v = 0 → ∃ c : K, g v = c • v)
    (e0 f0 e1 e2 : V) (hQe0 : Q e0 = 0) (hQf0 : Q f0 = 0) (hQe1 : Q e1 = 0) (hQe2 : Q e2 = 0)
    (hBe01 : QuadraticMap.polarBilin Q e0 e1 = 0) (hBe02 : QuadraticMap.polarBilin Q e0 e2 = 0)
    (hBe12 : QuadraticMap.polarBilin Q e1 e2 = 0) (hB0f0 : QuadraticMap.polarBilin Q e0 f0 = 1)
    (hLI_01 : LinearIndependent K ![e0, e1]) (hLI_12 : LinearIndependent K ![e1, e2])
    (hspan_top : ∃ Svec : Set V, Submodule.span K Svec = ⊤ ∧
      ∀ v ∈ Svec, Q v = 0 ∨ (QuadraticMap.polarBilin Q e0 v = 0 ∧ QuadraticMap.polarBilin Q f0 v = 0)) :
    ∃ sc0 : Kˣ, ∀ v : V, g v = (sc0 : K) • v := by
  let B := QuadraticMap.polarBilin Q
  have ⟨σg, hadd, hsmul⟩ := hgGL
  obtain ⟨sc0, hsc0⟩ := hfix_s e0 hQe0
  have hQadd0 : ∀ (u w : V), Q u = 0 → Q w = 0 → B u w = 0 → Q (u + w) = 0 := fun u w hu hw hB => by
    rw [QuadraticMap.map_add Q, hu, hw, zero_add, zero_add]; exact hB
  have hσ_id : σg = RingEquiv.refl K :=
    gammaL_sigma_id_of_pair hgGL hadd hsmul hLI_01 ⟨sc0, hsc0⟩ (hfix_s e1 hQe1) fun a => by
      apply hfix_s
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, smul_eq_mul, hQe0, hQe1, mul_zero, zero_add, zero_add]
      change B (a • e0) e1 = 0; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hBe01, mul_zero]
  let gL : V ≃ₗ[K] V :=
    { toEquiv := g, map_add' := hadd, map_smul' := fun c x => by change g (c • x) = _; rw [hsmul, hσ_id]; rfl }
  have hall_eq : ∀ w : V, w ≠ 0 → Q w = 0 → g w = sc0 • w := fun w hw0 hQw => by
    by_cases hcol : ∃ c : K, w = c • e0
    · obtain ⟨c, rfl⟩ := hcol
      rw [show g (c • e0) = gL (c • e0) from rfl, gL.map_smul, show gL e0 = g e0 from rfl, hsc0, smul_comm]
    · have hLI_w := gammaL_col_indep (hLI_01.ne_zero 0) hcol
      by_cases hBw : B e0 w = 0
      · obtain ⟨scs, hge0, hgw⟩ := gammaL_fix_same hadd hLI_w ⟨sc0, hsc0⟩ (hfix_s w hQw)
          (hfix_s _ (hQadd0 e0 w hQe0 hQw hBw))
        have hsc_eq : scs = sc0 := smul_left_injective K (hLI_01.ne_zero 0) (hge0.symm.trans hsc0)
        rwa [hsc_eq] at hgw
      · have h_ex_u : ∃ u : V, u ≠ 0 ∧ Q u = 0 ∧ B e0 u = 0 ∧ B w u = 0 := by
          let u0 := B w e2 • e1 - B w e1 • e2
          by_cases hu0 : u0 = 0
          · have hL12 := Fintype.linearIndependent_iff.1 hLI_12 ![B w e2, -B w e1] (by
              rw [Fin.sum_univ_two]; change B w e2 • e1 + (-B w e1) • e2 = 0
              rw [neg_smul, ← sub_eq_add_neg]; exact hu0)
            refine ⟨e1, hLI_01.ne_zero 1, hQe1, hBe01, neg_eq_zero.1 (by simpa using hL12 1)⟩
          · refine ⟨u0, hu0, ?_, ?_, ?_⟩
            · dsimp only [u0]; rw [sub_eq_add_neg, ← neg_smul]
              rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
                smul_eq_mul, smul_eq_mul, hQe1, hQe2, mul_zero, mul_zero, zero_add, zero_add]
              change QuadraticMap.polarBilin Q (B w e2 • e1) ((-B w e1) • e2) = 0
              simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hBe12, mul_zero]
            · change B e0 (B w e2 • e1 - B w e1 • e2) = 0
              rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBe01, hBe02, mul_zero, mul_zero, sub_zero]
            · change B w (B w e2 • e1 - B w e1 • e2) = 0
              rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        obtain ⟨u, hu0, hQu, hBe0u, hBwu⟩ := h_ex_u
        have hLI_0u : LinearIndependent K ![e0, u] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have hc' : c 0 • e0 + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc
          by_cases hc1 : c 1 = 0
          · rw [hc1, zero_smul, add_zero] at hc'
            fin_cases i; exact (smul_eq_zero.1 hc').resolve_right (hLI_01.ne_zero 0); exact hc1
          · exfalso; have h := congrArg (B w) hc'
            rw [map_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBwu, mul_zero, add_zero, mul_eq_zero] at h
            rcases h with hc0 | hBw0
            · rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc'; exact hc1 (hc'.resolve_right hu0)
            · exact hBw (by change QuadraticMap.polar Q e0 w = 0; rw [QuadraticMap.polar_comm]; exact hBw0)
        have hLI_wu : LinearIndependent K ![w, u] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have hc' : c 0 • w + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc
          by_cases hc1 : c 1 = 0
          · rw [hc1, zero_smul, add_zero] at hc'
            fin_cases i; exact (smul_eq_zero.1 hc').resolve_right hw0; exact hc1
          · exfalso; have h := congrArg (B e0) hc'
            rw [map_zero, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hBe0u, mul_zero, add_zero, mul_eq_zero] at h
            rcases h with hc0 | hBe0w
            · rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc'; exact hc1 (hc'.resolve_right hu0)
            · exact hBw hBe0w
        obtain ⟨sc0u, hge0', hgu'⟩ := gammaL_fix_same hadd hLI_0u ⟨sc0, hsc0⟩ (hfix_s u hQu)
          (hfix_s _ (hQadd0 e0 u hQe0 hQu hBe0u))
        have hscu_eq : g u = sc0 • u := by
          rw [smul_left_injective K (hLI_01.ne_zero 0) (hge0'.symm.trans hsc0)] at hgu'; exact hgu'
        obtain ⟨scwu, hgw', hgu''⟩ := gammaL_fix_same hadd hLI_wu (hfix_s w hQw) ⟨sc0, hscu_eq⟩
          (hfix_s _ (hQadd0 w u hQw hQu hBwu))
        have hscwu_eq : scwu = sc0 := smul_left_injective K hu0 (hgu''.symm.trans hscu_eq)
        rwa [hscwu_eq] at hgw'
  obtain ⟨Svec, hSspan, hSprop⟩ := hspan_top
  have hspan_sing : Submodule.span K {v : V | Q v = 0} = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_mem : v ∈ Submodule.span K Svec := hSspan ▸ trivial
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span K {v : V | Q v = 0})
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun c _ _ hx => Submodule.smul_mem _ c hx) hv_mem
    intro vi hvi
    rcases hSprop vi hvi with hQvi | ⟨hB0v, hB1v⟩
    · exact Submodule.subset_span hQvi
    · let uSing := vi + e0 - Q vi • f0
      have hQu : Q uSing = 0 := by
        dsimp only [uSing]; rw [sub_eq_add_neg, add_assoc, ← neg_smul]
        have hQ_ef : Q (e0 + (-Q vi) • f0) = -Q vi := by
          rw [QuadraticMap.map_add Q, hQe0, QuadraticMap.map_smul, smul_eq_mul, hQf0, mul_zero, zero_add, zero_add]
          change B e0 ((-Q vi) • f0) = -Q vi
          rw [map_smul, smul_eq_mul, hB0f0, mul_one]
        have hB_vi_ef : B vi (e0 + (-Q vi) • f0) = 0 := by
          rw [map_add, map_smul, smul_eq_mul]
          change QuadraticMap.polar Q vi e0 + (-Q vi) * QuadraticMap.polar Q vi f0 = 0
          rw [QuadraticMap.polar_comm Q vi e0, QuadraticMap.polar_comm Q vi f0]
          change B e0 vi + (-Q vi) * B f0 vi = 0
          rw [hB0v, hB1v, mul_zero, add_zero]
        rw [QuadraticMap.map_add Q, hQ_ef]; change Q vi + (-Q vi) + B vi (e0 + (-Q vi) • f0) = 0
        rw [hB_vi_ef]; ring
      have heq_vi : vi = uSing - e0 + Q vi • f0 := by dsimp [uSing]; module
      rw [heq_vi]
      exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span hQu) (Submodule.subset_span hQe0))
        (Submodule.smul_mem _ _ (Submodule.subset_span hQf0))
  have hg_all : ∀ v : V, g v = sc0 • v := fun v => by
    have hv_mem : v ∈ Submodule.span K {v : V | Q v = 0} := hspan_sing ▸ trivial
    refine Submodule.span_induction (p := fun x _ => g x = sc0 • x)
      (fun x hx => by by_cases hx0 : x = 0; subst hx0; simp [GammaL_map_zero K V hgGL]; exact hall_eq x hx0 hx)
      (GammaL_map_zero K V hgGL |>.trans (smul_zero sc0).symm)
      (fun x y _ _ hx hy => by rw [hadd, hx, hy, smul_add])
      (fun c x _ hx => by rw [show g (c • x) = gL (c • x) from rfl, gL.map_smul]; change c • g x = _; rw [hx, smul_comm])
      hv_mem
  exact ⟨Units.mk0 sc0 (fun h0 => (hLI_01.ne_zero 0) (g.injective (by
    change g e0 = g 0; rw [hsc0, h0, zero_smul, GammaL_map_zero K V hgGL]))), hg_all⟩

private theorem pgammaL_fix_su_core {K : Type*} [Field K] {d : ℕ}
    (σ : K ≃+* K) (B : (Fin d → K) → (Fin d → K) → K) (hHerm : IsHermitianForm σ B)
    (g : Perm (Fin d → K)) (hgGL : g ∈ GammaL K (Fin d → K))
    (hfix_s : ∀ v : Fin d → K, B v v = 0 → ∃ c : K, g v = c • v)
    (eVec : Fin d → (Fin d → K)) (hLI_E : LinearIndependent K eVec)
    (hgram_E : ∀ i j : Fin d, B (eVec i) (eVec j) = if i = j then 1 else 0)
    (ω ω₂ : K) (hω2_ne : ω₂ ≠ ω) (hω : σ ω * ω = -1) (hω2 : σ ω₂ * ω₂ = -1)
    (hd6 : 6 ≤ d) :
    ∃ sc0 : Kˣ, ∀ v : Fin d → K, g v = (sc0 : K) • v := by
  let V := Fin d → K
  have hB_sing : ∀ i j : Fin d, i ≠ j → B (eVec i + ω • eVec j) (eVec i + ω • eVec j) = 0 := fun i j hij => by
    rw [herm_add_left hHerm, hHerm.1, hHerm.1, herm_smul_left hHerm, herm_smul_left hHerm,
      hHerm.2.1, hHerm.2.1, hgram_E i i, hgram_E i j, hgram_E j i, hgram_E j j]
    simp only [↓reduceIte, hij, hij.symm, mul_zero, add_zero, zero_add, mul_one]; rw [hω]; ring
  have hB_orth : ∀ i j k l : Fin d, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      B (eVec i + ω • eVec j) (eVec k + ω • eVec l) = 0 := fun i j k l hik hil hjk hjl => by
    rw [herm_add_left hHerm, hHerm.1, hHerm.1, herm_smul_left hHerm, herm_smul_left hHerm,
      hHerm.2.1, hHerm.2.1, hgram_E i k, hgram_E i l, hgram_E j k, hgram_E j l]
    simp [hik, hil, hjk, hjl]
  let s0 := eVec ⟨0, by omega⟩ + ω • eVec ⟨1, by omega⟩
  let s1 := eVec ⟨2, by omega⟩ + ω • eVec ⟨3, by omega⟩
  let s2 := eVec ⟨4, by omega⟩ + ω • eVec ⟨5, by omega⟩
  have hBs0 : B s0 s0 = 0 := hB_sing ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1))
  have hBs1 : B s1 s1 = 0 := hB_sing ⟨2, by omega⟩ ⟨3, by omega⟩ (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 3))
  have hBs2 : B s2 s2 = 0 := hB_sing ⟨4, by omega⟩ ⟨5, by omega⟩ (Fin.ne_of_val_ne (by decide : (4 : ℕ) ≠ 5))
  have hBs01 : B s0 s1 = 0 := hB_orth ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)) (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 3))
    (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2)) (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 3))
  have hBs02 : B s0 s2 = 0 := hB_orth ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 4)) (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 5))
    (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 4)) (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 5))
  have hBs12 : B s1 s2 = 0 := hB_orth ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨5, by omega⟩
    (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 4)) (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 5))
    (Fin.ne_of_val_ne (by decide : (3 : ℕ) ≠ 4)) (Fin.ne_of_val_ne (by decide : (3 : ℕ) ≠ 5))
  have hLI_s012 : LinearIndependent K ![s0, s1, s2] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hc' : (c 0 • eVec ⟨0, by omega⟩ + (c 0 * ω) • eVec ⟨1, by omega⟩) +
        (c 1 • eVec ⟨2, by omega⟩ + (c 1 * ω) • eVec ⟨3, by omega⟩) +
        (c 2 • eVec ⟨4, by omega⟩ + (c 2 * ω) • eVec ⟨5, by omega⟩) = 0 := by
      rw [← hc, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, s0, s1, s2, smul_add, smul_smul]
    let cE : Fin d → K := fun j =>
      if j.1 = 0 then c 0 else if j.1 = 1 then c 0 * ω else
      if j.1 = 2 then c 1 else if j.1 = 3 then c 1 * ω else
      if j.1 = 4 then c 2 else if j.1 = 5 then c 2 * ω else 0
    have hcE : (∑ j : Fin d, cE j • eVec j) = 0 := by
      rw [← hc']
      have hsum_split : (∑ j : Fin d, cE j • eVec j) =
          cE ⟨0, by omega⟩ • eVec ⟨0, by omega⟩ + cE ⟨1, by omega⟩ • eVec ⟨1, by omega⟩ +
          cE ⟨2, by omega⟩ • eVec ⟨2, by omega⟩ + cE ⟨3, by omega⟩ • eVec ⟨3, by omega⟩ +
          cE ⟨4, by omega⟩ • eVec ⟨4, by omega⟩ + cE ⟨5, by omega⟩ • eVec ⟨5, by omega⟩ := by
        rw [← Finset.sum_subset (Finset.subset_univ {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
          ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩})]
        · simp [Finset.sum_insert, Fin.ext_iff, add_assoc]
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hj
          simp [cE, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2]
      rw [hsum_split]; simp [cE]; module
    have hL := Fintype.linearIndependent_iff.1 hLI_E cE hcE
    fin_cases i
    · simpa [cE] using hL ⟨0, by omega⟩
    · simpa [cE] using hL ⟨2, by omega⟩
    · simpa [cE] using hL ⟨4, by omega⟩
  have hLI_s01 : LinearIndependent K ![s0, s1] := by
    have hsub := hLI_s012.comp (fun i : Fin 2 => if i = 0 then 0 else 1) (by decide)
    convert hsub using 1; ext i k; fin_cases i <;> rfl
  have hLI_s12 : LinearIndependent K ![s1, s2] := by
    have hsub := hLI_s012.comp (fun i : Fin 2 => if i = 0 then 1 else 2) (by decide)
    convert hsub using 1; ext i k; fin_cases i <;> rfl
  have ⟨σg, hadd, hsmul⟩ := hgGL
  obtain ⟨sc0, hsc0⟩ := hfix_s s0 hBs0
  have hBadd0 : ∀ (u w : V), B u u = 0 → B w w = 0 → B u w = 0 → B (u + w) (u + w) = 0 := fun u w hu hw hB => by
    rw [herm_add_left hHerm u w (u + w), hHerm.1 u u w, hHerm.1 w u w, hu, hB, hw, hHerm.2.2.1 w u, hB, map_zero]; ring
  have hσ_id : σg = RingEquiv.refl K :=
    gammaL_sigma_id_of_pair hgGL hadd hsmul hLI_s01 ⟨sc0, hsc0⟩ (hfix_s s1 hBs1) fun a => by
      apply hfix_s
      rw [herm_add_left hHerm (a • s0) s1, hHerm.1 (a • s0) (a • s0) s1, hHerm.1 s1 (a • s0) s1,
        herm_smul_left hHerm, herm_smul_left hHerm,
        hHerm.2.1, hHerm.2.1, hBs0, hBs01, hBs1, hHerm.2.2.1 s1 s0, hBs01, map_zero]; ring
  let gL : V ≃ₗ[K] V :=
    { toEquiv := g, map_add' := hadd, map_smul' := fun c x => by change g (c • x) = _; rw [hsmul, hσ_id]; rfl }
  have hall_eq : ∀ w : V, w ≠ 0 → B w w = 0 → g w = sc0 • w := fun w hw0 hBw => by
    by_cases hcol : ∃ c : K, w = c • s0
    · obtain ⟨c, rfl⟩ := hcol
      rw [show g (c • s0) = gL (c • s0) from rfl, gL.map_smul, show gL s0 = g s0 from rfl, hsc0, smul_comm]
    · have hLI_w := gammaL_col_indep (hLI_s01.ne_zero 0) hcol
      by_cases hB0w : B s0 w = 0
      · obtain ⟨scs, hge0, hgw⟩ := gammaL_fix_same hadd hLI_w ⟨sc0, hsc0⟩ (hfix_s w hBw)
          (hfix_s _ (hBadd0 s0 w hBs0 hBw hB0w))
        rw [smul_left_injective K (hLI_s01.ne_zero 0) (hge0.symm.trans hsc0)] at hgw; exact hgw
      · have h_ex_u : ∃ u : V, u ≠ 0 ∧ B u u = 0 ∧ B s0 u = 0 ∧ B u w = 0 := by
          let u0 := B w s2 • s1 - B w s1 • s2
          by_cases hu0 : u0 = 0
          · have hL12 := Fintype.linearIndependent_iff.1 hLI_s12 ![B w s2, -B w s1] (by
              rw [Fin.sum_univ_two]; change B w s2 • s1 + (-B w s1) • s2 = 0
              rw [neg_smul, ← sub_eq_add_neg]; exact hu0)
            have hBw1 : B w s1 = 0 := neg_eq_zero.1 (by simpa using hL12 1)
            refine ⟨s1, hLI_s01.ne_zero 1, hBs1, hBs01, by rw [hHerm.2.2.1, hBw1, map_zero]⟩
          · refine ⟨u0, hu0, ?_, ?_, ?_⟩
            · dsimp only [u0]; rw [sub_eq_add_neg, ← neg_smul]
              rw [herm_add_left hHerm (B w s2 • s1) ((-B w s1) • s2),
                hHerm.1 (B w s2 • s1) (B w s2 • s1) ((-B w s1) • s2),
                hHerm.1 ((-B w s1) • s2) (B w s2 • s1) ((-B w s1) • s2)]
              simp only [herm_smul_left hHerm, hHerm.2.1, hBs1, hBs2, hBs12, hHerm.2.2.1 s2 s1, map_zero]
              ring
            · dsimp only [u0]; rw [sub_eq_add_neg, ← neg_smul, hHerm.1, hHerm.2.1, hHerm.2.1, hBs01, hBs02, mul_zero, mul_zero, add_zero]
            · dsimp only [u0]; rw [sub_eq_add_neg, ← neg_smul, herm_add_left hHerm, herm_smul_left hHerm, herm_smul_left hHerm,
                map_neg, ← hHerm.2.2.1 s2 w, ← hHerm.2.2.1 s1 w]; ring
        obtain ⟨u, hu0, hBu, hBs0u, hBuw⟩ := h_ex_u
        have hB0l : B 0 w = 0 := by
          have h := herm_smul_left hHerm (0 : K) s0 w; simpa using h
        have hLI_0u : LinearIndependent K ![s0, u] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have hc' : c 0 • s0 + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc
          by_cases hc1 : c 1 = 0
          · rw [hc1, zero_smul, add_zero] at hc'
            fin_cases i; exact (smul_eq_zero.1 hc').resolve_right (hLI_s01.ne_zero 0); exact hc1
          · exfalso; have h := congrArg (fun x => B x w) hc'
            rw [hB0l, herm_add_left hHerm, herm_smul_left hHerm, herm_smul_left hHerm,
              hBuw, mul_zero, add_zero, mul_eq_zero] at h
            rcases h with hσc0 | hB0
            · have hc0 : c 0 = 0 := σ.injective (hσc0.trans (map_zero σ).symm)
              rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc'; exact hc1 (hc'.resolve_right hu0)
            · exact hB0w hB0
        have hLI_wu : LinearIndependent K ![w, u] := by
          rw [Fintype.linearIndependent_iff]; intro c hc i
          have hc' : c 0 • w + c 1 • u = 0 := by simpa [Fin.sum_univ_two] using hc
          by_cases hc1 : c 1 = 0
          · rw [hc1, zero_smul, add_zero] at hc'
            fin_cases i; exact (smul_eq_zero.1 hc').resolve_right hw0; exact hc1
          · exfalso; have h := congrArg (B s0) hc'
            have hBs0z : B s0 0 = 0 := by have h0 := hHerm.2.1 (0 : K) s0 s0; simpa using h0
            rw [hBs0z, hHerm.1, hHerm.2.1, hHerm.2.1, hBs0u, mul_zero, add_zero, mul_eq_zero] at h
            rcases h with hc0 | hB0
            · rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc'; exact hc1 (hc'.resolve_right hu0)
            · exact hB0w hB0
        obtain ⟨sc0u, hge0', hgu'⟩ := gammaL_fix_same hadd hLI_0u ⟨sc0, hsc0⟩ (hfix_s u hBu)
          (hfix_s _ (hBadd0 s0 u hBs0 hBu hBs0u))
        have hscu_eq : g u = sc0 • u := by
          rw [smul_left_injective K (hLI_s01.ne_zero 0) (hge0'.symm.trans hsc0)] at hgu'; exact hgu'
        obtain ⟨scwu, hgw', hgu''⟩ := gammaL_fix_same hadd hLI_wu (hfix_s w hBw) ⟨sc0, hscu_eq⟩
          (hfix_s _ (hBadd0 w u hBw hBu (by rw [hHerm.2.2.1, hBuw, map_zero])))
        rw [smul_left_injective K hu0 (hgu''.symm.trans hscu_eq)] at hgw'; exact hgw'
  have hspan_sing : Submodule.span K {v : V | B v v = 0} = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hall_span : Submodule.span K (Set.range eVec) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hLI_E, Fintype.card_fin, Module.finrank_fin_fun]
    have hv_mem : v ∈ Submodule.span K (Set.range eVec) := hall_span ▸ trivial
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span K {v : V | B v v = 0})
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun c _ _ hx => Submodule.smul_mem _ c hx) hv_mem
    rintro _ ⟨i, rfl⟩
    let j : Fin d := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h
      by_cases hi0 : i.1 = 0
      · simp [j, hi0] at hv
      · simp [j, hi0] at hv
    have hj_sing : ∀ η : K, σ η * η = -1 → B (eVec j + η • eVec i) (eVec j + η • eVec i) = 0 := fun η hη => by
      rw [herm_add_left hHerm, hHerm.1, hHerm.1, herm_smul_left hHerm, herm_smul_left hHerm,
        hHerm.2.1, hHerm.2.1, hgram_E j j, hgram_E j i, hgram_E i j, hgram_E i i]
      simp only [↓reduceIte, hij, hij.symm, mul_zero, add_zero, zero_add, mul_one]; rw [hη]; ring
    have hv1 : eVec j + ω • eVec i ∈ Submodule.span K {v : V | B v v = 0} :=
      Submodule.subset_span (hj_sing ω hω)
    have hv2 : eVec j + ω₂ • eVec i ∈ Submodule.span K {v : V | B v v = 0} :=
      Submodule.subset_span (hj_sing ω₂ hω2)
    have hdiff : (ω₂ - ω)⁻¹ • ((eVec j + ω₂ • eVec i) - (eVec j + ω • eVec i)) = eVec i := by
      have hne : ω₂ - ω ≠ 0 := sub_ne_zero.2 hω2_ne
      calc (ω₂ - ω)⁻¹ • ((eVec j + ω₂ • eVec i) - (eVec j + ω • eVec i))
          = (ω₂ - ω)⁻¹ • ((ω₂ - ω) • eVec i) := by congr 1; module
        _ = ((ω₂ - ω)⁻¹ * (ω₂ - ω)) • eVec i := smul_smul _ _ _
        _ = eVec i := by rw [inv_mul_cancel₀ hne, one_smul]
    rw [← hdiff]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hv2 hv1)
  have hg_all : ∀ v : V, g v = sc0 • v := fun v => by
    have hv_mem : v ∈ Submodule.span K {v : V | B v v = 0} := hspan_sing ▸ trivial
    refine Submodule.span_induction (p := fun x _ => g x = sc0 • x)
      (fun x hx => by
        by_cases hx0 : x = 0
        · subst hx0; rw [GammaL_map_zero K V hgGL, smul_zero]
        · exact hall_eq x hx0 hx)
      (GammaL_map_zero K V hgGL |>.trans (smul_zero sc0).symm)
      (fun x y _ _ hx hy => by rw [hadd, hx, hy, smul_add])
      (fun c x _ hx => by rw [show g (c • x) = gL (c • x) from rfl, gL.map_smul]; change c • g x = _; rw [hx, smul_comm])
      hv_mem
  exact ⟨Units.mk0 sc0 (fun h0 => (hLI_s01.ne_zero 0) (g.injective (by
    change g s0 = g 0; rw [hsc0, h0, zero_smul, GammaL_map_zero K V hgGL]))), hg_all⟩

private theorem pgammaL_fix_orth {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .orth)
    (τ : let _ : Fact D.p.Prime := G.hp
      Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)))
    (g : let _ : Fact D.p.Prime := G.hp
      Perm (Fin D.d → GaloisField D.p D.e))
    (hgGL : let _ : Fact D.p.Prime := G.hp
      g ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hgmk : let _ : Fact D.p.Prime := G.hp
      ∀ (v : Fin D.d → GaloisField D.p D.e) (hv : v ≠ 0), ∃ hv' : g v ≠ 0,
        τ (Projectivization.mk _ v hv) = Projectivization.mk _ (g v) hv')
    (hfix : ∀ s : Fin M, τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
      G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) :
    τ = 1 := by
  haveI : Fact D.p.Prime := G.hp
  haveI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  obtain ⟨⟨hyp, aniso⟩, hbw⟩ := buildOrthWitt?_complete G hk
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨_, _, _, hSing_iff, _, _⟩
  have hv := verifyOrthWittB_sound G.hOps G.eF D.formMat hyp aniso (by
    unfold buildOrthWitt? at hbw; dsimp only at hbw
    cases hnorm : normOrthAniso? D.ops D.p D.formMat _ with
    | none => rw [hnorm] at hbw; cases hbw
    | some a =>
      rw [hnorm] at hbw; dsimp only at hbw
      split_ifs at hbw with hvt
      · cases Option.some.inj hbw; exact hvt)
  rcases hv with ⟨_, _, hall_len, hLI_all, hpair, hgram, hhyp_an, _⟩
  rw [List.length_append] at hall_len
  let Q := quadFormOfMat ρ D.formMat
  let B := QuadraticMap.polarBilin Q
  have hfix_s : ∀ v : V, Q v = 0 → ∃ c : K, g v = c • v := fun v hQv => by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨1, by rw [GammaL_map_zero K V hgGL, smul_zero]⟩
    · obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
        ((Projectivization.mk_rep (G.ιPG P)).trans hP)
      have hQP : Q (G.ιPG P).rep = 0 := by
        have h1 : Q (G.ιPG P).rep = (c : K) ^ 2 * Q v := by
          rw [← hc, show (c • v : V) = (c : K) • v from rfl, QuadraticMap.map_smul, smul_eq_mul, sq]
        rw [h1, hQv, mul_zero]
      let s : Fin M := ⟨P.1, (hSing_iff P).1 hQP⟩
      have hs : G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := by rw [← hP]
      obtain ⟨hv', heq⟩ := hgmk v hv0
      rw [← hs, hfix s, hs] at heq
      obtain ⟨c', hc'⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv' hv0).1 heq.symm
      exact ⟨c', hc'.symm⟩
  have hd9 := G.hd9
  have hhyp6 : 6 ≤ hyp.length := by omega
  let hVec : Fin hyp.length → V := fun i k => ρ ((hyp.getD i.1 (fun _ => D.ops.zero)) k)
  have hVec_eq_all : ∀ j : Fin hyp.length, hVec j =
      fun k => ρ (((hyp ++ aniso).getD j.1 (fun _ => D.ops.zero)) k) := fun j => by
    ext k
    have hj_all : j.1 < (hyp ++ aniso).length := by rw [List.length_append]; omega
    simp only [hVec, List.getD_eq_getElem _ _ j.2, List.getD_eq_getElem _ _ hj_all,
      List.getElem_append_left j.2]
  let e0 := hVec ⟨0, by omega⟩; let f0 := hVec ⟨1, by omega⟩
  let e1 := hVec ⟨2, by omega⟩; let e2 := hVec ⟨4, by omega⟩
  have hLI_01 : LinearIndependent K ![e0, e1] := by
    have heq : ![e0, e1] = (fun i : Fin D.d => fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) ∘
        (fun i : Fin 2 => ⟨if i = 0 then 0 else 2, by split_ifs <;> omega⟩) := by
      ext i k; fin_cases i
      · exact congrFun (hVec_eq_all ⟨0, by omega⟩) k
      · exact congrFun (hVec_eq_all ⟨2, by omega⟩) k
    rw [heq]
    exact hLI_all.comp _ (fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; have hv := congrArg Fin.val h; dsimp at hv; norm_num at hv))
  have hLI_12 : LinearIndependent K ![e1, e2] := by
    have heq : ![e1, e2] = (fun i : Fin D.d => fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) ∘
        (fun i : Fin 2 => ⟨if i = 0 then 2 else 4, by split_ifs <;> omega⟩) := by
      ext i k; fin_cases i
      · exact congrFun (hVec_eq_all ⟨2, by omega⟩) k
      · exact congrFun (hVec_eq_all ⟨4, by omega⟩) k
    rw [heq]
    exact hLI_all.comp _ (fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; have hv := congrArg Fin.val h; dsimp at hv; norm_num at hv))
  have hspan_top : ∃ Svec : Set V, Submodule.span K Svec = ⊤ ∧
      ∀ v ∈ Svec, Q v = 0 ∨ (B e0 v = 0 ∧ B f0 v = 0) := by
    refine ⟨Set.range fun i : Fin D.d =>
        fun k : Fin D.d => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k), ?_, ?_⟩
    · apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hLI_all, Fintype.card_fin, Module.finrank_fin_fun]
    · rintro _ ⟨i, rfl⟩
      dsimp only
      by_cases hi : i.1 < hyp.length
      · left
        have heq_vec : (fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) = hVec ⟨i.1, hi⟩ := by
          ext k
          have hi_all : i.1 < (hyp ++ aniso).length := by rw [List.length_append]; omega
          simp only [hVec, List.getD_eq_getElem _ _ hi_all, List.getD_eq_getElem _ _ hi,
            List.getElem_append_left hi]
        rw [heq_vec]
        rcases Nat.even_or_odd' i.1 with ⟨k, hk' | hk'⟩
        · have hk1 : 2 * k + 1 < hyp.length := by omega
          have hi0 : (⟨i.1, hi⟩ : Fin hyp.length) = ⟨2 * k, by omega⟩ := Fin.ext hk'
          rw [hi0]; exact (hpair k hk1).1
        · have hk1 : 2 * k + 1 < hyp.length := by omega
          have hi1 : (⟨i.1, hi⟩ : Fin hyp.length) = ⟨2 * k + 1, hk1⟩ := Fin.ext hk'
          rw [hi1]; exact (hpair k hk1).2.1
      · right
        have hget : (fun k => ρ (((hyp ++ aniso).getD i.1 (fun _ => D.ops.zero)) k)) =
            fun k => ρ ((aniso.getD (i.1 - hyp.length) (fun _ => D.ops.zero)) k) := by
          ext k
          have hi_all : i.1 < (hyp ++ aniso).length := by rw [List.length_append]; omega
          have hi_an : i.1 - hyp.length < aniso.length := by omega
          simp only [List.getD_eq_getElem _ _ hi_all, List.getD_eq_getElem _ _ hi_an,
            List.getElem_append_right (Nat.not_lt.1 hi)]
        rw [hget]
        exact ⟨hhyp_an ⟨0, by omega⟩ ⟨i.1 - hyp.length, by omega⟩,
          hhyp_an ⟨1, by omega⟩ ⟨i.1 - hyp.length, by omega⟩⟩
  haveI : Nontrivial V := ⟨⟨e0, 0, hLI_01.ne_zero 0⟩⟩
  obtain ⟨sc0, hsc0⟩ := pgammaL_fix_orth_core Q g hgGL hfix_s e0 f0 e1 e2
    (hpair 0 (by omega)).1 (hpair 0 (by omega)).2.1 (hpair 1 (by omega)).1 (hpair 2 (by omega)).1
    (by rw [hgram ⟨0, by omega⟩ ⟨2, by omega⟩]; simp)
    (by rw [hgram ⟨0, by omega⟩ ⟨4, by omega⟩]; simp)
    (by rw [hgram ⟨2, by omega⟩ ⟨4, by omega⟩]; simp)
    (hpair 0 (by omega)).2.2 hLI_01 hLI_12 hspan_top
  ext P; obtain ⟨hv', heq⟩ := hgmk P.rep P.rep_ne_zero
  have hτP : τ P = Projectivization.mk K (g P.rep) hv' := by conv_lhs => rw [← Projectivization.mk_rep P, heq]
  rw [hτP]; conv_rhs => rw [Perm.one_apply, ← Projectivization.mk_rep P]
  exact (Projectivization.mk_eq_mk_iff K _ _ hv' P.rep_ne_zero).2 ⟨sc0, (hsc0 P.rep).symm⟩

private theorem pgammaL_fix_su {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .su)
    (τ : let _ : Fact D.p.Prime := G.hp
      Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)))
    (g : let _ : Fact D.p.Prime := G.hp
      Perm (Fin D.d → GaloisField D.p D.e))
    (hgGL : let _ : Fact D.p.Prime := G.hp
      g ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hgmk : let _ : Fact D.p.Prime := G.hp
      ∀ (v : Fin D.d → GaloisField D.p D.e) (hv : v ≠ 0), ∃ hv' : g v ≠ 0,
        τ (Projectivization.mk _ v hv) = Projectivization.mk _ (g v) hv')
    (hfix : ∀ s : Fin M, τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
      G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) :
    τ = 1 := by
  haveI : Fact D.p.Prime := G.hp
  haveI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  obtain ⟨E, hbu⟩ := buildUnitaryBasis?_complete G hk
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨f0, hf2, hf0, _, _, σ, hσ2, hσne, hσ_eq, hHerm, hSing_iff, _, _⟩
  have hv := verifyUnitaryBasisB_sound G.hOps D.frob G.eF σ hσ_eq D.formMat E (by
    unfold buildUnitaryBasis? at hbu; dsimp only at hbu
    split_ifs at hbu with hvt
    · cases Option.some.inj hbu; exact hvt)
  rcases hv with ⟨_, hLI_E, hgram_E⟩
  let B := hermFormOfMat σ ρ D.formMat
  have hfix_s : ∀ v : V, B v v = 0 → ∃ c : K, g v = c • v := fun v hBv => by
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨1, by rw [GammaL_map_zero K V hgGL, smul_zero]⟩
    · obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (G.ιPG P).rep_ne_zero hv0).1
        ((Projectivization.mk_rep (G.ιPG P)).trans hP)
      have hBP : B (G.ιPG P).rep (G.ιPG P).rep = 0 := by
        have h1 : B (G.ιPG P).rep (G.ιPG P).rep = σ c * ((c : K) * B v v) := by
          rw [← hc, show (c • v : V) = (c : K) • v from rfl]
          dsimp only [B]; rw [herm_smul_left hHerm, hHerm.2.1]
        rw [h1, hBv, mul_zero, mul_zero]
      let s : Fin M := ⟨P.1, (hSing_iff P).1 hBP⟩
      have hs : G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ = Projectivization.mk K v hv0 := by rw [← hP]
      obtain ⟨hv', heq⟩ := hgmk v hv0
      rw [← hs, hfix s, hs] at heq
      obtain ⟨c', hc'⟩ := (Projectivization.mk_eq_mk_iff K _ _ hv' hv0).1 heq.symm
      exact ⟨c', hc'.symm⟩
  have hd9 := G.hd9
  have hσ_sub : ∀ x : K, σ (σ x) = x := fun x => by
    have h := σ.symm_apply_apply x; rwa [hσ2] at h
  haveI : NeZero D.e := ⟨by omega⟩
  letI : Fintype K := Fintype.ofFinite K
  obtain ⟨ω, hω⟩ := su_exists_norm_neg_one σ hσ2 hσne
  have h_ex_ω2 : ∃ ω₂ : K, ω₂ ≠ ω ∧ σ ω₂ * ω₂ = -1 := by
    by_cases hp2 : D.p = 2
    · haveI : CharP K 2 := by rw [← hp2]; infer_instance
      obtain ⟨z, hz⟩ : ∃ z : K, σ z ≠ z := by
        by_contra h; push Not at h; exact hσne (RingEquiv.ext h)
      have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0, map_zero])
      let ζ := z⁻¹ * σ z
      have hζ1 : ζ ≠ 1 := fun h1 => hz (by
        have := congrArg (z * ·) h1
        dsimp [ζ] at this; rw [← mul_assoc, mul_inv_cancel₀ hz0, one_mul, mul_one] at this; exact this)
      have hσζ : σ ζ * ζ = 1 := by
        dsimp [ζ]; rw [map_mul, map_inv₀, hσ_sub]; field_simp [hz0, (map_ne_zero σ).2 hz0]
      refine ⟨ω * ζ, fun h => hζ1 ?_, ?_⟩
      · have hω0 : ω ≠ 0 := fun h0 => by
          rw [h0, mul_zero, CharTwo.neg_eq] at hω; exact one_ne_zero hω.symm
        exact mul_left_cancel₀ hω0 (h.trans (mul_one ω).symm)
      · rw [map_mul, CharTwo.neg_eq]
        calc σ ω * σ ζ * (ω * ζ) = (σ ω * ω) * (σ ζ * ζ) := by ring
          _ = (-1) * 1 := by rw [hω, hσζ]
          _ = 1 := by rw [CharTwo.neg_eq, one_mul]
    · have htwo_ne : (2 : K) ≠ 0 := fun h2 => by
        have hdvd : D.p ∣ 2 := (CharP.cast_eq_zero_iff K D.p 2).1 (by simpa using h2)
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with hp1 | hp2'
        · exact G.hp.out.ne_one hp1
        · exact hp2 hp2'
      have hω0 : ω ≠ 0 := fun h0 => by rw [h0, mul_zero] at hω; exact one_ne_zero (neg_eq_zero.1 hω.symm)
      refine ⟨-ω, fun h => hω0 (by
        have h2 : (2 : K) * ω = 0 := by linear_combination -h
        exact (mul_eq_zero.1 h2).resolve_left htwo_ne), ?_⟩
      rw [map_neg, neg_mul_neg]; exact hω
  obtain ⟨ω₂, hω2_ne, hω2⟩ := h_ex_ω2
  let eVec : Fin D.d → V := fun i k => ρ ((E.getD i.1 (fun _ => D.ops.zero)) k)
  obtain ⟨sc0, hsc0⟩ := pgammaL_fix_su_core σ B hHerm g hgGL hfix_s eVec hLI_E hgram_E ω ω₂ hω2_ne hω hω2 (by omega)
  ext P; obtain ⟨hv', heq⟩ := hgmk P.rep P.rep_ne_zero
  have hτP : τ P = Projectivization.mk K (g P.rep) hv' := by conv_lhs => rw [← Projectivization.mk_rep P, heq]
  rw [hτP]; conv_rhs => rw [Perm.one_apply, ← Projectivization.mk_rep P]
  exact (Projectivization.mk_eq_mk_iff K _ _ hv' P.rep_ne_zero).2 ⟨sc0, (hsc0 P.rep).symm⟩

/-- Every `τ ∈ PGammaL K V` is uniquely determined by its restriction to `S`. -/
theorem pgammaL_eq_of_eq_on_S {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D)
    {τ₁ τ₂ : let _ : Fact D.p.Prime := G.hp
      Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))}
    (h₁ : let _ : Fact D.p.Prime := G.hp
      τ₁ ∈ PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (h₂ : let _ : Fact D.p.Prime := G.hp
      τ₂ ∈ PGammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (heqS : ∀ s : Fin M,
      τ₁ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        τ₂ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)) :
    τ₁ = τ₂ := by
  haveI : Fact D.p.Prime := G.hp
  let K := GaloisField D.p D.e; let V := Fin D.d → K
  suffices h1 : ∀ τ ∈ PGammaL K V,
      (∀ s : Fin M, τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) → τ = 1 by
    have hτ := h1 (τ₁⁻¹ * τ₂) ((PGammaL K V).mul_mem ((PGammaL K V).inv_mem h₁) h₂) (fun s => by
      simp only [Perm.mul_apply, ← heqS s]
      exact τ₁.symm_apply_apply _)
    exact (inv_mul_eq_one.1 hτ)
  intro τ hτ hfix
  rcases hτ with ⟨g, hgGL, hgmk⟩
  cases hk : D.kind with
  | sp =>
    have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
    obtain ⟨hNM, _⟩ := hspec
    ext P
    obtain ⟨s0, hs0⟩ := G.ιPG.surjective P
    let s : Fin M := ⟨s0.1, by omega⟩
    have hP : P = G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ := by rw [← hs0]
    rw [hP, hfix s, Perm.one_apply]
  | orth => exact pgammaL_fix_orth G hk τ g hgGL hgmk hfix
  | su => exact pgammaL_fix_su G hk τ g hgGL hgmk hfix

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

/-! ## 3. `D.q + 1 ≤ M` and Soundness/Completeness of `g4SocleGensM?` -/

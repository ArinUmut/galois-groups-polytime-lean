import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.FrobSep

/-!
# `.sp` (`PSp_{2m₀}(q)`) Outer Invariant Separator (`PhaseD_AS.G4Outer.SepSp`)

Computable `PΓSp / PSp` outer coset separator `g4SepSpP` on singular points `Fin M`:
- Frobenius twist (`PΓSp / PGSp`): handled by `g4FrobCross4SepP`.
- Even `q` (`D.p = 2`): `PGSp = PSp` (`PGSp_eq_PSp_of_even`), so `[P_frob]` suffices.
- Odd `q` (`D.p ≠ 2`): `PGSp / PSp = C₂`, handled by `paPSpOddTrilinInvP` on non-degenerate
  alternating-trilinear triples split by quadratic residue character (`tPlus` vs `tMinus`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Symplectic Trilinear Tuple Builder and Separator -/

section ComputableDefs

/-- Computable square test in `(Fin q, ops)`. -/
def ffIsSquareB {q : ℕ} (ops : FFOps q) (c : Fin q) : Bool :=
  (List.finRange q).any fun r => ops.mul r r == c

/-- Symplectic trilinear product `B(v₀, v₁) * B(v₁, v₂) * B(v₂, v₀)` for `s₀, s₁, s₂ : Fin M`. -/
def spTrilinProd {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (s₀ s₁ s₂ : Fin M) : Fin D.q :=
  let v₀ := D.coordPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 hM⟩
  let v₁ := D.coordPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 hM⟩
  let v₂ := D.coordPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 hM⟩
  let b₀₁ := evalAltMat D.ops D.formMat v₀ v₁
  let b₁₂ := evalAltMat D.ops D.formMat v₁ v₂
  let b₂₀ := evalAltMat D.ops D.formMat v₂ v₀
  D.ops.mul b₀₁ (D.ops.mul b₁₂ b₂₀)

/-- All ordered triples `(s₀, s₁, s₂) ∈ (Fin M)^3` with nonzero symplectic trilinear product
whose square status matches `wantSq`. -/
def spTrilinTuplesM {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (wantSq : Bool) : List (Fin 3 → ℕ) :=
  (List.finRange M).flatMap fun s₀ =>
    (List.finRange M).flatMap fun s₁ =>
      (List.finRange M).filterMap fun s₂ =>
        let t := spTrilinProd D hM s₀ s₁ s₂
        if (t != D.ops.zero) && (ffIsSquareB D.ops t == wantSq) then
          some ![s₀.1, s₁.1, s₂.1]
        else none

/-- Computable `PΓSp / PSp` outer separator on the degree-`M` singular-point resolvent `(f, a)`
(`f.natDegree = M`). Combines `g4FrobCross4SepP` with `paPSpOddTrilinInvP` when `D.p ≠ 2`. -/
def g4SepSpP (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
    (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M) : GProg (Option (List (SLP f.natDegree))) := do
  match ← g4FrobCross4SepP f a D hM hdeg with
  | none => pure none
  | some eFrob =>
    if D.p == 2 then
      pure (some eFrob)
    else
      let tPlus := spTrilinTuplesM D hM true
      let tMinus := spTrilinTuplesM D hM false
      let pts := identityVarSLPs f.natDegree
      match ← paPSpOddTrilinInvP f a pts tPlus tMinus with
      | none => pure none
      | some jSim => pure (some (eFrob ++ [jSim]))

#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.ffIsSquareB
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.spTrilinProd
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.spTrilinTuplesM
#assert_computable GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.g4SepSpP

end ComputableDefs

/-! ## 2. Reusable `PGL` Linearity Extraction & Symplectic Trilinear Theory -/

noncomputable section Proofs

local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd | apply polyB_max)

/-- If `g ∈ ΓL(K, V)` with `2 ≤ d` projects into `PGL(K, V)`, then its field automorphism `σ`
is the identity (`RingEquiv.refl K`), hence `(g : Perm V) ∈ GLV K V`. -/
theorem gammaL_sigma_eq_refl_of_projHom_mem_PGL {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (g : GammaL K (Fin d → K)) (σ : K ≃+* K)
    (hadd : ∀ x y, (g : Perm (Fin d → K)) (x + y) = (g : Perm (Fin d → K)) x + (g : Perm (Fin d → K)) y)
    (hsmul : ∀ (c : K) x, (g : Perm (Fin d → K)) (c • x) = σ c • (g : Perm (Fin d → K)) x)
    (hPGL : projHom K (Fin d → K) g ∈ PGL K (Fin d → K)) :
    σ = RingEquiv.refl K ∧ (g : Perm (Fin d → K)) ∈ GLV K (Fin d → K) := by
  rw [PGL_eq_map] at hPGL
  obtain ⟨L_gl, hL_mem, hL_eq⟩ := hPGL
  obtain ⟨L, hL_perm⟩ := hL_mem
  have hL_act : ∀ v : Fin d → K, ∀ hv : v ≠ 0,
      ∃ lam : Kˣ, (lam : K) • L v = (g : Perm _) v := fun v hv => by
    have hgv : (g : Perm _) v ≠ 0 := GammaL_apply_ne_zero g hv
    have hLv : L v ≠ 0 := fun h0 => hv (L.injective (h0.trans (map_zero L).symm))
    have hmk : Projectivization.mk K ((g : Perm _) v) hgv = Projectivization.mk K (L v) hLv := by
      have h1 : projHom K (Fin d → K) L_gl (Projectivization.mk K v hv) =
          Projectivization.mk K (L v) hLv := by
        have hLcoe : (L_gl : Perm (Fin d → K)) = L.toEquiv := hL_perm.symm
        change Projectivization.mk K ((L_gl : Perm (Fin d → K)) v) _ = _
        congr 1; simp [hLcoe]
      rw [← h1, hL_eq]; rfl
    exact (Projectivization.mk_eq_mk_iff K ((g : Perm _) v) (L v) hgv hLv).1 hmk
  let e₀ : Fin d → K := Pi.single (⟨0, by have := hd; omega⟩ : Fin d) 1
  let e₁ : Fin d → K := Pi.single (⟨1, by have := hd; omega⟩ : Fin d) 1
  have he0 : e₀ ≠ 0 := fun h0 => by
    have h00 := congrFun h0 ⟨0, by have := hd; omega⟩
    dsimp [e₀] at h00; rw [Pi.single_eq_same] at h00; exact one_ne_zero h00
  have he1 : e₁ ≠ 0 := fun h0 => by
    have h10 := congrFun h0 ⟨1, by have := hd; omega⟩
    dsimp [e₁] at h10; rw [Pi.single_eq_same] at h10; exact one_ne_zero h10
  have hLI_e : LinearIndependent K ![e₀, e₁] := by
    have hstd := (Pi.basisFun K (Fin d)).linearIndependent
    have heq : ![e₀, e₁] = (Pi.basisFun K (Fin d)) ∘ ![⟨0, by have := hd; omega⟩, ⟨1, by have := hd; omega⟩] := by
      ext i k; fin_cases i
      · change e₀ k = Pi.basisFun K (Fin d) ⟨0, by have := hd; omega⟩ k; rw [Pi.basisFun_apply]
      · change e₁ k = Pi.basisFun K (Fin d) ⟨1, by omega⟩ k; rw [Pi.basisFun_apply]
    rw [heq]; exact hstd.comp _ (fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by simp [Fin.ext_iff]))
  have hLI_L : LinearIndependent K ![L e₀, L e₁] := by
    have heq : ![L e₀, L e₁] = L.toLinearMap ∘ ![e₀, e₁] := by ext i k; fin_cases i <;> rfl
    rw [heq]; exact hLI_e.map' L.toLinearMap L.ker
  obtain ⟨lam₀, hlam₀⟩ := hL_act e₀ he0
  obtain ⟨lam₁, hlam₁⟩ := hL_act e₁ he1
  have hcoeff : ∀ a : K, ∃ μ : Kˣ,
      ((μ : K) - (lam₀ : K)) • L e₀ + ((μ : K) * a - σ a * (lam₁ : K)) • L e₁ = 0 := fun a => by
    have ha_ne : e₀ + a • e₁ ≠ 0 := fun h0 => by
      have hL := Fintype.linearIndependent_iff.1 hLI_e ![1, a] (by rw [Fin.sum_univ_two]; simpa using h0)
      have h00 := hL ⟨0, by decide⟩; simp at h00
    obtain ⟨μ, hμ⟩ := hL_act (e₀ + a • e₁) ha_ne
    refine ⟨μ, ?_⟩
    have h1 : (μ : K) • (L e₀ + a • L e₁) = (g : Perm _) e₀ + σ a • (g : Perm _) e₁ := by
      calc (μ : K) • (L e₀ + a • L e₁) = (μ : K) • L (e₀ + a • e₁) := by rw [L.map_add, L.map_smul]
        _ = (g : Perm _) (e₀ + a • e₁) := hμ
        _ = (g : Perm _) e₀ + σ a • (g : Perm _) e₁ := by rw [hadd, hsmul]
    rw [← hlam₀, ← hlam₁, smul_add, smul_smul, smul_smul] at h1
    rw [sub_smul, sub_smul]
    linear_combination h1
  have h01 : (lam₀ : K) = lam₁ := by
    obtain ⟨μ, hμ⟩ := hcoeff 1
    have hL := Fintype.linearIndependent_iff.1 hLI_L ![(μ : K) - lam₀, (μ : K) * 1 - σ 1 * lam₁]
      (by rw [Fin.sum_univ_two]; exact hμ)
    have ha : (μ : K) = lam₀ := sub_eq_zero.1 (by simpa using hL 0)
    have hb : (μ : K) = lam₁ := sub_eq_zero.1 (by simpa using hL 1)
    exact ha.symm.trans hb
  have hσ_refl : σ = RingEquiv.refl K := by
    ext a
    obtain ⟨μ, hμ⟩ := hcoeff a
    have hL := Fintype.linearIndependent_iff.1 hLI_L ![(μ : K) - lam₀, (μ : K) * a - σ a * lam₁]
      (by rw [Fin.sum_univ_two]; exact hμ)
    have ha : (μ : K) = lam₀ := sub_eq_zero.1 (by simpa using hL 0)
    have hb : (μ : K) * a = σ a * lam₁ := sub_eq_zero.1 (by simpa using hL 1)
    rw [ha, h01, mul_comm] at hb
    exact (mul_right_cancel₀ lam₁.ne_zero hb).symm
  subst hσ_refl
  refine ⟨rfl, ⟨{
    toFun := (g : Perm _)
    invFun := ((g⁻¹ : GammaL _ _) : Perm _)
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    map_add' := hadd
    map_smul' := fun c x => by simpa using hsmul c x }, rfl⟩⟩

private lemma ffIsSquareB_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (c : Fin D.q) :
    let _ : Fact D.p.Prime := G.hp
    ffIsSquareB D.ops c = true ↔ IsSquare (G.eF ⟨c⟩) := by
  letI := G.hp; letI := D.ops.toField G.hOps
  unfold ffIsSquareB
  simp only [List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨G.eF ⟨r⟩, ?_⟩
    have h1 : (⟨r⟩ : FFCarrier D.q D.ops) * ⟨r⟩ = ⟨c⟩ := FFCarrier.ext hr
    rw [← map_mul, h1]
  · rintro ⟨x, hx⟩
    let r : Fin D.q := (G.eF.symm x).1
    refine ⟨r, congrArg FFCarrier.val (G.eF.injective ?_)⟩
    change G.eF ((⟨r⟩ : FFCarrier D.q D.ops) * ⟨r⟩) = G.eF ⟨c⟩
    have hr : G.eF ⟨r⟩ = x := G.eF.apply_symm_apply x
    rw [map_mul, hr, ← hx]

private lemma spTrilinProd_eq {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (s₀ s₁ s₂ : Fin M) :
    let _ : Fact D.p.Prime := G.hp
    let ρ : Fin D.q → GaloisField D.p D.e := fun x => G.eF ⟨x⟩
    let B := altFormOfMat ρ D.formMat
    let coordK : Fin M → Fin D.d → GaloisField D.p D.e := fun s k =>
      G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩
    G.eF ⟨spTrilinProd D G.hMleN s₀ s₁ s₂⟩ =
      B (coordK s₀) (coordK s₁) * B (coordK s₁) (coordK s₂) * B (coordK s₂) (coordK s₀) := by
  letI := G.hp; letI := D.ops.toField G.hOps
  have hev : ∀ u v : Fin D.d → Fin D.q,
      G.eF ⟨evalAltMat D.ops D.formMat u v⟩ =
        altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat (fun i => G.eF ⟨u i⟩) (fun j => G.eF ⟨v j⟩) := by
    intro u v
    exact evalAltMat_eq D.ops G.eF.toRingHom (map_zero G.eF) (fun a b => map_add G.eF ⟨a⟩ ⟨b⟩)
      (fun a b => map_mul G.eF ⟨a⟩ ⟨b⟩) D.formMat u v
  unfold spTrilinProd
  change G.eF (⟨evalAltMat D.ops D.formMat _ _⟩ *
      (⟨evalAltMat D.ops D.formMat _ _⟩ * ⟨evalAltMat D.ops D.formMat _ _⟩)) = _
  simp only [map_mul, hev]
  ring

private lemma spTrilinTuplesM_length_le {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (wantSq : Bool) : (spTrilinTuplesM D hM wantSq).length ≤ M ^ 3 := by
  unfold spTrilinTuplesM
  have h1 : ∀ s₀ ∈ List.finRange M,
      ((List.finRange M).flatMap fun s₁ =>
        (List.finRange M).filterMap fun s₂ =>
          let t := spTrilinProd D hM s₀ s₁ s₂
          if (t != D.ops.zero) && (ffIsSquareB D.ops t == wantSq) then
            some ![s₀.1, s₁.1, s₂.1]
          else none).length ≤ M * M := by
    intro s₀ _
    have h2 : ∀ s₁ ∈ List.finRange M,
        ((List.finRange M).filterMap fun s₂ =>
          let t := spTrilinProd D hM s₀ s₁ s₂
          if (t != D.ops.zero) && (ffIsSquareB D.ops t == wantSq) then
            some ![s₀.1, s₁.1, s₂.1]
          else none).length ≤ M := fun s₁ _ =>
      (List.length_filterMap_le _ _).trans (by simp)
    have hs := List.sum_le_length_nsmul _ M fun l hl => by
      obtain ⟨s₁, hs₁, rfl⟩ := List.mem_map.1 hl; exact h2 s₁ hs₁
    simpa [List.length_flatMap, Function.comp_def, smul_eq_mul] using hs
  have hs0 := List.sum_le_length_nsmul _ (M * M) fun l hl => by
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.1 hl; exact h1 s₀ hs₀
  simpa [List.length_flatMap, Function.comp_def, smul_eq_mul, pow_succ, mul_assoc] using hs0

private lemma col3ToFinTuples_mem_iff {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) {n_h : ℕ} (hdeg : n_h = M) (wantSq : Bool)
    (u : Fin 3 → Fin n_h) :
    let _ : Fact D.p.Prime := G.hp
    let ρ : Fin D.q → GaloisField D.p D.e := fun x => G.eF ⟨x⟩
    let B := altFormOfMat ρ D.formMat
    let s : Fin 3 → Fin M := fun j => Fin.cast hdeg (u j)
    let trilin := fun v₀ v₁ v₂ => B v₀ v₁ * B v₁ v₂ * B v₂ v₀
    let coordK : Fin M → Fin D.d → GaloisField D.p D.e := fun q k =>
      G.eF ⟨D.coordPG ⟨q.1, Nat.lt_of_lt_of_le q.2 G.hMleN⟩ k⟩
    u ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN wantSq) ↔
      (trilin (coordK (s 0)) (coordK (s 1)) (coordK (s 2)) ≠ 0 ∧
       (IsSquare (trilin (coordK (s 0)) (coordK (s 1)) (coordK (s 2))) ↔ wantSq = true)) := by
  letI := G.hp
  letI := D.ops.toField G.hOps
  unfold col3ToFinTuples
  rw [mem_dedupFirst]
  simp only [List.mem_filterMap, spTrilinTuplesM, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨raw, ⟨s₀, s₁, s₂, hcond⟩, hcast⟩
    split_ifs at hcond with htb
    · have hcast' : (fun j : Fin 3 => (⟨(![s₀.1, s₁.1, s₂.1] j), by
          fin_cases j <;> simp <;> omega⟩ : Fin n_h)) = u := by
        rw [← Option.some.inj hcond] at hcast
        split_ifs at hcast with hlt
        exact Option.some.inj hcast
      have hs0 : Fin.cast hdeg (u 0) = s₀ := by
        rw [← hcast']; ext; simp
      have hs1 : Fin.cast hdeg (u 1) = s₁ := by
        rw [← hcast']; ext; simp
      have hs2 : Fin.cast hdeg (u 2) = s₂ := by
        rw [← hcast']; ext; simp
      simp only [hs0, hs1, hs2]
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htb
      have htr := spTrilinProd_eq G s₀ s₁ s₂
      refine ⟨fun h0 => ?_, ?_⟩
      · have hval : G.eF ⟨spTrilinProd D G.hMleN s₀ s₁ s₂⟩ = 0 := htr.trans h0
        have hzero := G.eF.injective (hval.trans (map_zero G.eF).symm)
        have hz : (0 : FFCarrier D.q D.ops).val = D.ops.zero := rfl
        exact htb.1 ((congrArg FFCarrier.val hzero).trans hz)
      · let B0 := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
        let coordK0 : Fin M → Fin D.d → GaloisField D.p D.e := fun q k =>
          G.eF ⟨D.coordPG ⟨q.1, Nat.lt_of_lt_of_le q.2 G.hMleN⟩ k⟩
        have hsq_eq : IsSquare (B0 (coordK0 s₀) (coordK0 s₁) * B0 (coordK0 s₁) (coordK0 s₂) *
            B0 (coordK0 s₂) (coordK0 s₀)) ↔
            ffIsSquareB D.ops (spTrilinProd D G.hMleN s₀ s₁ s₂) = true := by
          rw [← htr]; exact (ffIsSquareB_iff G _).symm
        change (IsSquare (B0 (coordK0 s₀) (coordK0 s₁) * B0 (coordK0 s₁) (coordK0 s₂) *
            B0 (coordK0 s₂) (coordK0 s₀)) ↔ wantSq = true)
        rw [hsq_eq]; cases wantSq <;> simp_all
  · rintro ⟨hne0, hsq_iff⟩
    let s₀ := Fin.cast hdeg (u 0)
    let s₁ := Fin.cast hdeg (u 1)
    let s₂ := Fin.cast hdeg (u 2)
    have htb : ((spTrilinProd D G.hMleN s₀ s₁ s₂ != D.ops.zero) &&
        (ffIsSquareB D.ops (spTrilinProd D G.hMleN s₀ s₁ s₂) == wantSq)) = true := by
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      refine ⟨fun hz => hne0 (by rw [← spTrilinProd_eq G s₀ s₁ s₂, hz]; exact map_zero G.eF), ?_⟩
      have hsq' : ffIsSquareB D.ops (spTrilinProd D G.hMleN s₀ s₁ s₂) = true ↔ wantSq = true :=
        (ffIsSquareB_iff G (spTrilinProd D G.hMleN s₀ s₁ s₂)).trans
          (by rw [spTrilinProd_eq G s₀ s₁ s₂]; exact hsq_iff)
      cases wantSq <;> simp_all
    refine ⟨![s₀.1, s₁.1, s₂.1], ⟨s₀, s₁, s₂, by rw [if_pos htb]⟩, ?_⟩
    have hlt : ∀ j : Fin 3, ![s₀.1, s₁.1, s₂.1] j < n_h := fun j => by
      fin_cases j <;> simp [s₀, s₁, s₂] <;> omega
    rw [dif_pos hlt]; congr 1; ext j; fin_cases j <;> simp [s₀, s₁, s₂]

private lemma sp_trilin_similitude_action {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] [NeZero D.d]
    (hk : D.kind = .sp) {n_h : ℕ} (hdeg : n_h = M)
    {τ : Perm (ℙ (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))}
    (hτ : τ ∈ PGammaSp (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
      (altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat))
    (σ_M : Perm (Fin M)) (hm : MatchesOnS G τ σ_M) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ (g : Perm V) (σ : K ≃+* K) (μ : K), μ ≠ 0 ∧
      (∀ x y, g (x + y) = g x + g y) ∧ (∀ (c : K) x, g (c • x) = σ c • g x) ∧
      (∀ x y, B (g x) (g y) = μ * σ (B x y)) ∧
      (∃ hgGL : g ∈ GammaL K V, projHom K V ⟨g, hgGL⟩ = τ) ∧
      (IsSquare μ → TupleSetStable (col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true))
          (Equiv.permCongr (finCongr hdeg).symm σ_M) ∧
        TupleSetStable (col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false))
          (Equiv.permCongr (finCongr hdeg).symm σ_M)) ∧
      (¬ IsSquare μ → (∀ u, u ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true) ↔
          (fun j => Equiv.permCongr (finCongr hdeg).symm σ_M (u j)) ∈
            col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false)) ∧
        (∀ u, u ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false) ↔
          (fun j => Equiv.permCongr (finCongr hdeg).symm σ_M (u j)) ∈
            col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true))) := by
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  classical
  rw [PGammaSp, projImage_eq_map (GammaSp K V B) (GammaSp_le_GammaL B)] at hτ
  obtain ⟨⟨g, hg_GSp⟩, hg_mem, rfl⟩ := hτ
  obtain ⟨σ, μ, hμ0, hadd, hsmul, hb⟩ := hg_mem
  have hgGL : g ∈ GammaL K V := ⟨σ, hadd, hsmul⟩
  have hscale : ∀ s : Fin M, ∃ c : Kˣ,
      (c : K) • g (fun k => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k⟩) =
        fun k => G.eF ⟨D.coordPG ⟨(σ_M s).1, Nat.lt_of_lt_of_le (σ_M s).2 G.hMleN⟩ k⟩ := by
    intro s
    obtain ⟨hu, hmk⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    obtain ⟨hu', hmk'⟩ := coordPG_mk G ⟨(σ_M s).1, Nat.lt_of_lt_of_le (σ_M s).2 G.hMleN⟩
    have hgu : g _ ≠ 0 := GammaL_apply_ne_zero ⟨g, hgGL⟩ hu
    have hpt : Projectivization.mk K (g _) hgu = Projectivization.mk K _ hu' := by
      have h1 : Projectivization.mk K (g _) hgu =
          projHom K V ⟨g, hgGL⟩ (Projectivization.mk K _ hu) := rfl
      rw [h1, hmk, hm s, ← hmk']
    exact (Projectivization.mk_eq_mk_iff K _ _ hu' hgu).1 hpt.symm
  have hiff_tr : ∀ (wantSq : Bool) (u : Fin 3 → Fin n_h),
      let π := Equiv.permCongr (finCongr hdeg).symm σ_M
      u ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN wantSq) ↔
        (fun j => π (u j)) ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN (if IsSquare μ then wantSq else !wantSq)) := by
    intro wantSq u π
    have hmem1 := col3ToFinTuples_mem_iff G hdeg wantSq u
    have hmem2 := col3ToFinTuples_mem_iff G hdeg (if IsSquare μ then wantSq else !wantSq) (fun j => π (u j))
    dsimp only at hmem1 hmem2
    rw [hmem1, hmem2]
    set s₀ := Fin.cast hdeg (u 0); set s₁ := Fin.cast hdeg (u 1); set s₂ := Fin.cast hdeg (u 2)
    have hs_π : ∀ j : Fin 3, Fin.cast hdeg (π (u j)) = σ_M (Fin.cast hdeg (u j)) := fun j => by
      ext; simp [π, Equiv.permCongr_apply, finCongr]
    simp only [hs_π]
    obtain ⟨c₀, hc₀⟩ := hscale s₀
    obtain ⟨c₁, hc₁⟩ := hscale s₁
    obtain ⟨c₂, hc₂⟩ := hscale s₂
    have hspec := symplectic_trilin_similitude_spec B g σ μ hμ0 hb
      (fun k => G.eF ⟨D.coordPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩ k⟩)
      (fun k => G.eF ⟨D.coordPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩ k⟩)
      (fun k => G.eF ⟨D.coordPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩ k⟩)
      c₀ c₁ c₂ c₀.ne_zero c₁.ne_zero c₂.ne_zero
    dsimp only at hspec
    rw [hc₀, hc₁, hc₂] at hspec
    obtain ⟨ht'_eq, hsq_equiv⟩ := hspec
    let tr0 := B (fun k => G.eF ⟨D.coordPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩ k⟩)
        (fun k => G.eF ⟨D.coordPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩ k⟩) *
      B (fun k => G.eF ⟨D.coordPG ⟨s₁.1, Nat.lt_of_lt_of_le s₁.2 G.hMleN⟩ k⟩)
        (fun k => G.eF ⟨D.coordPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩ k⟩) *
      B (fun k => G.eF ⟨D.coordPG ⟨s₂.1, Nat.lt_of_lt_of_le s₂.2 G.hMleN⟩ k⟩)
        (fun k => G.eF ⟨D.coordPG ⟨s₀.1, Nat.lt_of_lt_of_le s₀.2 G.hMleN⟩ k⟩)
    have hne_iff : (μ ^ 3 * (↑c₀ * ↑c₁ * ↑c₂) ^ 2 * σ tr0) ≠ 0 ↔ tr0 ≠ 0 := by
      simp [hμ0, c₀.ne_zero, c₁.ne_zero, c₂.ne_zero, σ.map_eq_zero_iff]
    rw [ht'_eq] at hsq_equiv ⊢
    by_cases hμs : IsSquare μ
    · simp only [hμs, ↓reduceIte]
      have hne0 : (μ ^ 3 * (↑c₀ * ↑c₁ * ↑c₂) ^ 2 * σ tr0 ≠ 0) ↔ tr0 ≠ 0 := hne_iff
      by_cases hw : wantSq = true
      · simp only [hw, iff_true] at hsq_equiv ⊢; exact ⟨fun ⟨hne, hsq⟩ => hsq_equiv.2 ⟨hne, Or.inl ⟨hμs, hsq⟩⟩,
          fun ⟨hne, hsq⟩ => by obtain ⟨ht0, h | h⟩ := hsq_equiv.1 ⟨hne, hsq⟩; exact ⟨ht0, h.2⟩; exact absurd hμs h.1⟩
      · have hwf : wantSq = false := Bool.eq_false_iff.2 hw
        simp only [hwf, Bool.false_eq_true, iff_false]
        exact ⟨fun ⟨hne, hnsq⟩ => ⟨hne_iff.2 hne, fun hsq' =>
            by obtain ⟨_, ⟨_, h⟩ | ⟨hno, _⟩⟩ := hsq_equiv.1 ⟨hne_iff.2 hne, hsq'⟩; exact hnsq h; exact hno hμs⟩,
          fun ⟨hne, hnsq⟩ => ⟨hne_iff.1 hne, fun hsq => hnsq (hsq_equiv.2 ⟨hne_iff.1 hne, Or.inl ⟨hμs, hsq⟩⟩).2⟩⟩
    · simp only [hμs, ↓reduceIte]
      by_cases hw : wantSq = true
      · simp only [hw, Bool.not_true, Bool.false_eq_true, iff_false, iff_true]
        exact ⟨fun ⟨hne, hsq⟩ => ⟨hne_iff.2 hne, fun hsq' =>
            by obtain ⟨_, ⟨hyes, _⟩ | ⟨_, hns⟩⟩ := hsq_equiv.1 ⟨hne_iff.2 hne, hsq'⟩; exact hμs hyes; exact hns hsq⟩,
          fun ⟨hne, hnsq⟩ => ⟨hne_iff.1 hne, by_contra fun hnt => hnsq (hsq_equiv.2 ⟨hne_iff.1 hne, Or.inr ⟨hμs, hnt⟩⟩).2⟩⟩
      · have hwf : wantSq = false := Bool.eq_false_iff.2 hw
        simp only [hwf, Bool.not_false, Bool.false_eq_true, iff_false, iff_true]
        exact ⟨fun ⟨hne, hnsq⟩ => (hsq_equiv.2 ⟨hne, Or.inr ⟨hμs, hnsq⟩⟩),
          fun ⟨hne, hsq⟩ => by obtain ⟨ht0, ⟨hyes, _⟩ | ⟨_, hns⟩⟩ := hsq_equiv.1 ⟨hne, hsq⟩; exact absurd hyes hμs; exact ⟨ht0, hns⟩⟩
  refine ⟨g, σ, μ, hμ0, hadd, hsmul, hb, ⟨hgGL, rfl⟩, ?_, ?_⟩
  · intro hμs
    refine ⟨?_, ?_⟩
    · intro u; simpa [hμs] using hiff_tr true u
    · intro u; simpa [hμs] using hiff_tr false u
  · intro hμns
    refine ⟨fun u => by simpa [hμns] using hiff_tr true u,
      fun u => by simpa [hμns] using hiff_tr false u⟩

private lemma spTrilin_nonempty_and_disjoint {n M : ℕ} {perpS : Fin M → Fin M → Bool}
    {D : ProjPolarData M} (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    (hk : D.kind = .sp) (hp2 : D.p ≠ 2) {n_h : ℕ} (hdeg : n_h = M) :
    col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true) ≠ [] ∧
    col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false) ≠ [] ∧
    (col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true)).toFinset ≠
      (col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false)).toFinset := by
  letI := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  let B := altFormOfMat ρ D.formMat
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  obtain ⟨hNM, heven, _, hBalt, _⟩ := hspec
  obtain ⟨E, hE_eq⟩ := buildSympBasis?_complete G hk
  have hv := verifySympBasisB_sound G.hOps G.eF D.formMat E (by
    unfold buildSympBasis? at hE_eq; dsimp only at hE_eq
    split_ifs at hE_eq with hvt; · cases Option.some.inj hE_eq; exact hvt)
  rcases hv with ⟨hE_len, _, hE_gram⟩
  have hd10 := G.hd9
  let e₀ : V := fun k => ρ ((E.getD 0 (fun _ => D.ops.zero)) k)
  let f₀ : V := fun k => ρ ((E.getD 1 (fun _ => D.ops.zero)) k)
  have h0 : ρ D.ops.zero = 0 := map_zero G.eF
  have h1ρ : ρ D.ops.one = 1 := map_one G.eF
  have he0f0 : B e₀ f₀ = 1 := by
    have h1 := hE_gram ⟨0, by omega⟩ ⟨1, by omega⟩
    simpa [e₀, f₀] using h1
  have hf0e0 : B f₀ e₀ = -1 := by
    have h1 := hE_gram ⟨1, by omega⟩ ⟨0, by omega⟩
    simpa [e₀, f₀] using h1
  have he00 : B e₀ e₀ = 0 := by
    have h1 := hE_gram ⟨0, by omega⟩ ⟨0, by omega⟩
    simpa [e₀] using h1
  have hf00 : B f₀ f₀ = 0 := by
    have h1 := hE_gram ⟨1, by omega⟩ ⟨1, by omega⟩
    simpa [f₀] using h1
  have hpt : ∀ v : V, v ≠ 0 → ∃ s : Fin M, ∃ lam : Kˣ,
      (lam : K) • v = fun k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k) := by
    intro v hv0
    obtain ⟨P, hP⟩ := G.ιPG.surjective (Projectivization.mk K v hv0)
    let s : Fin M := ⟨P.1, by omega⟩
    obtain ⟨hu, hm⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
    have hmk : Projectivization.mk K _ hu = Projectivization.mk K v hv0 := by rw [hm, hP]
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff K _ v hu hv0).1 hmk
    exact ⟨s, lam, hlam⟩
  have hmk_tr : ∀ c : K, c ≠ 0 → ∃ s₀ s₁ s₂ : Fin M,
      let coordK := fun s k => ρ (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ k)
      let tr := fun u v w => B u v * B v w * B w u
      tr (coordK s₀) (coordK s₁) (coordK s₂) ≠ 0 ∧
      (IsSquare (tr (coordK s₀) (coordK s₁) (coordK s₂)) ↔ IsSquare c) := by
    intro c hc0
    have he0_ne : e₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← he0f0, h0, map_zero, LinearMap.zero_apply])
    have hf0_ne : f₀ ≠ 0 := fun h0 => one_ne_zero (by rw [← he0f0, h0, map_zero])
    have hw_ne : e₀ + c • f₀ ≠ 0 := fun h0 => by
      have hB := congrArg (fun v => B v e₀) h0
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        he00, hf0e0, zero_add, map_zero, LinearMap.zero_apply] at hB
      exact hc0 (by simpa using hB)
    obtain ⟨s₀, lam₀, hlam₀⟩ := hpt e₀ he0_ne
    obtain ⟨s₁, lam₁, hlam₁⟩ := hpt f₀ hf0_ne
    obtain ⟨s₂, lam₂, hlam₂⟩ := hpt (e₀ + c • f₀) hw_ne
    have htr_e : B e₀ f₀ * B f₀ (e₀ + c • f₀) * B (e₀ + c • f₀) e₀ = c := by
      rw [map_add, map_smul, smul_eq_mul, he0f0, hf00, hf0e0, mul_zero, add_zero]
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        he00, hf0e0, zero_add]
      ring
    have htr_sc : B ((lam₀ : K) • e₀) ((lam₁ : K) • f₀) * B ((lam₁ : K) • f₀) ((lam₂ : K) • (e₀ + c • f₀)) *
          B ((lam₂ : K) • (e₀ + c • f₀)) ((lam₀ : K) • e₀) =
        c * ((lam₀ : K) * lam₁ * lam₂) ^ 2 := by
      have hsm : ∀ (a b : K) (u v : V), B (a • u) (b • v) = a * b * B u v := fun a b u v => by
        have h1 : B (a • u) = a • B u := map_smul B a u
        rw [h1, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [hsm, hsm, hsm]
      linear_combination (lam₀ : K) ^ 2 * (lam₁ : K) ^ 2 * (lam₂ : K) ^ 2 * htr_e
    refine ⟨s₀, s₁, s₂, ?_, ?_⟩
    · dsimp only; rw [← hlam₀, ← hlam₁, ← hlam₂, htr_sc]
      exact mul_ne_zero hc0 (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero lam₀.ne_zero lam₁.ne_zero) lam₂.ne_zero))
    · dsimp only; rw [← hlam₀, ← hlam₁, ← hlam₂, htr_sc]
      have hs0 : (lam₀ : K) * lam₁ * lam₂ ≠ 0 := mul_ne_zero (mul_ne_zero lam₀.ne_zero lam₁.ne_zero) lam₂.ne_zero
      refine ⟨fun ⟨r, hr⟩ => ⟨r * ((lam₀ : K) * lam₁ * lam₂)⁻¹, ?_⟩,
          fun ⟨r, hr⟩ => ⟨r * ((lam₀ : K) * lam₁ * lam₂), by rw [hr]; ring⟩⟩
      calc c = c * ((lam₀ : K) * lam₁ * lam₂) ^ 2 * (((lam₀ : K) * lam₁ * lam₂)⁻¹) ^ 2 := by field_simp [hs0]
        _ = (r * r) * (((lam₀ : K) * lam₁ * lam₂)⁻¹ * ((lam₀ : K) * lam₁ * lam₂)⁻¹) := by rw [hr]; ring
        _ = _ := by ring
  obtain ⟨s₀p, s₁p, s₂p, hp_ne, hp_sq⟩ := hmk_tr 1 one_ne_zero
  obtain ⟨hpnz, _, hpgen⟩ := ffFindPrim_spec G.he G.hq G.hOps G.eF
  have hnsq_prim : ¬ IsSquare (ρ (ffFindPrim D.q D.ops)) := by
    intro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 => hpnz (by simp [h0] at hr; exact hr)
    have hcard : Nat.card K = D.q := by rw [GaloisField.card D.p D.e (by have := G.he; omega), G.hq]
    have hq_odd : Odd D.q := by
      rw [← G.hq]; exact Odd.pow (Nat.Prime.odd_of_ne_two G.hp.out hp2)
    have heven_ord : 2 ∣ D.q - 1 := by obtain ⟨k, hk⟩ := hq_odd; exact ⟨k, by omega⟩
    let prim_u : Kˣ := Units.mk0 (ρ (ffFindPrim D.q D.ops)) hpnz
    have hpow : prim_u ^ ((D.q - 1) / 2) = 1 := by
      have hr_sq : prim_u = (Units.mk0 r hr0) ^ 2 := Units.ext (by simp [prim_u, hr, sq])
      rw [hr_sq, ← pow_mul, mul_comm 2, Nat.div_mul_cancel heven_ord]
      haveI : Fintype Kˣ := Fintype.ofFinite Kˣ
      rw [← show Fintype.card Kˣ = D.q - 1 by rw [← Nat.card_eq_fintype_card, Nat.card_units, hcard]]
      exact pow_card_eq_one
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    have hord_u : orderOf prim_u = D.q - 1 := (ffFindPrim_spec G.he G.hq G.hOps G.eF).2.1
    rw [hord_u] at hdvd
    have h2q : 2 ≤ D.q := by rw [← G.hq]; exact le_trans G.hp.out.two_le (Nat.le_self_pow (by have := G.he; omega) _)
    have hq_le := Nat.le_of_dvd (by omega) hdvd
    have h3p : 3 ≤ D.p := Nat.lt_of_le_of_ne G.hp.out.two_le hp2.symm
    have h3q : 3 ≤ D.q := by rw [← G.hq]; exact le_trans h3p (Nat.le_self_pow (by have := G.he; omega) _)
    omega
  obtain ⟨s₀m, s₁m, s₂m, hm_ne, hm_sq⟩ := hmk_tr (ρ (ffFindPrim D.q D.ops)) hpnz
  let up : Fin 3 → Fin n_h := fun j => Fin.cast hdeg.symm (![s₀p, s₁p, s₂p] j)
  let um : Fin 3 → Fin n_h := fun j => Fin.cast hdeg.symm (![s₀m, s₁m, s₂m] j)
  have htrp : ∀ j : Fin 3, Fin.cast hdeg (up j) = ![s₀p, s₁p, s₂p] j := fun j => Fin.ext rfl
  have htrm : ∀ j : Fin 3, Fin.cast hdeg (um j) = ![s₀m, s₁m, s₂m] j := fun j => Fin.ext rfl
  have hup_mem : up ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN true) :=
    (col3ToFinTuples_mem_iff G hdeg true up).2 (by
      dsimp only
      rw [htrp 0, htrp 1, htrp 2]
      exact ⟨hp_ne, hp_sq.trans ⟨fun _ => rfl, fun _ => IsSquare.one⟩⟩)
  have hum_mem : um ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false) :=
    (col3ToFinTuples_mem_iff G hdeg false um).2 (by
      dsimp only
      rw [htrm 0, htrm 1, htrm 2]
      exact ⟨hm_ne, hm_sq.trans ⟨fun h => absurd h hnsq_prim, fun h => absurd h Bool.false_ne_true⟩⟩)
  refine ⟨List.ne_nil_of_mem hup_mem, List.ne_nil_of_mem hum_mem, fun hfs => ?_⟩
  have hup_m : up ∈ col3ToFinTuples n_h (spTrilinTuplesM D G.hMleN false) :=
    List.mem_toFinset.1 (hfs ▸ List.mem_toFinset.2 hup_mem)
  have hmem_t := (col3ToFinTuples_mem_iff G hdeg true up).1 hup_mem
  have hmem_f := (col3ToFinTuples_mem_iff G hdeg false up).1 hup_m
  exact absurd (hmem_f.2.1 (hmem_t.2.2 rfl)) (by decide)

private lemma pGammaL_eq_pGL_of_e_eq_one {p e d : ℕ} [Fact p.Prime] [NeZero d] (he1 : e = 1) :
    PGammaL (GaloisField p e) (Fin d → GaloisField p e) =
      PGL (GaloisField p e) (Fin d → GaloisField p e) := by
  let K := GaloisField p e
  let V := Fin d → K
  ext τ; refine ⟨fun h => ?_, fun h => by
    obtain ⟨g, hg, hact⟩ := h
    exact ⟨g, GLV_le_GammaL K V hg, hact⟩⟩
  rw [PGammaL_eq_range] at h; obtain ⟨g, rfl⟩ := h
  obtain ⟨σ, hadd, hsmul⟩ := g.2
  obtain ⟨k, hk, hk_eq⟩ := ringAut_eq_frobPow_lt p e (by omega) σ
  have hk0 : k = 0 := by omega
  subst hk0
  have hσ1 : σ = RingEquiv.refl K := RingEquiv.ext fun x => by
    have hkx := hk_eq x; rw [pow_zero, pow_one] at hkx; exact hkx
  subst hσ1
  rw [PGL_eq_map]
  let L : V ≃ₗ[K] V :=
    { toFun := (g : Perm V)
      invFun := ((g⁻¹ : GammaL K V) : Perm V)
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := hadd
      map_smul' := fun c x => by exact hsmul c x }
  exact ⟨g, ⟨L, rfl⟩, rfl⟩

private lemma finiteField_isSquare_inv_iff {K : Type*} [Field K] {x : K} :
    IsSquare x⁻¹ ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    by_cases hx0 : x = 0
    · rw [hx0]; exact ⟨0, by simp⟩
    · refine ⟨r⁻¹, ?_⟩
      calc x = (x⁻¹)⁻¹ := (inv_inv x).symm
        _ = (r * r)⁻¹ := by rw [hr]
        _ = r⁻¹ * r⁻¹ := by ring
  · rintro ⟨r, hr⟩; exact ⟨r⁻¹, by rw [hr]; ring⟩

private lemma ff_isSquare_mul_of_not_isSquare {K : Type*} [Field K] [Finite K] {a b : K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 a ha0))
  obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 b hb0))
  have hodd : ∀ {x : K} {k : ℤ} (hx : x ≠ 0), g ^ k = Units.mk0 x hx → ¬ IsSquare x → k % 2 = 1 := by
    intro x k _ hk hns; by_contra he; have h2 : k = (k / 2) * 2 := by omega
    apply hns; refine ⟨((g ^ (k / 2) : Kˣ) : K), ?_⟩
    have := congrArg Units.val hk; rw [h2, zpow_mul, zpow_two, Units.val_mul] at this; exact this.symm
  have hka_o := hodd ha0 hka ha; have hkb_o := hodd hb0 hkb hb
  have hev : (ka + kb) % 2 = 0 := by omega
  have h2 : ka + kb = ((ka + kb) / 2) * 2 := by omega
  refine ⟨((g ^ ((ka + kb) / 2) : Kˣ) : K), ?_⟩
  have hmul : g ^ (ka + kb) = Units.mk0 (a * b) (mul_ne_zero ha0 hb0) := by
    rw [zpow_add, hka, hkb]; exact Units.ext rfl
  have := congrArg Units.val hmul; rw [h2, zpow_mul, zpow_two, Units.val_mul] at this; exact this.symm

private lemma finiteField_isSquare_div_iff {K : Type*} [Field K] [Finite K]
    {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    IsSquare (b⁻¹ * a) ↔ (IsSquare a ↔ IsSquare b) := by
  constructor
  · intro h
    constructor
    · intro ha
      have : IsSquare (b * (a⁻¹ * a)) := by
        convert IsSquare.mul (finiteField_isSquare_inv_iff.2 h) ha using 1
        rw [mul_inv, inv_inv]; ring
      simpa [inv_mul_cancel₀ ha0] using this
    · intro hb
      have : IsSquare (b * (b⁻¹ * a)) := IsSquare.mul hb h
      rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul] at this
      exact this
  · intro hiff
    by_cases ha : IsSquare a
    · exact IsSquare.mul (finiteField_isSquare_inv_iff.2 (hiff.1 ha)) ha
    · have hb : ¬ IsSquare b := fun hb => ha (hiff.2 hb)
      exact ff_isSquare_mul_of_not_isSquare (inv_ne_zero hb0) ha0
        (fun hinv => hb (finiteField_isSquare_inv_iff.1 hinv)) ha

theorem g4SepSpP_sound {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .sp)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M) {yBase : List (SLP f.natDegree)}
    (hrun : (g4SepSpP f a D G.hMleN hdeg).run O = some yBase) :
    let _ : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    (∀ P ∈ yBase, ∀ σ_M ∈ pullbackS G (PSp K V B), ∀ x : Fin f.natDegree → ℂ,
      (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M)).eval x = P.eval x) ∧
    (∀ τ₁ τ₂ : Perm (ℙ K V),
      τ₁ ∈ PGammaSp K V B → τ₂ ∈ PGammaSp K V B → τ₂⁻¹ * τ₁ ∉ PSp K V B →
      ∀ σ_M₁ σ_M₂ : Perm (Fin M), MatchesOnS G τ₁ σ_M₁ → MatchesOnS G τ₂ σ_M₂ →
        ∃ P ∈ yBase,
          slpVal ℓ_M (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₁)) ≠
            slpVal ℓ_M (P.relabel (Equiv.permCongr (finCongr hdeg).symm σ_M₂))) := by
  letI := G.hp
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  haveI : NeZero D.d := ⟨by have := G.hd9; omega⟩
  let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
  unfold g4SepSpP at hrun
  rw [Prog.run_bind] at hrun
  cases hfrob : (g4FrobCross4SepP f a D G.hMleN hdeg).run O with
  | none => rw [hfrob] at hrun; simp at hrun
  | some eFrob =>
    rw [hfrob] at hrun
    obtain ⟨_, _, hfr_inv, hfr_sep⟩ := g4FrobCross4SepP_sound hO G hg hdeg hfrob
    have hPSp_le_PGL : PSp K V B ≤ PGL K V := by
      rintro τ ⟨g, hg_sp, hact⟩
      exact ⟨g, Sp_le_GLV K V B hg_sp, hact⟩
    by_cases hp2 : D.p = 2
    · have hp2b : (D.p == 2) = true := beq_iff_eq.2 hp2
      simp only [hp2b, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      refine ⟨fun P hP σ_M hσM x => hfr_inv P hP σ_M (pullbackS_mono G hPSp_le_PGL hσM) x, ?_⟩
      intro τ₁ τ₂ hτ₁ hτ₂ hnot_sp σ_M₁ σ_M₂ hm₁ hm₂
      have hnot_pgl : τ₂⁻¹ * τ₁ ∉ PGL K V := by
        intro hpgl
        apply hnot_sp
        have hmem_GSp : τ₂⁻¹ * τ₁ ∈ PGammaSp K V B := (PGammaSp K V B).mul_mem ((PGammaSp K V B).inv_mem hτ₂) hτ₁
        rw [PGammaSp, projImage_eq_map (GammaSp K V B) (GammaSp_le_GammaL B)] at hmem_GSp
        obtain ⟨⟨g, hg_GSp⟩, hg_mem, hgeq⟩ := hmem_GSp
        obtain ⟨σ, μ, hμ0, hadd, hsmul, hb⟩ := hg_mem
        have hd2 : 2 ≤ D.d := by have := G.hd9; omega
        obtain ⟨hσ_id, _⟩ := gammaL_sigma_eq_refl_of_projHom_mem_PGL hd2 ⟨g, ⟨σ, hadd, hsmul⟩⟩
          σ hadd hsmul (by rwa [hgeq])
        subst hσ_id
        dsimp only [Subgroup.coe_subtype] at hadd hsmul hb
        have hmu_sq : IsSquare μ := by
          let r : K := μ ^ (2 ^ (D.e - 1))
          refine ⟨r, ?_⟩
          have hcard : Nat.card Kˣ = 2 ^ D.e - 1 := by
            rw [Nat.card_units, GaloisField.card D.p D.e (by have := G.he; omega), hp2]
          have hpow1 : (Units.mk0 μ hμ0) ^ (2 ^ D.e - 1) = 1 := by
            haveI : Fintype Kˣ := Fintype.ofFinite Kˣ
            rw [← show Fintype.card Kˣ = 2 ^ D.e - 1 by rw [← Nat.card_eq_fintype_card, hcard]]
            exact pow_card_eq_one
          have hm1 : μ ^ (2 ^ D.e - 1) = 1 := congrArg Units.val hpow1
          have hexp : 2 ^ (D.e - 1) + 2 ^ (D.e - 1) = (2 ^ D.e - 1) + 1 := by
            have he1 := G.he
            have h2e : 2 ^ D.e = 2 * 2 ^ (D.e - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel he1, pow_succ']
            have hpos : 1 ≤ 2 ^ D.e := Nat.one_le_pow _ _ (by norm_num)
            omega
          calc μ = 1 * μ := (one_mul μ).symm
            _ = μ ^ (2 ^ D.e - 1) * μ := by rw [hm1]
            _ = μ ^ ((2 ^ D.e - 1) + 1) := (pow_succ μ _).symm
            _ = μ ^ (2 ^ (D.e - 1) + 2 ^ (D.e - 1)) := by rw [hexp]
            _ = r * r := pow_add μ _ _
        obtain ⟨r, hr⟩ := hmu_sq
        have hr0 : r ≠ 0 := fun h0 => hμ0 (by rw [hr, h0, mul_zero])
        let L : V ≃ₗ[K] V :=
          { toFun := fun v => r⁻¹ • g v
            invFun := fun v => (g : Perm V)⁻¹ (r • v)
            left_inv := fun v => by simp [smul_smul, hr0]
            right_inv := fun v => by
              change r⁻¹ • (g : Perm V) ((g : Perm V)⁻¹ (r • v)) = v
              simp [smul_smul, hr0]
            map_add' := fun x y => by
              change r⁻¹ • g (x + y) = r⁻¹ • g x + r⁻¹ • g y
              rw [hadd, smul_add]
            map_smul' := fun c x => by
              change r⁻¹ • g (c • x) = (RingEquiv.refl K) c • (r⁻¹ • g x)
              rw [hsmul c x]; exact smul_comm r⁻¹ c _ }
        have hLiso : ∀ x y, B (L x) (L y) = B x y := fun x y => by
          change B (r⁻¹ • g x) (r⁻¹ • g y) = B x y
          have h1 : B (r⁻¹ • g x) = r⁻¹ • B (g x) := map_smul B r⁻¹ (g x)
          have hbx := hb x y; dsimp only [Subgroup.coe_subtype, RingEquiv.refl_apply] at hbx
          rw [h1, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hbx, hr]
          field_simp [hr0]
        rw [← hgeq]
        refine ⟨L.toEquiv, ⟨L, hLiso, rfl⟩, fun v hv => ?_⟩
        have hgv : g v ≠ 0 := GammaL_apply_ne_zero ⟨g, ⟨RingEquiv.refl K, hadd, hsmul⟩⟩ hv
        have hLv : L.toEquiv v ≠ 0 := fun h0 => hgv ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hr0))
        exact ⟨hLv, (Projectivization.mk_eq_mk_iff K (g v) (L.toEquiv v) hgv hLv).2
          ⟨Units.mk0 r hr0, by simp [L, Units.smul_def, smul_smul, mul_inv_cancel₀ hr0]⟩⟩
      have he2 : 2 ≤ D.e := by
        by_contra he1; have heq1 : D.e = 1 := by have := G.he; omega
        exact hnot_pgl ((pGammaL_eq_pGL_of_e_eq_one (p := D.p) (d := D.d) heq1) ▸
          PGammaSp_le_PGammaL B ((PGammaSp K V B).mul_mem ((PGammaSp K V B).inv_mem hτ₂) hτ₁))
      obtain ⟨P, hP_eq⟩ := ‹2 ≤ D.e → _› he2
      subst hP_eq
      exact ⟨P, List.mem_cons_self, hfr_sep P List.mem_cons_self τ₁ τ₂
        (PGammaSp_le_PGammaL B hτ₁) (PGammaSp_le_PGammaL B hτ₂) hnot_pgl σ_M₁ σ_M₂ hm₁ hm₂⟩
    · have hp2b : (D.p == 2) = false := beq_false_of_ne hp2
      simp only [hp2b, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
      cases htr : (paPSpOddTrilinInvP f a (identityVarSLPs f.natDegree)
          (spTrilinTuplesM D G.hMleN true) (spTrilinTuplesM D G.hMleN false)).run O with
      | none => rw [htr] at hrun; simp at hrun
      | some jSim =>
        rw [htr] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
        obtain ⟨_, _, _, _, _, ws, hev_j, hinv_j, hswap_j, hne_j, hnz_j⟩ :=
          paPSpOddTrilinInvP_sound hO hg htr
        have hid_get : ∀ i : Fin f.natDegree,
            ((identityVarSLPs f.natDegree).getD i.1 ⟨[]⟩) = ⟨[.var i]⟩ := fun i => by
          simp [identityVarSLPs]
        have hpts_perm : ∀ (π : Perm (Fin f.natDegree)) (x : Fin f.natDegree → ℂ) (i : Fin f.natDegree),
            ((identityVarSLPs f.natDegree).getD i.1 ⟨[]⟩).eval (fun k => x (π k)) =
              ((identityVarSLPs f.natDegree).getD (π i).1 ⟨[]⟩).eval x := fun π x i => by
          rw [hid_get i, hid_get (π i), eval_var_slp, eval_var_slp]
        have hspec_sp := G.hKindSpec; rw [hk] at hspec_sp; dsimp only at hspec_sp
        obtain ⟨_, _, _, hBalt, hBnd, _⟩ := hspec_sp
        refine ⟨fun P hP σ_M hσM x => ?_, ?_⟩
        · rcases List.mem_append.1 hP with hP_fr | hP_j
          · exact hfr_inv P hP_fr σ_M (pullbackS_mono G hPSp_le_PGL hσM) x
          · rw [List.mem_singleton.1 hP_j]
            obtain ⟨τ, hτ_Sp, hm⟩ := hσM
            have hτ_GSp : τ ∈ PGammaSp K V B := by
              obtain ⟨g, hg_sp, hact⟩ := hτ_Sp
              exact ⟨g, Sp_le_GammaSp B hg_sp, hact⟩
            obtain ⟨g, σ, μ, hμ0, hadd, hsmul, hb, ⟨hgGL, hg_eq⟩, hsq_inv, _⟩ :=
              sp_trilin_similitude_action G hk hdeg hτ_GSp σ_M hm
            have hμ_sq : IsSquare μ := by
              have hL_pgl : projHom K V ⟨g, hgGL⟩ ∈ PGL K V := by
                rw [hg_eq]; exact hPSp_le_PGL hτ_Sp
              rw [PSp, projImage_eq_map (Sp K V B) ((Sp_le_GLV K V B).trans (GLV_le_GammaL K V))] at hτ_Sp
              obtain ⟨L_sp, hL_sp, hL_eq⟩ := hτ_Sp
              have hd2 : 2 ≤ D.d := by have := G.hd9; omega
              obtain ⟨hσ_id, _⟩ := gammaL_sigma_eq_refl_of_projHom_mem_PGL hd2 ⟨g, hgGL⟩ σ hadd hsmul hL_pgl
              subst hσ_id
              dsimp only [Subgroup.coe_subtype] at hadd hsmul hb
              obtain ⟨L, hLiso, hLg⟩ := hL_sp
              have hL_act : ∀ v : V, ∀ hv : v ≠ 0, ∃ c : Kˣ, (c : K) • L v = g v := fun v hv => by
                have hgv : g v ≠ 0 := GammaL_apply_ne_zero ⟨g, hgGL⟩ hv
                have hLv : L v ≠ 0 := fun h0 => hv (L.injective (h0.trans (map_zero L).symm))
                have hmk : Projectivization.mk K (g v) hgv = Projectivization.mk K (L v) hLv := by
                  have h1 : projHom K V L_sp (Projectivization.mk K v hv) = Projectivization.mk K (L v) hLv := by
                    have hLc : (L_sp : Perm V) = L.toEquiv := hLg.symm
                    change Projectivization.mk K ((L_sp : Perm V) v) _ = _
                    congr 1; simp [hLc]
                  rw [← h1, hL_eq, ← hg_eq]; rfl
                exact (Projectivization.mk_eq_mk_iff K (g v) (L v) hgv hLv).1 hmk
              obtain ⟨x₀, y₀, hxy0⟩ : ∃ x₀ y₀ : V, B x₀ y₀ ≠ 0 := by
                by_contra h0; push Not at h0
                have hx₀ : (Pi.single ⟨0, by have := G.hd9; omega⟩ (1 : K) : V) ≠ 0 := fun h => by
                  have h00 := congrFun h ⟨0, by have := G.hd9; omega⟩
                  rw [Pi.single_eq_same] at h00; exact one_ne_zero h00
                exact hx₀ (hBnd.1 _ fun y => h0 _ y)
              have hx₀ : x₀ ≠ 0 := fun h0 => hxy0 (by rw [h0, map_zero, LinearMap.zero_apply])
              have hy₀ : y₀ ≠ 0 := fun h0 => hxy0 (by rw [h0, map_zero])
              obtain ⟨cx, hcx⟩ := hL_act x₀ hx₀
              obtain ⟨cy, hcy⟩ := hL_act y₀ hy₀
              have hxpy : x₀ + y₀ ≠ 0 := fun h0 => hxy0 (by
                have h1 := congrArg (B x₀) h0
                rw [map_add, map_zero, hBalt x₀, zero_add] at h1
                exact h1)
              obtain ⟨cxy, hcxy⟩ := hL_act (x₀ + y₀) hxpy
              have hLIxy : LinearIndependent K ![L x₀, L y₀] := by
                have hLI0 : LinearIndependent K ![x₀, y₀] := by
                  rw [Fintype.linearIndependent_iff]; intro f hf; rw [Fin.sum_univ_two] at hf
                  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
                  have hBx : f 1 * B x₀ y₀ = 0 := by
                    have := congrArg (B x₀) hf; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
                      hBalt x₀, mul_zero, zero_add, map_zero] at this; exact this
                  have hBy : f 0 * B x₀ y₀ = 0 := by
                    have := congrArg (B · y₀) hf; rw [map_add, LinearMap.add_apply, map_smul, map_smul,
                      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                      hBalt y₀, mul_zero, add_zero, map_zero, LinearMap.zero_apply] at this; exact this
                  intro i; fin_cases i
                  · exact (mul_eq_zero.1 hBy).resolve_right hxy0
                  · exact (mul_eq_zero.1 hBx).resolve_right hxy0
                have heq : ![L x₀, L y₀] = L.toLinearMap ∘ ![x₀, y₀] := by ext i k; fin_cases i <;> rfl
                rw [heq]; exact hLI0.map' L.toLinearMap L.ker
              have hsum_L : ((cxy : K) - cx) • L x₀ + ((cxy : K) - cy) • L y₀ = 0 := by
                have h1 : (cxy : K) • (L x₀ + L y₀) = (cx : K) • L x₀ + (cy : K) • L y₀ := by
                  rw [← L.map_add, hcxy, hadd, ← hcx, ← hcy]
                ext k
                have h1k := congrFun h1 k
                change ((cxy : K) - cx) * L x₀ k + ((cxy : K) - cy) * L y₀ k = 0
                have h1k' : (cxy : K) * (L x₀ k + L y₀ k) = (cx : K) * L x₀ k + (cy : K) * L y₀ k := h1k
                linear_combination h1k'
              have hL0 := Fintype.linearIndependent_iff.1 hLIxy ![(cxy : K) - cx, (cxy : K) - cy]
                (by rw [Fin.sum_univ_two]; exact hsum_L)
              have hcx_eq : (cx : K) = cxy := (sub_eq_zero.1 (by simpa using hL0 0)).symm
              have hcy_eq : (cy : K) = cxy := (sub_eq_zero.1 (by simpa using hL0 1)).symm
              have hB_eq : μ * B x₀ y₀ = (cxy : K) ^ 2 * B x₀ y₀ := by
                calc μ * B x₀ y₀ = B (g x₀) (g y₀) := by simpa using (hb x₀ y₀).symm
                  _ = B ((cx : K) • L x₀) ((cy : K) • L y₀) := by rw [hcx, hcy]
                  _ = (cx : K) * cy * B (L x₀) (L y₀) := by
                    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]; ring
                  _ = (cxy : K) ^ 2 * B x₀ y₀ := by rw [hcx_eq, hcy_eq, hLiso x₀ y₀, sq]
              exact ⟨cxy, by rw [← sq]; exact mul_right_cancel₀ hxy0 hB_eq⟩
            exact (SLP.eval_relabel jSim _ x).trans (hinv_j ℂ x (Equiv.permCongr (finCongr hdeg).symm σ_M)
              (Equiv.permCongr (finCongr hdeg).symm σ_M) (hpts_perm _ x) (hsq_inv hμ_sq).1 (hsq_inv hμ_sq).2)
        · intro τ₁ τ₂ hτ₁ hτ₂ hnot_sp σ_M₁ σ_M₂ hm₁ hm₂
          by_cases hpgl : τ₂⁻¹ * τ₁ ∈ PGL K V
          · obtain ⟨g₁, σ₁, μ₁, hμ₁0, hadd₁, hsmul₁, hb₁, ⟨hg₁GL, hg₁_eq⟩, hsq₁_inv, hsq₁_swap⟩ :=
              sp_trilin_similitude_action G hk hdeg hτ₁ σ_M₁ hm₁
            obtain ⟨g₂, σ₂, μ₂, hμ₂0, hadd₂, hsmul₂, hb₂, ⟨hg₂GL, hg₂_eq⟩, hsq₂_inv, hsq₂_swap⟩ :=
              sp_trilin_similitude_action G hk hdeg hτ₂ σ_M₂ hm₂
            have hd2 : 2 ≤ D.d := by have := G.hd9; omega
            let g : GammaL K V := ⟨g₂, hg₂GL⟩⁻¹ * ⟨g₁, hg₁GL⟩
            have hadd_g : ∀ x y, (g : Perm V) (x + y) = (g : Perm V) x + (g : Perm V) y := fun x y =>
              g₂.injective (by simp [g, hadd₁, hadd₂])
            have hsmul_g : ∀ (a : K) x, (g : Perm V) (a • x) = (σ₁.trans σ₂.symm) a • (g : Perm V) x := fun a x =>
              g₂.injective (by simp [g, hsmul₁, hsmul₂])
            have hproj_g : projHom K V g = τ₂⁻¹ * τ₁ := by
              dsimp only [g]
              rw [MonoidHom.map_mul, MonoidHom.map_inv, hg₁_eq, hg₂_eq]
            obtain ⟨hσ_eq, hg_GLV⟩ := gammaL_sigma_eq_refl_of_projHom_mem_PGL hd2 g (σ₁.trans σ₂.symm)
              hadd_g hsmul_g (by rwa [hproj_g])
            let μ : K := σ₂.symm (μ₂⁻¹ * μ₁)
            have hμ0 : μ ≠ 0 := by simp [μ, hμ₁0, hμ₂0]
            have hB_g' : ∀ x y, B ((g : Perm V) x) ((g : Perm V) y) = μ * B x y := fun x y => by
              have h1 : B (g₁ x) (g₁ y) = μ₂ * σ₂ (B ((g : Perm V) x) ((g : Perm V) y)) := by
                simpa [g, Perm.mul_apply] using hb₂ ((g : Perm V) x) ((g : Perm V) y)
              rw [hb₁ x y] at h1
              have h2 := congrArg σ₂.symm h1
              have hσ12 : ∀ z : K, σ₂.symm (σ₁ z) = z := fun z =>
                congrArg (fun f : K ≃+* K => f z) hσ_eq
              simp only [map_mul, RingEquiv.symm_apply_apply, hσ12] at h2
              have h3 : σ₂.symm μ₁ * B x y = σ₂.symm μ₂ * B ((g : Perm V) x) ((g : Perm V) y) := h2
              have hμ₂' : σ₂.symm μ₂ ≠ 0 := by simpa using hμ₂0
              calc B ((g : Perm V) x) ((g : Perm V) y)
                  = (σ₂.symm μ₂)⁻¹ * (σ₂.symm μ₂ * B ((g : Perm V) x) ((g : Perm V) y)) := by
                    field_simp [hμ₂']
                _ = (σ₂.symm μ₂)⁻¹ * (σ₂.symm μ₁ * B x y) := by rw [← h3]
                _ = μ * B x y := by simp only [μ, map_mul, map_inv₀, mul_assoc]
            have hnsq_μ : ¬ IsSquare μ := by
              rintro ⟨r, hr⟩
              apply hnot_sp
              have hr0 : r ≠ 0 := fun h0 => hμ0 (by rw [hr, h0, mul_zero])
              let L : V ≃ₗ[K] V :=
                { toFun := fun v => r⁻¹ • (g : Perm V) v
                  invFun := fun v => (g : Perm V)⁻¹ (r • v)
                  left_inv := fun v => by simp [smul_smul, hr0]
                  right_inv := fun v => by simp [smul_smul, hr0]
                  map_add' := fun x y => by simp [hadd_g, smul_add]
                  map_smul' := fun c x => by
                    dsimp only [RingHom.id_apply]
                    have h := hsmul_g c x; rw [hσ_eq] at h
                    change r⁻¹ • (g : Perm V) (c • x) = (RingEquiv.refl K) c • (r⁻¹ • (g : Perm V) x)
                    rw [h]; exact smul_comm r⁻¹ c _ }
              have hLiso : ∀ x y, B (L x) (L y) = B x y := fun x y => by
                change B (r⁻¹ • (g : Perm V) x) (r⁻¹ • (g : Perm V) y) = B x y
                have h1 : B (r⁻¹ • (g : Perm V) x) = r⁻¹ • B ((g : Perm V) x) := map_smul B r⁻¹ _
                rw [h1, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, hB_g' x y, hr]
                field_simp [hr0]
              rw [← hproj_g]
              refine ⟨L.toEquiv, ⟨L, hLiso, rfl⟩, fun v hv => ?_⟩
              have hgv : (g : Perm V) v ≠ 0 := GammaL_apply_ne_zero g hv
              have hLv : L.toEquiv v ≠ 0 := fun h0 => hgv ((smul_eq_zero.1 h0).resolve_left (inv_ne_zero hr0))
              exact ⟨hLv, (Projectivization.mk_eq_mk_iff K ((g : Perm V) v) (L.toEquiv v) hgv hLv).2
                ⟨Units.mk0 r hr0, by simp [L, Units.smul_def, smul_smul, mul_inv_cancel₀ hr0]⟩⟩
            have hnsq_div : ¬ IsSquare (μ₂⁻¹ * μ₁) := fun ⟨r, hr⟩ =>
              hnsq_μ ⟨σ₂.symm r, by rw [← map_mul, ← hr]⟩
            have hdiff_sq : ¬ (IsSquare μ₁ ↔ IsSquare μ₂) :=
              fun hiff => hnsq_div ((finiteField_isSquare_div_iff hμ₁0 hμ₂0).2 hiff)
            have hj_mem : jSim ∈ eFrob ++ [jSim] := by simp
            refine ⟨jSim, hj_mem, ?_⟩
            set π₁ := Equiv.permCongr (finCongr hdeg).symm σ_M₁
            set π₂ := Equiv.permCongr (finCongr hdeg).symm σ_M₂
            have hj_nz : jSim.eval (fun i => (ℓ_M i : ℂ)) ≠ 0 := by
              rw [hev_j ℂ (fun i => (ℓ_M i : ℂ))]
              have hid : (fun i : Fin f.natDegree => ((identityVarSLPs f.natDegree).getD i.1 ⟨[]⟩).eval
                  (fun k => (ℓ_M k : ℂ))) = fun i => (ℓ_M i : ℂ) := by
                ext i; rw [hid_get i, eval_var_slp]
              rw [hid]; exact sub_ne_zero.2 hne_j
            by_cases h1 : IsSquare μ₁
            · have h2 : ¬ IsSquare μ₂ := fun h2 => hdiff_sq ⟨fun _ => h2, fun _ => h1⟩
              have ev1 := hinv_j ℂ (fun i => (ℓ_M i : ℂ)) π₁ π₁ (hpts_perm π₁ (fun i => (ℓ_M i : ℂ))) (hsq₁_inv h1).1 (hsq₁_inv h1).2
              have ev2 := hswap_j ℂ (fun i => (ℓ_M i : ℂ)) π₂ π₂ (hpts_perm π₂ (fun i => (ℓ_M i : ℂ))) (hsq₂_swap h2).1 (hsq₂_swap h2).2
              change (jSim.relabel π₁).eval (fun i => (ℓ_M i : ℂ)) ≠
                (jSim.relabel π₂).eval (fun i => (ℓ_M i : ℂ))
              simp only [SLP.eval_relabel, Function.comp_def]
              rw [ev1, ev2]
              intro heq; apply hj_nz
              have : (2 : ℂ) * jSim.eval (fun i => (ℓ_M i : ℂ)) = 0 := by linear_combination heq
              exact (mul_eq_zero.1 this).resolve_left (by norm_num)
            · have h2 : IsSquare μ₂ := by_contra fun hn2 => hdiff_sq ⟨fun h => absurd h h1, fun h => absurd h hn2⟩
              have ev1 := hswap_j ℂ (fun i => (ℓ_M i : ℂ)) π₁ π₁ (hpts_perm π₁ (fun i => (ℓ_M i : ℂ))) (hsq₁_swap h1).1 (hsq₁_swap h1).2
              have ev2 := hinv_j ℂ (fun i => (ℓ_M i : ℂ)) π₂ π₂ (hpts_perm π₂ (fun i => (ℓ_M i : ℂ))) (hsq₂_inv h2).1 (hsq₂_inv h2).2
              change (jSim.relabel π₁).eval (fun i => (ℓ_M i : ℂ)) ≠
                (jSim.relabel π₂).eval (fun i => (ℓ_M i : ℂ))
              simp only [SLP.eval_relabel, Function.comp_def]
              rw [ev1, ev2]
              intro heq; apply hj_nz
              have : (2 : ℂ) * jSim.eval (fun i => (ℓ_M i : ℂ)) = 0 := by linear_combination -heq
              exact (mul_eq_zero.1 this).resolve_left (by norm_num)
          · have he2 : 2 ≤ D.e := by
              by_contra he1; have heq1 : D.e = 1 := by have := G.he; omega
              exact hpgl ((pGammaL_eq_pGL_of_e_eq_one (p := D.p) (d := D.d) heq1) ▸
                PGammaSp_le_PGammaL B ((PGammaSp K V B).mul_mem ((PGammaSp K V B).inv_mem hτ₂) hτ₁))
            obtain ⟨P, hP⟩ := ‹2 ≤ D.e → _› he2
            exact ⟨P, by simp [hP], hfr_sep P (by simp [hP]) τ₁ τ₂
              (PGammaSp_le_PGammaL B hτ₁) (PGammaSp_le_PGammaL B hτ₂) hpgl σ_M₁ σ_M₂ hm₁ hm₂⟩

theorem g4SepSpP_complete {O : GOracle} (hO : Level0Spec O)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hk : D.kind = .sp)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ_M : Labelling f} (hg : GoodInput f a ℓ_M)
    (hdeg : f.natDegree = M)
    (hM_gal : ∀ σ ∈ GalLab f ℓ_M,
      let _ : Fact D.p.Prime := G.hp
      let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
      ∃ σ_M ∈ pullbackS G (PGammaSp (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) B),
        σ = Equiv.permCongr (finCongr hdeg).symm σ_M) :
    ∃ yBase, (g4SepSpP f a D G.hMleN hdeg).run O = some yBase := by
  let _ := G.hp
  have : NeZero D.d := ⟨by have := G.hd9; omega⟩
  unfold g4SepSpP
  rw [Prog.run_bind]
  have hM_pgl : ∀ σ ∈ GalLab f ℓ_M, ∃ σ_M ∈ pullbackS G (PGammaL _ _),
      σ = Equiv.permCongr (finCongr hdeg).symm σ_M := fun σ hσ => by
    obtain ⟨σ_M, hσM, rfl⟩ := hM_gal σ hσ
    exact ⟨σ_M, pullbackS_mono G (PGammaSp_le_PGammaL _) hσM, rfl⟩
  obtain ⟨eFrob, hfrob⟩ := g4FrobCross4SepP_complete hO G hg hdeg hM_pgl
  rw [hfrob]; dsimp only
  by_cases hp2 : D.p = 2
  · simp [hp2]
  · simp only [beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    obtain ⟨hPne, hMne, hnePM⟩ := spTrilin_nonempty_and_disjoint G hk hp2 hdeg
    have hgal_tr : ∀ σ ∈ GalLab f ℓ_M, TupleFamilyStable
        [col3ToFinTuples f.natDegree (spTrilinTuplesM D G.hMleN true),
         col3ToFinTuples f.natDegree (spTrilinTuplesM D G.hMleN false), []] σ := by
      intro σ hσ
      obtain ⟨σ_M, ⟨τ, hτ_GSp, hm⟩, rfl⟩ := hM_gal σ hσ
      obtain ⟨_, _, μ, _, _, _, _, _, hsq_inv, hsq_swap⟩ :=
        sp_trilin_similitude_action G hk hdeg hτ_GSp σ_M hm
      set SP := col3ToFinTuples f.natDegree (spTrilinTuplesM D G.hMleN true)
      set SM := col3ToFinTuples f.natDegree (spTrilinTuplesM D G.hMleN false)
      set π := Equiv.permCongr (finCongr hdeg).symm σ_M
      intro S hS
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
      by_cases hμs : IsSquare μ
      · obtain ⟨hi1, hi2⟩ := hsq_inv hμs
        rcases hS with rfl | rfl | rfl
        · exact ⟨SP, List.mem_cons_self, fun u => (hi1 u)⟩
        · exact ⟨SM, List.mem_cons_of_mem _ List.mem_cons_self, fun u => (hi2 u)⟩
        · exact ⟨[], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ => by simp⟩
      · obtain ⟨hs1, hs2⟩ := hsq_swap hμs
        rcases hS with rfl | rfl | rfl
        · exact ⟨SM, List.mem_cons_of_mem _ List.mem_cons_self, fun u => (hs1 u)⟩
        · exact ⟨SP, List.mem_cons_self, fun u => (hs2 u)⟩
        · exact ⟨[], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun _ => by simp⟩
    obtain ⟨jSim, hjSim⟩ := paPSpOddTrilinInvP_complete hO hg (identityVarSLPs f.natDegree)
      (spTrilinTuplesM D G.hMleN true) (spTrilinTuplesM D G.hMleN false) hPne hMne hnePM hgal_tr
    rw [hjSim]
    exact ⟨_, rfl⟩

theorem g4SepSpP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) {M : ℕ} (D : ProjPolarData M)
      (hM : M ≤ D.N_pg) (hdeg : f.natDegree = M), D.e ≤ f.natDegree →
      (g4SepSpP f a D hM hdeg).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfr, hKfr⟩ := g4FrobCross4SepP_cost hO hA
  obtain ⟨Ktr, hKtr⟩ := paPSpOddTrilinInvP_cost hO hA
    (B_t := fun X => X ^ 3) (B_pts := fun X => X) (by polyB_auto) polyB_id
  let Gfn : ℕ → ℕ := fun X => Kfr * (X + 2) ^ Kfr + Ktr * (X + 2) ^ Ktr
  obtain ⟨K, hK⟩ : PolyB Gfn := by dsimp only [Gfn]; polyB_auto
  dsimp only [Gfn] at hK
  refine ⟨K, fun f a M D hM hdeg he_le => ?_⟩
  set X := inSize f a with hX
  have hdeg_le : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hfr_cost := hKfr f a D hM hdeg he_le
  have hkb := hK X
  rw [← hX] at hfr_cost
  unfold g4SepSpP
  rw [Prog.cost_bind]
  cases hfrob : (g4FrobCross4SepP f a D hM hdeg).run O with
  | none => simp only [Prog.cost_pure']; omega
  | some eFrob =>
    simp only
    by_cases hp2 : D.p = 2
    · simp only [beq_iff_eq.2 hp2, ↓reduceIte, Prog.cost_pure']; omega
    · simp only [beq_false_of_ne hp2, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      have hlen_p : (spTrilinTuplesM D hM true).length ≤ X ^ 3 :=
        (spTrilinTuplesM_length_le D hM true).trans (by rw [← hdeg]; exact Nat.pow_le_pow_left hdeg_le 3)
      have hlen_m : (spTrilinTuplesM D hM false).length ≤ X ^ 3 :=
        (spTrilinTuplesM_length_le D hM false).trans (by rw [← hdeg]; exact Nat.pow_le_pow_left hdeg_le 3)
      have hpts_sz : ((identityVarSLPs f.natDegree).map SLP.size).sum ≤ X := by
        have h1 : ((identityVarSLPs f.natDegree).map SLP.size).sum ≤ f.natDegree * 1 := by
          have := List.sum_le_length_nsmul ((identityVarSLPs f.natDegree).map SLP.size) 1 fun s hs => by
            obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs
            obtain ⟨i, _, rfl⟩ := List.mem_map.1 hP
            simp [SLP.size, SLPGate.constBits]
          simpa [identityVarSLPs] using this
        omega
      have htr_cost := hKtr f a (identityVarSLPs f.natDegree)
        (spTrilinTuplesM D hM true) (spTrilinTuplesM D hM false) hlen_p hlen_m hpts_sz
      rw [← hX] at htr_cost
      cases htr : (paPSpOddTrilinInvP f a (identityVarSLPs f.natDegree)
          (spTrilinTuplesM D hM true) (spTrilinTuplesM D hM false)).run O <;>
        simp only [Prog.cost_pure'] <;> omega

end Proofs

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

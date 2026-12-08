import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Outer.Cocycle
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Outer.Helpers

/-!
# `F3.cl b = 1` Affine Outer Solver (`PhaseC_HA/F3ClB1Outer.lean`)

Exports `unitaryOuterP_{sound,complete,cost}`, `orthOddOuterP_{sound,complete,cost}`,
`orthEvenOuterP_{sound,complete,cost}`, and `f3ClB1OuterCoreP_isHABranchQRHFreeAlg_of_dickson`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement

noncomputable section

section MainOuter

private lemma ffPrimGen?_rho_ne_zero {q p fDeg : ℕ} [Fact p.Prime] {ops : FFOps q} (ρ : Fin q ≃ GaloisField p fDeg)
    (h0 : ρ ops.zero = 0) {ζ : Fin q} (hζc : ffPrimGen? q ops = some ζ) : ρ ζ ≠ 0 := by
  intro hz
  have hp := List.find?_some hζc
  simp only [Bool.and_eq_true, bne_iff_ne] at hp
  exact hp.1.1 (ρ.injective (hz.trans h0.symm))

private lemma lineEvalFactor_map {n : ℕ} (x : Fin n → ℂ) (u : ℕ) (ζ : ℂ) (g : Fin n → Fin n) (P : List (Fin n)) :
    lineEvalFactor x u ζ (P.map g) = lineEvalFactor (x ∘ g) u ζ P := by
  dsimp only [lineEvalFactor]
  suffices ∀ off, ((P.map g).zipIdx off |>.map fun p => ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : ℂ) ^ e * (x p.1) ^ e).sum =
      (P.zipIdx off |>.map fun p => ζ ^ p.2 * ∑ e ∈ Finset.range n, (u : ℂ) ^ e * (x (g p.1)) ^ e).sum from this 0
  induction P with
  | nil => intro off; simp
  | cons a P ih => intro off; simp [List.zipIdx_cons, ih (off + 1)]

private lemma exists_nonzero_lineEval_u {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    (ha0 : 1 ≤ M.a0) {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x)
    (rc : List (Perm (Fin n))) (hrc1 : (1 : Perm (Fin n)) ∈ rc)
    (x : Fin n → ℂ) (hx : Function.Injective x) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.q - 1)) :
    ∃ u₀ < rc.length * ((projLineReps M ζ).map Prod.snd).length * n + 1,
      ∀ g0 ∈ rc, (((projLineReps M ζ).map Prod.snd).map (lineEvalFactor (x ∘ ⇑g0) u₀ ξ)).prod ≠ 0 := by
  let linesPV := (projLineReps M ζ).map Prod.snd
  have hps := projLineReps_spec hf hq M hqa ρ h0 h1 hmul ι hι hUn hζ0 hζ
  have hlines_nd : ∀ P ∈ linesPV, P.length = M.q - 1 ∧ P.Nodup := fun P hP => by
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP
    exact ⟨(hps.2.1 sp.1 sp.2 hsp).2.1, (hps.2.1 sp.1 sp.2 hsp).2.2.1⟩
  have hlines_ne : linesPV ≠ [] := by
    let _ : Nonempty (Fin M.a0) := ⟨⟨0, by omega⟩⟩
    obtain ⟨sp, ⟨hsp, _⟩, _⟩ := hps.2.2 (fun _ => (1 : GaloisField p fDeg))
      (fun h => one_ne_zero (congrFun h ⟨0, by omega⟩))
    exact List.ne_nil_of_mem (List.mem_map.2 ⟨sp, hsp, rfl⟩)
  let allLines := rc.flatMap fun (g0 : Perm (Fin n)) => linesPV.map fun P => P.map ⇑g0
  have hall_ne : allLines ≠ [] := by
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil linesPV hlines_ne
    exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨1, hrc1, List.mem_map.2 ⟨P, hP, rfl⟩⟩)
  have hall_len : ∀ P ∈ allLines, P.length = M.q - 1 ∧ P.Nodup := by
    intro P hP
    obtain ⟨g0, _, Q, hQ, rfl⟩ := by simpa [allLines] using hP
    exact ⟨(List.length_map g0).trans (hlines_nd Q hQ).1, (hlines_nd Q hQ).2.map g0.injective⟩
  have hm : 1 ≤ M.q - 1 := by
    have hq2 : 2 ≤ M.q := by rw [hqa, hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    omega
  obtain ⟨u₀, hu₀_le, hu₀_all⟩ := fThetaCycSLPP_exists_nonzero_prod_u hm allLines hall_ne hall_len x hx hξ
  have hlen_all : allLines.length = rc.length * linesPV.length := by
    simp [allLines, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨u₀, by rw [← hlen_all]; omega, fun g0 hg0 => List.prod_ne_zero fun hzero => ?_⟩
  obtain ⟨P, hP, hPz⟩ := List.mem_map.1 hzero
  rw [← lineEvalFactor_map x u₀ ξ g0 P] at hPz
  have hmem_all : P.map ⇑g0 ∈ allLines := List.mem_flatMap.2 ⟨g0, hg0, List.mem_map.2 ⟨P, hP, rfl⟩⟩
  exact hu₀_all (List.prod_eq_zero (List.mem_map.2 ⟨P.map ⇑g0, hmem_all, hPz⟩))

private lemma eq_zero_of_eq_neg_C {x : ℂ} (h : x = -x) : x = 0 := by
  rw [← mul_eq_zero_iff_right (two_ne_zero : (2 : ℂ) ≠ 0), mul_two, add_eq_zero_iff_eq_neg]
  exact h

private lemma frob_pow_inj (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    Function.Injective (fun y : K => y ^ (p ^ k)) := by
  induction k with
  | zero => intro a b hab; simpa using hab
  | succ k ih =>
    intro a b hab
    dsimp only at hab
    rw [pow_succ, pow_mul, pow_mul] at hab
    exact ih ((frobenius K p).injective hab)

private lemma lineEval_nz_of_scaling_hom (O : GOracle) {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x)
    {χ : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg) →* (GaloisField p fDeg)ˣ}
    (hcyc : ∀ g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg),
      ∃ (π : Perm (Fin (projLineReps M ζ).length)) (k : Fin (projLineReps M ζ).length → ℕ),
        (∏ a : Fin (projLineReps M ζ).length, (Units.mk0 (ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin (projLineReps M ζ).length) (r : Fin (M.q - 1))
          (h1' : r.1 < (projLineReps M ζ)[a.1].2.length)
          (h2' : (r.1 + k a) % (M.q - 1) < (projLineReps M ζ)[(π a).1].2.length),
          (ι.symm.permCongr g.1) ((projLineReps M ζ)[a.1].2[r.1]'h1') =
            (projLineReps M ζ)[(π a).1].2[(r.1 + k a) % (M.q - 1)]'h2')
    (u₀ : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.q - 1))
    (x : Fin n → ℂ) (hx_nz : (((projLineReps M ζ).map Prod.snd).map (lineEvalFactor x u₀ ξ)).prod ≠ 0)
    (g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) :
    (((projLineReps M ζ).map Prod.snd).map (lineEvalFactor (x ∘ ⇑(ι.symm.permCongr g.1)) u₀ ξ)).prod ≠ 0 := by
  let ps := projLineReps M ζ
  let linesPV := ps.map Prod.snd
  have hspec := projLineReps_spec hf hq M hqa ρ h0 h1 hmul ι hι hUn hζ0 hζ
  have hm : 1 ≤ M.q - 1 := by
    have hq2 : 2 ≤ M.q := by rw [hqa, hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
    omega
  have hlen : ∀ P ∈ linesPV, P.length = M.q - 1 := fun P hP => by
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP; exact (hspec.2.1 sp.1 sp.2 hsp).2.1
  obtain ⟨π, k, _, hact⟩ := hcyc g
  let π' : Perm (Fin linesPV.length) := (finCongr (List.length_map Prod.snd)).symm.permCongr π
  let k' : Fin linesPV.length → ℕ := k ∘ (finCongr (List.length_map Prod.snd))
  have hact' : ∀ (a : Fin linesPV.length) (r : Fin (M.q - 1)),
      (ι.symm.permCongr g.1) (linesPV[a.1][r.1]'(by rw [hlen _ (List.getElem_mem a.2)]; exact r.2)) =
        linesPV[(π' a).1][(r.1 + k' a) % (M.q - 1)]'(by rw [hlen _ (List.getElem_mem (π' a).2)]; exact Nat.mod_lt _ hm) := by
    intro a r
    let a0 : Fin ps.length := finCongr (List.length_map Prod.snd) a
    have h1' : r.1 < ps[a0.1].2.length := by
      rw [show ps[a0.1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem a0.2)).2.1]; exact r.2
    have h2' : (r.1 + k a0) % (M.q - 1) < ps[(π a0).1].2.length := by
      rw [show ps[(π a0).1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem (π a0).2)).2.1]
      exact Nat.mod_lt _ hm
    simpa [linesPV, a0, π', k'] using hact a0 r h1' h2'
  have hsc := (fThetaCycSLPP_scaling_hom O hm linesPV hlen u₀ hξ x (ι.symm.permCongr g.1) π' k' hact').1
  rw [fThetaCycSLPP_eval O hm linesPV u₀ hξ (x ∘ ⇑(ι.symm.permCongr g.1)),
      fThetaCycSLPP_eval O hm linesPV u₀ hξ x] at hsc
  intro hz
  rw [hz, mul_zero] at hsc
  exact hx_nz hsc.symm

theorem unitaryOuterP_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .unitary)
    {gens : List (Perm (Fin f.natDegree))} (hrun : (unitaryOuterP f a M).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkUnitaryCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  unfold unitaryOuterP at hrun
  cases hζc : ffPrimGen? M.q M.ops with
  | none => simp [hζc] at hrun
  | some ζ =>
    cases hu0c : ffUnitGen? M.q M.q0 M.ops M.frob with
    | none => simp [hζc, hu0c] at hrun
    | some u0 =>
      cases hesc : unitaryOrthoBasis? M with
      | none => simp [hζc, hu0c, hesc] at hrun
      | some es =>
        simp only [hζc, hu0c, hesc] at hrun
        cases hs0c : unitaryS0Gens? M ζ with
        | none => simp [hs0c] at hrun
        | some s0Gens =>
          cases hcosc : unitaryCosets? M es u0 with
          | none => simp [hs0c, hcosc] at hrun
          | some rcCos =>
            rcases rcCos with ⟨rc, cosetsA0⟩
            simp only [hs0c, hcosc, Prog.run_bind] at hrun
            cases hmsc : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
            | none => rw [hmsc] at hrun; simp at hrun
            | some ws =>
              rw [hmsc] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
              cases hfc : (findFThetaU_P f a M.q ((projLineReps M ζ).map Prod.snd) cosetsA0
                  ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1)
                  (rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1)).run O with
              | none => rw [hfc] at hrun; simp at hrun
              | some E0 =>
                rw [hfc] at hrun; dsimp only at hrun
                obtain ⟨ζ', hζ', hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
                rw [hζc] at hζ'; obtain ⟨rfl⟩ := Option.some.inj hζ'
                have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
                obtain ⟨u0', hu0', hu0_norm, hu0_gen⟩ := (unitary_norm_and_ker C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul C.hσ C.hσ2 C.hσne).2
                rw [hu0c] at hu0'; obtain ⟨rfl⟩ := Option.some.inj hu0'
                obtain ⟨u, _, rfl, _⟩ := findFThetaU_P_sound O M.q ((projLineReps M ζ).map Prod.snd) cosetsA0 _ _ hfc
                have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (SUV K V B) :=
                  ((unitaryS0Gens?_spec C hk hζ0 hζ_gen).2 s0Gens hs0c).2 hPrimLit
                obtain ⟨χ, hχ_act, _⟩ := projLineReps_cocycle C.hfDeg C.hq M rfl (by have := C.ha14; omega)
                  (by rw [C.hq, C.hf2]; calc 3 ≤ 2 ^ 2 := by decide
                    _ ≤ 2 ^ (2 * C.f0) := Nat.pow_le_pow_right (by decide) (by have := C.hf0; omega)
                    _ ≤ M.p ^ (2 * C.f0) := Nat.pow_le_pow_left hFact.out.two_le _)
                  C.ρ C.h0 C.h1 C.hadd C.hmul C.ι C.hι C.hUn hζ0 hζ_gen
                have hq3 : 3 ≤ M.q := by
                  rw [C.hq, C.hf2]; calc 3 ≤ 2 ^ 2 := by decide
                    _ ≤ 2 ^ (2 * C.f0) := Nat.pow_le_pow_right (by decide) (by have := C.hf0; omega)
                    _ ≤ M.p ^ (2 * C.f0) := Nat.pow_le_pow_left hFact.out.two_le _
                have hE0_inv : ∀ Q ∈ ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++
                    (fThetaCycSLPP f.natDegree (M.q - 1) ((projLineReps M ζ).map Prod.snd) u).run O,
                    ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x := fun Q hQ s hs x => by
                  rw [hS0_eq] at hs
                  rcases List.mem_append.1 hQ with hQm | hQf
                  · exact unitary_E_mult_inv C hk ws hQm hs x
                  · obtain ⟨s', hs', rfl⟩ := hs
                    have hχ1 : χ ⟨s', SLV_le_GLV K V hs'.2⟩ = 1 :=
                      projLineReps_cocycle_slv_triv C.hfDeg C.hq M rfl (by have := C.ha14; omega) hq3 χ hs'.2
                    exact fThetaCycSLPP_inv_of_chi_eq_one C.hfDeg C.hq M rfl hq3
                      C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn hζ0 hζ_gen
                      O u hχ_act ⟨s', SLV_le_GLV K V hs'.2⟩ hχ1 Q hQf x
                have hspec := unitary_affine_spec hPrimLit hg hV C hk hζ0 hζ_gen hesc hu0_norm hu0_gen hs0c hcosc hE0_inv
                exact solveAffineOuterK0P_sound hO hspec hrun

private lemma unitary_det_pow_q {f : ℤ[X]} {ℓ : Labelling f} {M : F3ClB1Model f.natDegree}
    [hFact : Fact M.p.Prime] (C : UnitaryCtx ℓ M) {u0 : Fin M.q}
    (hu0_norm : C.ρ u0 * C.σ (C.ρ u0) = 1)
    {djiL djjL : (Fin M.a0 → GaloisField M.p M.fDeg) ≃ₗ[GaloisField M.p M.fDeg] (Fin M.a0 → GaloisField M.p M.fDeg)}
    {ji jj : ℕ}
    (hji_det : LinearMap.det djiL.toLinearMap = (C.ρ u0) ^ ji)
    (hjj_det : LinearMap.det djjL.toLinearMap = (C.ρ u0) ^ jj) :
    (LinearEquiv.det (djiL⁻¹ * djjL)) ^ (M.q ^ (M.a0 - 1)) = LinearEquiv.det (djiL⁻¹ * djjL) := by
  let K := GaloisField M.p M.fDeg
  have hu0_ne0 : C.ρ u0 ≠ 0 := fun h => by rw [h, zero_mul] at hu0_norm; exact zero_ne_one hu0_norm
  let u0u : Kˣ := Units.mk0 (C.ρ u0) hu0_ne0
  have hdet_u : LinearEquiv.det (djiL⁻¹ * djjL) = u0u ^ (jj : ℤ) * u0u ^ (-(ji : ℤ)) := by
    apply Units.ext; simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [LinearEquiv.coe_det djiL, LinearEquiv.coe_det djjL, hji_det, hjj_det, mul_comm]
    simp [u0u, zpow_neg, zpow_natCast]
  have hord : u0u ^ (M.q0 + 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_add, pow_one]
    dsimp only [u0u]; simp only [Units.val_mk0]
    have hs := sigma_eq_pow_q0_of_hf2 C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul C.hσ2 C.hσne (C.ρ u0)
    rw [← hs, mul_comm]; exact hu0_norm
  have hpow_q : M.q ^ (M.a0 - 1) % (M.q0 + 1) = 1 := by
    have hqq0 : M.q = M.q0 * M.q0 := by rw [C.hq, C.hq0, C.hf2, two_mul, pow_add]
    have hq0_1 : 1 ≤ M.q0 := by rw [C.hq0]; exact Nat.one_le_pow _ _ hFact.out.pos
    have hq_mod : M.q % (M.q0 + 1) = 1 := by
      have : M.q0 * M.q0 = (M.q0 + 1) * (M.q0 - 1) + 1 := by zify [hq0_1]; ring
      rw [hqq0, this, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    clear hdet_u hord
    induction (M.a0 - 1) with
    | zero => rw [pow_zero]; exact Nat.mod_eq_of_lt (by omega)
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, hq_mod, one_mul]
      exact Nat.mod_eq_of_lt (by omega)
  have hord' : u0u ^ ((M.q0 + 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast]; exact hord
  have hdp : (LinearEquiv.det (djiL⁻¹ * djjL)) ^ (M.q0 + 1) = 1 := by
    rw [hdet_u, mul_pow]
    rw [← zpow_natCast (u0u ^ (jj : ℤ)), ← zpow_mul, mul_comm (jj : ℤ), zpow_mul, hord', one_zpow, one_mul]
    rw [← zpow_natCast (u0u ^ (-(ji : ℤ))), ← zpow_mul, mul_comm (-(ji : ℤ)), zpow_mul, hord', one_zpow]
  have hdiv : M.q ^ (M.a0 - 1) = (M.q0 + 1) * (M.q ^ (M.a0 - 1) / (M.q0 + 1)) + M.q ^ (M.a0 - 1) % (M.q0 + 1) :=
    (Nat.div_add_mod _ _).symm
  rw [hdiv, pow_add, pow_mul, hdp, one_pow, one_mul, hpow_q, pow_one]

theorem unitaryOuterP_complete {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .unitary) :
    ∃ gens, (unitaryOuterP f a M).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkUnitaryCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let B := hermFormOfMat C.σ C.ρ M.hMat
  obtain ⟨ζ, hζc, hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
  have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
  obtain ⟨u0, hu0c, hu0_norm, hu0_gen⟩ := (unitary_norm_and_ker C.hf0 C.hf2 C.hq C.hq0 C.ρ C.h0 C.h1 C.hadd C.hmul C.hσ C.hσ2 C.hσne).2
  obtain ⟨es, hesc⟩ := (unitaryOrthoBasis?_spec C).1
  obtain ⟨s0Gens, hs0c⟩ := (unitaryS0Gens?_spec C hk hζ0 hζ_gen).1
  obtain ⟨⟨rc, cosetsA0⟩, hcosc⟩ := (unitaryCosets?_spec C hesc hu0_norm hu0_gen).1
  obtain ⟨ws, hmsc, _, _, hws_sep⟩ := formFamAndPairs_unitary_spec hO hg hV hk
  have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (SUV K V B) :=
    ((unitaryS0Gens?_spec C hk hζ0 hζ_gen).2 s0Gens hs0c).2 hPrimLit
  have hcos_sp := (unitaryCosets?_spec C hesc hu0_norm hu0_gen).2 rc cosetsA0 hcosc
  have hq3 : 3 ≤ M.q := by
    rw [C.hq, C.hf2]; calc 3 ≤ 2 ^ 2 := by decide
      _ ≤ 2 ^ (2 * C.f0) := Nat.pow_le_pow_right (by decide) (by have := C.hf0; omega)
      _ ≤ M.p ^ (2 * C.f0) := Nat.pow_le_pow_left hFact.out.two_le _
  let linesPV := (projLineReps M ζ).map Prod.snd
  let ξ := Complex.exp (2 * Real.pi * Complex.I / ((M.q - 1 : ℕ) : ℂ))
  have hξ : IsPrimitiveRoot ξ (M.q - 1) := Complex.isPrimitiveRoot_exp (M.q - 1) (by omega)
  obtain ⟨u₀, hu₀_lt, hu₀_nz⟩ := exists_nonzero_lineEval_u C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
    (by have := C.ha14; omega) hζ0 hζ_gen rc hcos_sp.2.2.1 (fun i => (ℓ i : ℂ))
    (fun i j hij => ℓ.injective (Subtype.ext hij)) hξ
  let E_mult := (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1
  let Fu := (fThetaCycSLPP f.natDegree (M.q - 1) linesPV u₀).run O
  obtain ⟨χ, hχ_act, hχ_det⟩ := projLineReps_cocycle C.hfDeg C.hq M rfl (by have := C.ha14; omega) hq3
    C.ρ C.h0 C.h1 C.hadd C.hmul C.ι C.hι C.hUn hζ0 hζ_gen
  have h_inv_at : ∀ (u' : ℕ) (Q : SLP f.natDegree), Q ∈ E_mult ++ (fThetaCycSLPP f.natDegree (M.q - 1) linesPV u').run O →
      ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x := fun u' Q hQ s hs x => by
    rw [hS0_eq] at hs
    rcases List.mem_append.1 hQ with hQm | hQf
    · exact unitary_E_mult_inv C hk ws hQm hs x
    · obtain ⟨s', hs', rfl⟩ := hs
      have hχ1 : χ ⟨s', SLV_le_GLV K V hs'.2⟩ = 1 :=
        projLineReps_cocycle_slv_triv C.hfDeg C.hq M rfl (by have := C.ha14; omega) hq3 χ hs'.2
      exact fThetaCycSLPP_inv_of_chi_eq_one C.hfDeg C.hq M rfl hq3
        C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn hζ0 hζ_gen
        O u' hχ_act ⟨s', SLV_le_GLV K V hs'.2⟩ hχ1 Q hQf x
  have hspec0 := unitary_affine_spec hPrimLit hg hV C hk hζ0 hζ_gen hesc hu0_norm hu0_gen hs0c hcosc (h_inv_at u₀)
  have hconj : ∀ Q ∈ E_mult ++ Fu, ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
      R.card ≤ f.natDegree * cosetsA0.length ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q * (polySize f + 2))) ∧
      ∀ σ ∈ cosetsA0, slpVal ℓ (Q.relabel ⇑σ) ∈ R := fun Q hQ =>
    conjClosed_of_galLab_closed hg M.origin M.gensV hspec0.vTrans_le hspec0.vTrans_trans
      (genGroup s0Gens) (Geometry.tr C.ι.symm (GammaUV K V B)) hspec0.g0_le_a0 cosetsA0
      hspec0.coset_mem hspec0.coset_cover Q (h_inv_at u₀ Q hQ)
  have hsep : ∀ i j : Fin cosetsA0.length, i ≠ j → ∃ Q ∈ E_mult ++ Fu,
      slpVal ℓ (Q.relabel ⇑(cosetsA0[i.1]'i.2)) ≠ slpVal ℓ (Q.relabel ⇑(cosetsA0[j.1]'j.2)) := fun i j hij => by
    obtain ⟨g0i, hg0i, ji, djiL, hji_lt, hji_GUV, hji_det, hci_eq, huniq_ij⟩ := hcos_sp.2.2.2.2.2.2.2.2.2 i
    obtain ⟨g0j, hg0j, jj, djjL, hjj_lt, hjj_GUV, hjj_det, hcj_eq, _⟩ := hcos_sp.2.2.2.2.2.2.2.2.2 j
    obtain ⟨ri, lami, hri_lt, hlami0, hBi⟩ := (hcos_sp.2.2.2.1 g0i hg0i).2.2
    obtain ⟨rj, lamj, hrj_lt, hlamj0, hBj⟩ := (hcos_sp.2.2.2.1 g0j hg0j).2.2
    by_cases hgg : g0i = g0j
    · subst hgg
      have hjj_ne : ji ≠ jj := ((huniq_ij j hij g0i hg0i jj djjL hjj_lt hjj_GUV hjj_det hcj_eq).resolve_left (not_not.2 rfl)).2
      let D : V ≃ₗ[K] V := djiL⁻¹ * djjL
      have hD_eq : (cosetsA0[i.1]'i.2)⁻¹ * cosetsA0[j.1]'j.2 = C.ι.symm.permCongr D.toEquiv := by
        change (cosetsA0.get i)⁻¹ * cosetsA0.get j = _
        rw [hci_eq, hcj_eq]; simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [show (C.ι.symm.permCongr djiL.toEquiv)⁻¹ = C.ι.symm.permCongr djiL.toEquiv⁻¹ from
          (C.ι.symm.permCongrHom.map_inv djiL.toEquiv).symm]
        exact (C.ι.symm.permCongrHom.map_mul djiL.toEquiv⁻¹ djjL.toEquiv).symm
      have hD_GUV : D.toEquiv ∈ GUV K V B := (GUV K V B).mul_mem ((GUV K V B).inv_mem hji_GUV) hjj_GUV
      have hD_det1 : LinearEquiv.det D ≠ 1 := fun hdet1 => hij (hcos_sp.2.2.2.2.2.1 j i (C.ι.symm.permCongr D.toEquiv)
        ⟨D.toEquiv, ⟨hD_GUV, ⟨D, hdet1, rfl⟩⟩, rfl⟩ (by
          change cosetsA0[j.1]'j.2 = (cosetsA0[i.1]'i.2) * C.ι.symm.permCongr D.toEquiv
          rw [← hD_eq]; group)).symm
      have hD_pow : (LinearEquiv.det D) ^ (M.q ^ (M.a0 - 1)) = LinearEquiv.det D :=
        unitary_det_pow_q C hu0_norm hji_det hjj_det
      have hχD1 : χ ⟨D.toEquiv, D, rfl⟩ ≠ 1 := fun h => hD_det1 (hD_pow.symm.trans ((hχ_det D).symm.trans h))
      have h_nz_i : (linesPV.map (lineEvalFactor (fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) u₀ ξ)).prod ≠ 0 := by
        have hci_eq' : cosetsA0[i.1]'i.2 = g0i * C.ι.symm.permCongr djiL.toEquiv := hci_eq
        rw [hci_eq']
        exact lineEval_nz_of_scaling_hom O C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
          hζ0 hζ_gen hχ_act u₀ hξ (fun r => (ℓ (g0i r) : ℂ)) (hu₀_nz g0i hg0i) ⟨djiL.toEquiv, djiL, rfl⟩
      obtain ⟨Q, hQf, hneQ⟩ := fThetaCycSLPP_sep_of_chi_ne_one C.hfDeg C.hq M rfl hq3 C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
        hζ0 hζ_gen O rfl ((cosetsA0[i.1]'i.2).trans ℓ) hχ_act u₀ hξ h_nz_i
        1 ⟨D.toEquiv, D, rfl⟩ (by rw [map_one]; exact hχD1.symm)
      refine ⟨Q, List.mem_append_right _ hQf, ?_⟩
      change Q.eval ((fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr (1 : Perm V))) ≠
        Q.eval ((fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr D.toEquiv)) at hneQ
      rw [show C.ι.symm.permCongr (1 : Perm V) = 1 from map_one C.ι.symm.permCongrHom, Perm.coe_one, Function.comp_id] at hneQ
      rw [show (fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr D.toEquiv) =
          fun r => (ℓ ((cosetsA0[j.1]'j.2) r) : ℂ) from funext fun r => by
        dsimp only [Function.comp_apply]
        have h1 : ((cosetsA0[i.1]'i.2) * C.ι.symm.permCongr D.toEquiv) r = (cosetsA0[j.1]'j.2) r := by
          rw [← hD_eq]; simp
        exact congrArg (fun p => (ℓ p : ℂ)) h1] at hneQ
      simp only [slpVal, SLP.eval_relabel]; exact hneQ
    · have hdiff := hcos_sp.2.2.2.2.2.2.2.2.1 g0i hg0i g0j hg0j hgg ri rj lami lamj hri_lt hrj_lt hlami0 hlamj0 hBi hBj
      let sci := (C.ρ lami * C.σ (C.ρ lami)) ^ (M.p ^ ri)
      let scj := (C.ρ lamj * C.σ (C.ρ lamj)) ^ (M.p ^ rj)
      have hsci0 : sci ≠ 0 := pow_ne_zero _ (mul_ne_zero hlami0 (fun h => hlami0 (C.σ.injective (h.trans (map_zero C.σ).symm))))
      have hscj0 : scj ≠ 0 := pow_ne_zero _ (mul_ne_zero hlamj0 (fun h => hlamj0 (C.σ.injective (h.trans (map_zero C.σ).symm))))
      obtain ⟨c₀, hc₀_nz, hc₀_ne⟩ := exists_nz_scale_frob_ne C.hfDeg C.hq C.ρ C.h0 C.h1 hri_lt hrj_lt hsci0 hdiff
      let c1 := C.ρ.symm (sci * (C.ρ c₀) ^ (M.p ^ ri))
      let c2 := C.ρ.symm (scj * (C.ρ c₀) ^ (M.p ^ rj))
      have hc1_nz : M.ops.zero ≠ c1 := fun h => by
        have := congrArg C.ρ h; rw [C.h0, Equiv.apply_symm_apply] at this
        exact mul_ne_zero hsci0 (pow_ne_zero _ fun hc => hc₀_nz (C.ρ.injective (hc.trans C.h0.symm)).symm) this.symm
      have hc2_nz : M.ops.zero ≠ c2 := fun h => by
        have := congrArg C.ρ h; rw [C.h0, Equiv.apply_symm_apply] at this
        exact mul_ne_zero hscj0 (pow_ne_zero _ fun hc => hc₀_nz (C.ρ.injective (hc.trans C.h0.symm)).symm) this.symm
      have hc12_ne : c1 ≠ c2 := fun h => hc₀_ne (by simpa [c1, c2] using congrArg C.ρ h)
      have hEm_mem : comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀) ∈ E_mult := by
        by_cases h01 : c₀ = c1
        · exact List.mem_map.2 ⟨_, (hws_sep c₀ c2 hc₀_nz hc2_nz (h01 ▸ hc12_ne)).1, rfl⟩
        · exact List.mem_map.2 ⟨_, (hws_sep c₀ c1 hc₀_nz hc1_nz h01).1, rfl⟩
      refine ⟨comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀), List.mem_append_left _ hEm_mem, ?_⟩
      have hOrig0 : C.ι M.origin = 0 := funext fun j => by rw [C.hι, C.hOrig, C.h0]; rfl
      have hbij_cos : ∀ (cos_g g0 : Perm (Fin f.natDegree)) (djL : V ≃ₗ[K] V) (r : ℕ) (sc : K) (c_res : Fin M.q),
          sc ≠ 0 → g0 M.origin = M.origin →
          (∀ u v : V, B (C.ι.permCongr g0 u) (C.ι.permCongr g0 v) = sc * (B u v) ^ (M.p ^ r)) →
          djL.toEquiv ∈ GUV K V B → cos_g = g0 * C.ι.symm.permCongr djL.toEquiv →
          C.ρ c_res = sc * (C.ρ c₀) ^ (M.p ^ r) →
          ∀ u : Fin 2 → Fin f.natDegree, u ∈ formBucket M M.origin c₀ ↔ (fun k => cos_g (u k)) ∈ formBucket M M.origin c_res := by
        intro cos_g g0 djL r sc c_res hsc0 hg0_o hBg0 hdj hcg hcr u
        rw [mem_formBucket_unitary C hk M.origin c₀ u, mem_formBucket_unitary C hk M.origin c_res]
        have hact_d : ∀ z : Fin f.natDegree, C.ι (cos_g z) - C.ι M.origin = C.ι.permCongr g0 (djL (C.ι z - C.ι M.origin)) := fun z => by
          rw [hOrig0, sub_zero, sub_zero, hcg, Perm.mul_apply]; simp [Equiv.permCongr_apply]
        obtain ⟨L', hL', hBL'⟩ := hdj
        have hdj_B : ∀ u v : V, B (djL u) (djL v) = B u v := fun u v => by
          have hLu : ∀ x, djL x = L' x := fun x => by simpa using Equiv.congr_fun hL' x
          rw [hLu u, hLu v]; exact hBL' u v
        have hpr0 : M.p ^ r ≠ 0 := (Nat.pow_pos hFact.out.pos (n := r)).ne'
        have hzero_iff : ∀ x : K, (sc * x ^ (M.p ^ r) = 0 ↔ x = 0) := fun x =>
          ⟨fun h => (pow_eq_zero_iff hpr0).1 ((mul_eq_zero.1 h).resolve_left hsc0), fun h => by rw [h, zero_pow hpr0, mul_zero]⟩
        dsimp only [B] at hBg0 hdj_B
        simp only [hact_d (u 0), hact_d (u 1), hBg0, hdj_B, hcr, hzero_iff]
        exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [h3]⟩,
          fun ⟨h1, h2, h3⟩ => ⟨h1, h2, frob_pow_inj K M.p r (mul_left_cancel₀ hsc0 h3)⟩⟩
      have h1 : slpVal ℓ ((comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀)).relabel ⇑(cosetsA0[i.1]'i.2)) =
          slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c1)) := by
        simp only [slpVal, SLP.eval_relabel]
        exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₀) (formBucket_nodup M M.origin c1) _
          (hbij_cos (cosetsA0[i.1]'i.2) g0i djiL ri sci c1 hsci0 (hcos_sp.2.2.2.1 g0i hg0i).2.1
            (fun u v => by simpa using hBi u v) hji_GUV hci_eq (Equiv.apply_symm_apply _ _) ) _
      have h2 : slpVal ℓ ((comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₀)).relabel ⇑(cosetsA0[j.1]'j.2)) =
          slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c2)) := by
        simp only [slpVal, SLP.eval_relabel]
        exact eval_relabel_combo_of_bij ws (formBucket_nodup M M.origin c₀) (formBucket_nodup M M.origin c2) _
          (hbij_cos (cosetsA0[j.1]'j.2) g0j djjL rj scj c2 hscj0 (hcos_sp.2.2.2.1 g0j hg0j).2.1
            (fun u v => by simpa using hBj u v) hjj_GUV hcj_eq (Equiv.apply_symm_apply _ _) ) _
      rw [h1, h2]; exact (hws_sep c1 c2 hc1_nz hc2_nz hc12_ne).2
  obtain ⟨E0, hfc⟩ := findFThetaU_P_complete hO hg M.q linesPV cosetsA0 E_mult (rc.length * linesPV.length * f.natDegree + 1) u₀ hu₀_lt hconj hsep
  obtain ⟨u, _, hE0_eq, hok⟩ := findFThetaU_P_sound O M.q linesPV cosetsA0 E_mult _ hfc
  have hspec := unitary_affine_spec hPrimLit hg hV C hk hζ0 hζ_gen hesc hu0_norm hu0_gen hs0c hcosc (fun Q hQ => h_inv_at u Q (hE0_eq ▸ hQ))
  have hsep_E0 := sepTestSLPsP_sound hO hg (f.natDegree * cosetsA0.length) cosetsA0 E0 hok
  obtain ⟨gens, hrun, hgen⟩ := solveAffineOuterK0P_complete hO hspec (fun i j hij => hsep_E0 i j hij)
  refine ⟨gens, ?_, hgen⟩
  unfold unitaryOuterP
  dsimp only [linesPV, E_mult] at hfc
  simp only [hζc, hu0c, hesc, hs0c, hcosc, Prog.run_bind, hmsc, hfc, hrun]


theorem unitaryOuterP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree),
      (f3ClB1RecogP f a).run O = some M → (unitaryOuterP f a M).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := multilinear_E_cost_le O hO hA
  let B_cos : ℕ → ℕ := fun X => 2 * X ^ 3
  let B_s0 : ℕ → ℕ := fun X => X ^ 2
  let B_eb : ℕ → ℕ := fun X => Km * (X + 2) ^ Km
  let B_ub : ℕ → ℕ := fun X => X ^ 4 + 1
  obtain ⟨Kf, hKf⟩ := find_and_solve_cost_le hO hA (B_cos := B_cos) (B_s0 := B_s0) (B_eb := B_eb) (B_ub := B_ub)
    (polyB_mul (polyB_const 2) (polyB_pow polyB_id 3)) (polyB_pow polyB_id 2)
    (polyB_mul (polyB_const Km) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Km))
    (polyB_add (polyB_pow polyB_id 4) (polyB_const 1))
  let K := Km + Kf + 1
  refine ⟨K, fun f a M hrec => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := by
    have h1 : f.natDegree + 1 ≤ polySize f := by
      unfold polySize
      calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    unfold X inSize; omega
  obtain ⟨_, hp, hf1, _, hq_eq, _, hq0_le, hq_le, _, hf_le, hgV_le⟩ := recog_model_bounds O hrec
  have hq2 : 2 ≤ M.q := by rw [hq_eq]; exact Nat.succ_le_of_lt (one_lt_pow₀ hp.one_lt (by omega))
  unfold unitaryOuterP
  rcases hζc : ffPrimGen? M.q M.ops with _ | ζ; · dsimp only; simp
  rcases hu0c : ffUnitGen? M.q M.q0 M.ops M.frob with _ | u0; · dsimp only; simp
  rcases hesc : unitaryOrthoBasis? M with _ | es; · dsimp only; simp
  dsimp only
  rcases hs0c : unitaryS0Gens? M ζ with _ | s0Gens; · dsimp only; simp
  rcases hcosc : unitaryCosets? M es u0 with _ | ⟨rc, cosetsA0⟩; · dsimp only; simp
  dsimp only
  rw [Prog.cost_bind]
  have hms := hKm f a M hrec
  have hlines_len := projLineReps_length_le M ζ
  have hs0_len : s0Gens.length ≤ B_s0 X := (unitaryS0Gens?_length_le hs0c).trans
    ((Nat.mul_le_mul hdeg (hq_le.trans hdeg)).trans (by dsimp [B_s0]; rw [sq]))
  obtain ⟨hrc_len, hcos_len⟩ := unitaryCosets?_length_le hcosc
  have hrc_le : rc.length ≤ X ^ 2 := hrc_len.trans ((Nat.mul_le_mul (hf_le.trans hdeg) (hq_le.trans hdeg)).trans (by rw [sq]))
  have hcos_le : cosetsA0.length ≤ B_cos X := by
    have hq01 : M.q0 + 1 ≤ 2 * X := by have := hq0_le.trans (hq_le.trans hdeg); omega
    have h1 := hcos_len.trans (Nat.mul_le_mul (Nat.mul_le_mul (hf_le.trans hdeg) (hq_le.trans hdeg)) hq01)
    calc _ ≤ X * X * (2 * X) := h1
      _ = B_cos X := by dsimp [B_cos]; ring
  have hub_le : rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1 ≤ B_ub X := by
    have hl : ((projLineReps M ζ).map Prod.snd).length ≤ X := by simpa [List.length_map] using hlines_len.1.trans hdeg
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hrc_le hl) hdeg
    dsimp [B_ub]
    calc _ ≤ X ^ 2 * X * X + 1 := Nat.add_le_add_right h1 1
      _ = X ^ 4 + 1 := by ring
  have htail : Prog.cost O (match (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
      | none => pure none
      | some ws => (findFThetaU_P f a M.q ((projLineReps M ζ).map Prod.snd) cosetsA0
          ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1)
          (rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1)) >>= fun r =>
            (match r with | none => pure none | some E0 => solveAffineOuterK0P f a M.origin M.gensV s0Gens cosetsA0 E0)) ≤
      Kf * (X + 2) ^ Kf := by
    cases hm : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
    | none => simp [Prog.cost_pure']
    | some ws =>
      dsimp only
      exact hKf f a M.origin M.q hq2 ((projLineReps M ζ).map Prod.snd) hlines_len.2 M.gensV s0Gens cosetsA0
        ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1)
        (rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1)
        hdeg (hq_le.trans hdeg) (by simpa using hlines_len.1.trans hdeg)
        (hgV_le.trans (by rw [sq]; exact Nat.mul_le_mul hdeg hdeg))
        hcos_le hs0_len (hms.2 ws hm) hub_le
  have hadd := Nat.add_le_add hms.1 htail
  have hp1 : Km * (X + 2) ^ Km ≤ Km * (X + 2) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hp2 : Kf * (X + 2) ^ Kf ≤ Kf * (X + 2) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  calc _ ≤ Km * (X + 2) ^ Km + Kf * (X + 2) ^ Kf := hadd
    _ ≤ Km * (X + 2) ^ K + Kf * (X + 2) ^ K := Nat.add_le_add hp1 hp2
    _ ≤ K * (X + 2) ^ K := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)

/-! ### `orthOddOuterP` -/


theorem orthOddOuterP_sound {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) (hp2 : M.p ≠ 2)
    {gens : List (Perm (Fin f.natDegree))} (hrun : (orthOddOuterP f a M).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkOrthCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  unfold orthOddOuterP at hrun
  cases hζc : ffPrimGen? M.q M.ops with
  | none => simp [hζc] at hrun
  | some ζ =>
    cases hδc : ffNonSq? M.q M.ops with
    | none => simp [hζc, hδc] at hrun
    | some δ₀ =>
      cases hesc : orthOddOrthoBasis? M δ₀ with
      | none => simp [hζc, hδc, hesc] at hrun
      | some esd =>
        rcases esd with ⟨es, d⟩
        simp only [hζc, hδc, hesc] at hrun
        cases hs0c : orthS0Gens? M ζ (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) with
        | none =>
          cases hcosc2 : orthOddCosets? M es d δ₀ <;> (simp only [hs0c, hcosc2] at hrun; cases hrun)
        | some s0Gens =>
          cases hcosc : orthOddCosets? M es d δ₀ with
          | none => simp only [hs0c, hcosc] at hrun; cases hrun
          | some rcg =>
            rcases rcg with ⟨rc, gSO, cosetsA0⟩
            simp only [hs0c, hcosc, Prog.run_bind] at hrun
            cases hmsc : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
            | none => rw [hmsc] at hrun; simp at hrun
            | some ws =>
              rw [hmsc] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
              set deltaG? : GProg (Option (SLP f.natDegree)) :=
                if M.a0 % 2 == 0 then
                  pure (some (vandermondeListSLP ((List.finRange f.natDegree).filter fun x =>
                    evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one)))
                else
                  let sLines := (singLineReps M ζ).map Prod.snd
                  firstSomeM (fun u0 => do
                    let dS := deltaProjSLP u0 sLines
                    let ok ← sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [dS]
                    pure (if ok then some dS else none)) (List.range (sLines.length * sLines.length * M.q + 1))
              cases hdc : deltaG?.run O with
              | none => rw [hdc] at hrun; simp at hrun
              | some dSLP =>
                rw [hdc] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
                cases hfc : (findFThetaU_P f a M.q ((projLineReps M ζ).map Prod.snd) cosetsA0
                    (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ [dSLP])
                    (rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1)).run O with
                | none => rw [hfc] at hrun; simp at hrun
                | some E0 =>
                  rw [hfc] at hrun; dsimp only at hrun
                  obtain ⟨ζ', hζ', hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
                  rw [hζc] at hζ'; obtain ⟨rfl⟩ := Option.some.inj hζ'
                  have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
                  obtain ⟨δ₀', hδ₀', hδ₀0, hδ₀ns⟩ := ffNonSq?_exists C.hfDeg C.hq hp2 C.ρ C.h0 C.hmul
                  rw [hδc] at hδ₀'; obtain ⟨rfl⟩ := Option.some.inj hδ₀'
                  have hneg_iff := orthOdd_negI_mem_omegaV_iff C hp2 hPrimLit ⟨hδ₀0, hδ₀ns⟩ hesc
                  have hAdd : (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) = true → _ := fun h => by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
                    exact hneg_iff.2 h
                  have hNegI : _ → (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) = true ∨ M.p = 2 := fun hOm => by
                    left; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hneg_iff.1 hOm
                  have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (OmegaV K V Q) :=
                    ((orthS0Gens?_spec C hk hζ0 hζ_gen _ hAdd hNegI).2 s0Gens hs0c) hPrimLit
                  have hcos_sp := (orthOddCosets?_spec C hp2 hPrimLit es d δ₀ ⟨hδ₀0, hδ₀ns⟩ hesc).2 rc gSO cosetsA0 hcosc
                  obtain ⟨e0, w, he0, hw, hgSO_refl⟩ := hcos_sp.2.2.1
                  have hq3 : 3 ≤ M.q := by
                    rw [C.hq]
                    have hp3 : 3 ≤ M.p := Nat.lt_of_le_of_ne hFact.out.two_le hp2.symm
                    exact hp3.trans (Nat.le_self_pow (show M.fDeg ≠ 0 by have := C.hfDeg; omega) M.p)
                  obtain ⟨u, _, rfl, _⟩ := findFThetaU_P_sound O M.q ((projLineReps M ζ).map Prod.snd) cosetsA0 _ _ hfc
                  have hd_inv : ∀ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), ∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑s) = dSLP.eval x := by
                    by_cases ha_par : (M.a0 % 2 == 0) = true
                    · have ha_even : M.a0 % 2 = 0 := by simpa using ha_par
                      simp only [deltaG?, ha_par, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hdc
                      subst hdc
                      exact (orthOdd_even_dSLP_props C hp2 ha_even ⟨hδ₀0, hδ₀ns⟩ he0 hw hgSO_refl).1
                    · have ha_odd : M.a0 % 2 = 1 := by simp only [beq_iff_eq] at ha_par; omega
                      simp only [deltaG?, ha_par, Bool.false_eq_true, ↓reduceIte] at hdc
                      obtain ⟨u0, _, hp0⟩ := firstSomeM_eq_some hdc
                      simp only [Prog.run_bind, Prog.run_pure'] at hp0
                      split_ifs at hp0
                      cases hp0
                      exact (orthOdd_odd_dSLP_props C hk hp2 ha_odd ⟨hδ₀0, hδ₀ns⟩ hζ0 hζ_gen he0 hw hgSO_refl).1 u0
                  have hE0_inv : ∀ Q ∈ (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ [dSLP]) ++
                      (fThetaCycSLPP f.natDegree (M.q - 1) ((projLineReps M ζ).map Prod.snd) u).run O,
                      ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x := fun Q' hQ' s hs x => by
                    rw [hS0_eq] at hs
                    rcases List.mem_append.1 hQ' with hQb | hQf
                    · rcases List.mem_append.1 hQb with hQm | hQd
                      · exact orth_E_mult_inv C hk ws hQm hs x
                      · rw [List.mem_singleton] at hQd; subst hQd; exact hd_inv s hs x
                    · obtain ⟨s', hs', rfl⟩ := hs
                      exact fTheta_slv_inv C.hfDeg C.hq M rfl (by have := C.ha15; omega) hq3
                        C.ρ C.h0 C.h1 C.hadd C.hmul C.ι C.hι C.hUn hζ0 hζ_gen u hQf ⟨s', (OmegaV_le_SOV Q hs').2, rfl⟩ x
                  have hspec := orthOdd_affine_spec hPrimLit hg hV C hk hp2 ⟨hδ₀0, hδ₀ns⟩ hesc hζ0 hζ_gen hAdd hNegI hs0c hcosc hE0_inv
                  exact solveAffineOuterK0P_sound hO hspec hrun

theorem orthOddOuterP_complete {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) (hp2 : M.p ≠ 2) :
    ∃ gens, (orthOddOuterP f a M).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkOrthCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  obtain ⟨ζ, hζc, hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
  have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
  obtain ⟨δ₀, hδc, hδ₀0, hδ₀ns⟩ := ffNonSq?_exists C.hfDeg C.hq hp2 C.ρ C.h0 C.hmul
  obtain ⟨⟨es, d⟩, hesc⟩ := (orthOddOrthoBasis?_spec C hp2 ⟨hδ₀0, hδ₀ns⟩).1
  have hneg_iff := orthOdd_negI_mem_omegaV_iff C hp2 hPrimLit ⟨hδ₀0, hδ₀ns⟩ hesc
  have hAdd : (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) = true → _ := fun h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact hneg_iff.2 h
  have hNegI : _ → (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) = true ∨ M.p = 2 := fun hOm => by
    left; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hneg_iff.1 hOm
  obtain ⟨s0Gens, hs0c⟩ := (orthS0Gens?_spec C hk hζ0 hζ_gen _ hAdd hNegI).1
  obtain ⟨rc, gSO, cosetsA0, hcosc⟩ := (orthOddCosets?_spec C hp2 hPrimLit es d δ₀ ⟨hδ₀0, hδ₀ns⟩ hesc).1
  obtain ⟨ws, hmsc, _, _, hws_sep⟩ := formFamAndPairs_orth_spec hO hg hV hk
  have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (OmegaV K V Q) :=
    ((orthS0Gens?_spec C hk hζ0 hζ_gen _ hAdd hNegI).2 s0Gens hs0c) hPrimLit
  have hcos_sp := (orthOddCosets?_spec C hp2 hPrimLit es d δ₀ ⟨hδ₀0, hδ₀ns⟩ hesc).2 rc gSO cosetsA0 hcosc
  have hcos_eq := (orthOddCosets?_cosets_and_length hcosc).1
  obtain ⟨e0, w, he0, hw, hgSO_refl⟩ := hcos_sp.2.2.1
  have hq3 : 3 ≤ M.q := by
    rw [C.hq]
    have hm' : M.fDeg ≠ 0 := by have := C.hfDeg; omega
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne hFact.out.two_le hp2.symm) (Nat.le_self_pow hm' M.p)
  let E_mult := (formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1
  have hd_ex : ∃ dSLP : SLP f.natDegree,
      (if M.a0 % 2 == 0 then
        pure (some (vandermondeListSLP ((List.finRange f.natDegree).filter fun x =>
          evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one)))
      else
        let sLines := (singLineReps M ζ).map Prod.snd
        firstSomeM (fun u0 => do
          let dS := deltaProjSLP u0 sLines
          let ok ← sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [dS]
          pure (if ok then some dS else none)) (List.range (sLines.length * sLines.length * M.q + 1))).run O = some dSLP ∧
      (∀ s ∈ Geometry.tr C.ι.symm (OmegaV K V Q), ∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑s) = dSLP.eval x) ∧
      (∀ x : Fin f.natDegree → ℂ, dSLP.eval (x ∘ ⇑gSO) = -dSLP.eval x) ∧
      (∀ c ∈ cosetsA0, dSLP.eval (fun i => (ℓ (c i) : ℂ)) ≠ 0) := by
    by_cases ha_par : (M.a0 % 2 == 0) = true
    · have ha_even : M.a0 % 2 = 0 := by simpa using ha_par
      have hp := orthOdd_even_dSLP_props C hp2 ha_even ⟨hδ₀0, hδ₀ns⟩ he0 hw hgSO_refl
      refine ⟨_, by simp [ha_par, Prog.run_pure'], hp.1, hp.2.1, fun c _ => hp.2.2 c⟩
    · have ha_odd : M.a0 % 2 = 1 := by simp only [beq_iff_eq] at ha_par; omega
      have hp := orthOdd_odd_dSLP_props C hk hp2 ha_odd ⟨hδ₀0, hδ₀ns⟩ hζ0 hζ_gen he0 hw hgSO_refl
      obtain ⟨ud, hud_mem, hud_nz⟩ := hp.2.2.2
      let sLines := (singLineReps M ζ).map Prod.snd
      let dS0 := deltaProjSLP ud sLines
      have hspec_triv := orthOdd_affine_spec hPrimLit hg hV C hk hp2 ⟨hδ₀0, hδ₀ns⟩ hesc hζ0 hζ_gen hAdd hNegI hs0c hcosc
        (E0 := []) (fun _ h => absurd h List.not_mem_nil)
      have hconj_d :=
        conjClosed_of_pm_galLab_closed hg M.origin M.gensV hspec_triv.vTrans_le hspec_triv.vTrans_trans
          (Geometry.tr C.ι.symm (GammaOV K V Q)) hspec_triv.g0_le_a0 gSO dS0 (hp.2.2.1 ud) (hp.2.1 ud)
      have hsep_d : ∀ i j : Fin ([1, gSO] : List (Perm (Fin f.natDegree))).length, i ≠ j →
          ∃ Q ∈ [dS0], slpVal ℓ (Q.relabel ⇑(([1, gSO] : List (Perm (Fin f.natDegree)))[i.1]'i.2)) ≠
            slpVal ℓ (Q.relabel ⇑(([1, gSO] : List (Perm (Fin f.natDegree)))[j.1]'j.2)) := fun i j hij => by
        refine ⟨dS0, List.mem_singleton_self _, ?_⟩
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · intro heq
          change slpVal ℓ (dS0.relabel ⇑(1 : Perm (Fin f.natDegree))) = slpVal ℓ (dS0.relabel ⇑gSO) at heq
          simp only [slpVal, SLP.eval_relabel, Perm.coe_one, Function.comp_id] at heq
          rw [hp.2.2.1 ud] at heq
          dsimp only [dS0] at heq
          exact hud_nz (eq_zero_of_eq_neg_C heq)
        · intro heq
          change slpVal ℓ (dS0.relabel ⇑gSO) = slpVal ℓ (dS0.relabel ⇑(1 : Perm (Fin f.natDegree))) at heq
          simp only [slpVal, SLP.eval_relabel, Perm.coe_one, Function.comp_id] at heq
          rw [hp.2.2.1 ud] at heq
          dsimp only [dS0] at heq
          exact hud_nz (eq_zero_of_eq_neg_C heq.symm)
        · exact absurd rfl hij
      have hsep_ok : (sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [dS0]).run O = true :=
        sepTestSLPsP_complete hO hg (2 * f.natDegree) [1, gSO] [dS0]
          (fun _ h => by rw [List.mem_singleton] at h; subst h; exact hconj_d) hsep_d
      have hex_some : ∃ dSLP, (firstSomeM (fun u0 => do
          let dS := deltaProjSLP u0 sLines
          let ok ← sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [dS]
          pure (if ok then some dS else none)) (List.range (sLines.length * sLines.length * M.q + 1))).run O = some dSLP :=
        firstSomeM_isSome hud_mem (by
          simp only [Prog.run_bind, Prog.run_pure']
          rw [show deltaProjSLP ud sLines = dS0 from rfl, hsep_ok]; rfl)
      obtain ⟨dSLP, hdSLP_run⟩ := hex_some
      obtain ⟨u', _, hp'⟩ := firstSomeM_eq_some hdSLP_run
      simp only [Prog.run_bind, Prog.run_pure'] at hp'
      split_ifs at hp' with hok'
      cases hp'
      have hsnd := sepTestSLPsP_sound hO hg (2 * f.natDegree) [1, gSO] [deltaProjSLP u' sLines] hok'
      have hne12 := hsnd ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.ne_of_lt (by decide : (0 : ℕ) < 1))
      simp only [List.mem_singleton] at hne12
      obtain ⟨_, rfl, hne_val⟩ := hne12
      have hnz_base : (deltaProjSLP u' sLines).eval (fun i => (ℓ i : ℂ)) ≠ 0 := by
        intro hz; apply hne_val
        change slpVal ℓ ((deltaProjSLP u' sLines).relabel ⇑(1 : Perm (Fin f.natDegree))) =
          slpVal ℓ ((deltaProjSLP u' sLines).relabel ⇑gSO)
        simp only [slpVal, SLP.eval_relabel, Perm.coe_one, Function.comp_id]
        rw [hp.2.2.1 u', hz, neg_zero]
      refine ⟨deltaProjSLP u' sLines, ?_, hp.1 u', hp.2.2.1 u', fun c hc => ?_⟩
      · split_ifs
        exact hdSLP_run
      rcases hp.2.1 u' c (hcos_sp.2.2.2.1 c hc) (fun i => (ℓ i : ℂ)) with hpos | hneg
      · rw [show (fun i => (ℓ (c i) : ℂ)) = (fun i => (ℓ i : ℂ)) ∘ ⇑c from rfl, hpos]; exact hnz_base
      · rw [show (fun i => (ℓ (c i) : ℂ)) = (fun i => (ℓ i : ℂ)) ∘ ⇑c from rfl, hneg, neg_ne_zero]; exact hnz_base
  obtain ⟨dSLP, hdc, hd_inv, hd_gSO, hd_nz⟩ := hd_ex
  let linesPV := (projLineReps M ζ).map Prod.snd
  let ξ := Complex.exp (2 * Real.pi * Complex.I / ((M.q - 1 : ℕ) : ℂ))
  have hξ : IsPrimitiveRoot ξ (M.q - 1) := Complex.isPrimitiveRoot_exp (M.q - 1) (by omega)
  obtain ⟨u₀, hu₀_lt, hu₀_nz⟩ := exists_nonzero_lineEval_u C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
    (by have := C.ha15; omega) hζ0 hζ_gen rc hcos_sp.2.2.2.2.1 (fun i => (ℓ i : ℂ))
    (fun i j hij => ℓ.injective (Subtype.ext hij)) hξ
  let E_base := E_mult ++ [dSLP]
  let Fu := (fThetaCycSLPP f.natDegree (M.q - 1) linesPV u₀).run O
  obtain ⟨χ, hχ_act, hχ_det⟩ := projLineReps_cocycle C.hfDeg C.hq M rfl (by have := C.ha15; omega) hq3
    C.ρ C.h0 C.h1 C.hadd C.hmul C.ι C.hι C.hUn hζ0 hζ_gen
  have h_inv_at : ∀ (u' : ℕ) (Q' : SLP f.natDegree), Q' ∈ E_base ++ (fThetaCycSLPP f.natDegree (M.q - 1) linesPV u').run O →
      ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q'.eval (x ∘ ⇑s) = Q'.eval x := fun u' Q' hQ' s hs x => by
    rw [hS0_eq] at hs
    rcases List.mem_append.1 hQ' with hQb | hQf
    · rcases List.mem_append.1 hQb with hQm | hQd
      · exact orth_E_mult_inv C hk ws hQm hs x
      · rw [List.mem_singleton] at hQd; subst hQd; exact hd_inv s hs x
    · obtain ⟨s', hs', rfl⟩ := hs
      exact fTheta_slv_inv C.hfDeg C.hq M rfl (by have := C.ha15; omega) hq3
        C.ρ C.h0 C.h1 C.hadd C.hmul C.ι C.hι C.hUn hζ0 hζ_gen u' hQf ⟨s', (OmegaV_le_SOV Q hs').2, rfl⟩ x
  have hspec0 := orthOdd_affine_spec hPrimLit hg hV C hk hp2 ⟨hδ₀0, hδ₀ns⟩ hesc hζ0 hζ_gen hAdd hNegI hs0c hcosc (h_inv_at u₀)
  have hconj : ∀ Q' ∈ E_base ++ Fu, ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
      R.card ≤ f.natDegree * cosetsA0.length ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q' * (polySize f + 2))) ∧
      ∀ σ ∈ cosetsA0, slpVal ℓ (Q'.relabel ⇑σ) ∈ R := fun Q' hQ' =>
    conjClosed_of_galLab_closed hg M.origin M.gensV hspec0.vTrans_le hspec0.vTrans_trans
      (genGroup s0Gens) (Geometry.tr C.ι.symm (GammaOV K V Q)) hspec0.g0_le_a0 cosetsA0
      hspec0.coset_mem hspec0.coset_cover Q' (h_inv_at u₀ Q' hQ')
  have hsep : ∀ i j : Fin cosetsA0.length, i ≠ j → ∃ Q' ∈ E_base ++ Fu,
      slpVal ℓ (Q'.relabel ⇑(cosetsA0[i.1]'i.2)) ≠ slpVal ℓ (Q'.relabel ⇑(cosetsA0[j.1]'j.2)) := fun i j hij => by
    obtain ⟨ri, rj, ci, cj, hri, hrj, hBi, hBj, hdiff⟩ := hcos_sp.2.2.2.2.2.2.2.2.2.2.2 i j hij
    rcases hdiff with hrr | hcc | ⟨L, hL_eq, _, hL_cases⟩
    · obtain ⟨Q', hQm, hne⟩ := orth_E_mult_coset_sep C hk ws hws_sep (cosetsA0.get i) (cosetsA0.get j)
        (hcos_sp.2.2.2.1 _ (List.get_mem _ _)) (hcos_sp.2.2.2.1 _ (List.get_mem _ _)) hri hrj (Or.inl hrr) hBi hBj
      exact ⟨Q', List.mem_append_left _ (List.mem_append_left _ hQm), hne⟩
    · obtain ⟨Q', hQm, hne⟩ := orth_E_mult_coset_sep C hk ws hws_sep (cosetsA0.get i) (cosetsA0.get j)
        (hcos_sp.2.2.2.1 _ (List.get_mem _ _)) (hcos_sp.2.2.2.1 _ (List.get_mem _ _)) hri hrj
        (Or.inr (fun h => hcc (Units.ext h))) hBi hBj
      exact ⟨Q', List.mem_append_left _ (List.mem_append_left _ hQm), hne⟩
    · rcases hL_cases with hdet | hL_g | hL_ginv
      · have hq_odd : M.q ^ (M.a0 - 1) % 2 = 1 := by
          have hp_odd : M.p % 2 = 1 := Or.resolve_left hFact.out.eq_two_or_odd hp2
          have hq_o : M.q % 2 = 1 := by rw [C.hq, Nat.pow_mod, hp_odd, one_pow]; rfl
          rw [Nat.pow_mod, hq_o, one_pow]; rfl
        have hχL1 : χ ⟨L.toEquiv, L, rfl⟩ ≠ 1 := by
          have hdetu : LinearEquiv.det L = -1 := Units.ext (by rw [LinearEquiv.coe_det, hdet]; rfl)
          rw [hχ_det L, hdetu]
          obtain ⟨m, hm⟩ : ∃ m, M.q ^ (M.a0 - 1) = 2 * m + 1 := ⟨M.q ^ (M.a0 - 1) / 2, by omega⟩
          rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          intro hm1
          have hm1' : (-1 : K) = 1 := by simpa only [Units.val_neg, Units.val_one] using congrArg Units.val hm1
          have h2 : (2 : K) = 0 := by linear_combination -hm1'
          exact hp2 ((Nat.Prime.dvd_iff_eq (by decide) hFact.out.ne_one).1 ((CharP.cast_eq_zero_iff K M.p 2).1 h2)).symm
        have hcos_nz : (linesPV.map (lineEvalFactor (fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) u₀ ξ)).prod ≠ 0 := by
          have hi_mem : cosetsA0[i.1]'i.2 ∈ rc.flatMap (fun g0 => [g0, g0 * gSO]) := by
            simpa only [← hcos_eq] using List.getElem_mem i.2
          obtain ⟨g0, hg0, hc_in⟩ := List.mem_flatMap.1 hi_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with heq | heq
          · rw [heq]; exact hu₀_nz g0 hg0
          · have hgSO_GL : C.ι.permCongr gSO ∈ GLV K V := by
              obtain ⟨x, hx, hxq⟩ := hcos_sp.1
              have : C.ι.permCongr gSO = x := by rw [← hxq]; exact Equiv.ext fun z => by simp [Equiv.permCongr_apply]
              rw [this]; exact SLV_le_GLV K V hx.2
            have hsc := lineEval_nz_of_scaling_hom O C.hfDeg C.hq M rfl C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
              hζ0 hζ_gen hχ_act u₀ hξ (fun r => (ℓ (g0 r) : ℂ)) (hu₀_nz g0 hg0) ⟨C.ι.permCongr gSO, hgSO_GL⟩
            rw [show (fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) =
                (fun r => (ℓ (g0 r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr (C.ι.permCongr gSO)) from funext fun r => by
              rw [heq]; dsimp only [Function.comp_apply]
              exact congrArg (fun p => (ℓ p : ℂ)) (by
                change g0 (gSO r) = g0 ((C.ι.symm.permCongr (C.ι.permCongr gSO)) r)
                simp [Equiv.permCongr_apply])]
            exact hsc
        obtain ⟨Q', hQf, hneQ⟩ := fThetaCycSLPP_sep_of_chi_ne_one C.hfDeg C.hq M rfl hq3 C.ρ C.h0 C.h1 C.hmul C.ι C.hι C.hUn
          hζ0 hζ_gen O rfl ((cosetsA0[i.1]'i.2).trans ℓ) hχ_act u₀ hξ hcos_nz
          1 ⟨L.toEquiv, L, rfl⟩ (by rw [map_one]; exact hχL1.symm)
        refine ⟨Q', List.mem_append_right _ hQf, ?_⟩
        change Q'.eval ((fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr (1 : Perm V))) ≠
          Q'.eval ((fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr L.toEquiv)) at hneQ
        rw [show C.ι.symm.permCongr (1 : Perm V) = 1 from map_one C.ι.symm.permCongrHom, Perm.coe_one, Function.comp_id] at hneQ
        have hcomp_eq : (fun r => (ℓ ((cosetsA0[i.1]'i.2) r) : ℂ)) ∘ ⇑(C.ι.symm.permCongr L.toEquiv) =
            fun r => (ℓ ((cosetsA0[j.1]'j.2) r) : ℂ) := funext fun r => by
          dsimp only [Function.comp_apply]
          have h1 : ((cosetsA0[i.1]'i.2) * C.ι.symm.permCongr L.toEquiv) r = (cosetsA0[j.1]'j.2) r := by
            rw [← hL_eq]; simp
          exact congrArg (fun p => (ℓ p : ℂ)) h1
        rw [hcomp_eq] at hneQ
        simp only [slpVal, SLP.eval_relabel]; exact hneQ
      · refine ⟨dSLP, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
        have hcj : cosetsA0.get j = cosetsA0.get i * gSO := by
          have hg' : C.ι.symm.permCongr L.toEquiv = gSO := by
            have := congrArg C.ι.symm.permCongr hL_g
            exact this.trans (Equiv.ext fun z => by simp [Equiv.permCongr_apply])
          rw [← hg', ← hL_eq]; group
        intro heq
        simp only [slpVal, SLP.eval_relabel] at heq
        change dSLP.eval ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get i)) = dSLP.eval ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get j)) at heq
        rw [hcj, show ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get i * gSO)) =
            ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get i)) ∘ ⇑gSO from rfl, hd_gSO] at heq
        exact hd_nz (cosetsA0.get i) (List.get_mem _ _) (eq_zero_of_eq_neg_C heq)
      · refine ⟨dSLP, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
        have hci : cosetsA0.get i = cosetsA0.get j * gSO := by
          have hg' : C.ι.symm.permCongr L.toEquiv = gSO⁻¹ := by
            have := congrArg C.ι.symm.permCongr hL_ginv
            change C.ι.symm.permCongrHom L.toEquiv = C.ι.symm.permCongrHom (C.ι.permCongr gSO)⁻¹ at this
            rw [map_inv] at this
            exact this.trans (congrArg Inv.inv (Equiv.ext fun z => by simp [Equiv.permCongr_apply]))
          have h1 : (cosetsA0.get i)⁻¹ * cosetsA0.get j = gSO⁻¹ := by rw [hL_eq, hg']
          have h2 : cosetsA0.get j = cosetsA0.get i * gSO⁻¹ := by rw [← h1]; group
          rw [h2]; group
        intro heq
        simp only [slpVal, SLP.eval_relabel] at heq
        change dSLP.eval ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get i)) = dSLP.eval ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get j)) at heq
        rw [hci, show ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get j * gSO)) =
            ((fun r => (ℓ r : ℂ)) ∘ ⇑(cosetsA0.get j)) ∘ ⇑gSO from rfl, hd_gSO] at heq
        exact hd_nz (cosetsA0.get j) (List.get_mem _ _) (eq_zero_of_eq_neg_C heq.symm)
  obtain ⟨E0, hfc⟩ := findFThetaU_P_complete hO hg M.q linesPV cosetsA0 E_base (rc.length * linesPV.length * f.natDegree + 1) u₀ hu₀_lt hconj hsep
  obtain ⟨u, _, hE0_eq, hok⟩ := findFThetaU_P_sound O M.q linesPV cosetsA0 E_base _ hfc
  have hspec := orthOdd_affine_spec hPrimLit hg hV C hk hp2 ⟨hδ₀0, hδ₀ns⟩ hesc hζ0 hζ_gen hAdd hNegI hs0c hcosc (fun Q' hQ' => h_inv_at u Q' (hE0_eq ▸ hQ'))
  have hsep_E0 := sepTestSLPsP_sound hO hg (f.natDegree * cosetsA0.length) cosetsA0 E0 hok
  obtain ⟨gens, hrun, hgen⟩ := solveAffineOuterK0P_complete hO hspec (fun i j hij => hsep_E0 i j hij)
  refine ⟨gens, ?_, hgen⟩
  unfold orthOddOuterP
  dsimp only [linesPV, E_base, E_mult] at hfc
  simp only [hζc, hδc, hesc, hs0c, hcosc, Prog.run_bind, hmsc, hdc, hfc, hrun]

theorem orthOddOuterP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree),
      (f3ClB1RecogP f a).run O = some M → (orthOddOuterP f a M).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := multilinear_E_cost_le O hO hA
  obtain ⟨Cs, hCs⟩ := sepTestSLPsP_cost hO hA
  let Bd : ℕ → ℕ := fun X =>
    Km * (X + 2) ^ Km + ((X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4 + 3 * X ^ 2 + 4 + 1)
  have hBd : PolyB Bd := polyB_add (polyB_mul (polyB_const Km) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Km))
    (polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
      (polyB_add (polyB_add (polyB_mul (polyB_const 12) polyB_id) (polyB_mul (polyB_mul (polyB_const 2) polyB_id)
        (polyB_add (polyB_pow polyB_id 3) (polyB_const 2)))) (polyB_const 12)))
      (polyB_const 4)) (polyB_mul (polyB_const 3) (polyB_pow polyB_id 2))) (polyB_const 4)) (polyB_const 1))
  let B_cos : ℕ → ℕ := fun X => 8 * X ^ 2
  let B_s0 : ℕ → ℕ := fun X => X ^ 3 + 1
  let B_ub : ℕ → ℕ := fun X => 4 * X ^ 4 + 1
  obtain ⟨Kf, hKf⟩ := find_and_solve_cost_le hO hA (B_cos := B_cos) (B_s0 := B_s0) (B_eb := Bd) (B_ub := B_ub)
    (polyB_mul (polyB_const 8) (polyB_pow polyB_id 2))
    (polyB_add (polyB_pow polyB_id 3) (polyB_const 1)) hBd
    (polyB_add (polyB_mul (polyB_const 4) (polyB_pow polyB_id 4)) (polyB_const 1))
  let B_d : ℕ → ℕ := fun X =>
    (X ^ 3 + 1) * (Cs * (X + X + 2 * X + 2 + 1 + ((X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4) + 2) ^ Cs)
  have hB_d : PolyB B_d := polyB_mul (polyB_add (polyB_pow polyB_id 3) (polyB_const 1))
    (polyB_mul (polyB_const Cs) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 2)) (polyB_const 1))
      (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id (polyB_const 1)) 2)
        (polyB_add (polyB_add (polyB_mul (polyB_const 12) polyB_id) (polyB_mul (polyB_mul (polyB_const 2) polyB_id)
          (polyB_add (polyB_pow polyB_id 3) (polyB_const 2)))) (polyB_const 12)))
        (polyB_const 4))) (polyB_const 2)) Cs))
  obtain ⟨Kd, hKd⟩ := hB_d
  let K := Km + Kd + Kf + 1
  refine ⟨K, fun f a M hrec => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := by
    have h1 : f.natDegree + 1 ≤ polySize f := by
      unfold polySize
      calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    unfold X inSize; omega
  obtain ⟨hn2, hp, hf1, _, hq_eq, _, _, hq_le, _, hf_le, hgV_le⟩ := recog_model_bounds O hrec
  have hq2 : 2 ≤ M.q := by rw [hq_eq]; exact Nat.succ_le_of_lt (one_lt_pow₀ hp.one_lt (by omega))
  unfold orthOddOuterP
  rcases hζc : ffPrimGen? M.q M.ops with _ | ζ; · dsimp only; simp
  rcases hδc : ffNonSq? M.q M.ops with _ | δ₀; · dsimp only; simp
  dsimp only
  rcases hesc : orthOddOrthoBasis? M δ₀ with _ | ⟨es, d⟩; · dsimp only; simp
  dsimp only
  rcases hs0c : orthS0Gens? M ζ (decide (M.a0 % 2 == 0) && decide (d == M.ops.one)) with _ | s0Gens
  · dsimp only; simp
  rcases hcosc : orthOddCosets? M es d δ₀ with _ | ⟨rc, gSO, cosetsA0⟩
  · dsimp only; simp
  dsimp only
  rw [Prog.cost_bind]
  have hms := hKm f a M hrec
  have hlines_len := projLineReps_length_le M ζ
  have hsLines_len := singLineReps_length_le M ζ
  have hs0_len : s0Gens.length ≤ B_s0 X := (orthS0Gens?_length_le hs0c).trans (by
    have h1 : f.natDegree * f.natDegree * M.q ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hdeg hdeg) (hq_le.trans hdeg)
    dsimp [B_s0]; calc _ ≤ X * X * X + 1 := by omega
      _ = X ^ 3 + 1 := by ring)
  obtain ⟨_, hrc_len, hcos_len⟩ := orthOddCosets?_cosets_and_length hcosc
  have hrc_le : rc.length ≤ 4 * X ^ 2 := by
    have hmq : M.q + 1 ≤ 2 * X := by have := hq_le.trans hdeg; omega
    calc rc.length ≤ M.fDeg * (2 * (M.q + 1)) := hrc_len
      _ ≤ X * (2 * (2 * X)) := Nat.mul_le_mul (hf_le.trans hdeg) (by omega)
      _ = 4 * X ^ 2 := by ring
  have hcos_le : cosetsA0.length ≤ B_cos X := by
    have hmq : M.q + 1 ≤ 2 * X := by have := hq_le.trans hdeg; omega
    calc cosetsA0.length ≤ M.fDeg * (4 * (M.q + 1)) := hcos_len
      _ ≤ X * (4 * (2 * X)) := Nat.mul_le_mul (hf_le.trans hdeg) (by omega)
      _ = B_cos X := by dsimp [B_cos]; ring
  have hub_le : rc.length * ((projLineReps M ζ).map Prod.snd).length * f.natDegree + 1 ≤ B_ub X := by
    have hl : ((projLineReps M ζ).map Prod.snd).length ≤ X := by simpa [List.length_map] using hlines_len.1.trans hdeg
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hrc_le hl) hdeg
    dsimp [B_ub]
    calc _ ≤ 4 * X ^ 2 * X * X + 1 := Nat.add_le_add_right h1 1
      _ = 4 * X ^ 4 + 1 := by ring
  have hms1 : Prog.cost O (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2) ≤ Km * (X + 2) ^ Km := hms.1
  have hpow : Km * (X + 2) ^ Km + (Kd + Kf) * (X + 2) ^ (Kd + Kf) ≤ K * (X + 2) ^ K := by
    calc _ ≤ Km * (X + 2) ^ K + (Kd + Kf) * (X + 2) ^ K :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ K * (X + 2) ^ K := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  refine (Nat.add_le_add hms1 ?_).trans hpow
  · cases hm : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
    | none => simp [Prog.cost_pure']
    | some ws =>
      dsimp only
      rw [Prog.cost_bind]
      set sLines := (singLineReps M ζ).map Prod.snd
      set uB := sLines.length * sLines.length * M.q + 1
      have huB_le : uB ≤ X ^ 3 + 1 := by
        have h1 : sLines.length * sLines.length * M.q ≤ X * X * X :=
          Nat.mul_le_mul (Nat.mul_le_mul (by simpa [sLines] using hsLines_len.1.trans hdeg)
            (by simpa [sLines] using hsLines_len.1.trans hdeg)) (hq_le.trans hdeg)
        dsimp [uB]; calc _ ≤ X * X * X + 1 := by omega
          _ = X ^ 3 + 1 := by ring
      have hd_meas : ∀ dSLP,
          (if M.a0 % 2 == 0 then
            (pure (some (vandermondeListSLP ((List.finRange f.natDegree).filter fun x =>
              evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one))) : GProg (Option (SLP f.natDegree)))
          else
            firstSomeM (fun u0 => do
              let ok ← sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [deltaProjSLP u0 sLines]
              pure (if ok then some (deltaProjSLP u0 sLines) else none)) (List.range uB)).run O = some dSLP →
          slpMeasure dSLP ≤ (X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4 + 3 * X ^ 2 + 4 := by
        intro dSLP hdr
        by_cases ha_par : (M.a0 % 2 == 0) = true
        · simp only [ha_par, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hdr; subst hdr
          have hpts : ((List.finRange f.natDegree).filter fun x =>
              evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one).length ≤ X :=
            (List.length_filter_le _ _).trans (by simpa using hdeg)
          have h1 := slpMeasure_vandermondeListSLP_le ((List.finRange f.natDegree).filter fun x =>
            evalQuadMat M.ops M.a0 M.qMat (M.coord x) == M.ops.one)
          have h2 : 3 * ((List.finRange f.natDegree).filter _).length ^ 2 ≤ 3 * X ^ 2 :=
            Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hpts 2)
          omega
        · simp only [ha_par, Bool.false_eq_true, ↓reduceIte] at hdr
          obtain ⟨u0, hu0, hp0⟩ := firstSomeM_eq_some hdr
          simp only [Prog.run_bind, Prog.run_pure'] at hp0
          split_ifs at hp0; cases hp0
          have hu0_le : u0 ≤ X ^ 3 + 1 := by rw [List.mem_range] at hu0; omega
          have hbit : bitLen (u0 : ℤ) ≤ X ^ 3 + 2 :=
            (bitLen_le_natAbs_add_one (u0 : ℤ)).trans (by simp; omega)
          have hm := slpMeasure_deltaProjSLP_le u0 sLines (fun P hP => (hsLines_len.2 P hP).trans (hq_le.trans hdeg))
          have hsL_le : (sLines.length + 1) ^ 2 ≤ (X + 1) ^ 2 :=
            Nat.pow_le_pow_left (Nat.add_le_add_right (by simpa [sLines] using hsLines_len.1.trans hdeg) 1) 2
          have hmul1 : 2 * X * bitLen (u0 : ℤ) ≤ 2 * X * (X ^ 3 + 2) := Nat.mul_le_mul_left (2 * X) hbit
          have hmul2 : (sLines.length + 1) ^ 2 * (12 * X + 2 * X * bitLen (u0 : ℤ) + 12) ≤
              (X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) :=
            Nat.mul_le_mul hsL_le (by omega)
          omega
      have hp_d : Kd * (X + 2) ^ Kd ≤ Kd * (X + 2) ^ (Kd + Kf) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have hp_f : Kf * (X + 2) ^ Kf ≤ Kf * (X + 2) ^ (Kd + Kf) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      refine (Nat.add_le_add ?_ ?_).trans ((Nat.add_le_add hp_d hp_f).trans (by rw [← add_mul]))
      · by_cases ha_par : (M.a0 % 2 == 0) = true
        · simp [ha_par, Prog.cost_pure']
        · simp only [ha_par, Bool.false_eq_true, ↓reduceIte]
          have hstep : ∀ u0 ∈ List.range uB, Prog.cost O (do
              let ok ← sepTestSLPsP f a (2 * f.natDegree) [1, gSO] [deltaProjSLP u0 sLines]
              pure (if ok then some (deltaProjSLP u0 sLines) else none)) ≤
              Cs * (X + X + 2 * X + 2 + 1 + ((X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4) + 2) ^ Cs := by
            intro u0 hu0
            simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
            have hu0_le : u0 ≤ X ^ 3 + 1 := by rw [List.mem_range] at hu0; omega
            have hbit : bitLen (u0 : ℤ) ≤ X ^ 3 + 2 :=
              (bitLen_le_natAbs_add_one (u0 : ℤ)).trans (by simp; omega)
            have hm := slpMeasure_deltaProjSLP_le u0 sLines (fun P hP => (hsLines_len.2 P hP).trans (hq_le.trans hdeg))
            have hsL_le : (sLines.length + 1) ^ 2 ≤ (X + 1) ^ 2 :=
              Nat.pow_le_pow_left (Nat.add_le_add_right (by simpa [sLines] using hsLines_len.1.trans hdeg) 1) 2
            have hmul1 : 2 * X * bitLen (u0 : ℤ) ≤ 2 * X * (X ^ 3 + 2) := Nat.mul_le_mul_left (2 * X) hbit
            have hmul2 : (sLines.length + 1) ^ 2 * (12 * X + 2 * X * bitLen (u0 : ℤ) + 12) ≤
                (X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) :=
              Nat.mul_le_mul hsL_le (by omega)
            have hc := hCs f a (2 * f.natDegree) [1, gSO] [deltaProjSLP u0 sLines]
            have harg : f.natDegree + X + 2 * f.natDegree + ([1, gSO] : List (Perm (Fin f.natDegree))).length +
                ([deltaProjSLP u0 sLines] : List (SLP f.natDegree)).length +
                (([deltaProjSLP u0 sLines] : List (SLP f.natDegree)).map slpMeasure).sum + 2 ≤
                X + X + 2 * X + 2 + 1 + ((X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4) + 2 := by
              simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              change f.natDegree + X + 2 * f.natDegree + 2 + 1 + slpMeasure (deltaProjSLP u0 sLines) + 2 ≤ _
              omega
            exact hc.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left harg Cs))
          refine (cost_firstSomeM_le O _ _ hstep).trans ?_
          rw [List.length_range]
          have h1 : uB * (Cs * (X + X + 2 * X + 2 + 1 + ((X + 1) ^ 2 * (12 * X + 2 * X * (X ^ 3 + 2) + 12) + 4) + 2) ^ Cs) ≤ B_d X :=
            Nat.mul_le_mul_right _ huB_le
          exact h1.trans (hKd X)
      · split
        · simp [Prog.cost_pure']
        · next dSLP hd =>
          have hdm := hd_meas dSLP hd
          have heb_le : (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ [dSLP]).length +
              ((((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ [dSLP]).map slpMeasure).sum ≤ Bd X := by
            simp only [List.length_append, List.length_singleton, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            have hms2 : ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).length +
                (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).map slpMeasure).sum ≤
                Km * (X + 2) ^ Km := hms.2 ws hm
            dsimp only [Bd]; omega
          exact hKf f a M.origin M.q hq2 ((projLineReps M ζ).map Prod.snd) hlines_len.2 M.gensV s0Gens cosetsA0 _ _
            hdeg (hq_le.trans hdeg) (by simpa using hlines_len.1.trans hdeg)
            (hgV_le.trans (by rw [sq]; exact Nat.mul_le_mul hdeg hdeg))
            hcos_le hs0_len heb_le hub_le

/-! ### `orthEvenOuterP` -/

theorem orthEvenOuterP_sound {dicksonP : Orth2fDicksonProg} (hD : Orth2fDicksonSpec dicksonP)
    {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) (hp2 : M.p = 2)
    {gens : List (Perm (Fin f.natDegree))} (hrun : (orthEvenOuterP dicksonP f a M).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkOrthCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  unfold orthEvenOuterP at hrun
  cases hζc : ffPrimGen? M.q M.ops with
  | none => simp [hζc] at hrun
  | some ζ =>
    cases hpsc : orthEvenBasis? M with
    | none => simp [hζc, hpsc] at hrun
    | some ps =>
      simp only [hζc, hpsc] at hrun
      cases hs0c : orthS0Gens? M ζ false with
      | none => simp [hs0c] at hrun
      | some s0Gens =>
        cases hcosc : orthEvenCosets? M ps with
        | none => simp [hs0c, hcosc] at hrun
        | some rcg =>
          rcases rcg with ⟨rc, tw0, cosetsA0⟩
          simp only [hs0c, hcosc, Prog.run_bind] at hrun
          cases hmsc : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
          | none => rw [hmsc] at hrun; simp at hrun
          | some ws =>
            rw [hmsc] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
            cases hdc : (dicksonP f a M rc tw0).run O with
            | none => rw [hdc] at hrun; simp at hrun
            | some E_dick =>
              rw [hdc] at hrun; dsimp only at hrun
              obtain ⟨ζ', hζ', hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
              rw [hζc] at hζ'; obtain ⟨rfl⟩ := Option.some.inj hζ'
              have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
              have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (OmegaV K V Q) :=
                ((orthS0Gens?_spec C hk hζ0 hζ_gen false (fun h => absurd h Bool.false_ne_true) (fun _ => Or.inr hp2)).2 s0Gens hs0c) hPrimLit
              have hE0_inv : ∀ Q' ∈ ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick,
                  ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q'.eval (x ∘ ⇑s) = Q'.eval x := fun Q' hQ' s hs x => by
                rw [hS0_eq] at hs
                rcases List.mem_append.1 hQ' with hQm | hQd
                · exact orth_E_mult_inv C hk ws hQm hs x
                · exact hD.sound hO f a ℓ hg M hV hk hp2 rc tw0 E_dick hdc Q' hQd hFact C.ρ C.ι C.hι s hs x
              have hspec := orthEven_affine_spec hPrimLit hg hV C hk hp2 hpsc hζ0 hζ_gen hs0c hcosc hE0_inv
              exact solveAffineOuterK0P_sound hO hspec hrun

theorem orthEvenOuterP_complete {dicksonP : Orth2fDicksonProg} (hD : Orth2fDicksonSpec dicksonP)
    {O : GOracle} (hO : Level0Spec O) (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : F3ClB1Model f.natDegree} (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) (hp2 : M.p = 2) :
    ∃ gens, (orthEvenOuterP dicksonP f a M).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  obtain ⟨hFact, ⟨C⟩⟩ := mkOrthCtx hV hk
  let K := GaloisField M.p M.fDeg; let V := Fin M.a0 → K; let Q := quadFormOfMat C.ρ M.qMat
  obtain ⟨ζ, hζc, hζ_gen⟩ := ffPrimGen?_exists C.hfDeg C.hq C.ρ C.h0 C.h1 C.hmul
  have hζ0 : C.ρ ζ ≠ 0 := ffPrimGen?_rho_ne_zero C.ρ C.h0 hζc
  obtain ⟨_, ⟨ps, hpsc⟩, _⟩ := orthEvenBasis?_spec C hp2
  obtain ⟨s0Gens, hs0c⟩ := (orthS0Gens?_spec C hk hζ0 hζ_gen false (fun h => absurd h Bool.false_ne_true) (fun _ => Or.inr hp2)).1
  obtain ⟨rc, tw0, cosetsA0, hcosc⟩ := (orthEvenCosets?_spec C hp2 hPrimLit ps hpsc).1
  obtain ⟨ws, hmsc, _, _, hws_sep⟩ := formFamAndPairs_orth_spec hO hg hV hk
  obtain ⟨E_dick, hdc, hD_sep⟩ := hD.complete hO hPrimLit f a ℓ hg M hV hk hp2 ps rc tw0 cosetsA0 hpsc hcosc
  have hS0_eq : genGroup s0Gens = Geometry.tr C.ι.symm (OmegaV K V Q) :=
    ((orthS0Gens?_spec C hk hζ0 hζ_gen false (fun h => absurd h Bool.false_ne_true) (fun _ => Or.inr hp2)).2 s0Gens hs0c) hPrimLit
  have hcos_sp := (orthEvenCosets?_spec C hp2 hPrimLit ps hpsc).2 rc tw0 cosetsA0 hcosc
  let E0 := ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick
  have hE0_inv : ∀ Q' ∈ E0, ∀ s ∈ genGroup s0Gens, ∀ x : Fin f.natDegree → ℂ, Q'.eval (x ∘ ⇑s) = Q'.eval x := fun Q' hQ' s hs x => by
    rw [hS0_eq] at hs
    rcases List.mem_append.1 hQ' with hQm | hQd
    · exact orth_E_mult_inv C hk ws hQm hs x
    · exact hD.sound hO f a ℓ hg M hV hk hp2 rc tw0 E_dick hdc Q' hQd hFact C.ρ C.ι C.hι s hs x
  have hspec := orthEven_affine_spec hPrimLit hg hV C hk hp2 hpsc hζ0 hζ_gen hs0c hcosc hE0_inv
  have hsep : ∀ i j : Fin cosetsA0.length, i ≠ j → ∃ Q' ∈ E0,
      slpVal ℓ (Q'.relabel ⇑(cosetsA0.get i)) ≠ slpVal ℓ (Q'.relabel ⇑(cosetsA0.get j)) := fun i j hij => by
    have hmem_i : cosetsA0[i.1]'i.2 ∈ rc.flatMap (fun g0 => [g0, g0 * tw0]) := by
      simpa only [← hcos_sp.2.2.2.2.2.2.2.2.2.2.1] using List.getElem_mem i.2
    have hmem_j : cosetsA0[j.1]'j.2 ∈ rc.flatMap (fun g0 => [g0, g0 * tw0]) := by
      simpa only [← hcos_sp.2.2.2.2.2.2.2.2.2.2.1] using List.getElem_mem j.2
    obtain ⟨g0i, hg0i, hci⟩ := List.mem_flatMap.1 hmem_i
    obtain ⟨g0j, hg0j, hcj⟩ := List.mem_flatMap.1 hmem_j
    simp only [List.mem_cons, List.not_mem_nil, or_false, ← List.get_eq_getElem] at hci hcj
    by_cases hgg : g0i = g0j
    · subst hgg
      obtain ⟨Q', hQd, hne⟩ := hD_sep g0i hg0i
      rcases hci with hci | hci <;> rcases hcj with hcj | hcj
      · exact absurd (hspec.coset_uniq i j 1 (genGroup _).one_mem (by rw [mul_one, hci, hcj])) hij
      · refine ⟨Q', List.mem_append_right _ hQd, ?_⟩; rw [hci, hcj]; exact hne.symm
      · refine ⟨Q', List.mem_append_right _ hQd, ?_⟩; rw [hci, hcj]; exact hne
      · exact absurd (hspec.coset_uniq i j 1 (genGroup _).one_mem (by rw [mul_one, hci, hcj])) hij
    · obtain ⟨ri, ci, hri, hBi⟩ := (hcos_sp.2.2.2.2.2.1 g0i hg0i).2.2
      obtain ⟨rj, cj, hrj, hBj⟩ := (hcos_sp.2.2.2.2.2.1 g0j hg0j).2.2
      have hdiff := hcos_sp.2.2.2.2.2.2.2.2.2.2.2 g0i hg0i g0j hg0j hgg ri rj ci cj hri hrj hBi hBj
      have htw_pres : ∀ u v : V, QuadraticMap.polarBilin Q (C.ι.permCongr tw0 u) (C.ι.permCongr tw0 v) =
          QuadraticMap.polarBilin Q u v := fun u v => by
        obtain ⟨x, hx, hxq⟩ := hcos_sp.1
        have hpx : C.ι.permCongr tw0 = x := by rw [← hxq]; exact Equiv.ext fun z => by simp [Equiv.permCongr_apply]
        rw [hpx]; obtain ⟨L, hL, hQL⟩ := hx
        rw [hL]
        change QuadraticMap.polar Q (L u) (L v) = QuadraticMap.polar Q u v
        simp only [QuadraticMap.polar, ← L.map_add]
        rw [hQL, hQL, hQL]
      have hB_i : ∀ u v, QuadraticMap.polarBilin Q (C.ι.permCongr (cosetsA0.get i) u) (C.ι.permCongr (cosetsA0.get i) v) =
          (ci : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ ri) := fun u v => by
        rcases hci with hci | hci
        · rw [hci]; exact hBi u v
        · rw [hci, Equiv.permCongr_mul]; exact (hBi _ _).trans (by rw [htw_pres])
      have hB_j : ∀ u v, QuadraticMap.polarBilin Q (C.ι.permCongr (cosetsA0.get j) u) (C.ι.permCongr (cosetsA0.get j) v) =
          (cj : K) * (QuadraticMap.polarBilin Q u v) ^ (M.p ^ rj) := fun u v => by
        rcases hcj with hcj | hcj
        · rw [hcj]; exact hBj u v
        · rw [hcj, Equiv.permCongr_mul]; exact (hBj _ _).trans (by rw [htw_pres])
      obtain ⟨Q', hQm, hne⟩ := orth_E_mult_coset_sep C hk ws hws_sep (cosetsA0.get i) (cosetsA0.get j)
        (hcos_sp.2.2.1 _ (List.get_mem _ _)) (hcos_sp.2.2.1 _ (List.get_mem _ _)) hri hrj hdiff hB_i hB_j
      exact ⟨Q', List.mem_append_left _ hQm, hne⟩
  obtain ⟨gens, hrun, hgen⟩ := solveAffineOuterK0P_complete hO hspec hsep
  refine ⟨gens, ?_, hgen⟩
  unfold orthEvenOuterP
  dsimp only [E0] at hrun
  simp only [hζc, hpsc, hs0c, hcosc, Prog.run_bind, hmsc, hdc]
  exact hrun

theorem orthEvenOuterP_cost {dicksonP : Orth2fDicksonProg} (hD : Orth2fDicksonSpec dicksonP)
    {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : F3ClB1Model f.natDegree),
      (f3ClB1RecogP f a).run O = some M → (orthEvenOuterP dicksonP f a M).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Km, hKm⟩ := multilinear_E_cost_le O hO hA
  obtain ⟨Kd, hKd⟩ := hD.cost hO hA
  obtain ⟨Ks, hKs⟩ := solveAffineOuterK0P_cost hO hA
  let Bd : ℕ → ℕ := fun X => Kd * (X + X ^ 2 + 2) ^ Kd
  have hBd : PolyB Bd := polyB_mul (polyB_const Kd) (polyB_pow (polyB_add (polyB_add polyB_id (polyB_pow polyB_id 2)) (polyB_const 2)) Kd)
  let Btot : ℕ → ℕ := fun X =>
    Km * (X + 2) ^ Km + Bd X + Ks * (X + X + X ^ 2 + (X ^ 3 + 1) + 2 * X ^ 2 + (Km * (X + 2) ^ Km + Bd X) + 2) ^ Ks
  have hBtot : PolyB Btot :=
    polyB_add (polyB_add (polyB_mul (polyB_const Km) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Km)) hBd)
      (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
        (polyB_pow polyB_id 2)) (polyB_add (polyB_pow polyB_id 3) (polyB_const 1)))
        (polyB_mul (polyB_const 2) (polyB_pow polyB_id 2)))
        (polyB_add (polyB_mul (polyB_const Km) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Km)) hBd)) (polyB_const 2)) Ks))
  obtain ⟨K, hK⟩ := hBtot
  refine ⟨K, fun f a M hrec => ?_⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := by
    have h1 : f.natDegree + 1 ≤ polySize f := by
      unfold polySize
      calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
        _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
    unfold X inSize; omega
  obtain ⟨_, _, _, _, _, _, _, hq_le, _, hf_le, hgV_le⟩ := recog_model_bounds O hrec
  unfold orthEvenOuterP
  rcases hζc : ffPrimGen? M.q M.ops with _ | ζ; · simp [Prog.cost_pure']
  rcases hpsc : orthEvenBasis? M with _ | ps; · simp [Prog.cost_pure']
  dsimp only
  rcases hs0c : orthS0Gens? M ζ false with _ | s0Gens; · simp [Prog.cost_pure']
  rcases hcosc : orthEvenCosets? M ps with _ | ⟨rc, tw0, cosetsA0⟩; · simp [Prog.cost_pure']
  dsimp only
  rw [Prog.cost_bind]
  have hms := hKm f a M hrec
  have hs0_len : s0Gens.length ≤ X ^ 3 + 1 := (orthS0Gens?_length_le hs0c).trans (by
    have h1 : f.natDegree * f.natDegree * M.q ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hdeg hdeg) (hq_le.trans hdeg)
    calc _ ≤ X * X * X + 1 := by omega
      _ = X ^ 3 + 1 := by ring)
  obtain ⟨hrc_len, hcos_len⟩ := orthEvenCosets?_length_le hcosc
  have hrc_le : rc.length ≤ X ^ 2 := hrc_len.trans ((Nat.mul_le_mul (hf_le.trans hdeg) (hq_le.trans hdeg)).trans (by rw [sq]))
  have hcos_le : cosetsA0.length ≤ 2 * X ^ 2 := hcos_len.trans (by
    have h1 : M.fDeg * (2 * M.q) ≤ X * (2 * X) := Nat.mul_le_mul (hf_le.trans hdeg) (Nat.mul_le_mul_left 2 (hq_le.trans hdeg))
    calc _ ≤ X * (2 * X) := h1
      _ = 2 * X ^ 2 := by ring)
  have htail : Prog.cost O (match (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
      | none => pure none
      | some ws => (dicksonP f a M rc tw0 >>= fun r =>
          (match r with
          | none => pure none
          | some E_dick => solveAffineOuterK0P f a M.origin M.gensV s0Gens cosetsA0
              (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick)))) ≤
      Bd X + Ks * (X + X + X ^ 2 + (X ^ 3 + 1) + 2 * X ^ 2 + (Km * (X + 2) ^ Km + Bd X) + 2) ^ Ks := by
    cases hm : (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O with
    | none => simp [Prog.cost_pure']
    | some ws =>
      dsimp only
      rw [Prog.cost_bind]
      have hdc_spec := hKd f a M rc tw0
      have hdc_c : (dicksonP f a M rc tw0).cost O ≤ Bd X :=
        hdc_spec.1.trans (Nat.mul_le_mul_left Kd (Nat.pow_le_pow_left (by have hin : inSize f a = X := rfl; rw [hin]; omega) Kd))
      refine Nat.add_le_add hdc_c ?_
      cases hd : (dicksonP f a M rc tw0).run O with
      | none => simp [Prog.cost_pure']
      | some E_dick =>
        dsimp only
        have hd_m : E_dick.length + (E_dick.map slpMeasure).sum ≤ Bd X :=
          (hdc_spec.2 E_dick hd).trans (Nat.mul_le_mul_left Kd (Nat.pow_le_pow_left (by have hin : inSize f a = X := rfl; rw [hin]; omega) Kd))
        have hsol := hKs f a M.origin M.gensV s0Gens cosetsA0
          (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick)
        have harg : f.natDegree + inSize f a + M.gensV.length + s0Gens.length + cosetsA0.length +
            (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick).length +
            ((((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1) ++ E_dick).map slpMeasure).sum + 2 ≤
            X + X + X ^ 2 + (X ^ 3 + 1) + 2 * X ^ 2 + (Km * (X + 2) ^ Km + Bd X) + 2 := by
          simp only [List.length_append, List.map_append, List.sum_append]
          have hms2 : ((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).length +
              (((formFamAndPairs M).2.map fun p => comboMultilinearSLP f.natDegree 2 ws p.1).map slpMeasure).sum ≤
              Km * (X + 2) ^ Km := hms.2 ws hm
          have hv2 : M.gensV.length ≤ X ^ 2 := hgV_le.trans (by rw [sq]; exact Nat.mul_le_mul hdeg hdeg)
          have hin : inSize f a = X := rfl
          rw [hin]; omega
        exact hsol.trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left harg Ks))
  calc _ ≤ Km * (X + 2) ^ Km + (Bd X + Ks * (X + X + X ^ 2 + (X ^ 3 + 1) + 2 * X ^ 2 + (Km * (X + 2) ^ Km + Bd X) + 2) ^ Ks) :=
      Nat.add_le_add hms.1 htail
    _ = Btot X := by dsimp [Btot]; omega
    _ ≤ K * (X + 2) ^ K := hK X

/-! ### Top-level `IsHABranchQRHFreeAlg` contract -/

theorem f3ClB1OuterCoreP_isHABranchQRHFreeAlg_of_dickson
    (dicksonP : Orth2fDicksonProg) (hD : Orth2fDicksonSpec dicksonP) :
    IsHABranchQRHFreeAlg IsF3ClB1Gal (f3ClB1OuterCoreP dicksonP) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hprim => ⟨fun gens hrun => ?_, fun _ hF3 => ?_⟩, fun hA => ?_⟩
  · unfold f3ClB1OuterCoreP at hrun
    rw [Prog.run_bind] at hrun
    cases hrec : (f3ClB1RecogP f a).run O with
    | none => rw [hrec] at hrun; simp at hrun
    | some M =>
      rw [hrec] at hrun; dsimp only at hrun
      have hV := f3ClB1RecogP_sound hLit hPrimLit hO hg hprim hrec
      cases hk : M.kind with
      | unitary => rw [hk] at hrun; exact unitaryOuterP_sound hO hPrimLit hg hV hk hrun
      | orth =>
        rw [hk] at hrun; dsimp only at hrun
        by_cases hp2 : (M.p == 2) = true
        · rw [ite_eq_left hp2] at hrun
          exact orthEvenOuterP_sound hD hO hPrimLit hg hV hk (beq_iff_eq.1 hp2) hrun
        · rw [ite_eq_right hp2] at hrun
          exact orthOddOuterP_sound hO hPrimLit hg hV hk (fun h => hp2 (beq_iff_eq.2 h)) hrun
  · obtain ⟨M, hrec⟩ := f3ClB1RecogP_complete hLit hPrimLit hO hg hF3
    have hV := f3ClB1RecogP_sound hLit hPrimLit hO hg hprim hrec
    have hex : ∃ gens, (match M.kind with
        | .unitary => unitaryOuterP f a M
        | .orth => if M.p == 2 then orthEvenOuterP dicksonP f a M else orthOddOuterP f a M).run O = some gens := by
      cases hk : M.kind with
      | unitary => obtain ⟨gens, h1, _⟩ := unitaryOuterP_complete hO hPrimLit hg hV hk; exact ⟨gens, h1⟩
      | orth =>
        dsimp only
        by_cases hp2 : (M.p == 2) = true
        · rw [ite_eq_left hp2]
          obtain ⟨gens, h1, _⟩ := orthEvenOuterP_complete hD hO hPrimLit hg hV hk (beq_iff_eq.1 hp2)
          exact ⟨gens, h1⟩
        · rw [ite_eq_right hp2]
          obtain ⟨gens, h1, _⟩ := orthOddOuterP_complete hO hPrimLit hg hV hk (fun h => hp2 (beq_iff_eq.2 h))
          exact ⟨gens, h1⟩
    obtain ⟨gens, hrun⟩ := hex
    exact ⟨gens, by unfold f3ClB1OuterCoreP; rw [Prog.run_bind, hrec]; exact hrun⟩
  · obtain ⟨Kr, hKr⟩ := f3ClB1RecogP_cost hO hA
    obtain ⟨Ku, hKu⟩ := unitaryOuterP_cost hO hA
    obtain ⟨Ke, hKe⟩ := orthEvenOuterP_cost hD hO hA
    obtain ⟨Ko, hKo⟩ := orthOddOuterP_cost hO hA
    let K := Kr + Ku + Ke + Ko + 1
    refine ⟨K, fun f a => ?_⟩
    set X := inSize f a
    unfold f3ClB1OuterCoreP
    rw [Prog.cost_bind]
    have hrec_c : (f3ClB1RecogP f a).cost O ≤ Kr * (X + 2) ^ Kr := hKr f a
    have htail : Prog.cost O (match (f3ClB1RecogP f a).run O with
        | none => pure none
        | some M => match M.kind with
            | .unitary => unitaryOuterP f a M
            | .orth => if M.p == 2 then orthEvenOuterP dicksonP f a M else orthOddOuterP f a M) ≤
        (Ku + Ke + Ko) * (X + 2) ^ (Ku + Ke + Ko) := by
      cases hr : (f3ClB1RecogP f a).run O with
      | none => simp [Prog.cost_pure']
      | some M =>
        dsimp only
        cases hk : M.kind with
        | unitary =>
          dsimp only
          exact (hKu f a M hr).trans
            (Nat.mul_le_mul (by omega : Ku ≤ Ku + Ke + Ko)
              (Nat.pow_le_pow_right (by omega : 1 ≤ X + 2) (by omega : Ku ≤ Ku + Ke + Ko)))
        | orth =>
          dsimp only; split_ifs
          · exact (hKe f a M hr).trans
              (Nat.mul_le_mul (by omega : Ke ≤ Ku + Ke + Ko)
                (Nat.pow_le_pow_right (by omega : 1 ≤ X + 2) (by omega : Ke ≤ Ku + Ke + Ko)))
          · exact (hKo f a M hr).trans
              (Nat.mul_le_mul (by omega : Ko ≤ Ku + Ke + Ko)
                (Nat.pow_le_pow_right (by omega : 1 ≤ X + 2) (by omega : Ko ≤ Ku + Ke + Ko)))
    have hp1 : Kr * (X + 2) ^ Kr ≤ Kr * (X + 2) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hp2 : (Ku + Ke + Ko) * (X + 2) ^ (Ku + Ke + Ko) ≤ (Ku + Ke + Ko) * (X + 2) ^ K :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    calc _ ≤ Kr * (X + 2) ^ Kr + (Ku + Ke + Ko) * (X + 2) ^ (Ku + Ke + Ko) := Nat.add_le_add hrec_c htail
      _ ≤ Kr * (X + 2) ^ K + (Ku + Ke + Ko) * (X + 2) ^ K := Nat.add_le_add hp1 hp2
      _ ≤ K * (X + 2) ^ K := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)

end MainOuter

end

end GaloisGroups.E2E.Primitive.PhaseC_HA


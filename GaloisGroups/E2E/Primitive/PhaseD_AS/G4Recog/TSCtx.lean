import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSDescentComplete
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.TSBoundsOrth
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.SingComplete

/-!
# `TS_k` Action Completeness & Shared `g4RecogCandsP` / Singular-Match Bridges
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ActionCompleteTS`)

Provides:
1. Shared entry lemmas `g4RecogCandsP_mem_of_candsS`, `g4RecogCandsP_mem_of_tsCand`,
   `g4RecogCandsP_mem_of_nkCand` and `four_le_deg_of_g4Cutoff_lt`.
2. Shared singular-point completeness bridges `trySingCandP_of_sing_match_{sp,su,orth}`
   (reused by both `TS_k` descent and `N_k` orbital-join completeness).
3. Concrete `PolarTSCtx` instances (`polarTSCtx_{sp,su,orth}`) for symplectic, Hermitian, and
   quadratic spaces in all characteristics.
4. Witt collinear-pair transitivity on `TS_k` and full `g4RecogCandsP_complete_ts`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4ActionCompleteTS

/-! ## 1. Shared Entry Helpers for `g4RecogCandsP` -/

/-- `g4Cutoff f.natDegree < |GalLab f ℓ|` on a valid input forces `4 ≤ f.natDegree`. -/
theorem four_le_deg_of_g4Cutoff_lt {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)) :
    4 ≤ f.natDegree := by
  have hpos : 1 ≤ f.natDegree := by
    have hnd : f.natDegree ≠ 0 := fun h0 => by
      have h1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg.1 h0
      exact hg.2.1.not_isUnit (h1 ▸ isUnit_one)
    omega
  have hle : Nat.card (GalLab f ℓ) ≤ Nat.factorial f.natDegree := by
    calc Nat.card (GalLab f ℓ)
        ≤ Nat.card (Perm (Fin f.natDegree)) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Nat.factorial f.natDegree := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  by_contra hlt
  have hlt4 : f.natDegree ≤ 3 := by omega
  have hfac : f.natDegree.factorial ≤ 6 := by
    rcases (show f.natDegree = 1 ∨ f.natDegree = 2 ∨ f.natDegree = 3 by omega) with h | h | h <;> rw [h] <;> decide
  have hcut : 6 ≤ g4Cutoff f.natDegree := by
    unfold g4Cutoff
    calc 6 ≤ 6 * f.natDegree := by omega
      _ = (6 * f.natDegree) ^ 1 := (pow_one _).symm
      _ ≤ (6 * f.natDegree) ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem landau_none_of_g4Cutoff_lt {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ)) :
    (Core.landauLabP f a (g4Cutoff f.natDegree)).run O = none := by
  have h4 := four_le_deg_of_g4Cutoff_lt hg hbig
  have hpos : 0 < g4Cutoff f.natDegree := by unfold g4Cutoff; exact pow_pos (by omega) 16
  exact ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (g4Cutoff f.natDegree) hg hpos).2 hbig

/-- Path-1 membership in `g4RecogCandsP` (`S`). -/
theorem g4RecogCandsP_mem_of_candsS {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (verifySingSpaceP f f.natDegree (fun i => [i]) f a).run O) :
    mdl ∈ (g4RecogCandsP f a).run O := by
  have h4 := four_le_deg_of_g4Cutoff_lt hg hbig
  have hnone := landau_none_of_g4Cutoff_lt hO hg hbig
  unfold g4RecogCandsP
  simp only [show ¬ (f.natDegree < 4) by omega, ↓reduceIte, Prog.run_bind, hnone,
    Option.isSome_none, Bool.false_eq_true, Prog.run_pure', List.mem_append]
  exact Or.inl (Or.inl hmem)

/-- Path-2 membership in `g4RecogCandsP` (`TS_k`). -/
theorem g4RecogCandsP_mem_of_tsCand {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {O₂ : List (Fin 2 ↪ Fin f.natDegree)}
    (hO₂ : O₂ ∈ (tupleOrbFastP f a 2).run O) (hne : (!O₂.isEmpty) = true)
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (trySingCandP f a (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).1
      (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).2.2).run O) :
    mdl ∈ (g4RecogCandsP f a).run O := by
  have h4 := four_le_deg_of_g4Cutoff_lt hg hbig
  have hnone := landau_none_of_g4Cutoff_lt hO hg hbig
  unfold g4RecogCandsP
  simp only [show ¬ (f.natDegree < 4) by omega, ↓reduceIte, Prog.run_bind, hnone,
    Option.isSome_none, Bool.false_eq_true, Prog.run_pure', Prog.run_mapM,
    List.mem_append, List.mem_flatten, List.mem_map]
  left; right
  refine ⟨(trySingCandP f a (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).1
    (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).2.2).run O, ?_, hmem⟩
  refine ⟨⟨(polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).1,
    (polarGrassDescent (pairOrbGraph f.natDegree O₂).adj).2.2⟩, ?_, rfl⟩
  exact ⟨O₂, List.mem_filter.2 ⟨hO₂, hne⟩, rfl⟩

/-- Path-3 membership in `g4RecogCandsP` (`N_k`). -/
theorem g4RecogCandsP_mem_of_nkCand {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hbig : g4Cutoff f.natDegree < Nat.card (GalLab f ℓ))
    {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)}
    (hmem_c : (⟨M, B_pts⟩ : Σ M : ℕ, Fin M → List (Fin f.natDegree)) ∈
      nKBlockCands ((tupleOrbFastP f a 0).run O) ((tupleOrbFastP f a 1).run O)
        ((tupleOrbFastP f a 2).run O) ((tupleOrbFastP f a 3).run O)
        ((tupleOrbFastP f a 4).run O))
    {mdl : G4Model f.natDegree}
    (hmem : mdl ∈ (trySingCandP f a M B_pts).run O) :
    mdl ∈ (g4RecogCandsP f a).run O := by
  have h4 := four_le_deg_of_g4Cutoff_lt hg hbig
  have hnone := landau_none_of_g4Cutoff_lt hO hg hbig
  unfold g4RecogCandsP
  simp only [show ¬ (f.natDegree < 4) by omega, ↓reduceIte, Prog.run_bind, hnone,
    Option.isSome_none, Bool.false_eq_true, Prog.run_pure', Prog.run_mapM,
    List.mem_append, List.mem_flatten, List.mem_map]
  right
  exact ⟨(trySingCandP f a M B_pts).run O, ⟨⟨M, B_pts⟩, hmem_c, rfl⟩, hmem⟩

/-! ## 2. Shared Singular-Point Match Bridges (`trySingCandP_of_sing_match_{sp,su,orth}`) -/

theorem trySingCandP_of_sing_match_sp (hLit : Literature) {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e d M : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd10 : 10 ≤ d) (hEven : Even d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hPSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    {B_pts : Fin M → List (Fin f.natDegree)} (hB : IsSubsetFamily (GalLab f ℓ) B_pts)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * f.natDegree) (hinc : isIncInjectiveB B_pts = true)
    (φ : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hconj : (subsetFamilyHom ℓ hB).range.map (Equiv.permCongrHom φ).toMonoidHom = H) :
    ∃ mdl ∈ (trySingCandP f a M B_pts).run O,
      mdl.data.kind = .sp ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  classical
  let perpS : Fin M → Fin M → Bool := fun x y => decide (B (φ x).rep (φ y).rep = 0)
  have hperp : ∀ x y : Fin M, perpS x y = true ↔ B (φ x).rep (φ y).rep = 0 := fun _ _ => decide_eq_true_iff
  have hR3 := polar_rank3_sp hLit he hd10 B hAlt hNd hPSp hH_le φ hconj hperp
  obtain ⟨D, hD_mem, hD_ver, hk, hp, he', hd⟩ :=
    buildProjPolarData?_complete_sp (n := f.natDegree) he hd10 hEven hM4 hM6n B hAlt hNd φ hperp
  obtain ⟨mdl, hmdl, -, hk', hp', he'', hd'⟩ := trySingCandP_complete_of_rank3 hO hg hB hM4 hM6n hinc hR3 hD_mem hD_ver
  exact ⟨mdl, hmdl, hk'.trans hk, hp'.trans hp, he''.trans he', hd'.trans hd⟩

theorem trySingCandP_of_sing_match_su (hPrimLit : PrimitiveLiterature) {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p f0 d M : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0) (hd10 : 10 ≤ d)
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f0)) → (Fin d → GaloisField p (2 * f0)) → GaloisField p (2 * f0))
    (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0))))}
    (hPSU : PSU (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)) B)
    (hinv : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B)
    {B_pts : Fin M → List (Fin f.natDegree)} (hBf : IsSubsetFamily (GalLab f ℓ) B_pts)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * f.natDegree) (hinc : isIncInjectiveB B_pts = true)
    (φ : Fin M ≃ {P : ℙ (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)) // B P.rep P.rep = 0})
    (hconj : (subsetFamilyHom ℓ hBf).range.map (Equiv.permCongrHom φ).toMonoidHom =
      (restrictPermSub (H := H) (SingPtsU B) hinv).range) :
    ∃ mdl ∈ (trySingCandP f a M B_pts).run O,
      mdl.data.kind = .su ∧ mdl.data.p = p ∧ mdl.data.e = 2 * f0 ∧ mdl.data.d = d := by
  classical
  let perpS : Fin M → Fin M → Bool := fun x y => decide (B (φ x).1.rep (φ y).1.rep = 0)
  have hperp : ∀ x y : Fin M, perpS x y = true ↔ B (φ x).1.rep (φ y).1.rep = 0 := fun _ _ => decide_eq_true_iff
  have hR3 := polar_rank3_su hPrimLit hf0 hd10 σ hσ hne B hB hPSU hH_le hinv φ hconj hperp
  obtain ⟨D, hD_mem, hD_ver, hk, hp, he', hd⟩ :=
    buildProjPolarData?_complete_su (n := f.natDegree) hf0 (by omega) hM4 hM6n σ hσ hne B hB φ hperp
  obtain ⟨mdl, hmdl, -, hk', hp', he'', hd'⟩ := trySingCandP_complete_of_rank3 hO hg hBf hM4 hM6n hinc hR3 hD_mem hD_ver
  exact ⟨mdl, hmdl, hk'.trans hk, hp'.trans hp, he''.trans he', hd'.trans hd⟩

theorem trySingCandP_of_sing_match_orth (hPrimLit : PrimitiveLiterature) {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e d M : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd10 : 10 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hOm : POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H)
    (hH_le : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (hinv : ∀ π ∈ H, ∀ P, P ∈ SingPtsO Q ↔ π P ∈ SingPtsO Q)
    {B_pts : Fin M → List (Fin f.natDegree)} (hBf : IsSubsetFamily (GalLab f ℓ) B_pts)
    (hM4 : 4 ≤ M) (hM6n : M ≤ 6 * f.natDegree) (hinc : isIncInjectiveB B_pts = true)
    (φ : Fin M ≃ {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})
    (hconj : (subsetFamilyHom ℓ hBf).range.map (Equiv.permCongrHom φ).toMonoidHom =
      (restrictPermSub (H := H) (SingPtsO Q) hinv).range) :
    ∃ mdl ∈ (trySingCandP f a M B_pts).run O,
      mdl.data.kind = .orth ∧ mdl.data.p = p ∧ mdl.data.e = e ∧ mdl.data.d = d := by
  classical
  let perpS : Fin M → Fin M → Bool := fun x y => decide (QuadraticMap.polarBilin Q (φ x).1.rep (φ y).1.rep = 0)
  have hperp : ∀ x y : Fin M, perpS x y = true ↔ QuadraticMap.polarBilin Q (φ x).1.rep (φ y).1.rep = 0 :=
    fun _ _ => decide_eq_true_iff
  have hR3 := polar_rank3_orth hPrimLit he hd10 Q hQ hOm hH_le hinv φ hconj hperp
  obtain ⟨D, hD_mem, hD_ver, hk, hp, he', hd⟩ :=
    buildProjPolarData?_complete_orth (n := f.natDegree) he (by omega) hM4 hM6n Q hQ φ hperp
  obtain ⟨mdl, hmdl, -, hk', hp', he'', hd'⟩ := trySingCandP_complete_of_rank3 hO hg hBf hM4 hM6n hinc hR3 hD_mem hD_ver
  exact ⟨mdl, hmdl, hk'.trans hk, hp'.trans hp, he''.trans he', hd'.trans hd⟩

/-! ## 3. Shared Nondegenerate-Complement Lemma & `PolarTSCtx` Instances (`Sp`, `SU`, `O`) -/

/-- Orthogonal complement `A^⊥` and nondegenerate complement `C` of `A ∩ A^⊥` inside `A^⊥` for any
symmetric/alternating nondegenerate bilinear form `B` on `V`. -/
theorem exists_nondeg_compl_bilin {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (hNd : B.Nondegenerate)
    (hSym : ∀ x y, B x y = 0 ↔ B y x = 0)
    (A : Submodule K V) :
    ∃ C : Submodule K V,
      (∀ a ∈ A, ∀ c ∈ C, B a c = 0) ∧
      Disjoint A C ∧
      Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C ∧
      (∀ c ∈ C, (∀ c' ∈ C, B c c' = 0) → c = 0) := by
  classical
  let Ap : Submodule K V :=
    { carrier := {v | ∀ a ∈ A, B a v = 0}
      add_mem' := fun hx hy a ha => by change B a (_ + _) = 0; simp [hx a ha, hy a ha]
      zero_mem' := fun a _ => by simp
      smul_mem' := fun r _ hx a ha => by change B a (r • _) = 0; simp [hx a ha] }
  have hdimAp : Module.finrank K V - Module.finrank K A ≤ Module.finrank K Ap := by
    let bA := Module.finBasis K A
    let ev : V →ₗ[K] (Fin (Module.finrank K A) → K) :=
      { toFun := fun v i => B (bA i).1 v
        map_add' := fun _ _ => funext fun _ => by simp
        map_smul' := fun _ _ => funext fun _ => by simp }
    have hker : LinearMap.ker ev ≤ Ap := fun v hv a ha => by
      have ha_eq : a = ∑ i, (bA.repr ⟨a, ha⟩ i) • (bA i).1 := by
        have h1 := congrArg A.subtype (bA.sum_repr ⟨a, ha⟩); rw [map_sum] at h1; simpa [map_smul] using h1.symm
      rw [ha_eq, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by
        have hvi : B (bA i).1 v = 0 := congrFun hv i
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hvi, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K A := by
      simpa using Submodule.finrank_le (LinearMap.range ev)
    have hle := Submodule.finrank_mono hker; omega
  have hApp_eq : ∀ v : V, (∀ w ∈ Ap, B v w = 0) → v ∈ A := by
    let App : Submodule K V :=
      { carrier := {v | ∀ w ∈ Ap, B v w = 0}
        add_mem' := fun hx hy w hw => by change B (_ + _) w = 0; simp [hx w hw, hy w hw]
        zero_mem' := fun w _ => by simp
        smul_mem' := fun r _ hx w hw => by change B (r • _) w = 0; simp [hx w hw] }
    have hAle : A ≤ App := fun a ha w hw => hw a ha
    have hdimApp : Module.finrank K App ≤ Module.finrank K A := by
      let bP := Module.finBasis K Ap
      let ev2 : V →ₗ[K] (Fin (Module.finrank K Ap) → K) :=
        { toFun := fun v i => B v (bP i).1
          map_add' := fun _ _ => funext fun _ => by simp
          map_smul' := fun _ _ => funext fun _ => by simp }
      let bV := Module.finBasis K V
      let Φ : V →ₗ[K] (Fin (Module.finrank K V) → K) :=
        { toFun := fun v j => B v (bV j)
          map_add' := fun _ _ => funext fun _ => by simp
          map_smul' := fun _ _ => funext fun _ => by simp }
      have hΦ_inj : Function.Injective Φ := fun x y hxy => sub_eq_zero.1 (hNd.1 (x - y) fun z => by
        have hz : z = ∑ j, bV.repr z j • bV j := (bV.sum_repr z).symm
        rw [hz, map_sum]; refine Finset.sum_eq_zero fun j _ => ?_
        have hΦj : B x (bV j) = B y (bV j) := congrFun hxy j
        rw [map_smul, smul_eq_mul, map_sub, LinearMap.sub_apply, sub_eq_zero.2 hΦj, mul_zero])
      have hΦ_surj : Function.Surjective Φ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).1 hΦ_inj
      have hev2_surj : Function.Surjective ev2 := fun y => by
        obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl Ap
        let ℓ : V →ₗ[K] K := ((bP.constr K y).comp (LinearMap.fst K Ap Wc)).comp
          (Submodule.prodEquivOfIsCompl Ap Wc hWc).symm.toLinearMap
        obtain ⟨v, hv⟩ := hΦ_surj (fun j => ℓ (bV j))
        have hv_all : ∀ x : V, B v x = ℓ x := fun x => by
          have hx : x = ∑ j, bV.repr x j • bV j := (bV.sum_repr x).symm
          rw [hx, map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          have hvj : B v (bV j) = ℓ (bV j) := congrFun hv j
          rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hvj]
        refine ⟨v, funext fun i => ?_⟩
        have hpair : Submodule.prodEquivOfIsCompl Ap Wc hWc (bP i, 0) = (bP i).1 := by simp
        change B v (bP i).1 = y i
        rw [hv_all (bP i).1]
        change (bP.constr K y) ((Submodule.prodEquivOfIsCompl Ap Wc hWc).symm (bP i).1).1 = y i
        rw [← hpair, LinearEquiv.symm_apply_apply]; simp
      have hrk := LinearMap.finrank_range_add_finrank_ker ev2
      rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun] at hrk
      have hle : App ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ (bP i).2
      have hfm := Submodule.finrank_mono hle
      omega
    have hEq := Submodule.eq_of_le_of_finrank_eq hAle (le_antisymm (Submodule.finrank_mono hAle) hdimApp)
    intro v hv; exact hEq.symm ▸ hv
  let I : Submodule K Ap := A.comap Ap.subtype
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl I
  let C : Submodule K V := C0.map Ap.subtype
  have hCle : C ≤ Ap := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hI_dim : Module.finrank K I ≤ Module.finrank K A := by
    have hle : I.map Ap.subtype ≤ A := by rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ap.subtype Subtype.val_injective I)]
    exact Submodule.finrank_mono hle
  have hCdim : Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ap.subtype Subtype.val_injective C0)]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq I C0
    rw [hC0.sup_eq_top, hC0.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1; omega
  have hdisj : Disjoint A C := by
    rw [Submodule.disjoint_def]; rintro x hxA ⟨w, hwC, rfl⟩
    exact congrArg Subtype.val ((Submodule.disjoint_def.1 hC0.disjoint) w hxA hwC)
  have hndC : ∀ c ∈ C, (∀ c' ∈ C, B c c' = 0) → c = 0 := fun c hc hc0 => by
    have hcApp : ∀ w ∈ Ap, B c w = 0 := fun w hw => by
      obtain ⟨u, huI, y, hyC, huy⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : Ap) ∈ I ⊔ C0 by rw [hC0.sup_eq_top]; trivial)
      have hw_eq : w = u.1 + y.1 := congrArg Subtype.val huy.symm
      rw [hw_eq, map_add, (hSym c u.1).2 ((hCle hc) u.1 huI), zero_add]
      exact hc0 y.1 ⟨y, hyC, rfl⟩
    exact (Submodule.disjoint_def.1 hdisj) c (hApp_eq c hcApp) hc
  exact ⟨C, fun a ha c hc => (hCle hc) a ha, hdisj, hCdim, hndC⟩

/-- Same nondegenerate complement `C` inside `A^⊥` for a nondegenerate Hermitian form `B`. -/
theorem exists_nondeg_compl_herm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B)
    (A : Submodule K V) :
    ∃ C : Submodule K V,
      (∀ a ∈ A, ∀ c ∈ C, B a c = 0) ∧
      Disjoint A C ∧
      Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C ∧
      (∀ c ∈ C, (∀ c' ∈ C, B c c' = 0) → c = 0) := by
  classical
  let Ap : Submodule K V :=
    { carrier := {v | ∀ a ∈ A, B a v = 0}
      add_mem' := fun hx hy a ha => by change B a (_ + _) = 0; rw [hB.1, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => hermitian_zero_right hB a
      smul_mem' := fun r _ hx a ha => by change B a (r • _) = 0; rw [hB.2.1, hx a ha, mul_zero] }
  have hdimAp : Module.finrank K V - Module.finrank K A ≤ Module.finrank K Ap := by
    let bA := Module.finBasis K A
    let ev : V →ₗ[K] (Fin (Module.finrank K A) → K) :=
      { toFun := fun v i => B (bA i).1 v
        map_add' := fun _ _ => funext fun _ => hB.1 _ _ _
        map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
    have hker : LinearMap.ker ev ≤ Ap := fun v hv a ha => by
      have ha_eq : a = ∑ i, (bA.repr ⟨a, ha⟩ i) • (bA i).1 := by
        have h1 := congrArg A.subtype (bA.sum_repr ⟨a, ha⟩); rw [map_sum] at h1; simpa [map_smul] using h1.symm
      rw [ha_eq, hermitian_sum_left hB]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hvi : B (bA i).1 v = 0 := congrFun hv i
      rw [hermitian_smul_left hB, hvi, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    have hrg : Module.finrank K (LinearMap.range ev) ≤ Module.finrank K A := by
      simpa using Submodule.finrank_le (LinearMap.range ev)
    have hle := Submodule.finrank_mono hker; omega
  have hApp_eq : ∀ v : V, (∀ w ∈ Ap, B v w = 0) → v ∈ A := by
    let App : Submodule K V :=
      { carrier := {v | ∀ w ∈ Ap, B v w = 0}
        add_mem' := fun hx hy w hw => by change B (_ + _) w = 0; rw [hermitian_add_left hB, hx w hw, hy w hw, add_zero]
        zero_mem' := fun w _ => hermitian_zero_left hB w
        smul_mem' := fun r _ hx w hw => by change B (r • _) w = 0; rw [hermitian_smul_left hB, hx w hw, mul_zero] }
    have hAle : A ≤ App := fun a ha w hw => hw a ha
    have hdimApp : Module.finrank K App ≤ Module.finrank K A := by
      let bP := Module.finBasis K Ap
      let ev2' : V →ₗ[K] (Fin (Module.finrank K Ap) → K) :=
        { toFun := fun v i => B (bP i).1 v
          map_add' := fun _ _ => funext fun _ => hB.1 _ _ _
          map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
      have hev2'_surj : Function.Surjective ev2' := by
        by_contra hns
        have hlt : Module.finrank K (LinearMap.range ev2') < Module.finrank K (Fin (Module.finrank K Ap) → K) := by
          by_contra hge
          have hle := Submodule.finrank_le (LinearMap.range ev2')
          have htop := Submodule.eq_top_of_finrank_eq (le_antisymm hle (by omega))
          exact hns (LinearMap.range_eq_top.1 htop)
        obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range ev2')
        have hC'pos : 0 < Module.finrank K C' := by
          have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ev2') C'
          rw [hC'.sup_eq_top, hC'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this; omega
        let bC' := Module.finBasis K C'
        let φ : (Fin (Module.finrank K Ap) → K) →ₗ[K] K :=
          ((bC'.coord ⟨0, hC'pos⟩).comp (LinearMap.snd K (LinearMap.range ev2') C')).comp
            (Submodule.prodEquivOfIsCompl (LinearMap.range ev2') C' hC').symm.toLinearMap
        have hφ_ne : φ ≠ 0 := fun h0 => by
          have h1 := LinearMap.congr_fun h0 (bC' ⟨0, hC'pos⟩).1
          have hp : Submodule.prodEquivOfIsCompl (LinearMap.range ev2') C' hC' (0, bC' ⟨0, hC'pos⟩) = (bC' ⟨0, hC'pos⟩).1 := by simp
          change (bC'.coord ⟨0, hC'pos⟩) ((Submodule.prodEquivOfIsCompl _ _ hC').symm (bC' ⟨0, hC'pos⟩).1).2 = 0 at h1
          rw [← hp, LinearEquiv.symm_apply_apply] at h1; simp at h1
        have hφ_ker : ∀ v : V, φ (ev2' v) = 0 := fun v => by
          change (bC'.coord ⟨0, hC'pos⟩) ((Submodule.prodEquivOfIsCompl _ _ hC').symm (ev2' v)).2 = 0
          have hp : Submodule.prodEquivOfIsCompl (LinearMap.range ev2') C' hC' (⟨ev2' v, ⟨v, rfl⟩⟩, 0) = ev2' v := by simp
          rw [← hp, LinearEquiv.symm_apply_apply]; simp
        let w : V := ∑ i : Fin (Module.finrank K Ap), (σ.symm (φ (Pi.single i 1))) • (bP i).1
        have hw0 : w = 0 := hB.2.2.2 w fun v => by
          rw [hermitian_sum_left hB]
          have hsum : ∑ i, B ((σ.symm (φ (Pi.single i 1))) • (bP i).1) v = φ (ev2' v) := by
            have hev_eq : ev2' v = ∑ i, (ev2' v i) • Pi.single i (1 : K) := by
              funext j; simp [Finset.sum_apply, Pi.single_apply]
            conv_rhs => rw [hev_eq, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hermitian_smul_left hB, RingEquiv.apply_symm_apply, map_smul, smul_eq_mul, mul_comm]; rfl
          rw [hsum, hφ_ker v]
        have hcoeffs : ∀ i, φ (Pi.single i 1) = 0 := fun i => by
          have hwAp : (∑ j : Fin (Module.finrank K Ap), (σ.symm (φ (Pi.single j 1))) • bP j) = 0 :=
            Subtype.ext (by rw [Submodule.coe_sum]; simpa using hw0)
          have hli := Fintype.linearIndependent_iff.1 bP.linearIndependent
            (fun j => σ.symm (φ (Pi.single j 1))) hwAp i
          have := congrArg σ hli; rwa [RingEquiv.apply_symm_apply, map_zero] at this
        exact hφ_ne (LinearMap.ext fun z => by
          have hz : z = ∑ i, z i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hz, map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hcoeffs i, smul_zero])
      have hrk := LinearMap.finrank_range_add_finrank_ker ev2'
      rw [LinearMap.range_eq_top.2 hev2'_surj, finrank_top, Module.finrank_fin_fun] at hrk
      have hApp_ker : App ≤ LinearMap.ker ev2' := fun v hv => funext fun i => by
        have h1 := hv (bP i).1 (bP i).2
        change B (bP i).1 v = 0
        rw [hB.2.2.1, h1, map_zero]
      exact (Submodule.finrank_mono hApp_ker).trans (by omega)
    have hEq := Submodule.eq_of_le_of_finrank_eq hAle (le_antisymm (Submodule.finrank_mono hAle) hdimApp)
    intro v hv; exact hEq.symm ▸ hv
  let I : Submodule K Ap := A.comap Ap.subtype
  obtain ⟨C0, hC0⟩ := Submodule.exists_isCompl I
  let C : Submodule K V := C0.map Ap.subtype
  have hCle : C ≤ Ap := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hI_dim : Module.finrank K I ≤ Module.finrank K A := by
    have hle : I.map Ap.subtype ≤ A := by rintro _ ⟨x, hx, rfl⟩; exact hx
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ap.subtype Subtype.val_injective I)]
    exact Submodule.finrank_mono hle
  have hCdim : Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C := by
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Ap.subtype Subtype.val_injective C0)]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq I C0
    rw [hC0.sup_eq_top, hC0.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1; omega
  have hdisj : Disjoint A C := by
    rw [Submodule.disjoint_def]; rintro x hxA ⟨w, hwC, rfl⟩
    exact congrArg Subtype.val ((Submodule.disjoint_def.1 hC0.disjoint) w hxA hwC)
  have hndC : ∀ c ∈ C, (∀ c' ∈ C, B c c' = 0) → c = 0 := fun c hc hc0 => by
    have hcApp : ∀ w ∈ Ap, B c w = 0 := fun w hw => by
      obtain ⟨u, huI, y, hyC, huy⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : Ap) ∈ I ⊔ C0 by rw [hC0.sup_eq_top]; trivial)
      have hw_eq : w = u.1 + y.1 := congrArg Subtype.val huy.symm
      have hcu : B c u.1 = 0 := by rw [hB.2.2.1, (hCle hc) u.1 huI, map_zero]
      rw [hw_eq, hB.1, hcu, zero_add]; exact hc0 y.1 ⟨y, hyC, rfl⟩
    exact (Submodule.disjoint_def.1 hdisj) c (hApp_eq c hcApp) hc
  exact ⟨C, fun a ha c hc => (hCle hc) a ha, hdisj, hCdim, hndC⟩

/-- Given a subspace `PiSub` and a vector `x ∉ PiSub`, there exists a linear functional
vanishing on `PiSub` and taking value `1` at `x`. -/
private lemma exists_linearForm_zero_on_one_at {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (PiSub : Submodule K V) {x : V} (hxPi : x ∉ PiSub) :
    ∃ ℓ : V →ₗ[K] K, (∀ a ∈ PiSub, ℓ a = 0) ∧ ℓ x = 1 := by
  let Px : Submodule K V := PiSub ⊔ K ∙ x
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl Px
  have hx_ne : x ≠ 0 := fun h0 => hxPi (h0 ▸ PiSub.zero_mem)
  have hdisj_x : Disjoint PiSub (K ∙ x) := by
    rw [Submodule.disjoint_def]; intro z hzP hzx; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hzx
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; exact hxPi (by have := PiSub.smul_mem c⁻¹ hzP; rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this)
  have hcompl_Px : IsCompl (PiSub.comap Px.subtype) ((K ∙ x).comap Px.subtype) :=
    ⟨by rw [Submodule.disjoint_def]; intro z h1 h2; exact Subtype.ext ((Submodule.disjoint_def.1 hdisj_x) z.1 h1 h2),
     by rw [codisjoint_iff, eq_top_iff]; intro z _; obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 z.2
        have hz : z = ⟨p, Submodule.mem_sup_left hp⟩ + ⟨q, Submodule.mem_sup_right hq⟩ := Subtype.ext hpq.symm
        rw [hz]; exact Submodule.add_mem_sup hp hq⟩
  let ePx := Submodule.prodEquivOfIsCompl (PiSub.comap Px.subtype) ((K ∙ x).comap Px.subtype) hcompl_Px
  let xPx : Px := ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)⟩
  have hxPx_ne : xPx ≠ 0 := fun h => hx_ne (congrArg Subtype.val h)
  let eSpan : ((K ∙ x).comap Px.subtype : Submodule K Px) ≃ₗ[K] (K ∙ xPx : Submodule K Px) :=
    LinearEquiv.ofEq _ _ (by
      ext ⟨v, hv⟩; simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext hc⟩
      · rintro ⟨c, hc⟩; exact ⟨c, congrArg Subtype.val hc⟩)
  let f0 : Px →ₗ[K] K :=
    ((LinearEquiv.toSpanNonzeroSingleton K Px xPx hxPx_ne).symm.toLinearMap.comp
      eSpan.toLinearMap).comp ((LinearMap.snd K _ _).comp ePx.symm.toLinearMap)
  let ℓ : V →ₗ[K] K := (f0.comp (LinearMap.fst K Px W)).comp
    (Submodule.prodEquivOfIsCompl Px W hW).symm.toLinearMap
  refine ⟨ℓ, fun a ha => ?_, ?_⟩
  · have h1 : Submodule.prodEquivOfIsCompl Px W hW (⟨a, Submodule.mem_sup_left ha⟩, 0) = a := by simp
    have ha_in : (⟨a, Submodule.mem_sup_left ha⟩ : Px) ∈ PiSub.comap Px.subtype := ha
    have h2 : ePx.symm ⟨a, Submodule.mem_sup_left ha⟩ = (⟨⟨a, Submodule.mem_sup_left ha⟩, ha_in⟩, 0) :=
      ePx.symm_apply_eq.2 (by simp [ePx])
    change f0 ((Submodule.prodEquivOfIsCompl Px W hW).symm a).1 = 0
    rw [← h1, LinearEquiv.symm_apply_apply]; dsimp only [f0, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h2, LinearMap.snd_apply, LinearEquiv.map_zero, LinearEquiv.map_zero]
  · have h1 : Submodule.prodEquivOfIsCompl Px W hW (xPx, 0) = x := by simp [xPx]
    have hx_in : xPx ∈ (K ∙ x).comap Px.subtype := Submodule.mem_span_singleton_self x
    have h2 : ePx.symm xPx = (0, ⟨xPx, hx_in⟩) := ePx.symm_apply_eq.2 (by simp [ePx])
    change f0 ((Submodule.prodEquivOfIsCompl Px W hW).symm x).1 = 1
    rw [← h1, LinearEquiv.symm_apply_apply]; dsimp only [f0, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h2]
    simp only [LinearMap.snd_apply]
    apply (LinearEquiv.toSpanNonzeroSingleton K Px xPx hxPx_ne).injective
    rw [LinearEquiv.apply_symm_apply]; ext; simp [LinearEquiv.toSpanNonzeroSingleton, eSpan]

/-- `PolarTSCtx` for symplectic `(V, B)`. -/
def polarTSCtx_sp {p e d : ℕ} [Fact p.Prime] (hd4 : 4 ≤ d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) :
    letI : Nontrivial (Fin d → GaloisField p e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    PolarTSCtx (GaloisField p e) (Fin d → GaloisField p e) := by
  let K := GaloisField p e; let V := Fin d → K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hSym : ∀ x y : V, B x y = 0 ↔ B y x = 0 := fun x y => by
    have h0 : B (x + y) (x + y) = 0 := hAlt (x + y)
    rw [map_add, map_add B x y, LinearMap.add_apply, LinearMap.add_apply,
      hAlt x, hAlt y, zero_add, add_zero] at h0
    constructor <;> intro h
    · rw [h, add_zero] at h0; exact h0
    · rw [h, zero_add] at h0; exact h0
  refine
    { isSing := fun _ => True
      perp := fun u v => B u v = 0
      isSing_zero := trivial
      isSing_smul := fun _ _ _ => trivial
      isSing_add := fun _ _ _ _ _ => trivial
      perp_comm := hSym
      perp_self_of_isSing := fun u _ => hAlt u
      perp_zero_right := fun u => by simp
      perp_add_right := fun u v w h1 h2 => by simp [h1, h2]
      perp_smul_right := fun u c v h => by simp [h]
      exists_hyp_pair_in_perp := fun A hA => by
        obtain ⟨C, hAC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_bilin B hNd hSym A
        have hA' : 2 * Module.finrank K A + 3 ≤ Module.finrank K V := hA
        have hCdim' : Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C := hCdim
        have hCpos : 0 < Module.finrank K C := by omega
        let bC := Module.finBasis K C
        let x := (bC ⟨0, hCpos⟩).1
        have hx0 : x ≠ 0 := fun h0 => bC.ne_zero ⟨0, hCpos⟩ (Subtype.ext h0)
        obtain ⟨y, hyC, hxy⟩ : ∃ y ∈ C, B x y ≠ 0 := by
          by_contra hall; push Not at hall; exact hx0 (hndC x (bC ⟨0, hCpos⟩).2 hall)
        have hy0 : y ≠ 0 := fun h0 => hxy (by rw [h0, map_zero])
        exact ⟨x, y, trivial, trivial, hxy,
          fun hxA => hx0 ((Submodule.disjoint_def.1 hdisj) x hxA (bC ⟨0, hCpos⟩).2),
          fun hyA => hy0 ((Submodule.disjoint_def.1 hdisj) y hyA hyC),
          fun a ha => hAC a ha x (bC ⟨0, hCpos⟩).2, fun a ha => hAC a ha y hyC⟩
      exists_nonperp_sing_in_perp := fun PiSub _ _ _ x _ hxPi hPix => by
        let ψ : V →ₗ[K] (V →ₗ[K] K) := B
        have hψ_inj : Function.Injective ψ := fun a b hab => sub_eq_zero.1 (hNd.1 (a - b) fun z => by
          have := LinearMap.congr_fun hab z; simp only [ψ, map_sub, LinearMap.sub_apply] at this ⊢; exact sub_eq_zero.2 this)
        have hψ_surj : Function.Surjective ψ :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hψ_inj
        obtain ⟨ℓ, hℓP, hℓx⟩ := exists_linearForm_zero_on_one_at PiSub hxPi
        obtain ⟨y, hy⟩ := hψ_surj ℓ
        have hBy : ∀ v, B y v = ℓ v := fun v => LinearMap.congr_fun hy v
        have hPy : ∀ a ∈ PiSub, B a y = 0 := fun a ha => (hSym a y).2 ((hBy a).trans (hℓP a ha))
        have hxy : B x y ≠ 0 := fun h0 => one_ne_zero (hℓx.symm.trans ((hBy x).symm.trans ((hSym x y).1 h0)))
        exact ⟨y, trivial, fun hyPi => hxy ((hSym x y).2 (hPix y hyPi)), hPy, hxy⟩
      card_star_gt := fun [Fintype K] H _ hHp hHdim => by
        obtain ⟨C, hHC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_bilin B hNd hSym H
        have hHdim' : 3 * (Module.finrank K H + 1) + 6 ≤ Module.finrank K V := hHdim
        have hCdim' : Module.finrank K V - 2 * Module.finrank K H ≤ Module.finrank K C := hCdim
        have hC_ge : Module.finrank K H + 9 ≤ Module.finrank K C := by omega
        let eC : C ≃ₗ[K] (Fin (Module.finrank K C) → K) := (Module.finBasis K C).equivFun
        let BC : LinearMap.BilinForm K (Fin (Module.finrank K C) → K) :=
          B.comp (C.subtype.comp eC.symm.toLinearMap) (C.subtype.comp eC.symm.toLinearMap)
        have hBC_alt : BC.IsAlt := fun x => hAlt (eC.symm x).1
        have hBC_nd : BC.Nondegenerate := by
          have hsep : ∀ x, (∀ y, BC x y = 0) → x = 0 := fun x hx => by
            have h0 : (eC.symm x).1 = 0 := hndC (eC.symm x).1 (eC.symm x).2 fun c hc => by
              have := hx (eC ⟨c, hc⟩); simpa [BC] using this
            exact eC.symm.injective ((Subtype.ext h0).trans (map_zero eC.symm).symm)
          exact ⟨hsep, fun x hx => hsep x fun y => (hSym _ _).1 (hx y)⟩
        have hTS := card_TSAlt_ge BC hBC_alt hBC_nd (k := 1) le_rfl (by omega)
        let toStar (L : TSAlt BC 1) : {U : SubspaceK K V (Module.finrank K H + 1) //
            (∀ _ ∈ U.1, True) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, B u v = 0) ∧ H ≤ U.1} :=
          let LV : Submodule K V := L.1.1.map (C.subtype.comp eC.symm.toLinearMap)
          have hLV_dim : Module.finrank K LV = 1 := by
            rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Subtype.val_injective.comp eC.symm.injective) L.1.1), L.1.2]
          have hLV_le_C : LV ≤ C := by rintro _ ⟨w, -, rfl⟩; exact (eC.symm w).2
          have hdisjHL : Disjoint H LV := hdisj.mono_right hLV_le_C
          have hdimHL : Module.finrank K (H ⊔ LV : Submodule K V) = Module.finrank K H + 1 := by
            have := Submodule.finrank_sup_add_finrank_inf_eq H LV
            rw [hdisjHL.eq_bot, finrank_bot, add_zero, hLV_dim] at this; exact this
          ⟨⟨H ⊔ LV, hdimHL⟩, fun _ _ => trivial, fun u hu v hv => by
            obtain ⟨huH, hhuH, huL, hhuL, rfl⟩ := Submodule.mem_sup.1 hu
            obtain ⟨hvH, hhvH, hvL, hhvL, rfl⟩ := Submodule.mem_sup.1 hv
            obtain ⟨wu, hwu, rfl⟩ := hhuL; obtain ⟨wv, hwv, rfl⟩ := hhvL
            change B (huH + (eC.symm wu).1) (hvH + (eC.symm wv).1) = 0
            rw [map_add, map_add B, LinearMap.add_apply, LinearMap.add_apply,
              hHp huH hhuH hvH hhvH, hHC huH hhuH _ (eC.symm wv).2,
              (hSym _ _).2 (hHC hvH hhvH _ (eC.symm wu).2), show B (eC.symm wu).1 (eC.symm wv).1 = 0 from L.2 wu hwu wv hwv]
            ring, le_sup_left⟩
        have htoStar_inj : Function.Injective toStar := fun L₁ L₂ heq => by
          have hsup : H ⊔ L₁.1.1.map (C.subtype.comp eC.symm.toLinearMap) = H ⊔ L₂.1.1.map (C.subtype.comp eC.symm.toLinearMap) :=
            congrArg (fun z => z.1.1) heq
          apply Subtype.ext; apply Subtype.ext
          apply Submodule.eq_of_le_of_finrank_eq _ (L₁.1.2.trans L₂.1.2.symm)
          intro w hw
          have hm : (eC.symm w).1 ∈ H ⊔ L₂.1.1.map (C.subtype.comp eC.symm.toLinearMap) :=
            hsup ▸ Submodule.mem_sup_right ⟨w, hw, rfl⟩
          obtain ⟨h, hh, _, ⟨w₂, hw₂, rfl⟩, hEq⟩ := Submodule.mem_sup.1 hm
          have hhC : h ∈ C := by
            have : h = (eC.symm w).1 - (eC.symm w₂).1 := eq_sub_of_add_eq hEq
            rw [this]; exact C.sub_mem (eC.symm w).2 (eC.symm w₂).2
          have hh0 : h = 0 := (Submodule.disjoint_def.1 hdisj) h hh hhC
          rw [hh0, zero_add] at hEq
          exact (eC.symm.injective (Subtype.ext hEq)) ▸ hw₂
        have hle := hTS.trans (Nat.card_le_card_of_injective toStar htoStar_inj)
        have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have hexp : Module.finrank K H + 1 < 1 * (2 * Module.finrank K C - 3 * 1 + 1) / 2 := by omega
        exact lt_of_lt_of_le (Nat.pow_lt_pow_right hq2 hexp) hle }

private lemma polarTSCtx_su_hyp {p f0 d : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0)
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f0)) → (Fin d → GaloisField p (2 * f0)) → GaloisField p (2 * f0))
    (hB : IsHermitianForm σ B)
    (A : Submodule (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)))
    (hA : 2 * Module.finrank (GaloisField p (2 * f0)) A + 3 ≤
      Module.finrank (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0))) :
    ∃ x y : Fin d → GaloisField p (2 * f0), B x x = 0 ∧ B y y = 0 ∧ B x y ≠ 0 ∧
      x ∉ A ∧ y ∉ A ∧ (∀ a ∈ A, B a x = 0) ∧ (∀ a ∈ A, B a y = 0) := by
  let K := GaloisField p (2 * f0); let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨C, hAC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_herm hB A
  have hA' : 2 * Module.finrank K A + 3 ≤ Module.finrank K V := hA
  have hCdim' : Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C := hCdim
  let eC : C ≃ₗ[K] (Fin (Module.finrank K C) → K) := (Module.finBasis K C).equivFun
  let BC : (Fin (Module.finrank K C) → K) → (Fin (Module.finrank K C) → K) → K :=
    fun u v => B (eC.symm u).1 (eC.symm v).1
  have hBC : IsHermitianForm σ BC :=
    ⟨fun a b c => by simp [BC, map_add, hB.1], fun r a b => by simp [BC, map_smul, hB.2.1],
     fun a b => hB.2.2.1 _ _, fun a ha => eC.symm.injective ((Subtype.ext (hndC _ (eC.symm a).2 fun c hc => by
       have := ha (eC ⟨c, hc⟩); simpa [BC] using this)).trans (map_zero eC.symm).symm)⟩
  have hTS := card_TSHerm_ge hf0 σ hσ hne BC hBC (k := 1) le_rfl (by omega)
  have hpos : 0 < Nat.card (TSHerm BC 1) := lt_of_lt_of_le (pow_pos (pow_pos (Fact.out : p.Prime).pos _) _) hTS
  obtain ⟨⟨L, hL⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  let bL := Module.finBasis K L.1
  let x0 := bL ⟨0, by rw [L.2]; omega⟩
  have hx0_ne : x0.1 ≠ 0 := fun h0 => bL.ne_zero ⟨0, by rw [L.2]; omega⟩ (Subtype.ext h0)
  let x : V := (eC.symm x0.1).1
  have hxC : x ∈ C := (eC.symm x0.1).2
  have hx_ne : x ≠ 0 := fun h0 => hx0_ne (eC.symm.injective ((Subtype.ext h0).trans (map_zero eC.symm).symm))
  have hBxx : B x x = 0 := hL x0.1 x0.2 x0.1 x0.2
  obtain ⟨u, huC, hBxu⟩ : ∃ u ∈ C, B x u ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_ne (hndC x hxC hall)
  let u' := (B x u)⁻¹ • u
  have hu'C : u' ∈ C := C.smul_mem _ huC
  have hBxu' : B x u' = 1 := by simp [u', hB.2.1, inv_mul_cancel₀ hBxu]
  have hBu'x : B u' x = 1 := by rw [hB.2.2.1, hBxu', map_one]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B u' u') (by rw [map_neg, hermitian_self_fixed hB])
  let y := u' + c • x
  have hyC : y ∈ C := C.add_mem hu'C (C.smul_mem c hxC)
  have hByy : B y y = 0 := by
    change B (u' + c • x) (u' + c • x) = 0
    rw [hermitian_add_left hB, hB.1 u' u' (c • x), hB.1 (c • x) u' (c • x),
      hB.2.1 c u' x, hermitian_smul_left hB c x u',
      hB.2.1 c (c • x) x, hermitian_smul_left hB c x x, hBxx, hBxu', hBu'x]
    linear_combination hc
  have hBxy : B x y = 1 := by
    change B x (u' + c • x) = 1
    rw [hB.1 x u' (c • x), hB.2.1 c x x, hBxu', hBxx, mul_zero, add_zero]
  have hy_ne : y ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxy, h0, hermitian_zero_right hB])
  exact ⟨x, y, hBxx, hByy, by rw [hBxy]; exact one_ne_zero,
    fun h => hx_ne ((Submodule.disjoint_def.1 hdisj) x h hxC),
    fun h => hy_ne ((Submodule.disjoint_def.1 hdisj) y h hyC),
    fun a ha => hAC a ha x hxC, fun a ha => hAC a ha y hyC⟩

private lemma polarTSCtx_su_nonperp {p f0 d : ℕ} [Fact p.Prime]
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f0)) → (Fin d → GaloisField p (2 * f0)) → GaloisField p (2 * f0))
    (hB : IsHermitianForm σ B)
    (PiSub : Submodule (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)))
    (x : Fin d → GaloisField p (2 * f0)) (hxs : B x x = 0) (hxPi : x ∉ PiSub)
    (hPix : ∀ a ∈ PiSub, B a x = 0) :
    ∃ y : Fin d → GaloisField p (2 * f0), B y y = 0 ∧ y ∉ PiSub ∧
      (∀ a ∈ PiSub, B a y = 0) ∧ B x y ≠ 0 := by
  let K := GaloisField p (2 * f0); let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hSym : ∀ u v : V, B u v = 0 ↔ B v u = 0 := fun u v => by
    rw [hB.2.2.1]; exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
  let bP := Module.finBasis K PiSub
  let ev : V →ₗ[K] (Fin (Module.finrank K PiSub + 1) → K) :=
    { toFun := fun v i =>
        if h : i.1 < Module.finrank K PiSub then B (bP ⟨i.1, h⟩).1 v else B x v
      map_add' := fun a b => funext fun i => by simp only [Pi.add_apply]; split_ifs <;> exact hB.1 _ a b
      map_smul' := fun r a => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> exact hB.2.1 r _ a }
  have hev_surj : Function.Surjective ev := by
    by_contra hns
    have hlt : Module.finrank K (LinearMap.range ev) < Module.finrank K (Fin (Module.finrank K PiSub + 1) → K) := by
      by_contra hge
      exact hns (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))))
    obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (LinearMap.range ev)
    have hC'pos : 0 < Module.finrank K C' := by
      have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ev) C'
      rw [hC'.sup_eq_top, hC'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this; omega
    let bC' := Module.finBasis K C'
    let φ : (Fin (Module.finrank K PiSub + 1) → K) →ₗ[K] K :=
      ((bC'.coord ⟨0, hC'pos⟩).comp (LinearMap.snd K (LinearMap.range ev) C')).comp
        (Submodule.prodEquivOfIsCompl (LinearMap.range ev) C' hC').symm.toLinearMap
    have hφ_ne : φ ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun h0 (bC' ⟨0, hC'pos⟩).1
      have hp : Submodule.prodEquivOfIsCompl (LinearMap.range ev) C' hC' (0, bC' ⟨0, hC'pos⟩) = (bC' ⟨0, hC'pos⟩).1 := by simp
      change (bC'.coord ⟨0, hC'pos⟩) ((Submodule.prodEquivOfIsCompl _ _ hC').symm (bC' ⟨0, hC'pos⟩).1).2 = 0 at h1
      rw [← hp, LinearEquiv.symm_apply_apply] at h1; simp at h1
    have hφ_ker : ∀ v : V, φ (ev v) = 0 := fun v => by
      change (bC'.coord ⟨0, hC'pos⟩) ((Submodule.prodEquivOfIsCompl _ _ hC').symm (ev v)).2 = 0
      have hp : Submodule.prodEquivOfIsCompl (LinearMap.range ev) C' hC' (⟨ev v, ⟨v, rfl⟩⟩, 0) = ev v := by simp
      rw [← hp, LinearEquiv.symm_apply_apply]; simp
    let vecAt (i : Fin (Module.finrank K PiSub + 1)) : V :=
      if h : i.1 < Module.finrank K PiSub then (bP ⟨i.1, h⟩).1 else x
    let w : V := ∑ i : Fin (Module.finrank K PiSub + 1), (σ.symm (φ (Pi.single i 1))) • vecAt i
    have hw0 : w = 0 := hB.2.2.2 w fun v => by
      rw [hermitian_sum_left hB]
      have hsum : ∑ i, B ((σ.symm (φ (Pi.single i 1))) • vecAt i) v = φ (ev v) := by
        have hev_eq : ev v = ∑ i, (ev v i) • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hev_eq, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbv : B (vecAt i) v = ev v i := by dsimp only [vecAt, ev, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> rfl
        rw [hermitian_smul_left hB, RingEquiv.apply_symm_apply, map_smul, smul_eq_mul]
        exact (congrArg (φ (Pi.single i 1) * ·) hbv).trans (mul_comm _ _)
      rw [hsum, hφ_ker v]
    have hlast : φ (Pi.single ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩ 1) = 0 := by
      let ilast : Fin (Module.finrank K PiSub + 1) := ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩
      by_contra hne_c
      have hc0 : σ.symm (φ (Pi.single ilast 1)) ≠ 0 := fun h => hne_c (by have := congrArg σ h; rwa [RingEquiv.apply_symm_apply, map_zero] at this)
      have hx_sum : (σ.symm (φ (Pi.single ilast 1))) • x ∈ PiSub := by
        have hsplit := Fin.sum_univ_castSucc (fun i : Fin (Module.finrank K PiSub + 1) => (σ.symm (φ (Pi.single i 1))) • vecAt i)
        rw [show (∑ i, (σ.symm (φ (Pi.single i 1))) • vecAt i) = w from rfl, hw0] at hsplit
        have hvec_last : vecAt (Fin.last _) = x := by simp [vecAt, Fin.last]
        rw [hvec_last] at hsplit
        have hmemP : (∑ i : Fin (Module.finrank K PiSub), (σ.symm (φ (Pi.single i.castSucc 1))) • vecAt i.castSucc) ∈ PiSub :=
          Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (by simp [vecAt, i.2])
        have heq : (σ.symm (φ (Pi.single (Fin.last _) 1))) • x =
            -(∑ i : Fin (Module.finrank K PiSub), (σ.symm (φ (Pi.single i.castSucc 1))) • vecAt i.castSucc) :=
          eq_neg_of_add_eq_zero_right hsplit.symm
        rw [show ilast = Fin.last _ from rfl, heq]; exact PiSub.neg_mem hmemP
      exact hxPi (by have := PiSub.smul_mem (σ.symm (φ (Pi.single ilast 1)))⁻¹ hx_sum; rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at this)
    have hcoeffs : ∀ i, φ (Pi.single i 1) = 0 := fun i => by
      by_cases hi : i.1 < Module.finrank K PiSub
      · have hsplit := Fin.sum_univ_castSucc (fun j : Fin (Module.finrank K PiSub + 1) => (σ.symm (φ (Pi.single j 1))) • vecAt j)
        rw [show (∑ j, (σ.symm (φ (Pi.single j 1))) • vecAt j) = w from rfl, hw0,
          show Fin.last (Module.finrank K PiSub) = ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩ from rfl,
          hlast, map_zero, zero_smul, add_zero] at hsplit
        have hwP : (∑ j : Fin (Module.finrank K PiSub), (σ.symm (φ (Pi.single j.castSucc 1))) • bP j) = 0 :=
          Subtype.ext (by rw [Submodule.coe_sum]; simpa [vecAt] using hsplit.symm)
        have hli := Fintype.linearIndependent_iff.1 bP.linearIndependent
          (fun j => σ.symm (φ (Pi.single j.castSucc 1))) hwP ⟨i.1, hi⟩
        have := congrArg σ hli; rw [RingEquiv.apply_symm_apply, map_zero] at this
        exact (show (⟨i.1, hi⟩ : Fin (Module.finrank K PiSub)).castSucc = i from Fin.ext rfl) ▸ this
      · have hi_eq : i = ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; have := i.2; omega)
        rw [hi_eq]; exact hlast
    exact hφ_ne (LinearMap.ext fun z => by
      have hz : z = ∑ i, z i • Pi.single i (1 : K) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hz, map_sum]; exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hcoeffs i, smul_zero])
  obtain ⟨u, hu⟩ := hev_surj (Pi.single ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩ 1)
  have hPu : ∀ a ∈ PiSub, B a u = 0 := fun a ha => by
    have ha_eq : a = ∑ i, (bP.repr ⟨a, ha⟩ i) • (bP i).1 := by
      have h1 := congrArg PiSub.subtype (bP.sum_repr ⟨a, ha⟩); rw [map_sum] at h1; simpa [map_smul] using h1.symm
    rw [ha_eq, hermitian_sum_left hB]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : B (bP i).1 u = 0 := by
      have h1 := congrFun hu i.castSucc
      dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk] at h1
      simpa [Fin.val_castSucc, i.2, Pi.single_apply, Fin.ext_iff, ne_of_lt i.2] using h1
    rw [hermitian_smul_left hB, hi, mul_zero]
  have hBxu : B x u = 1 := by
    have h1 := congrFun hu ⟨Module.finrank K PiSub, Nat.lt_succ_self _⟩
    dsimp only [ev, LinearMap.coe_mk, AddHom.coe_mk] at h1
    simpa using h1
  have hBux : B u x = 1 := by rw [hB.2.2.1, hBxu, map_one]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B u u) (by rw [map_neg, hermitian_self_fixed hB])
  let y := u + c • x
  have hByy : B y y = 0 := by
    change B (u + c • x) (u + c • x) = 0
    rw [hermitian_add_left hB, hB.1 u u (c • x), hB.1 (c • x) u (c • x),
      hB.2.1 c u x, hermitian_smul_left hB c x u,
      hB.2.1 c (c • x) x, hermitian_smul_left hB c x x, hxs, hBxu, hBux]
    linear_combination hc
  have hBxy : B x y = 1 := by
    change B x (u + c • x) = 1
    rw [hB.1 x u (c • x), hB.2.1 c x x, hBxu, hxs, mul_zero, add_zero]
  have hPy : ∀ a ∈ PiSub, B a y = 0 := fun a ha => by
    change B a (u + c • x) = 0
    rw [hB.1 a u (c • x), hPu a ha, hB.2.1 c a x, hPix a ha, mul_zero, add_zero]
  exact ⟨y, hByy, fun hyPi => one_ne_zero (hBxy.symm.trans ((hSym x y).2 (hPix y hyPi))), hPy, by rw [hBxy]; exact one_ne_zero⟩

private lemma polarTSCtx_su_card_star {p f0 d : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0)
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f0)) → (Fin d → GaloisField p (2 * f0)) → GaloisField p (2 * f0))
    (hB : IsHermitianForm σ B) [Fintype (GaloisField p (2 * f0))]
    (H : Submodule (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)))
    (hHp : ∀ u ∈ H, ∀ v ∈ H, B u v = 0)
    (hHdim : 3 * (Module.finrank (GaloisField p (2 * f0)) H + 1) + 6 ≤
      Module.finrank (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0))) :
    (Fintype.card (GaloisField p (2 * f0))) ^ (Module.finrank (GaloisField p (2 * f0)) H + 1) <
      Nat.card {U : SubspaceK (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0))
          (Module.finrank (GaloisField p (2 * f0)) H + 1) //
        (∀ v ∈ U.1, B v v = 0) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, B u v = 0) ∧ H ≤ U.1} := by
  let K := GaloisField p (2 * f0); let V := Fin d → K
  have hK : Fintype.card K = (p ^ f0) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f0) (by omega), mul_comm 2 f0, pow_mul]
  have hSym : ∀ u v : V, B u v = 0 ↔ B v u = 0 := fun u v => by
    rw [hB.2.2.1]; exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
  obtain ⟨C, hHC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_herm hB H
  have hHdim' : 3 * (Module.finrank K H + 1) + 6 ≤ Module.finrank K V := hHdim
  have hCdim' : Module.finrank K V - 2 * Module.finrank K H ≤ Module.finrank K C := hCdim
  have hC_ge : Module.finrank K H + 9 ≤ Module.finrank K C := by omega
  let eC : C ≃ₗ[K] (Fin (Module.finrank K C) → K) := (Module.finBasis K C).equivFun
  let BC : (Fin (Module.finrank K C) → K) → (Fin (Module.finrank K C) → K) → K :=
    fun u v => B (eC.symm u).1 (eC.symm v).1
  have hBC : IsHermitianForm σ BC :=
    ⟨fun a b c => by simp [BC, map_add, hB.1], fun r a b => by simp [BC, map_smul, hB.2.1],
     fun a b => hB.2.2.1 _ _, fun a ha => eC.symm.injective ((Subtype.ext (hndC _ (eC.symm a).2 fun c hc => by
       have := ha (eC ⟨c, hc⟩); simpa [BC] using this)).trans (map_zero eC.symm).symm)⟩
  have hTS := card_TSHerm_ge hf0 σ hσ hne BC hBC (k := 1) le_rfl (by omega)
  let toStar (L : TSHerm BC 1) : {U : SubspaceK K V (Module.finrank K H + 1) //
      (∀ v ∈ U.1, B v v = 0) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, B u v = 0) ∧ H ≤ U.1} :=
    let LV : Submodule K V := L.1.1.map (C.subtype.comp eC.symm.toLinearMap)
    have hLV_dim : Module.finrank K LV = 1 := by
      rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Subtype.val_injective.comp eC.symm.injective) L.1.1), L.1.2]
    have hLV_le_C : LV ≤ C := by rintro _ ⟨w, -, rfl⟩; exact (eC.symm w).2
    have hdisjHL : Disjoint H LV := hdisj.mono_right hLV_le_C
    have hdimHL : Module.finrank K (H ⊔ LV : Submodule K V) = Module.finrank K H + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq H LV
      rw [hdisjHL.eq_bot, finrank_bot, add_zero, hLV_dim] at this; exact this
    have hall_p : ∀ u ∈ (H ⊔ LV : Submodule K V), ∀ v ∈ (H ⊔ LV : Submodule K V), B u v = 0 := fun u hu v hv => by
      obtain ⟨huH, hhuH, huL, hhuL, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨hvH, hhvH, hvL, hhvL, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨wu, hwu, rfl⟩ := hhuL; obtain ⟨wv, hwv, rfl⟩ := hhvL
      change B (huH + (eC.symm wu).1) (hvH + (eC.symm wv).1) = 0
      rw [hermitian_add_left hB, hB.1 huH hvH (eC.symm wv).1, hB.1 (eC.symm wu).1 hvH (eC.symm wv).1,
        hHp huH hhuH hvH hhvH, hHC huH hhuH _ (eC.symm wv).2,
        (hSym _ _).2 (hHC hvH hhvH _ (eC.symm wu).2), show B (eC.symm wu).1 (eC.symm wv).1 = 0 from L.2 wu hwu wv hwv]
      ring
    ⟨⟨H ⊔ LV, hdimHL⟩, fun v hv => hall_p v hv v hv, hall_p, le_sup_left⟩
  have htoStar_inj : Function.Injective toStar := fun L₁ L₂ heq => by
    have hsup : H ⊔ L₁.1.1.map (C.subtype.comp eC.symm.toLinearMap) = H ⊔ L₂.1.1.map (C.subtype.comp eC.symm.toLinearMap) :=
      congrArg (fun z => z.1.1) heq
    apply Subtype.ext; apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_eq _ (L₁.1.2.trans L₂.1.2.symm)
    intro w hw
    have hm : (eC.symm w).1 ∈ H ⊔ L₂.1.1.map (C.subtype.comp eC.symm.toLinearMap) :=
      hsup ▸ Submodule.mem_sup_right ⟨w, hw, rfl⟩
    obtain ⟨h, hh, _, ⟨w₂, hw₂, rfl⟩, hEq⟩ := Submodule.mem_sup.1 hm
    have hhC : h ∈ C := by
      have : h = (eC.symm w).1 - (eC.symm w₂).1 := eq_sub_of_add_eq hEq
      rw [this]; exact C.sub_mem (eC.symm w).2 (eC.symm w₂).2
    have hh0 : h = 0 := (Submodule.disjoint_def.1 hdisj) h hh hhC
    rw [hh0, zero_add] at hEq
    exact (eC.symm.injective (Subtype.ext hEq)) ▸ hw₂
  have hle := hTS.trans (Nat.card_le_card_of_injective toStar htoStar_inj)
  have hq0 : 2 ≤ p ^ f0 := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf0)
  rw [hK, ← pow_mul]
  have hexp : 2 * (Module.finrank K H + 1) < 1 * (2 * Module.finrank K C - 3 * 1 - 1) := by omega
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right hq0 hexp) hle

/-- `PolarTSCtx` for Hermitian `(V, B)`. -/
def polarTSCtx_su {p f0 d : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0) (hd4 : 4 ≤ d)
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f0)) → (Fin d → GaloisField p (2 * f0)) → GaloisField p (2 * f0))
    (hB : IsHermitianForm σ B) :
    letI : Nontrivial (Fin d → GaloisField p (2 * f0)) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    PolarTSCtx (GaloisField p (2 * f0)) (Fin d → GaloisField p (2 * f0)) := by
  let K := GaloisField p (2 * f0); let V := Fin d → K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hSym : ∀ u v : V, B u v = 0 ↔ B v u = 0 := fun u v => by
    rw [hB.2.2.1]; exact ⟨fun h => σ.injective (h.trans (map_zero σ).symm), fun h => by rw [h, map_zero]⟩
  exact
    { isSing := fun u => B u u = 0
      perp := fun u v => B u v = 0
      isSing_zero := hermitian_zero_left hB 0
      isSing_smul := fun c v hv => by rw [hermitian_smul_left hB, hB.2.1, hv, mul_zero, mul_zero]
      isSing_add := fun u v hu hv huv => by
        rw [hermitian_add_left hB, hB.1, hB.1, hu, hv, huv, (hSym u v).1 huv]; ring
      perp_comm := hSym
      perp_self_of_isSing := fun _ h => h
      perp_zero_right := fun u => hermitian_zero_right hB u
      perp_add_right := fun u v w h1 h2 => by rw [hB.1, h1, h2, add_zero]
      perp_smul_right := fun u c v h => by rw [hB.2.1, h, mul_zero]
      exists_hyp_pair_in_perp := fun A hA => polarTSCtx_su_hyp hf0 σ hσ hne B hB A hA
      exists_nonperp_sing_in_perp := fun PiSub _ _ _ x hxs hxPi hPix =>
        polarTSCtx_su_nonperp σ hσ hne B hB PiSub x hxs hxPi hPix
      card_star_gt := fun [Fintype K] H _ hHp hHdim =>
        polarTSCtx_su_card_star hf0 σ hσ hne B hB H hHp hHdim }

private lemma polarTSCtx_orth_hyp {p e d : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (A : Submodule (GaloisField p e) (Fin d → GaloisField p e))
    (hA : 2 * Module.finrank (GaloisField p e) A + 3 ≤
      Module.finrank (GaloisField p e) (Fin d → GaloisField p e)) :
    ∃ x y : Fin d → GaloisField p e, Q x = 0 ∧ Q y = 0 ∧ QuadraticMap.polarBilin Q x y ≠ 0 ∧
      x ∉ A ∧ y ∉ A ∧ (∀ a ∈ A, QuadraticMap.polarBilin Q a x = 0) ∧
      (∀ a ∈ A, QuadraticMap.polarBilin Q a y = 0) := by
  let K := GaloisField p e; let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hSym : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0 ↔ QuadraticMap.polarBilin Q v u = 0 := fun u v => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  obtain ⟨C, hAC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_bilin (QuadraticMap.polarBilin Q) hQ hSym A
  have hA' : 2 * Module.finrank K A + 3 ≤ Module.finrank K V := hA
  have hCdim' : Module.finrank K V - 2 * Module.finrank K A ≤ Module.finrank K C := hCdim
  have hC_nd : (QuadraticMap.polarBilin (Q.comp C.subtype)).Nondegenerate :=
    ⟨fun x hx => Subtype.ext (hndC x.1 x.2 fun c hc => hx ⟨c, hc⟩),
     fun x hx => Subtype.ext (hndC x.1 x.2 fun c hc => (hSym _ _).1 (hx ⟨c, hc⟩))⟩
  have hC3 : 3 ≤ Module.finrank K C := by omega
  have hcard := PhaseC_HA.card_quad_eq_c_ge (Q.comp C.subtype) hC_nd hC3 (0 : K)
  change (Fintype.card K - 1) * Fintype.card K ^ (Module.finrank K C - 2) ≤
    Nat.card {w : C // w ≠ 0 ∧ Q w.1 = 0} at hcard
  have hpos : 0 < Nat.card {w : C // w ≠ 0 ∧ Q w.1 = 0} :=
    lt_of_lt_of_le (Nat.mul_pos (by have : 2 ≤ Fintype.card K := Fintype.one_lt_card; omega) (pow_pos Fintype.card_pos _)) hcard
  obtain ⟨⟨xC, hxC0, hxQ⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  have hx0 : xC.1 ≠ 0 := fun h0 => hxC0 (Subtype.ext h0)
  obtain ⟨u, huC, hBxu⟩ : ∃ u ∈ C, QuadraticMap.polarBilin Q xC.1 u ≠ 0 := by
    by_contra hall; push Not at hall; exact hx0 (hndC xC.1 xC.2 hall)
  let u' := (QuadraticMap.polarBilin Q xC.1 u)⁻¹ • u
  have hu'C : u' ∈ C := C.smul_mem _ huC
  have hBxu' : QuadraticMap.polarBilin Q xC.1 u' = 1 := by
    change QuadraticMap.polarBilin Q xC.1 ((QuadraticMap.polarBilin Q xC.1 u)⁻¹ • u) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hBxu]
  let y := u' - (Q u') • xC.1
  have hyC : y ∈ C := C.sub_mem hu'C (C.smul_mem _ xC.2)
  have hQy : Q y = 0 := by
    have hy_eq : y = u' + (-Q u') • xC.1 := by simp only [y, neg_smul, sub_eq_add_neg]
    rw [hy_eq, QuadraticMap.map_add Q u' ((-Q u') • xC.1),
      QuadraticMap.map_smul Q (-Q u') xC.1, hxQ,
      smul_zero, add_zero, ← QuadraticMap.polarBilin_apply_apply,
      LinearMap.map_smul (QuadraticMap.polarBilin Q u') (-Q u') xC.1, smul_eq_mul,
      show QuadraticMap.polarBilin Q u' xC.1 = 1 from by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hBxu']
    ring
  have hBxy : QuadraticMap.polarBilin Q xC.1 y = 1 := by
    have hxx : QuadraticMap.polarBilin Q xC.1 xC.1 = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hxQ, smul_zero]
    change QuadraticMap.polarBilin Q xC.1 (u' - (Q u') • xC.1) = 1
    rw [map_sub, hBxu', map_smul, smul_eq_mul, hxx, mul_zero, sub_zero]
  have hy0 : y ≠ 0 := fun h0 => one_ne_zero (by rw [← hBxy, h0, map_zero])
  exact ⟨xC.1, y, hxQ, hQy, by rw [hBxy]; exact one_ne_zero,
    fun h => hx0 ((Submodule.disjoint_def.1 hdisj) xC.1 h xC.2),
    fun h => hy0 ((Submodule.disjoint_def.1 hdisj) y h hyC),
    fun a ha => hAC a ha xC.1 xC.2, fun a ha => hAC a ha y hyC⟩

private lemma polarTSCtx_orth_nonperp {p e d : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (PiSub : Submodule (GaloisField p e) (Fin d → GaloisField p e))
    (x : Fin d → GaloisField p e) (hxs : Q x = 0) (hxPi : x ∉ PiSub)
    (hPix : ∀ a ∈ PiSub, QuadraticMap.polarBilin Q a x = 0) :
    ∃ y : Fin d → GaloisField p e, Q y = 0 ∧ y ∉ PiSub ∧
      (∀ a ∈ PiSub, QuadraticMap.polarBilin Q a y = 0) ∧ QuadraticMap.polarBilin Q x y ≠ 0 := by
  let K := GaloisField p e; let V := Fin d → K
  have hSym : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0 ↔ QuadraticMap.polarBilin Q v u = 0 := fun u v => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  let ψ : V →ₗ[K] (V →ₗ[K] K) := QuadraticMap.polarBilin Q
  have hψ_inj : Function.Injective ψ := fun a b hab => sub_eq_zero.1 (hQ.1 (a - b) fun z => by
    have := LinearMap.congr_fun hab z; simp only [ψ, map_sub, LinearMap.sub_apply] at this ⊢; exact sub_eq_zero.2 this)
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := K) (V := V)).symm).1 hψ_inj
  obtain ⟨ℓ, hℓP, hℓx⟩ := exists_linearForm_zero_on_one_at PiSub hxPi
  obtain ⟨u, hu⟩ := hψ_surj ℓ
  have hBu : ∀ v, QuadraticMap.polarBilin Q u v = ℓ v := fun v => LinearMap.congr_fun hu v
  have hPu : ∀ a ∈ PiSub, QuadraticMap.polarBilin Q a u = 0 := fun a ha => (hSym a u).2 ((hBu a).trans (hℓP a ha))
  have hBxu : QuadraticMap.polarBilin Q x u = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply, hBu x, hℓx]
  let y := u - (Q u) • x
  have hQy : Q y = 0 := by
    have hy_eq : y = u + (-Q u) • x := by simp only [y, neg_smul, sub_eq_add_neg]
    rw [hy_eq, QuadraticMap.map_add Q u ((-Q u) • x), QuadraticMap.map_smul Q (-Q u) x, hxs,
      smul_zero, add_zero, ← QuadraticMap.polarBilin_apply_apply,
      LinearMap.map_smul (QuadraticMap.polarBilin Q u) (-Q u) x, smul_eq_mul,
      show QuadraticMap.polarBilin Q u x = 1 from by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hBxu]
    ring
  have hBxy : QuadraticMap.polarBilin Q x y = 1 := by
    have hxx : QuadraticMap.polarBilin Q x x = 0 := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hxs, smul_zero]
    change QuadraticMap.polarBilin Q x (u - (Q u) • x) = 1
    rw [map_sub, hBxu, map_smul, smul_eq_mul, hxx, mul_zero, sub_zero]
  have hPy : ∀ a ∈ PiSub, QuadraticMap.polarBilin Q a y = 0 := fun a ha => by
    change QuadraticMap.polarBilin Q a (u - (Q u) • x) = 0
    rw [map_sub, hPu a ha, map_smul, smul_eq_mul, hPix a ha, mul_zero, sub_zero]
  exact ⟨y, hQy, fun hyPi => one_ne_zero (hBxy.symm.trans ((hSym x y).2 (hPix y hyPi))), hPy, by rw [hBxy]; exact one_ne_zero⟩

/-- Dividing the count of nonzero singular vectors of `QW` by `|Kˣ| = |K| - 1` yields the
number of projective singular points. -/
private lemma card_proj_quad_zero_ge {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [Finite W] (QW : QuadraticForm K W) {m : ℕ}
    (hcard : (Fintype.card K - 1) * Fintype.card K ^ m ≤ Nat.card {w : W // w ≠ 0 ∧ QW w = 0}) :
    Fintype.card K ^ m ≤ Nat.card {P : ℙ K W // QW P.rep = 0} := by
  classical
  let eVec : {w : W // w ≠ 0 ∧ QW w = 0} ≃ {P : ℙ K W // QW P.rep = 0} × Kˣ :=
    { toFun := fun w =>
        let P := Projectivization.mk K w.1 w.2.1
        have hP : QW P.rep = 0 := by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
          rw [show P.rep = (c : K) • w.1 from hc.symm, QuadraticMap.map_smul, w.2.2, smul_zero]
        let c := Classical.choose ((Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P))
        (⟨P, hP⟩, c)
      invFun := fun p =>
        ⟨(p.2 : K)⁻¹ • p.1.1.rep, smul_ne_zero (inv_ne_zero p.2.ne_zero) p.1.1.rep_ne_zero, by
          rw [QuadraticMap.map_smul, p.1.2, smul_zero]⟩
      left_inv := fun w => Subtype.ext (by
        dsimp only
        set c := Classical.choose ((Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K w.1 w.2.1)))
        have hspec := Classical.choose_spec ((Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (Projectivization.mk K w.1 w.2.1)))
        have hspec' : (c : K) • w.1 = (Projectivization.mk K w.1 w.2.1).rep := by simpa [c, Units.smul_def] using hspec
        rw [← hspec', smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul])
      right_inv := fun ⟨⟨P, hP⟩, c⟩ => by
        dsimp only
        let P' := Projectivization.mk K ((c : K)⁻¹ • P.rep) (smul_ne_zero (inv_ne_zero c.ne_zero) P.rep_ne_zero)
        have hmk : P' = P :=
          ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c⁻¹, by
            rw [Units.smul_def, Units.val_inv_eq_inv_val]⟩).trans (Projectivization.mk_rep P)
        refine Prod.ext (Subtype.ext hmk) ?_
        set c' := Classical.choose ((Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P'))
        have hspec : (c' : K) • ((c : K)⁻¹ • P.rep) = P'.rep := by
          have := Classical.choose_spec ((Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P'))
          simpa [c', Units.smul_def] using this
        have hrep : P'.rep = P.rep := congrArg Projectivization.rep hmk
        rw [hrep, smul_smul] at hspec
        have hsm : ((c' : K) * (c : K)⁻¹) • P.rep = (1 : K) • P.rep := by rw [one_smul]; exact hspec
        have hsc : (c' : K) * (c : K)⁻¹ = 1 :=
          sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, hsm, sub_self])).resolve_right P.rep_ne_zero)
        exact Units.ext (by have := congrArg (· * (c : K)) hsc; simpa [mul_assoc, inv_mul_cancel₀ c.ne_zero] using this) }
  rw [Nat.card_congr eVec, Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units] at hcard
  exact le_of_mul_le_mul_right (by linarith) (show 0 < Fintype.card K - 1 by have := Fintype.one_lt_card (α := K); omega)

private lemma polarTSCtx_orth_card_star {p e d : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) [Fintype (GaloisField p e)]
    [Nontrivial (Fin d → GaloisField p e)]
    (H : Submodule (GaloisField p e) (Fin d → GaloisField p e))
    (hHs : ∀ v ∈ H, Q v = 0)
    (hHdim : 3 * (Module.finrank (GaloisField p e) H + 1) + 6 ≤
      Module.finrank (GaloisField p e) (Fin d → GaloisField p e)) :
    (Fintype.card (GaloisField p e)) ^ (Module.finrank (GaloisField p e) H + 1) <
      Nat.card {U : SubspaceK (GaloisField p e) (Fin d → GaloisField p e)
          (Module.finrank (GaloisField p e) H + 1) //
        (∀ v ∈ U.1, Q v = 0) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, QuadraticMap.polarBilin Q u v = 0) ∧ H ≤ U.1} := by
  let K := GaloisField p e; let V := Fin d → K
  have hSym : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0 ↔ QuadraticMap.polarBilin Q v u = 0 := fun u v => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  obtain ⟨C, hHC, hdisj, hCdim, hndC⟩ := exists_nondeg_compl_bilin (QuadraticMap.polarBilin Q) hQ hSym H
  have hHdim' : 3 * (Module.finrank K H + 1) + 6 ≤ Module.finrank K V := hHdim
  have hCdim' : Module.finrank K V - 2 * Module.finrank K H ≤ Module.finrank K C := hCdim
  have hC_ge : Module.finrank K H + 9 ≤ Module.finrank K C := by omega
  have hC_nd : (QuadraticMap.polarBilin (Q.comp C.subtype)).Nondegenerate :=
    ⟨fun x hx => Subtype.ext (hndC x.1 x.2 fun c hc => hx ⟨c, hc⟩),
     fun x hx => Subtype.ext (hndC x.1 x.2 fun c hc => (hSym _ _).1 (hx ⟨c, hc⟩))⟩
  have hcard := PhaseC_HA.card_quad_eq_c_ge (Q.comp C.subtype) hC_nd (by omega) (0 : K)
  have hcardP : Fintype.card K ^ (Module.finrank K C - 2) ≤ Nat.card {P : ℙ K C // Q P.rep.1 = 0} :=
    card_proj_quad_zero_ge (Q.comp C.subtype) hcard
  let toStar (P : {P : ℙ K C // Q P.rep.1 = 0}) : {U : SubspaceK K V (Module.finrank K H + 1) //
      (∀ v ∈ U.1, Q v = 0) ∧ (∀ u ∈ U.1, ∀ v ∈ U.1, QuadraticMap.polarBilin Q u v = 0) ∧ H ≤ U.1} :=
    have hPne : P.1.rep.1 ≠ 0 := fun h0 => P.1.rep_ne_zero (Subtype.ext h0)
    have hPnotH : P.1.rep.1 ∉ H := fun h => hPne ((Submodule.disjoint_def.1 hdisj) _ h P.1.rep.2)
    have hQall : ∀ v ∈ H ⊔ K ∙ P.1.rep.1, Q v = 0 := fun v hv => by
      obtain ⟨h, hh, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [QuadraticMap.map_add Q, hHs h hh, QuadraticMap.map_smul Q, P.2, smul_zero,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, hHC h hh _ P.1.rep.2, smul_zero]; ring
    ⟨⟨H ⊔ K ∙ P.1.rep.1, ts_finrank_sup_span_singleton hPnotH⟩, hQall, fun u hu v hv => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQall (u + v) (Submodule.add_mem _ hu hv),
        hQall u hu, hQall v hv]; ring, le_sup_left⟩
  have htoStar_inj : Function.Injective toStar := fun P₁ P₂ heq => by
    have hsup : H ⊔ K ∙ P₁.1.rep.1 = H ⊔ K ∙ P₂.1.rep.1 := congrArg (fun z => z.1.1) heq
    have hm : P₁.1.rep.1 ∈ H ⊔ K ∙ P₂.1.rep.1 := hsup ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    obtain ⟨h, hh, y, hy, hEq⟩ := Submodule.mem_sup.1 hm
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hhC : h ∈ C := by
      have : h = P₁.1.rep.1 - c • P₂.1.rep.1 := eq_sub_of_add_eq hEq
      rw [this]; exact C.sub_mem P₁.1.rep.2 (C.smul_mem c P₂.1.rep.2)
    have hh0 : h = 0 := (Submodule.disjoint_def.1 hdisj) h hh hhC
    rw [hh0, zero_add] at hEq
    have hc0 : c ≠ 0 := fun h0 => P₁.1.rep_ne_zero (Subtype.ext (by change P₁.1.rep.1 = 0; rw [← hEq, h0, zero_smul]))
    apply Subtype.ext; rw [← Projectivization.mk_rep P₁.1, ← Projectivization.mk_rep P₂.1, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hc0, Subtype.ext hEq⟩
  have hle := hcardP.trans (Nat.card_le_card_of_injective toStar htoStar_inj)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hexp : Module.finrank K H + 1 < Module.finrank K C - 2 := by omega
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right hq2 hexp) hle

/-- `PolarTSCtx` for quadratic `(V, Q)` (valid in ALL characteristics including char 2). -/
def polarTSCtx_orth {p e d : ℕ} [Fact p.Prime] (hd5 : 5 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    letI : Nontrivial (Fin d → GaloisField p e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    PolarTSCtx (GaloisField p e) (Fin d → GaloisField p e) := by
  let K := GaloisField p e; let V := Fin d → K
  letI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  have hSym : ∀ u v : V, QuadraticMap.polarBilin Q u v = 0 ↔ QuadraticMap.polarBilin Q v u = 0 := fun u v => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
  exact
    { isSing := fun u => Q u = 0
      perp := fun u v => QuadraticMap.polarBilin Q u v = 0
      isSing_zero := map_zero Q
      isSing_smul := fun c v hv => by rw [QuadraticMap.map_smul, hv, smul_zero]
      isSing_add := fun u v hu hv huv => by
        rw [QuadraticMap.map_add Q, hu, hv, ← QuadraticMap.polarBilin_apply_apply, huv]; ring
      perp_comm := hSym
      perp_self_of_isSing := fun u hu => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hu, smul_zero]
      perp_zero_right := fun u => by simp
      perp_add_right := fun u v w h1 h2 => by rw [map_add, h1, h2, add_zero]
      perp_smul_right := fun u c v h => by simp [h]
      exists_hyp_pair_in_perp := fun A hA => polarTSCtx_orth_hyp Q hQ A hA
      exists_nonperp_sing_in_perp := fun PiSub _ _ _ x hxs hxPi hPix =>
        polarTSCtx_orth_nonperp Q hQ PiSub x hxs hxPi hPix
      card_star_gt := fun [Fintype K] H hHs _ hHdim =>
        polarTSCtx_orth_card_star Q hQ H hHs hHdim }

/-! ## 4. Witt Collinear-Pair Transitivity & Full `TS_k` Action Completeness -/

/-- Build a linear isomorphism `Pi₁ ≃ₗ[K] Pi₂` mapping `U₁ → U₂` and `W₁ → W₂` for two collinear
`k`-pairs `(U₁, W₁)` and `(U₂, W₂)` (`2 ≤ k`). -/
theorem exists_collinear_linearEquiv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (ctx : PolarTSCtx K V) {k : ℕ} (hk2 : 2 ≤ k)
    {U₁ W₁ U₂ W₂ : SubspaceK K V k}
    (h1 : IsCollinearTS ctx U₁ W₁) (h2 : IsCollinearTS ctx U₂ W₂) :
    ∃ φ : (U₁.1 ⊔ W₁.1 : Submodule K V) ≃ₗ[K] (U₂.1 ⊔ W₂.1 : Submodule K V),
      (∀ u (hu : u ∈ U₁.1), (φ ⟨u, Submodule.mem_sup_left hu⟩).1 ∈ U₂.1) ∧
      (∀ w (hw : w ∈ W₁.1), (φ ⟨w, Submodule.mem_sup_right hw⟩).1 ∈ W₂.1) := by
  classical
  set H₁ := U₁.1 ⊓ W₁.1; set H₂ := U₂.1 ⊓ W₂.1
  have hH1 := finrank_inf_of_collinear ctx h1
  have hH2 := finrank_inf_of_collinear ctx h2
  obtain ⟨u₁, hu₁U, hu₁H, hU1eq⟩ := ts_exists_ext_vec (inf_le_left : H₁ ≤ U₁.1) (by rw [U₁.2, hH1]; omega)
  obtain ⟨w₁, hw₁W, hw₁H, hW1eq⟩ := ts_exists_ext_vec (inf_le_right : H₁ ≤ W₁.1) (by rw [W₁.2, hH1]; omega)
  obtain ⟨u₂, hu₂U, hu₂H, hU2eq⟩ := ts_exists_ext_vec (inf_le_left : H₂ ≤ U₂.1) (by rw [U₂.2, hH2]; omega)
  obtain ⟨w₂, hw₂W, hw₂H, hW2eq⟩ := ts_exists_ext_vec (inf_le_right : H₂ ≤ W₂.1) (by rw [W₂.2, hH2]; omega)
  let mkB (H U W : Submodule K V) (u w : V) (hH : Module.finrank K H = k - 1)
      (hU : Module.finrank K U = k) (hW : Module.finrank K W = k) (hP : Module.finrank K (U ⊔ W : Submodule K V) = k + 1)
      (hUeq : U = H ⊔ K ∙ u) (hWeq : W = H ⊔ K ∙ w) (huH : u ∉ H) (hwH : w ∉ H) :
      Module.Basis (Fin (k - 1) ⊕ Fin 2) K (U ⊔ W : Submodule K V) := by
    let bH : Module.Basis (Fin (k - 1)) K H := (Module.finBasis K H).reindex (finCongr hH)
    let f : Fin (k - 1) ⊕ Fin 2 → (U ⊔ W : Submodule K V) := fun i =>
      match i with
      | Sum.inl j => ⟨(bH j).1, Submodule.mem_sup_left (hUeq ▸ Submodule.mem_sup_left (bH j).2)⟩
      | Sum.inr 0 => ⟨u, Submodule.mem_sup_left (hUeq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self u))⟩
      | Sum.inr 1 => ⟨w, Submodule.mem_sup_right (hWeq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))⟩
    have hsp : ⊤ ≤ Submodule.span K (Set.range f) := fun z _ => by
      obtain ⟨a, haU, b, hbW, hab⟩ := Submodule.mem_sup.1 z.2
      rw [hUeq] at haU; obtain ⟨h1', hh1', y1, hy1, rfl⟩ := Submodule.mem_sup.1 haU
      obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.1 hy1
      rw [hWeq] at hbW; obtain ⟨h2', hh2', y2, hy2, rfl⟩ := Submodule.mem_sup.1 hbW
      obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.1 hy2
      have hHsum : ∀ h : H, (⟨h.1, Submodule.mem_sup_left (hUeq ▸ Submodule.mem_sup_left h.2)⟩ : (U ⊔ W : Submodule K V)) ∈ Submodule.span K (Set.range f) := fun h => by
        have hr := bH.sum_repr h
        have hEq : (⟨h.1, Submodule.mem_sup_left (hUeq ▸ Submodule.mem_sup_left h.2)⟩ : (U ⊔ W : Submodule K V)) =
            ∑ j : Fin (k - 1), (bH.repr h j) • f (Sum.inl j) := by
          apply Subtype.ext; rw [Submodule.coe_sum]
          have := congrArg Subtype.val hr; rw [Submodule.coe_sum] at this; simpa [f] using this.symm
        rw [hEq]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
      have hz_eq : z = ⟨h1' + h2', Submodule.mem_sup_left (hUeq ▸ Submodule.mem_sup_left (H.add_mem hh1' hh2'))⟩ +
          c1 • f (Sum.inr 0) + c2 • f (Sum.inr 1) := by
        apply Subtype.ext; change z.1 = (h1' + h2') + c1 • u + c2 • w
        rw [← hab]; abel
      rw [hz_eq]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hHsum ⟨h1' + h2', H.add_mem hh1' hh2'⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr 0, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr 1, rfl⟩))
    have hcard : Fintype.card (Fin (k - 1) ⊕ Fin 2) = Module.finrank K (U ⊔ W : Submodule K V) := by
      simp [hP]; omega
    exact basisOfTopLeSpanOfCardEqFinrank f hsp hcard
  let b1 := mkB H₁ U₁.1 W₁.1 u₁ w₁ hH1 U₁.2 W₁.2 h1.2.1 hU1eq hW1eq hu₁H hw₁H
  let b2 := mkB H₂ U₂.1 W₂.1 u₂ w₂ hH2 U₂.2 W₂.2 h2.2.1 hU2eq hW2eq hu₂H hw₂H
  let φ : (U₁.1 ⊔ W₁.1 : Submodule K V) ≃ₗ[K] (U₂.1 ⊔ W₂.1 : Submodule K V) := b1.equiv b2 (Equiv.refl _)
  refine ⟨φ, ?_, ?_⟩
  · intro u hu
    rw [hU1eq] at hu; obtain ⟨h, hh, y1, hy1, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    let bH1 : Module.Basis (Fin (k - 1)) K H₁ := (Module.finBasis K H₁).reindex (finCongr hH1)
    have hu_mem : h + c • u₁ ∈ (U₁.1 ⊔ W₁.1 : Submodule K V) :=
      Submodule.mem_sup_left (hU1eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hh)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩)))
    have hdecomp : (⟨h + c • u₁, hu_mem⟩ : (U₁.1 ⊔ W₁.1 : Submodule K V)) =
        (∑ j : Fin (k - 1), (bH1.repr ⟨h, hh⟩ j) • b1 (Sum.inl j)) + c • b1 (Sum.inr 0) := by
      apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_sum,
        SetLike.val_smul, b1, mkB, coe_basisOfTopLeSpanOfCardEqFinrank]
      congr 1; have := congrArg Subtype.val (bH1.sum_repr ⟨h, hh⟩); rw [Submodule.coe_sum] at this
      simpa [bH1] using this.symm
    have hmap : φ ⟨h + c • u₁, hu_mem⟩ = (∑ j : Fin (k - 1), (bH1.repr ⟨h, hh⟩ j) • b2 (Sum.inl j)) + c • b2 (Sum.inr 0) := by
      rw [hdecomp, map_add, map_sum, map_smul]; congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; simp [φ]
      · simp [φ]
    rw [hmap]; simp only [Submodule.coe_add, Submodule.coe_sum,
      SetLike.val_smul, b2, mkB, coe_basisOfTopLeSpanOfCardEqFinrank]
    exact U₂.1.add_mem (U₂.1.sum_mem fun j _ => U₂.1.smul_mem _ (hU2eq ▸ Submodule.mem_sup_left ((Module.finBasis K H₂).reindex (finCongr hH2) j).2))
      (U₂.1.smul_mem c hu₂U)
  · intro w hw
    rw [hW1eq] at hw; obtain ⟨h, hh, y1, hy1, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy1
    let bH1 : Module.Basis (Fin (k - 1)) K H₁ := (Module.finBasis K H₁).reindex (finCongr hH1)
    have hw_mem : h + c • w₁ ∈ (U₁.1 ⊔ W₁.1 : Submodule K V) :=
      Submodule.mem_sup_right (hW1eq ▸ Submodule.add_mem _ (Submodule.mem_sup_left hh)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton.2 ⟨c, rfl⟩)))
    have hdecomp : (⟨h + c • w₁, hw_mem⟩ : (U₁.1 ⊔ W₁.1 : Submodule K V)) =
        (∑ j : Fin (k - 1), (bH1.repr ⟨h, hh⟩ j) • b1 (Sum.inl j)) + c • b1 (Sum.inr 1) := by
      apply Subtype.ext; simp only [Submodule.coe_add, Submodule.coe_sum,
        SetLike.val_smul, b1, mkB, coe_basisOfTopLeSpanOfCardEqFinrank]
      congr 1; have := congrArg Subtype.val (bH1.sum_repr ⟨h, hh⟩); rw [Submodule.coe_sum] at this
      simpa [bH1] using this.symm
    have hmap : φ ⟨h + c • w₁, hw_mem⟩ = (∑ j : Fin (k - 1), (bH1.repr ⟨h, hh⟩ j) • b2 (Sum.inl j)) + c • b2 (Sum.inr 1) := by
      rw [hdecomp, map_add, map_sum, map_smul]; congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; simp [φ]
      · simp [φ]
    rw [hmap]; simp only [Submodule.coe_add, Submodule.coe_sum,
      SetLike.val_smul, b2, mkB, coe_basisOfTopLeSpanOfCardEqFinrank]
    exact W₂.1.add_mem (W₂.1.sum_mem fun j _ => W₂.1.smul_mem _ (hW2eq ▸ Submodule.mem_sup_left ((Module.finBasis K H₂).reindex (finCongr hH2) j).2))
      (W₂.1.smul_mem c hw₂W)


end G4ActionCompleteTS

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupStep

/-!
# Maximal subfield-chain tower setup: full tower specification and uniform polynomial cost

Exports the Wave 2 tower API on top of `TowerSetupBase`, `TowerSetupNode`, and `TowerSetupStep`:

1. `buildTowerP_spec`: on any `GoodInput f a l` (`0 < f.natDegree`), under `Level0Spec O`,
   `buildTowerP f a` returns `some tower` satisfying `TowerValid f a l tower` with
   `tower.steps.length <= Nat.log 2 f.natDegree`.
2. `TowerNodeSizeBound`, `TowerStepSizeBound`, and `buildTowerP_cost`: under `Level0Spec O` and
   `AnsSizeBound O`, `(buildTowerP f a).cost O <= K * (inSize f a + 2) ^ K`, and every step
   in `tower.steps` satisfies a uniform polynomial size bound independent of layer index.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 2. Full tower specification (`buildTowerP_spec`) -/

section FullTowerSpec

/-- Helper: transport `CovBy` of intermediate fields inside `L = rootField (fQ f) ℂ` from root `0`
to any root `x : Fin f.natDegree` using `GalLab f ℓ` transitivity. -/
private theorem covBy_transport_root {f : ℤ[X]} {ℓ : Labelling f}
    (hm : f.Monic) (hirr : Irreducible f) (hn : 0 < f.natDegree) {γ₁ γ₂ : List ℚ}
    (hCov0 : IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₁)} ⋖
      IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₂)})
    (x : Fin f.natDegree) :
    IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ₁)} ⋖
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ₂)} := by
  let L := rootField (fQ f) ℂ
  obtain ⟨π, hπ, hπ0⟩ := galLab_transitive ℓ hm hirr ⟨0, hn⟩ x
  obtain ⟨φ, -, hφp⟩ := galLab_aut_aeval_rat hπ
  have hval_range : ∀ (A : IntermediateField ℚ ℂ), A ≤ L → A ≤ L.val.fieldRange :=
    fun _ hAL z hz => ⟨⟨z, hAL hz⟩, rfl⟩
  -- `map L.val` reflects and preserves `CovBy` for subfields of `L`
  have hCov_L_iff : ∀ (A B : IntermediateField ℚ L),
      A.map L.val ⋖ B.map L.val ↔ A ⋖ B := by
    intro A B
    have hmap_lt : ∀ X Y : IntermediateField ℚ L, X.map L.val < Y.map L.val ↔ X < Y := by
      intro X Y
      constructor
      · intro h
        refine lt_of_le_of_ne (fun w hw => ?_) (fun hEq => h.ne (congrArg _ hEq))
        have hw' := h.le ((IntermediateField.mem_map _).2 ⟨w, hw, rfl⟩)
        obtain ⟨u, hu, huw⟩ := (IntermediateField.mem_map _).1 hw'
        exact (L.val.injective huw) ▸ hu
      · intro h
        refine lt_of_le_of_ne (fun z hz => by
          obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
          exact (IntermediateField.mem_map _).2 ⟨w, h.le hw, rfl⟩) fun hEq => h.ne ?_
        ext w
        constructor <;> intro hw
        · have hw' : L.val w ∈ Y.map L.val := hEq ▸ (IntermediateField.mem_map _).2 ⟨w, hw, rfl⟩
          obtain ⟨u, hu, huw⟩ := (IntermediateField.mem_map _).1 hw'
          exact (L.val.injective huw) ▸ hu
        · have hw' : L.val w ∈ X.map L.val := hEq.symm ▸ (IntermediateField.mem_map _).2 ⟨w, hw, rfl⟩
          obtain ⟨u, hu, huw⟩ := (IntermediateField.mem_map _).1 hw'
          exact (L.val.injective huw) ▸ hu
    constructor
    · rintro ⟨hlt, hno⟩
      refine ⟨(hmap_lt A B).1 hlt, fun M hAM hMB =>
        hno ((hmap_lt A M).2 hAM) ((hmap_lt M B).2 hMB)⟩
    · rintro ⟨hlt, hno⟩
      refine ⟨(hmap_lt A B).2 hlt, fun M hAM hMB => ?_⟩
      have hML : M ≤ L := fun z hz => by
        obtain ⟨u, -, rfl⟩ := (IntermediateField.mem_map _).1 (hMB.le hz)
        exact u.2
      have hM_eq : (M.comap L.val).map L.val = M := IntermediateField.map_comap_eq_self (hval_range M hML)
      exact hno ((hmap_lt A _).1 (hM_eq.symm ▸ hAM)) ((hmap_lt _ B).1 (hM_eq.symm ▸ hMB))
  -- `map φ.toAlgHom` is an `OrderIso` on `IntermediateField ℚ L`
  let eφ : IntermediateField ℚ L ≃o IntermediateField ℚ L :=
    { toFun := fun A => A.map φ.toAlgHom
      invFun := fun A => A.map φ.symm.toAlgHom
      left_inv := fun A => by
        ext z; simp only [IntermediateField.mem_map]
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
        · intro hz; exact ⟨φ z, ⟨z, hz, rfl⟩, by simp⟩
      right_inv := fun A => by
        ext z; simp only [IntermediateField.mem_map]
        constructor
        · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; simpa using hu
        · intro hz; exact ⟨φ.symm z, ⟨z, hz, rfl⟩, by simp⟩
      map_rel_iff' := by
        intro A B
        constructor
        · intro h z hz
          have h1 : φ z ∈ B.map φ.toAlgHom := h ((IntermediateField.mem_map _).2 ⟨z, hz, rfl⟩)
          obtain ⟨u, hu, huφ⟩ := (IntermediateField.mem_map _).1 h1
          exact (φ.injective huφ) ▸ hu
        · intro h z hz
          obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
          exact (IntermediateField.mem_map _).2 ⟨w, h hw, rfl⟩ }
  let A₁ : IntermediateField ℚ L :=
    IntermediateField.adjoin ℚ {⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₁), aeval_mem_rootField ℓ _ _⟩}
  let A₂ : IntermediateField ℚ L :=
    IntermediateField.adjoin ℚ {⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₂), aeval_mem_rootField ℓ _ _⟩}
  have hA₁_map : A₁.map L.val = IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₁)} := by
    simp [A₁, IntermediateField.adjoin_map]
  have hA₂_map : A₂.map L.val = IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ₂)} := by
    simp [A₂, IntermediateField.adjoin_map]
  have hCovL : A₁ ⋖ A₂ := (hCov_L_iff A₁ A₂).1 (by rwa [hA₁_map, hA₂_map])
  have hCovL' : eφ A₁ ⋖ eφ A₂ :=
    ⟨eφ.lt_iff_lt.2 hCovL.lt, fun M h1 h2 =>
      hCovL.2
        (eφ.lt_iff_lt.1 (by rw [eφ.apply_symm_apply]; exact h1))
        (eφ.lt_iff_lt.1 (by rw [eφ.apply_symm_apply]; exact h2))⟩
  have hCovC' := (hCov_L_iff (eφ A₁) (eφ A₂)).2 hCovL'
  have hImg : ∀ (γ : List ℚ),
      (eφ (IntermediateField.adjoin ℚ
        {⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ), aeval_mem_rootField ℓ _ _⟩})).map L.val =
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ)} := by
    intro γ
    have heφ_apply : ∀ A : IntermediateField ℚ L, eφ A = A.map φ.toAlgHom := fun _ => rfl
    rw [heφ_apply, IntermediateField.adjoin_map, IntermediateField.adjoin_map,
      Set.image_singleton, Set.image_singleton]
    congr 2
    exact (hφp (listToPoly γ) ⟨0, hn⟩ (aeval_mem_rootField ℓ _ _)).trans (by rw [hπ0])
  rwa [hImg γ₁, hImg γ₂] at hCovC'

/-- Helper: `buildStepsAlongP` succeeds along a chain of valid nodes with `CovBy` links, returning
glued valid `TowerStep`s of length `nodes.length - 1` with `2 ^ steps.length * nodes[0].deg ≤ nodes[last].deg`. -/
private theorem buildStepsAlongP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn : 0 < f.natDegree) :
    ∀ (γs : List (List ℚ)) (nodes : List (TowerNode f.natDegree))
      (hlen : nodes.length = γs.length),
      (∀ (i : ℕ) (hi : i < nodes.length),
        TowerNodeValid f a ℓ (γs[i]'(by omega)) (nodes[i])) →
      (∀ (i : ℕ) (hi : i + 1 < γs.length) (x : Fin f.natDegree),
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γs[i])} ⋖
          IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γs[i + 1])}) →
      ∃ steps, (buildStepsAlongP f a hn nodes).run O = some steps ∧
        (0 < nodes.length → nodes.length = steps.length + 1) ∧
        (∀ s ∈ steps, TowerStepValid f a ℓ s) ∧
        (∀ (i : ℕ) (hi : i < steps.length) (h1 : i < nodes.length) (h2 : i + 1 < nodes.length),
          let st := steps[i]
          let b := nodes[i]
          let t := nodes[i + 1]
          ∃ (hb : st.baseDeg = b.deg) (ht : st.topDeg = t.deg),
            st.basePoly = b.poly ∧ st.baseApprox = b.approx ∧
            st.topPoly = t.poly ∧ st.topApprox = t.approx ∧
            (∀ c : Fin st.baseDeg, st.baseSLPs c = b.rootSLPs (finCongr hb c)) ∧
            (∀ k : Fin st.topDeg, st.topSLPs k = t.rootSLPs (finCongr ht k))) ∧
        (∀ hne : 0 < nodes.length,
          2 ^ steps.length * (nodes[0]).deg ≤ (nodes[nodes.length - 1]'(Nat.sub_lt hne (by omega))).deg) := by
  intro γs
  induction γs with
  | nil =>
    intro nodes hlen _ _
    cases nodes with
    | nil =>
      refine ⟨[], rfl, fun h => by simp at h, fun _ h => by simp at h, fun _ h _ _ => by simp at h,
        fun h => by simp at h⟩
    | cons _ _ => simp at hlen
  | cons γ₀ γrest ih =>
    intro nodes hlen hvalid hcov
    cases nodes with
    | nil => simp at hlen
    | cons n₀ nrest =>
      cases γrest with
      | nil =>
        cases nrest with
        | nil =>
          refine ⟨[], rfl, fun _ => rfl, fun _ h => by simp at h, fun _ h _ _ => by simp at h,
            fun _ => by simp⟩
        | cons _ _ => simp at hlen
      | cons γ₁ γtl =>
        cases nrest with
        | nil => simp at hlen
        | cons n₁ ntl =>
          have hStep := buildTowerStepP_spec hO hg hn
            (hvalid 0 (by simp)) (hvalid 1 (by simp)) (fun x => hcov 0 (by simp) x)
          obtain ⟨st, hst_run, hst_val, hst_hb, hst_ht, hst_bp, hst_ba, hst_tp, hst_ta, hst_bs, hst_ts⟩ := hStep
          have hRest := ih (n₁ :: ntl) (by simpa using hlen)
            (fun i hi => hvalid (i + 1) (by simpa using hi))
            (fun i hi x => hcov (i + 1) (by simpa using hi) x)
          obtain ⟨sts, hsts_run, hsts_len, hsts_val, hsts_glue, hsts_pow⟩ := hRest
          refine ⟨st :: sts, ?_, fun _ => by have := hsts_len (by simp); simp at this ⊢; omega,
            fun s hs => by rcases List.mem_cons.1 hs with rfl | hs'; exact hst_val; exact hsts_val s hs',
            ?_, fun _ => ?_⟩
          · change (buildTowerStepP f a hn n₀ n₁).run O = some st at hst_run
            simp only [buildStepsAlongP, Prog.run_bind, hst_run, hsts_run, Prog.run_pure', Option.map_some]
          · intro i hi h1 h2
            cases i with
            | zero => exact ⟨hst_hb, hst_ht, hst_bp, hst_ba, hst_tp, hst_ta, hst_bs, hst_ts⟩
            | succ i' =>
              exact hsts_glue i' (by simpa using hi) (by simpa using h1) (by simpa using h2)
          · have h2m : 2 * n₀.deg ≤ n₁.deg := by
              have h1 := st.hm
              have h2 := st.hmul
              rw [hst_hb, hst_ht] at h2
              calc 2 * n₀.deg = n₀.deg * 2 := mul_comm _ _
                _ ≤ n₀.deg * st.fiberDeg := Nat.mul_le_mul_left _ h1
                _ = n₁.deg := h2
            have htail := hsts_pow (by simp)
            simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_zero,
              List.getElem_cons_succ] at htail ⊢
            have hpow_step : 2 ^ (sts.length + 1) * n₀.deg = 2 ^ sts.length * (2 * n₀.deg) := by
              rw [pow_succ]; ring
            rw [hpow_step]
            exact (Nat.mul_le_mul_left _ h2m).trans htail

/-- Helper: if blocks partition `Fin n` and distinct roots map to distinct values under `val`,
then `blocks.length = n`. -/
private theorem blocks_length_eq_of_injective_val {n : ℕ} {val : Fin n → ℂ}
    (hinj : Function.Injective val) (B : List (List (Fin n)))
    (hne : ∀ b ∈ B, b ≠ [] ∧ b.Nodup)
    (hpart : ∀ x : Fin n, ∃! b : Fin B.length, x ∈ B[b])
    (heqv : ∀ (b₁ b₂ : Fin B.length) (x y : Fin n), x ∈ B[b₁] → y ∈ B[b₂] →
      (b₁ = b₂ ↔ val x = val y)) :
    B.length = n := by
  let blkOf : Fin n → Fin B.length := fun x => (hpart x).choose
  have hblk_inj : Function.Injective blkOf := fun x y hxy =>
    hinj ((heqv (blkOf x) (blkOf y) x y (hpart x).choose_spec.1 (hpart y).choose_spec.1).1 hxy)
  have hge : n ≤ B.length := by
    simpa using Fintype.card_le_of_injective blkOf hblk_inj
  let rep : Fin B.length → Fin n := fun b => B[b].head (hne B[b] (List.getElem_mem b.isLt)).1
  have hrep_inj : Function.Injective rep := fun b₁ b₂ heq => by
    have h1 : rep b₁ ∈ B[b₁] := List.head_mem (hne B[b₁] (List.getElem_mem b₁.isLt)).1
    have h2 : rep b₂ ∈ B[b₂] := List.head_mem (hne B[b₂] (List.getElem_mem b₂.isLt)).1
    rw [heq] at h1
    exact (hpart (rep b₂)).unique h1 h2
  have hle : B.length ≤ n := by
    simpa using Fintype.card_le_of_injective rep hrep_inj
  omega

/-- Helper: if `ℚ(γ(ℓ 0)) = ℚ(ℓ 0)` then `x ↦ γ(ℓ x)` is injective on `Fin f.natDegree`. -/
private theorem aeval_injective_of_adjoin_eq_root {f : ℤ[X]} {ℓ : Labelling f}
    (hm : f.Monic) (hirr : Irreducible f) (hn : 0 < f.natDegree) (c : List ℚ)
    (hlast0 : IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c)} =
      IntermediateField.adjoin ℚ {(ℓ ⟨0, hn⟩ : ℂ)}) :
    Function.Injective fun x : Fin f.natDegree => aeval (ℓ x : ℂ) (listToPoly c) := by
  intro x y hxy
  obtain ⟨π₀, hπ₀, hπ₀x⟩ := galLab_transitive ℓ hm hirr ⟨0, hn⟩ x
  obtain ⟨π₁, hπ₁, hπ₁xy⟩ := galLab_transitive ℓ hm hirr x y
  let π := π₀⁻¹ * π₁ * π₀
  have hπ : π ∈ GalLab f ℓ := (GalLab f ℓ).mul_mem ((GalLab f ℓ).mul_mem
    ((GalLab f ℓ).inv_mem hπ₀) hπ₁) hπ₀
  obtain ⟨φ, hφ_roots, hφp⟩ := galLab_aut_aeval_rat hπ
  have hπ0_eq : π ⟨0, hn⟩ = π₀⁻¹ y := by simp [π, Perm.mul_apply, hπ₀x, hπ₁xy]
  obtain ⟨φ₀, -, hφ₀p⟩ := galLab_aut_aeval_rat hπ₀
  have hγ_eq0 : aeval (ℓ (π ⟨0, hn⟩) : ℂ) (listToPoly c) = aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c) := by
    have h1 := hφ₀p (listToPoly c) (π₀⁻¹ y) (aeval_mem_rootField ℓ _ _)
    have h2 := hφ₀p (listToPoly c) ⟨0, hn⟩ (aeval_mem_rootField ℓ _ _)
    have hπ₀y : π₀ (π₀⁻¹ y) = y := Equiv.apply_symm_apply π₀ y
    rw [hπ₀y] at h1; rw [hπ₀x] at h2; rw [hπ0_eq]
    exact congrArg Subtype.val (φ₀.injective (Subtype.ext (h1.trans (hxy.symm.trans h2.symm))))
  have hfix_γ : φ ⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c), aeval_mem_rootField ℓ _ _⟩ =
      ⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c), aeval_mem_rootField ℓ _ _⟩ := by
    apply Subtype.ext
    rw [hφp (listToPoly c) ⟨0, hn⟩ (aeval_mem_rootField ℓ _ _), hγ_eq0]
  let L := rootField (fQ f) ℂ
  have hℓ0_in : (⟨ℓ ⟨0, hn⟩, mem_rootField _ ℂ (ℓ ⟨0, hn⟩).2⟩ : L) ∈
      IntermediateField.adjoin ℚ ({⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c), aeval_mem_rootField ℓ _ _⟩} : Set L) := by
    have hmem : (ℓ ⟨0, hn⟩ : ℂ) ∈ IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c)} := by
      rw [hlast0]; exact IntermediateField.mem_adjoin_simple_self ℚ _
    have hmap : (IntermediateField.adjoin ℚ
        ({⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c), aeval_mem_rootField ℓ _ _⟩} : Set L)).map L.val =
        IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c)} := by
      simp [IntermediateField.adjoin_map]
    rw [← hmap] at hmem
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).1 hmem
    have : w = ⟨ℓ ⟨0, hn⟩, mem_rootField _ ℂ (ℓ ⟨0, hn⟩).2⟩ := Subtype.ext hwv
    exact this ▸ hw
  have hfix_ℓ0 := congrArg Subtype.val (adjoin_fixed_of_eq φ _ hfix_γ _ hℓ0_in)
  rw [hφ_roots ⟨0, hn⟩] at hfix_ℓ0
  have hπ0_fix : π ⟨0, hn⟩ = ⟨0, hn⟩ := ℓ.injective (Subtype.ext hfix_ℓ0)
  rw [hπ0_eq] at hπ0_fix
  have : y = π₀ ⟨0, hn⟩ := by rw [← hπ0_fix]; exact (Equiv.apply_symm_apply π₀ y).symm
  exact hπ₀x.symm.trans this.symm

/-- **Full tower specification (`Full_B_Algorithm.md` §1.1):** on any `GoodInput f a ℓ` with
`0 < f.natDegree`, under `Level0Spec O`, `buildTowerP f a` succeeds and returns a valid maximal
subfield tower `tower` with `TowerValid f a ℓ tower` and `tower.steps.length ≤ Nat.log 2 f.natDegree`. -/
theorem buildTowerP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn : 0 < f.natDegree) :
    ∃ tower, (buildTowerP f a).run O = some tower ∧ TowerValid f a ℓ tower := by
  set γ := ansChain O f
  have hLM := hO.landauMiller f hg.1 hg.2.1 (ℓ ⟨0, hn⟩) (ℓ ⟨0, hn⟩).2
  obtain ⟨hHead, hLast, hChain⟩ := hLM
  have hγ_def : ansChain O f = γ := rfl
  rw [hγ_def] at hHead hLast hChain
  have hγ_ne : γ ≠ [] := by
    intro h; simp [h] at hHead
  have hγ_empty : γ.isEmpty = false := List.isEmpty_eq_false_iff.2 hγ_ne
  have hγ_pos : 0 < γ.length := List.length_pos_of_ne_nil hγ_ne
  -- Build all nodes along `γ`
  have hnode_all : ∀ γ_i : List ℚ,
      ∃ node, (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O = some node ∧
        TowerNodeValid f a ℓ γ_i node ∧
        (((chainBlocksStepP f a γ_i).run O).length = 1 → node.poly = Polynomial.X ∧ node.deg = 1) ∧
        (2 ≤ f.natDegree → ((chainBlocksStepP f a γ_i).run O).length = f.natDegree →
          ∃ hdeg : node.deg = f.natDegree, node.poly = f ∧ node.approx = a ∧
          ∀ k : Fin node.deg, slpVal ℓ (node.rootSLPs k) = (ℓ (finCongr hdeg k) : ℂ)) :=
    fun γ_i => buildTowerNodeP_spec hO hg hn γ_i
  let nodes : List (TowerNode f.natDegree) := γ.map fun γ_i => (hnode_all γ_i).choose
  have hnodes_len : nodes.length = γ.length := List.length_map _
  have hnodes_run : ∀ γ_i, (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O =
      some (hnode_all γ_i).choose := fun γ_i => (hnode_all γ_i).choose_spec.1
  have hnodes_mapM : ((γ.map fun γ_i =>
      (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O).mapM id) = some nodes := by
    have aux : ∀ (l : List (List ℚ)),
        ((l.map fun γ_i => (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O).mapM id) =
          some (l.map fun γ_i => (hnode_all γ_i).choose) := by
      intro l
      induction l with
      | nil => rfl
      | cons g rest ih =>
        rw [List.map_cons, List.mapM_cons, hnodes_run g]
        change Option.bind (some (hnode_all g).choose)
          (fun nd => Option.bind ((rest.map fun γ_i =>
            (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O).mapM id)
            (fun ns => some (nd :: ns))) = _
        dsimp only [Option.bind]
        rw [ih]; rfl
    exact aux γ
  have hnodes_val : ∀ (i : ℕ) (hi : i < nodes.length),
      TowerNodeValid f a ℓ (γ[i]'(by omega)) nodes[i] := fun i hi => by
    have hi' : i < γ.length := by omega
    simpa [nodes, List.getElem_map] using (hnode_all γ[i]).choose_spec.2.1
  have hcov_all : ∀ (i : ℕ) (hi : i + 1 < γ.length) (x : Fin f.natDegree),
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ[i])} ⋖
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ[i + 1])} := by
    intro i hi x
    have hcov0 := List.isChain_iff_getElem.1 hChain i (by simp [hi])
    simp only [List.getElem_map] at hcov0
    exact covBy_transport_root hg.1 hg.2.1 hn hcov0 x
  obtain ⟨steps, hsteps_run, hsteps_len, hsteps_val, hsteps_glue, hsteps_pow⟩ :=
    buildStepsAlongP_spec hO hg hn γ nodes hnodes_len hnodes_val hcov_all
  have hrun_tower : (buildTowerP f a).run O = some ⟨nodes, steps⟩ := by
    unfold buildTowerP
    rw [dite_eq_left hn]
    simp only [Prog.run_bind, show (ask (.subfieldChain f)).run O = γ from rfl, hγ_empty,
      Bool.false_eq_true, ↓reduceIte, Prog.run_mapM, List.map_map]
    change (match ((γ.map fun γ_i =>
        (buildTowerNodeP f a ((chainBlocksStepP f a γ_i).run O)).run O).mapM id) with
      | none => pure none
      | some ns => do
        let stepsOpt ← buildStepsAlongP f a hn ns
        pure (stepsOpt.map fun sts => (⟨ns, sts⟩ : TowerData f.natDegree))).run O =
      some (⟨nodes, steps⟩ : TowerData f.natDegree)
    rw [hnodes_mapM]
    simp only [Prog.run_bind, hsteps_run, Prog.run_pure', Option.map_some]
  -- Bottom layer `γ[0]` has `adjoin ℚ {γ[0](ℓ 0)} = ⊥`, so `blocks_0.length = 1`
  have hbot_blocks : ((chainBlocksStepP f a γ[0]).run O).length = 1 := by
    have hhead0 : IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[0])} = ⊥ := by
      have h1 : (γ.map fun c => IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c)}).head? =
          some (IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[0])}) := by
        rw [List.head?_eq_getElem?]
        simp [hγ_pos]
      exact Option.some.inj (h1.symm.trans hHead)
    have hmemQ : aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[0]) ∈ (⊥ : IntermediateField ℚ ℂ) :=
      hhead0 ▸ IntermediateField.mem_adjoin_simple_self ℚ _
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hmemQ
    have hall_eq : ∀ x : Fin f.natDegree, aeval (ℓ x : ℂ) (listToPoly γ[0]) = (q : ℂ) := by
      intro x
      obtain ⟨π, hπ, hπ0⟩ := galLab_transitive ℓ hg.1 hg.2.1 ⟨0, hn⟩ x
      obtain ⟨φ, -, hφp⟩ := galLab_aut_aeval_rat hπ
      have h1 := hφp (listToPoly γ[0]) ⟨0, hn⟩ (aeval_mem_rootField ℓ _ _)
      rw [hπ0] at h1
      have h2 : (⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[0]), aeval_mem_rootField ℓ _ _⟩ :
          rootField (fQ f) ℂ) = algebraMap ℚ (rootField (fQ f) ℂ) q := Subtype.ext hq.symm
      rw [h2, AlgEquiv.commutes] at h1
      exact h1.symm
    obtain ⟨hBne, hBpart, -, hBeqv, -⟩ := chainBlocksStepP_spec hO hg γ[0]
    obtain ⟨b0, hb0, -⟩ := hBpart ⟨0, hn⟩
    have hsub : ∀ b : Fin ((chainBlocksStepP f a γ[0]).run O).length, b = b0 := by
      intro b
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hBne _ (List.getElem_mem _)).1
      exact (hBeqv b b0 x ⟨0, hn⟩ hx hb0).2 ((hall_eq x).trans (hall_eq ⟨0, hn⟩).symm)
    have hpos_b : 0 < ((chainBlocksStepP f a γ[0]).run O).length :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) b0.isLt
    have hle1 : ((chainBlocksStepP f a γ[0]).run O).length ≤ 1 := by
      by_contra hgt; push Not at hgt
      have := (hsub ⟨0, by omega⟩).trans (hsub ⟨1, hgt⟩).symm
      simp [Fin.ext_iff] at this
    omega
  have hbot_node : (nodes[0]'(by omega)).poly = Polynomial.X ∧ (nodes[0]'(by omega)).deg = 1 := by
    simpa [nodes, List.getElem_map] using (hnode_all γ[0]).choose_spec.2.2.1 hbot_blocks
  -- Top layer `γ[last]` has `adjoin ℚ {γ[last](ℓ 0)} = adjoin ℚ {ℓ 0}`, so `blocks_last.length = n`
  have htop_blocks : ((chainBlocksStepP f a γ[γ.length - 1]).run O).length = f.natDegree := by
    have hlast0 : IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[γ.length - 1])} =
        IntermediateField.adjoin ℚ {(ℓ ⟨0, hn⟩ : ℂ)} := by
      have h1 : (γ.map fun c => IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly c)}).getLast? =
          some (IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ[γ.length - 1])}) := by
        rw [List.getLast?_eq_getElem?]
        simp [Nat.sub_lt hγ_pos (by omega : 0 < 1)]
      exact Option.some.inj (h1.symm.trans hLast)
    have hinj_last := aeval_injective_of_adjoin_eq_root hg.1 hg.2.1 hn γ[γ.length - 1] hlast0
    obtain ⟨hBne, hBpart, -, hBeqv, -⟩ := chainBlocksStepP_spec hO hg γ[γ.length - 1]
    exact blocks_length_eq_of_injective_val hinj_last _ hBne hBpart hBeqv
  refine ⟨⟨nodes, steps⟩, hrun_tower, ?_, ?_, hsteps_val, fun _ => ⟨hbot_node.2, hbot_node.1⟩, fun hn2 => ?_⟩
  · have hlen_s : nodes.length = steps.length + 1 := hsteps_len (by omega)
    refine ⟨hlen_s, fun i hi => by dsimp only at hi; exact hsteps_glue i hi (by omega) (by omega)⟩
  · have hpow := hsteps_pow (by omega)
    rw [hbot_node.2, mul_one] at hpow
    have htop_le : (nodes[nodes.length - 1]'(Nat.sub_lt (by omega) (by omega))).deg ≤ f.natDegree :=
      (hnodes_val (nodes.length - 1) (Nat.sub_lt (by omega) (by omega))).2.1
    exact Nat.le_log_of_pow_le (by norm_num) (hpow.trans htop_le)
  · refine ⟨show 0 < nodes.length by omega, ?_⟩
    have hspec_last := (hnode_all γ[γ.length - 1]).choose_spec.2.2.2 hn2 htop_blocks
    have hget : nodes[nodes.length - 1]'(Nat.sub_lt (by omega) (by omega)) =
        (hnode_all γ[γ.length - 1]).choose := by
      simp [nodes]
    change ∃ hdeg : (nodes[nodes.length - 1]'(Nat.sub_lt (by omega) (by omega))).deg = f.natDegree, _
    rw [hget]
    exact hspec_last

end FullTowerSpec

/-! ## 3. Uniform polynomial cost and per-step output size bounds (`buildTowerP_cost`) -/

section TowerCost

/-- Uniform size bound for a `TowerNode` (independent of layer index). -/
def TowerNodeSizeBound {n : ℕ} (node : TowerNode n) (B : ℕ) : Prop :=
  node.deg ≤ n ∧
  polySize node.poly + approxListSize node.approx ≤ B ∧
  (∀ b : Fin node.deg, (node.nfBase b).size ≤ B) ∧
  (∀ b : Fin node.deg, slpMeasure (node.rootSLPs b) ≤ B)

/-- Uniform size bound for a `TowerStep` (independent of layer index — zero height compounding). -/
def TowerStepSizeBound {n : ℕ} (st : TowerStep n) (B : ℕ) : Prop :=
  st.baseDeg ≤ n ∧ st.fiberDeg ≤ n ∧ st.topDeg ≤ n ∧
  polySize st.basePoly + approxListSize st.baseApprox ≤ B ∧
  polySize st.topPoly + approxListSize st.topApprox ≤ B ∧
  (∀ c : Fin st.baseDeg, (st.baseNF c).size ≤ B) ∧
  (∀ c : Fin st.baseDeg, (st.relPoly c).size ≤ B) ∧
  (∀ c : Fin st.baseDeg, approxListSize (st.relApprox c) ≤ B) ∧
  (∀ c : Fin st.baseDeg, slpMeasure (st.baseSLPs c) ≤ B) ∧
  (∀ k : Fin st.topDeg, slpMeasure (st.topSLPs k) ≤ B)

/-- Unconditional length bounds on the blocks output by `chainBlocksStepP`. -/
theorem chainBlocksStepP_lengths_le (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (γ_i : List ℚ) :
    let blocks := (chainBlocksStepP f a γ_i).run O
    blocks.length ≤ f.natDegree ∧ ∀ B ∈ blocks, B.length ≤ f.natDegree := by
  intro blocks
  simp only [blocks, chainBlocksStepP, Prog.run_bind, Prog.run_pure']
  constructor
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · intro B hB
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hB
    exact (List.length_filter_le _ _).trans (by simp)

/-- Uniform polynomial cost and output size for `buildTowerNodeP`. -/
theorem buildTowerNodeP_size_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (blocks : List (List (Fin f.natDegree))),
      blocks.length ≤ f.natDegree →
      (∀ B ∈ blocks, B.length ≤ f.natDegree) →
      (∀ node, (buildTowerNodeP f a blocks).run O = some node →
        TowerNodeSizeBound node (K * (inSize f a + 2) ^ K)) ∧
      (buildTowerNodeP f a blocks).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kf, hKf⟩ := findBlockPolyP_size_cost hO hA
  obtain ⟨Km, hKm⟩ := mkLayerNFsP_size_cost hO hA
  let NF_mid : ℕ → ℕ := fun X => Kf * (X + 2) ^ Kf + 2 * X + 2
  let NB : ℕ → ℕ := fun X =>
    Km * (NF_mid X + X + 2) ^ Km + NF_mid X + X * (NF_mid X + 10) +
      polySize (intPoly [0, 1]) + approxListSize [(0, 0)] + towerRatNF.size + 20
  have hNF : PolyB NF_mid :=
    polyB_add (polyB_add (polyB_mul (polyB_const Kf) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kf))
      (polyB_mul (polyB_const 2) polyB_id)) (polyB_const 2)
  have hNB : PolyB NB := by
    refine polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add ?_ hNF) ?_)
      (polyB_const _)) (polyB_const _)) (polyB_const _)) (polyB_const 20)
    · exact polyB_mul (polyB_const Km) (polyB_pow (polyB_add (polyB_add hNF polyB_id) (polyB_const 2)) Km)
    · exact polyB_mul polyB_id (polyB_add hNF (polyB_const 10))
  obtain ⟨K, hK⟩ := hNB
  refine ⟨K, fun f a blocks hblen hBlen => ?_⟩
  set X := inSize f a
  have hKX := hK X
  have hnf : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by unfold X inSize; omega)
  have hps : polySize f + approxListSize a ≤ X + 1 := by
    simp only [X, inSize, approxListSize]; omega
  unfold buildTowerNodeP
  dsimp only
  split_ifs with hr0 hr1 hrn
  · exact ⟨fun _ h => by simp at h, by simp⟩
  · constructor
    · intro node hrun
      simp only [Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      refine ⟨hblen, ?_, fun _ => ?_, fun _ => ?_⟩
      · refine le_trans ?_ hKX; simp only [NB]; omega
      · refine le_trans ?_ hKX; simp only [NB]; omega
      · have h0 : slpMeasure (⟨[.const 0]⟩ : SLP f.natDegree) ≤ 20 := by
          simp [slpMeasure, SLP.size, SLPGate.constBits, SLP.deg, SLP.degs, slpScan, SLPGate.deg, bitLen]
        exact h0.trans (le_trans (by simp only [NB]; omega) hKX)
    · simp
  · have hmk := hKm f a blocks.length
    have hmk_le : Km * (inSize f a + blocks.length + 2) ^ Km ≤
        Km * (NF_mid X + X + 2) ^ Km :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [NF_mid]; omega) _)
    constructor
    · intro node hrun
      simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      refine ⟨hblen, ?_, fun b => (hmk.1 b).trans (hmk_le.trans (le_trans (by simp only [NB]; omega) hKX)), fun b => ?_⟩
      · refine le_trans ?_ hKX; simp only [NB, NF_mid]; omega
      · have hv : slpMeasure (⟨[.var (finCongr hrn b)]⟩ : SLP f.natDegree) ≤ 20 := by
          simp [slpMeasure, SLP.size, SLPGate.constBits, SLP.deg, SLP.degs, slpScan, SLPGate.deg]
        exact hv.trans (le_trans (by simp only [NB]; omega) hKX)
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      exact hmk.2.trans (hmk_le.trans (le_trans (by simp only [NB]; omega) hKX))
  · have hf := hKf f a blocks hblen hBlen
    constructor
    · intro node hrun
      simp only [Prog.run_bind] at hrun
      cases hres : (findBlockPolyP f a blocks).run O with
      | none => rw [hres] at hrun; simp at hrun
      | some cg =>
        rcases cg with ⟨c, g, a_g⟩
        rw [hres] at hrun
        simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        have hsz_ga : bitLen c + polySize g + approxListSize a_g ≤ Kf * (X + 2) ^ Kf := hf.1 c g a_g hres
        have hin_ga : inSize g a_g ≤ polySize g + approxListSize a_g := by
          unfold inSize approxListSize; omega
        have hmk := hKm g a_g blocks.length
        have hmk_le : Km * (inSize g a_g + blocks.length + 2) ^ Km ≤
            Km * (NF_mid X + X + 2) ^ Km :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [NF_mid]; omega) _)
        refine ⟨hblen, (by omega : polySize g + approxListSize a_g ≤ Kf * (X + 2) ^ Kf).trans
            (le_trans (by simp only [NB, NF_mid]; omega) hKX),
          fun b => (hmk.1 b).trans (hmk_le.trans (le_trans (by simp only [NB]; omega) hKX)),
          fun b => ?_⟩
        have hsm := slpMeasure_blockProdSLP_le c blocks[b]
        have hbl : blocks[b].length ≤ X := (hBlen _ (List.getElem_mem _)).trans hnf
        have hmul : blocks[b].length * (bitLen c + 7) ≤ X * (NF_mid X + 10) :=
          Nat.mul_le_mul hbl (by simp only [NF_mid]; omega)
        exact hsm.trans (le_trans (by simp only [NB]; omega) hKX)
    · have hf2 : (findBlockPolyP f a blocks).cost O ≤ Kf * (X + 2) ^ Kf := hf.2
      simp only [Prog.cost_bind]
      cases hres : (findBlockPolyP f a blocks).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact hf2.trans (le_trans (by simp only [NB, NF_mid]; omega) hKX)
      | some cg =>
        rcases cg with ⟨c, g, a_g⟩
        simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hsz_ga : bitLen c + polySize g + approxListSize a_g ≤ Kf * (X + 2) ^ Kf := hf.1 c g a_g hres
        have hin_ga : inSize g a_g ≤ polySize g + approxListSize a_g := by
          unfold inSize approxListSize; omega
        have hmk := hKm g a_g blocks.length
        have hmk_le : Km * (inSize g a_g + blocks.length + 2) ^ Km ≤
            Km * (NF_mid X + X + 2) ^ Km :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [NF_mid]; omega) _)
        refine (Nat.add_le_add hf2 (hmk.2.trans hmk_le)).trans ?_
        refine le_trans ?_ hKX; simp only [NB, NF_mid]; omega

/-- Uniform polynomial cost and output size for `buildTowerStepP`. -/
theorem buildTowerStepP_size_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (hn : 0 < f.natDegree)
      (base top : TowerNode f.natDegree) (B : ℕ),
      TowerNodeSizeBound base B → TowerNodeSizeBound top B →
      (∀ st, (buildTowerStepP f a hn base top).run O = some st →
        TowerStepSizeBound st (K * (inSize f a + B + 2) ^ K)) ∧
      (buildTowerStepP f a hn base top).cost O ≤ K * (inSize f a + B + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Ks, hKs⟩ := symPolyNF_cost hO hA
  let CM : ℕ → ℕ := fun X => X + X * (X + X + X * X)
  let G : ℕ → ℕ := fun X =>
    ((2 * X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
    (X * X * (X + 1) + 1) * (K₀ * 3 ^ K₀) +
    X * (Ks * (3 * X + CM X + 2) ^ Ks) +
    Ks * (3 * X + CM X + 2) ^ Ks +
    X * (X + 6) + 10
  have hCM : PolyB CM :=
    polyB_add polyB_id (polyB_mul polyB_id (polyB_add (polyB_add polyB_id polyB_id) (polyB_mul polyB_id polyB_id)))
  have hS : PolyB fun X => Ks * (3 * X + CM X + 2) ^ Ks :=
    polyB_mul (polyB_const Ks) (polyB_pow (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id) hCM) (polyB_const 2)) Ks)
  have hG : PolyB G := by
    refine polyB_add (polyB_add (polyB_add (polyB_add (polyB_add ?_ ?_) ?_) hS) ?_) (polyB_const 10)
    · exact polyB_mul (polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 1))
        (polyB_add polyB_id (polyB_const 1))) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    · exact polyB_mul (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) (polyB_add polyB_id (polyB_const 1)))
        (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
    · exact polyB_mul polyB_id hS
    · exact polyB_mul polyB_id (polyB_add polyB_id (polyB_const 6))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a hn base top B hBaseB hTopB => ?_⟩
  set X := inSize f a + B
  have hKX := hK X
  have hnf : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by unfold X inSize; omega)
  have hBdeg : base.deg ≤ X := hBaseB.1.trans hnf
  have hTdeg : top.deg ≤ X := hTopB.1.trans hnf
  have hc1 : (stepsLinP ((base.deg + top.deg + 1) * (f.natDegree + 1) + 1)).cost O ≤
      ((2 * X + 1) * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul (by omega : base.deg + top.deg + 1 ≤ 2 * X + 1) (by omega : f.natDegree + 1 ≤ X + 1)
      omega))
  unfold buildTowerStepP
  dsimp only
  cases hRef : buildRefinementCoords hn base top with
  | none =>
    refine ⟨fun _ h => by simp [Prog.run_bind, Prog.run_pure'] at h, ?_⟩
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    exact hc1.trans (le_trans (by simp only [G]; omega) hKX)
  | some ref =>
    rcases ref with ⟨m, hm, hmul, children, parent⟩
    have hm_le_top : m ≤ top.deg := by
      have hb1 : 1 ≤ base.deg := by
        by_contra h0; push Not at h0
        have : base.deg = 0 := by omega
        rw [this, zero_mul] at hmul
        -- Note `top.deg` could be 0 if `base.deg = 0`, though `buildRefinementCoords` rejects `base.deg = 0`
        unfold buildRefinementCoords at hRef
        simp [this] at hRef
      nlinarith
    have hm_le : m ≤ X := hm_le_top.trans (hTopB.1.trans hnf)
    have hc2 : (stepsLinP (base.deg * base.deg * (m + 1) + 1)).cost O ≤
        (X * X * (X + 1) + 1) * (K₀ * 3 ^ K₀) :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
        have h1 := Nat.mul_le_mul hBdeg hBdeg
        have h2 := Nat.mul_le_mul h1 (by omega : m + 1 ≤ X + 1)
        omega))
    let mkConj : Fin base.deg → List (SLP f.natDegree × List (SLP f.natDegree)) := fun c =>
      let others := (List.finRange base.deg).filter fun c' => decide (c' ≠ c)
      let mkPair : Fin base.deg → SLP f.natDegree × List (SLP f.natDegree) := fun c' =>
        (base.rootSLPs c', (List.finRange m).map fun x => top.rootSLPs (children c' x))
      mkPair c :: others.map mkPair
    have hconj_le : ∀ c : Fin base.deg, conjMeasure (mkConj c) ≤ CM X := by
      intro c
      have hlen_oth : ((List.finRange base.deg).filter fun c' => decide (c' ≠ c)).length ≤ base.deg :=
        (List.length_filter_le _ _).trans (by simp)
      have hlen_c : (mkConj c).length ≤ X := by
        have hnd : (c :: (List.finRange base.deg).filter fun c' => decide (c' ≠ c)).Nodup := by
          rw [List.nodup_cons]; exact ⟨by simp, (List.nodup_finRange _).filter _⟩
        have hsub : (c :: (List.finRange base.deg).filter fun c' => decide (c' ≠ c)).length ≤ base.deg := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact (Finset.card_le_univ _).trans (by simp)
        simp only [mkConj, List.length_cons, List.length_map] at hsub ⊢
        omega
      have hpair_le : ∀ p ∈ mkConj c,
          slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum ≤ X + X + X * X := by
        intro p hp
        have hex : ∃ c' : Fin base.deg, p = (base.rootSLPs c', (List.finRange m).map fun x => top.rootSLPs (children c' x)) := by
          simp only [mkConj, List.mem_cons, List.mem_map] at hp
          rcases hp with rfl | ⟨c', -, rfl⟩
          · exact ⟨c, rfl⟩
          · exact ⟨c', rfl⟩
        obtain ⟨c', rfl⟩ := hex
        have h1 : slpMeasure (base.rootSLPs c') ≤ X := (hBaseB.2.2.2 c').trans (by omega)
        have h2 : ((List.finRange m).map fun x => top.rootSLPs (children c' x)).length ≤ X := by
          simp only [List.length_map, List.length_finRange]; exact hm_le
        have h3 : (((List.finRange m).map fun x => top.rootSLPs (children c' x)).map slpMeasure).sum ≤ X * X := by
          refine (List.sum_le_length_nsmul _ X fun v hv => ?_).trans ?_
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
            obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
            exact (hTopB.2.2.2 _).trans (by omega)
          · simp only [List.length_map, List.length_finRange, smul_eq_mul]
            exact Nat.mul_le_mul hm_le le_rfl
        dsimp only
        omega
      unfold conjMeasure
      have hsum_le : ((mkConj c).map fun p => slpMeasure p.1 + p.2.length + (p.2.map slpMeasure).sum).sum ≤
          (mkConj c).length * (X + X + X * X) := by
        refine (List.sum_le_card_nsmul _ (X + X + X * X) fun v hv => ?_).trans ?_
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv; exact hpair_le p hp
        · simp only [List.length_map, smul_eq_mul]; exact le_rfl
      have hmul_le := Nat.mul_le_mul_right (X + X + X * X) hlen_c
      simp only [CM]; omega
    have hsym_cell : ∀ c : Fin base.deg,
        ((symPolyNFP f a (base.nfBase c) (mkConj c)).run O).size ≤ Ks * (3 * X + CM X + 2) ^ Ks ∧
        (symPolyNFP f a (base.nfBase c) (mkConj c)).cost O ≤ Ks * (3 * X + CM X + 2) ^ Ks := by
      intro c
      have hsc := hKs f a (base.nfBase c) (mkConj c)
      have harg : f.natDegree + inSize f a + (base.nfBase c).size + conjMeasure (mkConj c) + 2 ≤
          3 * X + CM X + 2 := by
        have hnf_sz : (base.nfBase c).size ≤ B := hBaseB.2.2.1 c
        have hcm := hconj_le c
        omega
      have hpow := Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left harg Ks)
      exact ⟨hsc.1.trans hpow, hsc.2.trans hpow⟩
    have hB_le_G : B ≤ G X := by
      have h1 : X ≤ X * (X + 6) := Nat.le_mul_of_pos_right X (by omega)
      simp only [G]; omega
    constructor
    · intro st hrun
      simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      refine ⟨hBaseB.1, hm_le_top.trans hTopB.1, hTopB.1,
        hBaseB.2.1.trans (hB_le_G.trans hKX),
        hTopB.2.1.trans (hB_le_G.trans hKX),
        fun c => (hBaseB.2.2.1 c).trans (hB_le_G.trans hKX),
        fun c => ?_, fun c => ?_,
        fun c => (hBaseB.2.2.2 c).trans (hB_le_G.trans hKX),
        fun k => (hTopB.2.2.2 k).trans (hB_le_G.trans hKX)⟩
      · have hmapM := Prog.run_mapM O (fun c' => symPolyNFP f a (base.nfBase c') (mkConj c'))
          (List.finRange base.deg)
        change (((List.finRange base.deg).mapM fun c' => symPolyNFP f a (base.nfBase c') (mkConj c')).run O |>.getD c.1 []).size ≤ _
        rw [hmapM, List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_finRange]
        exact (hsym_cell c).1.trans (le_trans (by simp only [G]; omega) hKX)
      · -- `approxListSize (relApprox c) ≤ X * (X + 6) + 1`
        change approxListSize ((List.finRange m).map fun x => top.approx.getD (children c x).1 (0, 0)) ≤ _
        have hcw : ∀ w ∈ top.approx, approxSize w ≤ X := fun w hw =>
          (approxSize_le_of_mem hw).trans (by have := hTopB.2.1; omega)
        have hsum : (((List.finRange m).map fun x => top.approx.getD (children c x).1 (0, 0)).map approxSize).sum ≤
            X * (X + 6) := by
          refine (List.sum_le_card_nsmul _ (X + 6) fun v hv => ?_).trans ?_
          · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
            obtain ⟨x, -, rfl⟩ := List.mem_map.1 hw
            exact approxSize_getD_le hcw (children c x).1
          · simp only [List.length_map, List.length_finRange, smul_eq_mul]
            exact Nat.mul_le_mul_right _ hm_le
        unfold approxListSize
        refine le_trans ?_ hKX; simp only [G]; omega
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hc3 : ((List.finRange base.deg).mapM fun c => symPolyNFP f a (base.nfBase c) (mkConj c)).cost O ≤
          X * (Ks * (3 * X + CM X + 2) ^ Ks) :=
        (Prog.cost_mapM_le O _ (List.finRange base.deg) fun c _ => (hsym_cell c).2).trans
          (by rw [List.length_finRange]; exact Nat.mul_le_mul_right _ hBdeg)
      refine le_trans ?_ hKX
      change (stepsLinP ((base.deg + top.deg + 1) * (f.natDegree + 1) + 1)).cost O +
        ((stepsLinP (base.deg * base.deg * (m + 1) + 1)).cost O +
          ((List.finRange base.deg).mapM fun c => symPolyNFP f a (base.nfBase c) (mkConj c)).cost O) ≤ G X
      simp only [G]; omega

/-- **Polynomial cost and uniform per-step size bound for `buildTowerP`**:
under `Level0Spec O` and `AnsSizeBound O`, `(buildTowerP f a).cost O ≤ K * (inSize f a + 2) ^ K`,
and every step `st ∈ tower.steps` satisfies `TowerStepSizeBound st (K * (inSize f a + 2) ^ K)`
(completely independent of layer index — zero height compounding). -/
theorem buildTowerP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)),
      (∀ tower, (buildTowerP f a).run O = some tower →
        ∀ st ∈ tower.steps, TowerStepSizeBound st (K * (inSize f a + 2) ^ K)) ∧
      (buildTowerP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Kc, hKc⟩ := chainBlocksStepP_cost hO hA
  obtain ⟨Kn, hKn⟩ := buildTowerNodeP_size_cost hO hA
  obtain ⟨Ks, hKs⟩ := buildTowerStepP_size_cost hO hA
  obtain ⟨KA, hKA⟩ := hA
  let L_B : ℕ → ℕ := fun X => KA * (X + 2) ^ KA
  let NB : ℕ → ℕ := fun X => Kn * (X + 2) ^ Kn
  let SB : ℕ → ℕ := fun X => Ks * (X + NB X + 2) ^ Ks
  let G : ℕ → ℕ := fun X =>
    K₀ * (X + 2) ^ K₀ +
    L_B X * (Kc * (X + L_B X + 2) ^ Kc) +
    L_B X * NB X +
    L_B X * SB X +
    SB X
  have hLB : PolyB L_B := polyB_mul (polyB_const KA) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KA)
  have hNB : PolyB NB := polyB_mul (polyB_const Kn) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kn)
  have hSB : PolyB SB := polyB_mul (polyB_const Ks) (polyB_pow (polyB_add (polyB_add polyB_id hNB) (polyB_const 2)) Ks)
  have hG : PolyB G :=
    polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀))
      (polyB_mul hLB (polyB_mul (polyB_const Kc) (polyB_pow (polyB_add (polyB_add polyB_id hLB) (polyB_const 2)) Kc))))
      (polyB_mul hLB hNB))
      (polyB_mul hLB hSB)) hSB
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hKX := hK X
  have hps : polySize f ≤ X := by unfold X inSize; omega
  unfold buildTowerP
  by_cases hn : 0 < f.natDegree
  · rw [dite_eq_left hn]
    set γ := ansChain O f
    have hγ_sz : ((γ.map listSize).sum + 1) ≤ L_B X := by
      have h1 := hKA (.subfieldChain f)
      change ((γ.map listSize).sum + 1) ≤ KA * (polySize f + 2) ^ KA at h1
      exact h1.trans (Nat.mul_le_mul_left KA (Nat.pow_le_pow_left (by omega) KA))
    have hγ_len : γ.length ≤ L_B X := by
      have aux : ∀ l : List (List ℚ), l.length ≤ (l.map listSize).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hx1 : 1 ≤ listSize x := by unfold listSize; omega
          omega
      exact (aux γ).trans (by omega)
    have hγ_elem : ∀ γ_i ∈ γ, listSize γ_i ≤ L_B X := fun γ_i hmem =>
      (List.le_sum_of_mem (List.mem_map_of_mem hmem)).trans (by omega)
    have hcost_ask : (ask (.subfieldChain f)).cost O ≤ K₀ * (X + 2) ^ K₀ := by
      change O.cost (.subfieldChain f) ≤ _
      exact (hK₀ (.subfieldChain f)).trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by simp [Query.size]; omega) K₀))
    by_cases hempty : γ.isEmpty = true
    · constructor
      · intro tower hrun
        simp only [Prog.run_bind, show (ask (.subfieldChain f)).run O = γ from rfl, hempty, ↓reduceIte,
          Prog.run_pure'] at hrun
        cases hrun
      · simp only [Prog.cost_bind, show (ask (.subfieldChain f)).run O = γ from rfl, hempty, ↓reduceIte,
          Prog.cost_pure', add_zero]
        exact hcost_ask.trans (le_trans (by simp only [G]; omega) hKX)
    · have hempty_f : γ.isEmpty = false := Bool.eq_false_iff.2 hempty
      set blockLists := (γ.mapM fun γ_i => chainBlocksStepP f a γ_i).run O
      have hbl_eq : blockLists = γ.map fun γ_i => (chainBlocksStepP f a γ_i).run O := Prog.run_mapM O _ γ
      have hbl_len : blockLists.length = γ.length := by rw [hbl_eq, List.length_map]
      have hbl_bds : ∀ bs ∈ blockLists, bs.length ≤ f.natDegree ∧ ∀ B ∈ bs, B.length ≤ f.natDegree := by
        intro bs hbs; rw [hbl_eq] at hbs
        obtain ⟨γ_i, -, rfl⟩ := List.mem_map.1 hbs
        exact chainBlocksStepP_lengths_le O f a γ_i
      set nodeOpts := (blockLists.mapM fun bs => buildTowerNodeP f a bs).run O
      have hno_eq : nodeOpts = blockLists.map fun bs => (buildTowerNodeP f a bs).run O := Prog.run_mapM O _ blockLists
      -- Helper for `buildStepsAlongP` cost and per-step size bound
      have hsteps_aux : ∀ (ns : List (TowerNode f.natDegree)),
          (∀ nd ∈ ns, TowerNodeSizeBound nd (NB X)) →
          (∀ sts, (buildStepsAlongP f a hn ns).run O = some sts →
            ∀ st ∈ sts, TowerStepSizeBound st (SB X)) ∧
          (buildStepsAlongP f a hn ns).cost O ≤ ns.length * SB X := by
        intro ns
        induction ns with
        | nil =>
          intro _
          refine ⟨fun _ h st hst => ?_, by simp [buildStepsAlongP]⟩
          simp [buildStepsAlongP] at h; subst h; cases hst
        | cons n₁ rest ih =>
          cases rest with
          | nil =>
            intro _
            refine ⟨fun _ h st hst => ?_, by simp [buildStepsAlongP]⟩
            simp [buildStepsAlongP] at h; subst h; cases hst
          | cons n₂ tl =>
            intro hall
            have h1 := hKs f a hn n₁ n₂ (NB X) (hall n₁ (by simp)) (hall n₂ (by simp))
            have hih := ih (fun nd hnd => hall nd (by simp [hnd]))
            constructor
            · intro sts hrun st hst
              simp only [buildStepsAlongP, Prog.run_bind] at hrun
              cases hos : (buildTowerStepP f a hn n₁ n₂).run O with
              | none => rw [hos] at hrun; simp at hrun
              | some st₀ =>
                rw [hos] at hrun
                simp only [Prog.run_bind, Prog.run_pure'] at hrun
                rcases Option.map_eq_some_iff.1 hrun with ⟨sts', hsts', rfl⟩
                rcases List.mem_cons.1 hst with rfl | hst'
                · exact h1.1 _ hos
                · exact hih.1 sts' hsts' st hst'
            · simp only [buildStepsAlongP, Prog.cost_bind]
              cases hos : (buildTowerStepP f a hn n₁ n₂).run O with
              | none =>
                simp only [Prog.cost_pure', add_zero]
                exact h1.2.trans (by
                  have h1le : 1 ≤ (n₁ :: n₂ :: tl).length := by simp
                  calc SB X = 1 * SB X := (one_mul _).symm
                    _ ≤ (n₁ :: n₂ :: tl).length * SB X := Nat.mul_le_mul_right _ h1le)
              | some st₀ =>
                simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
                refine (Nat.add_le_add h1.2 hih.2).trans ?_
                simp only [List.length_cons]
                calc SB X + (tl.length + 1) * SB X = (tl.length + 2) * SB X := by ring
                  _ ≤ (tl.length + 1 + 1) * SB X := le_rfl
      -- Extract `TowerNodeSizeBound` for every node in `some nodes`
      have hnodes_prop : ∀ nodes, nodeOpts.mapM id = some nodes →
          nodes.length = γ.length ∧ ∀ nd ∈ nodes, TowerNodeSizeBound nd (NB X) := by
        have aux : ∀ (l : List (List (List (Fin f.natDegree)))) (ns : List (TowerNode f.natDegree)),
            (∀ bs ∈ l, bs.length ≤ f.natDegree ∧ ∀ B ∈ bs, B.length ≤ f.natDegree) →
            ((l.map fun bs => (buildTowerNodeP f a bs).run O).mapM id) = some ns →
            ns.length = l.length ∧ ∀ nd ∈ ns, TowerNodeSizeBound nd (NB X) := by
          intro l
          induction l with
          | nil =>
            intro ns _ h; simp [Option.pure_def] at h; subst h; exact ⟨rfl, fun _ h => by cases h⟩
          | cons bs rest ih =>
            intro ns hb h
            simp only [List.map_cons, List.mapM_cons, id_eq, Option.bind_eq_bind] at h
            cases hnd : (buildTowerNodeP f a bs).run O with
            | none => rw [hnd] at h; cases h
            | some nd =>
              rw [hnd] at h; dsimp only [Option.bind] at h
              cases hrest : ((rest.map fun b => (buildTowerNodeP f a b).run O).mapM id) with
              | none => rw [hrest] at h; cases h
              | some ns' =>
                rw [hrest] at h; simp only [Option.bind, Option.pure_def, Option.some.injEq] at h
                subst h
                obtain ⟨hl', hall'⟩ := ih ns' (fun b hb' => hb b (by simp [hb'])) hrest
                have hb0 := hb bs (by simp)
                have hnd_bd := (hKn f a bs hb0.1 hb0.2).1 nd hnd
                refine ⟨by simp [hl'], fun x hx => ?_⟩
                rcases List.mem_cons.1 hx with rfl | hx'
                · exact hnd_bd
                · exact hall' x hx'
        intro nodes hmap
        rw [hno_eq] at hmap
        obtain ⟨hl, hall⟩ := aux blockLists nodes hbl_bds hmap
        exact ⟨hl.trans hbl_len, hall⟩
      constructor
      · intro tower hrun st hst
        simp only [Prog.run_bind, show (ask (.subfieldChain f)).run O = γ from rfl, hempty_f,
          Bool.false_eq_true, ↓reduceIte] at hrun
        change (match nodeOpts.mapM id with
          | none => pure none
          | some nodes => do
            let stepsOpt ← buildStepsAlongP f a hn nodes
            pure (stepsOpt.map fun steps => (⟨nodes, steps⟩ : TowerData f.natDegree))).run O = some tower at hrun
        cases hm : nodeOpts.mapM id with
        | none => rw [hm] at hrun; simp at hrun
        | some nodes =>
          rw [hm] at hrun
          simp only [Prog.run_bind, Prog.run_pure'] at hrun
          rcases Option.map_eq_some_iff.1 hrun with ⟨sts, hsts, rfl⟩
          obtain ⟨-, hnd_all⟩ := hnodes_prop nodes hm
          have hst_bd := (hsteps_aux nodes hnd_all).1 sts hsts st hst
          have hSB_le : SB X ≤ K * (X + 2) ^ K := le_trans (by simp only [G]; omega) hKX
          exact ⟨hst_bd.1, hst_bd.2.1, hst_bd.2.2.1,
            hst_bd.2.2.2.1.trans hSB_le, hst_bd.2.2.2.2.1.trans hSB_le,
            fun c => (hst_bd.2.2.2.2.2.1 c).trans hSB_le,
            fun c => (hst_bd.2.2.2.2.2.2.1 c).trans hSB_le,
            fun c => (hst_bd.2.2.2.2.2.2.2.1 c).trans hSB_le,
            fun c => (hst_bd.2.2.2.2.2.2.2.2.1 c).trans hSB_le,
            fun k => (hst_bd.2.2.2.2.2.2.2.2.2 k).trans hSB_le⟩
      · simp only [Prog.cost_bind, show (ask (.subfieldChain f)).run O = γ from rfl, hempty_f,
          Bool.false_eq_true, ↓reduceIte]
        have hc_blocks : (γ.mapM fun γ_i => chainBlocksStepP f a γ_i).cost O ≤
            L_B X * (Kc * (X + L_B X + 2) ^ Kc) :=
          (Prog.cost_mapM_le O _ γ fun γ_i hγi =>
            (hKc f a γ_i).trans (Nat.mul_le_mul_left Kc (Nat.pow_le_pow_left
              (by have := hγ_elem γ_i hγi; omega) Kc))).trans
            (Nat.mul_le_mul_right _ hγ_len)
        have hc_nodes : (blockLists.mapM fun bs => buildTowerNodeP f a bs).cost O ≤ L_B X * NB X :=
          (Prog.cost_mapM_le O _ blockLists fun bs hbs => by
            have hb := hbl_bds bs hbs; exact (hKn f a bs hb.1 hb.2).2).trans
            (by rw [hbl_len]; exact Nat.mul_le_mul_right _ hγ_len)
        refine le_trans ?_ hKX
        change (ask (.subfieldChain f)).cost O +
          ((γ.mapM fun γ_i => chainBlocksStepP f a γ_i).cost O +
            ((blockLists.mapM fun bs => buildTowerNodeP f a bs).cost O +
              (match nodeOpts.mapM id with
                | none => pure none
                | some nodes => do
                  let stepsOpt ← buildStepsAlongP f a hn nodes
                  pure (stepsOpt.map fun steps => (⟨nodes, steps⟩ : TowerData f.natDegree))).cost O)) ≤ G X
        cases hm : nodeOpts.mapM id with
        | none =>
          simp only [Prog.cost_pure', add_zero, G]
          omega
        | some nodes =>
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          obtain ⟨hl, hnd_all⟩ := hnodes_prop nodes hm
          have hst_c : (buildStepsAlongP f a hn nodes).cost O ≤ L_B X * SB X :=
            (hsteps_aux nodes hnd_all).2.trans (by rw [hl]; exact Nat.mul_le_mul_right _ hγ_len)
          simp only [G]; omega
  · rw [dite_eq_right hn]
    exact ⟨fun _ h => by simp at h, by simp⟩

end TowerCost

end GaloisGroups.E2E.Primitive

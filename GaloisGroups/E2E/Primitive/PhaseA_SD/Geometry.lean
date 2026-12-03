import Mathlib
import GaloisGroups.E2E.Primitive.PhaseA_SD.DiagonalCore

/-!
# Geometry, Orbit Separation, and Invariant Stabilizers for Simple Diagonal (`SD`)

Provides Sections 3 and 4 of the `PhaseA_SD` foundation, kept in a dedicated module so all
subfiles under `PhaseA_SD/` remain cohesive and modular:

1. `SDGeometry`: right-coset coordinate lines `sdLine` and weight-1 adjacency `sdAdj` on
   `DiagSpace T k`, equivariance under `sdTop T k`, common-neighbor line characterization
   (`sdLine_eq_commonNeighbors`, `5 ≤ k`), weight-1 stabilizer orbit-size separation
   (`sd_weight_one_orbit_iff`, `sd_symm_orbital_deg_lt_iff`, Lemma A.2(1)), coordinate-line
   stabilizer orbit-size separation (`sd_line_orbit_iff`, Lemma A.2(2)), and line-system
   rigidity (`sd_aut_lines_eq_sdTop`, Lemma A.3(3)).
2. `SDInvariants`: `sdNormalCore T k` generation from 2-generated `T` and `threeCyclesL k`
   (`sd_normalCore_eq_closure`), generating-pair orbit family `sdOGenSet` stabilizing
   `T^k : S_k` (`sd_stab_sdOGenSet_eq`), and line foliations `sdFoliationSet`
   (`sd_perm_sdFoliationSet`, `sd_foliation_disjoint`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open scoped Pointwise

noncomputable section

/-! ## 3. Weight-1 Graph `sdAdj`, Coordinate Lines `sdLine`, Lemma A.2, and Lemma A.3(3) -/

section SDGeometry

private def sdLineMk {T : Type*} [Group T] {k : ℕ} (x : Fin k → T) (i : Fin k) :
    Set (DiagSpace T k) :=
  {q | ∃ a : T, q = ⟦fun u => x u * coordElem i a u⟧}

private theorem sdLineMk_eq_of_mk_eq {T : Type*} [Group T] {k : ℕ} {x y : Fin k → T}
    (hxy : (⟦x⟧ : DiagSpace T k) = ⟦y⟧) (i : Fin k) :
    sdLineMk x i = sdLineMk y i := by
  rw [diagSpace_mk_eq_mk_iff] at hxy
  obtain ⟨d, hd⟩ := hxy
  ext q
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨d⁻¹ * a * d, ?_⟩
    rw [diagSpace_mk_eq_mk_iff]
    refine ⟨d, fun u => ?_⟩
    by_cases hu : u = i
    · subst hu; simp [hd, coordElem_apply_self, mul_assoc]
    · simp [hd, coordElem_apply_ne hu, mul_assoc]
  · rintro ⟨a, rfl⟩
    refine ⟨d * a * d⁻¹, ?_⟩
    rw [diagSpace_mk_eq_mk_iff]
    refine ⟨d⁻¹, fun u => ?_⟩
    by_cases hu : u = i
    · subst hu; simp [hd, coordElem_apply_self, mul_assoc]
    · simp [hd, coordElem_apply_ne hu, mul_assoc]

/-- The coordinate line `L_i(q)` through `q : DiagSpace T k` along coordinate `i : Fin k`. -/
def sdLine {T : Type*} [Group T] {k : ℕ} (q : DiagSpace T k) (i : Fin k) :
    Set (DiagSpace T k) :=
  Quotient.lift (fun x => sdLineMk x i) (fun _ _ h => sdLineMk_eq_of_mk_eq (Quotient.sound h) i) q

theorem sdLine_mk {T : Type*} [Group T] {k : ℕ} (x : Fin k → T) (i : Fin k) :
    sdLine (⟦x⟧ : DiagSpace T k) i =
      {q | ∃ a : T, q = ⟦fun u => x u * coordElem i a u⟧} := rfl

theorem mem_sdLine_self {T : Type*} [Group T] {k : ℕ} (q : DiagSpace T k) (i : Fin k) :
    q ∈ sdLine q i := by
  induction q using Quotient.inductionOn with
  | h x =>
    rw [sdLine_mk]
    exact ⟨1, by simp⟩

theorem sdLine_eq_of_mem {T : Type*} [Group T] {k : ℕ} {q₁ q₂ : DiagSpace T k} {i : Fin k}
    (h : q₂ ∈ sdLine q₁ i) : sdLine q₂ i = sdLine q₁ i := by
  induction q₁ using Quotient.inductionOn with
  | h x =>
    rw [sdLine_mk] at h
    obtain ⟨a, rfl⟩ := h
    ext q
    simp only [sdLine_mk, Set.mem_setOf_eq]
    constructor
    · rintro ⟨b, rfl⟩
      refine ⟨a * b, ?_⟩
      congr 1; funext u
      rw [← coordElem_mul]
      simp [mul_assoc]
    · rintro ⟨c, rfl⟩
      refine ⟨a⁻¹ * c, ?_⟩
      congr 1; funext u
      by_cases hu : u = i
      · subst hu; simp [coordElem_apply_self, mul_assoc]
      · simp [coordElem_apply_ne hu]

theorem sdLine_mem_symm {T : Type*} [Group T] {k : ℕ} {q₁ q₂ : DiagSpace T k} {i : Fin k}
    (h : q₂ ∈ sdLine q₁ i) : q₁ ∈ sdLine q₂ i := by
  rw [sdLine_eq_of_mem h]
  exact mem_sdLine_self q₁ i

/-- Weight-1 adjacency on `DiagSpace T k`: distinct elements lying on a common coordinate line. -/
def sdAdj {T : Type*} [Group T] {k : ℕ} (q₁ q₂ : DiagSpace T k) : Prop :=
  q₁ ≠ q₂ ∧ ∃ i : Fin k, q₂ ∈ sdLine q₁ i

theorem sdAdj_irrefl {T : Type*} [Group T] {k : ℕ} (q : DiagSpace T k) : ¬ sdAdj q q :=
  fun h => h.1 rfl

theorem sdAdj_symm {T : Type*} [Group T] {k : ℕ} {q₁ q₂ : DiagSpace T k}
    (h : sdAdj q₁ q₂) : sdAdj q₂ q₁ :=
  ⟨h.1.symm, let ⟨i, hi⟩ := h.2; ⟨i, sdLine_mem_symm hi⟩⟩

theorem sdLine_inj_coord {T : Type*} [Group T] {k : ℕ} (hk : 2 ≤ k) (x : Fin k → T) (i : Fin k) :
    Function.Injective (fun a : T => (⟦fun u => x u * coordElem i a u⟧ : DiagSpace T k)) := by
  intro a b hab
  rw [diagSpace_mk_eq_mk_iff] at hab
  obtain ⟨d, hd⟩ := hab
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin k, u₀ ≠ i := by
    by_cases hi : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
  have hu := hd u₀
  simp only [coordElem_apply_ne hu₀, mul_one] at hu
  have hd1 : d = 1 := mul_left_cancel (a := x u₀) (by simpa using hu.symm)
  have hi := hd i
  simp only [coordElem_apply_self, hd1, mul_one] at hi
  exact (mul_left_cancel (a := x i) hi).symm

theorem sdLine_card {T : Type*} [Group T] [Finite T] {k : ℕ} (hk : 2 ≤ k)
    (q : DiagSpace T k) (i : Fin k) : Nat.card (sdLine q i) = Nat.card T := by
  induction q using Quotient.inductionOn with
  | h x =>
    let f : T → sdLine (⟦x⟧ : DiagSpace T k) i := fun a =>
      ⟨⟦fun u => x u * coordElem i a u⟧, by rw [sdLine_mk]; exact ⟨a, rfl⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun a b h => sdLine_inj_coord hk x i (congrArg Subtype.val h), ?_⟩
      rintro ⟨q', hq'⟩
      rw [sdLine_mk] at hq'
      obtain ⟨a, rfl⟩ := hq'
      exact ⟨a, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

theorem sdLine_inter {T : Type*} [Group T] {k : ℕ} (hk : 3 ≤ k) (q : DiagSpace T k)
    {i j : Fin k} (hij : i ≠ j) : sdLine q i ∩ sdLine q j = {q} := by
  induction q using Quotient.inductionOn with
  | h x =>
    ext q'
    simp only [Set.mem_inter_iff, sdLine_mk, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
      rw [diagSpace_mk_eq_mk_iff] at hb
      obtain ⟨d, hd⟩ := hb
      obtain ⟨u₀, hu₀i, hu₀j⟩ : ∃ u₀ : Fin k, u₀ ≠ i ∧ u₀ ≠ j := by
        let S : Finset (Fin k) := {i, j}
        have hcard : S.card ≤ 2 := Finset.card_le_two
        have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨u₀, fun h => hu₀ (by simp [S, h]), fun h => hu₀ (by simp [S, h])⟩
      have hu := hd u₀
      simp only [coordElem_apply_ne hu₀i, coordElem_apply_ne hu₀j, mul_one] at hu
      have hd1 : d = 1 := mul_left_cancel (a := x u₀) (by simpa using hu.symm)
      have hi := hd i
      simp only [coordElem_apply_self, coordElem_apply_ne hij, mul_one, hd1] at hi
      have ha1 : a = 1 := mul_left_cancel (a := x i) (by simpa using hi.symm)
      subst ha1
      congr 1; funext u; simp
    · rintro rfl
      exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩

theorem sdLine_inj_coord_one {T : Type*} [Group T] {k : ℕ} (hk : 2 ≤ k) (i : Fin k) {a b : T}
    (h : (⟦coordElem i a⟧ : DiagSpace T k) = ⟦coordElem i b⟧) : a = b := by
  refine sdLine_inj_coord hk (1 : Fin k → T) i ?_
  simpa using h

theorem sdLine_eq_of_mem_ne {T : Type*} [Group T] {k : ℕ} (hk : 3 ≤ k)
    {q₁ q₂ : DiagSpace T k} (hne : q₁ ≠ q₂) {i j : Fin k}
    (hi : q₂ ∈ sdLine q₁ i) (hj : q₂ ∈ sdLine q₁ j) : i = j := by
  by_contra hij
  have hmem : q₂ ∈ sdLine q₁ i ∩ sdLine q₁ j := ⟨hi, hj⟩
  rw [sdLine_inter hk q₁ hij, Set.mem_singleton_iff] at hmem
  exact hne hmem.symm

theorem sdAdj_mk_one_iff {T : Type*} [Group T] {k : ℕ} (hk : 2 ≤ k) (q : DiagSpace T k) :
    sdAdj (⟦1⟧ : DiagSpace T k) q ↔ ∃ (i : Fin k) (a : T), a ≠ 1 ∧ q = ⟦coordElem i a⟧ := by
  constructor
  · rintro ⟨hne, i, hi⟩
    rw [sdLine_mk] at hi
    obtain ⟨a, rfl⟩ := hi
    refine ⟨i, a, ?_, ?_⟩
    · rintro rfl; apply hne
      congr 1; funext u; simp
    · congr 1; funext u; simp
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨?_, i, ?_⟩
    · intro h
      have h1 : (⟦coordElem i 1⟧ : DiagSpace T k) = ⟦coordElem i a⟧ :=
        (congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (coordElem_one i)).trans h
      exact ha (sdLine_inj_coord_one hk i h1).symm
    · rw [sdLine_mk]; exact ⟨a, by congr 1; funext u; simp⟩

theorem sdPerm_maps_sdLine {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) (q : DiagSpace T k) (i : Fin k) :
    (sdPerm t α τ) '' sdLine q i = sdLine (sdPerm t α τ q) (τ i) := by
  induction q using Quotient.inductionOn with
  | h x =>
    ext q'
    simp only [Set.mem_image, sdLine_mk, sdPerm_mk]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨α a, ?_⟩
      rw [sdPerm_mk]
      congr 1
      funext u
      by_cases hu : u = τ i
      · rw [hu]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, coordElem_apply_self, map_mul, mul_assoc]
      · have hτu : τ⁻¹ u ≠ i := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
        simp only [coordElem_apply_ne hτu, coordElem_apply_ne hu, mul_one, map_one]
    · rintro ⟨b, rfl⟩
      refine ⟨⟦fun u => x u * coordElem i (α.symm b) u⟧, ⟨α.symm b, rfl⟩, ?_⟩
      rw [sdPerm_mk]
      congr 1
      funext u
      by_cases hu : u = τ i
      · rw [hu]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, coordElem_apply_self, map_mul,
          MulEquiv.apply_symm_apply, mul_assoc]
      · have hτu : τ⁻¹ u ≠ i := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
        simp only [coordElem_apply_ne hτu, coordElem_apply_ne hu, mul_one, map_one]

theorem sdPerm_preserves_sdAdj {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) (q₁ q₂ : DiagSpace T k) :
    sdAdj (sdPerm t α τ q₁) (sdPerm t α τ q₂) ↔ sdAdj q₁ q₂ := by
  constructor
  · rintro ⟨hne, j, hj⟩
    refine ⟨fun h => hne (congrArg _ h), τ⁻¹ j, ?_⟩
    have him : (sdPerm t α τ) '' sdLine q₁ (τ⁻¹ j) = sdLine (sdPerm t α τ q₁) j := by
      simpa using sdPerm_maps_sdLine t α τ q₁ (τ⁻¹ j)
    rw [← him] at hj
    obtain ⟨w, hw, hweq⟩ := hj
    rwa [← (sdPerm t α τ).injective hweq]
  · rintro ⟨hne, i, hi⟩
    refine ⟨fun h => hne ((sdPerm t α τ).injective h), τ i, ?_⟩
    rw [← sdPerm_maps_sdLine]
    exact ⟨q₂, hi, rfl⟩

theorem sdLine_eq_commonNeighbors {T : Type*} [Group T] {k : ℕ} (hk : 5 ≤ k)
    {q₁ q₂ : DiagSpace T k} (hne : q₁ ≠ q₂) {i : Fin k} (hi : q₂ ∈ sdLine q₁ i) :
    sdLine q₁ i = {q₁, q₂} ∪ {q₃ | sdAdj q₁ q₃ ∧ sdAdj q₂ q₃} := by
  ext q₃
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · intro hq₃
    by_cases h1 : q₃ = q₁
    · exact Or.inl (Or.inl h1)
    by_cases h2 : q₃ = q₂
    · exact Or.inl (Or.inr h2)
    refine Or.inr ⟨⟨Ne.symm h1, i, hq₃⟩, ⟨Ne.symm h2, i, ?_⟩⟩
    rw [sdLine_eq_of_mem hi]
    exact hq₃
  · rintro ((h1 | h2) | ⟨⟨h13, r, hr⟩, ⟨h23, s, hs⟩⟩)
    · rw [h1]; exact mem_sdLine_self q₁ i
    · rw [h2]; exact hi
    · induction q₁ using Quotient.inductionOn with
      | h x =>
        let hx_perm := sdPerm (fun u => (x u)⁻¹) (MulEquiv.refl T) 1
        have hx1 : hx_perm (⟦x⟧ : DiagSpace T k) = ⟦1⟧ := by
          simp only [hx_perm, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply]
          congr 1; funext u; simp
        have hq₂' : (hx_perm q₂) ∈ sdLine (⟦1⟧ : DiagSpace T k) i := by
          have := sdPerm_maps_sdLine (fun u => (x u)⁻¹) (MulEquiv.refl T) 1 (⟦x⟧) i
          rw [hx1, Equiv.Perm.one_apply] at this
          rw [← this]
          exact ⟨q₂, hi, rfl⟩
        have hq₃' : (hx_perm q₃) ∈ sdLine (⟦1⟧ : DiagSpace T k) r := by
          have := sdPerm_maps_sdLine (fun u => (x u)⁻¹) (MulEquiv.refl T) 1 (⟦x⟧) r
          rw [hx1, Equiv.Perm.one_apply] at this
          rw [← this]
          exact ⟨q₃, hr, rfl⟩
        have h23' : (hx_perm q₃) ∈ sdLine (hx_perm q₂) s := by
          have := sdPerm_maps_sdLine (fun u => (x u)⁻¹) (MulEquiv.refl T) 1 q₂ s
          change hx_perm '' sdLine q₂ s = sdLine (hx_perm q₂) s at this
          rw [← this]
          exact ⟨q₃, hs, rfl⟩
        rw [sdLine_mk] at hq₂' hq₃'
        obtain ⟨a, haq⟩ := hq₂'
        obtain ⟨c, hcq⟩ := hq₃'
        have ha1 : a ≠ 1 := by
          rintro rfl
          apply hne
          apply hx_perm.injective
          rw [haq, hx1]
          congr 1; funext u; simp
        have hc1 : c ≠ 1 := by
          rintro rfl
          apply h13
          apply hx_perm.injective
          rw [hcq, hx1]
          congr 1; funext u; simp
        rw [haq, sdLine_mk] at h23'
        obtain ⟨d', hd'⟩ := h23'
        rw [hcq, diagSpace_mk_eq_mk_iff] at hd'
        obtain ⟨t₀, ht₀⟩ := hd'
        by_cases hri : r = i
        · subst hri; exact hr
        · exfalso
          have heq : ∀ u : Fin k, coordElem i a u * coordElem s d' u =
              (coordElem r c u * coordElem i 1 u) * t₀ := fun u => by
            simpa [one_mul, coordElem_one] using ht₀ u
          obtain ⟨-, hrect⟩ := sd_grid_rectangle_unique_right hk (Ne.symm hri) ha1 hc1 heq
          rcases hrect with ⟨_, _, _, h1a⟩ | ⟨_, hir, _, _⟩
          · exact ha1 h1a.symm
          · exact hri hir.symm

private lemma choose_mono_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
theorem sd_weight_one_orbit_iff {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (h2tk : 2 * Nat.card T < k)
    {G' : Subgroup (Perm (DiagSpace T k))}
    (hCore : sdNormalCore T k ≤ G') (hTop : G' ≤ sdTop T k)
    {q₁ q₂ : DiagSpace T k} (hne : q₁ ≠ q₂) :
    Nat.card (MulAction.orbit (MulAction.stabilizer G' q₁) q₂) ≤ k * (Nat.card T - 1) ↔
      sdAdj q₁ q₂ := by
  classical
  have _ : Fintype T := Fintype.ofFinite T
  set t := Nat.card T
  have hnt : Nontrivial T := by rw [← Finite.one_lt_card_iff_nontrivial]; omega
  -- Transport `q₁` to `⟦1⟧` via `sdSocle T k ≤ G'`
  induction q₁ using Quotient.inductionOn with
  | h x₁ =>
    let s₀ : Perm (DiagSpace T k) := sdPerm (fun i => (x₁ i)⁻¹) (MulEquiv.refl T) 1
    have hs₀_mem : s₀ ∈ G' := hCore ⟨fun i => (x₁ i)⁻¹, 1, (alternatingGroup (Fin k)).one_mem, rfl⟩
    have hs₀_q₁ : s₀ (⟦x₁⟧ : DiagSpace T k) = ⟦1⟧ := by
      simp only [s₀, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
      congr 1; funext i; simp
    let q₂' := s₀ q₂
    have hne' : (⟦1⟧ : DiagSpace T k) ≠ q₂' := fun h => hne (s₀.injective (hs₀_q₁.trans h))
    have hadj_iff : sdAdj (⟦x₁⟧ : DiagSpace T k) q₂ ↔ sdAdj (⟦1⟧ : DiagSpace T k) q₂' := by
      rw [← hs₀_q₁]
      exact (sdPerm_preserves_sdAdj _ (MulEquiv.refl T) 1 (⟦x₁⟧) q₂).symm
    have horb_eq : Nat.card (MulAction.orbit (MulAction.stabilizer G' (⟦x₁⟧ : DiagSpace T k)) q₂) =
        Nat.card (MulAction.orbit (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) q₂') := by
      have horb_iff : ∀ y, y ∈ MulAction.orbit (MulAction.stabilizer G' (⟦x₁⟧ : DiagSpace T k)) q₂ ↔
          s₀ y ∈ MulAction.orbit (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) q₂' := by
        intro y
        constructor
        · rintro ⟨g, rfl⟩
          refine ⟨⟨⟨s₀ * g.1.1 * s₀⁻¹, G'.mul_mem (G'.mul_mem hs₀_mem g.1.2) (G'.inv_mem hs₀_mem)⟩, ?_⟩, ?_⟩
          · change s₀ (g.1.1 (s₀⁻¹ (⟦1⟧ : DiagSpace T k))) = ⟦1⟧
            have hinv : s₀⁻¹ (⟦1⟧ : DiagSpace T k) = ⟦x₁⟧ := by
              rw [Perm.inv_eq_iff_eq]; exact hs₀_q₁.symm
            rw [hinv, show g.1.1 (⟦x₁⟧ : DiagSpace T k) = ⟦x₁⟧ from g.property, hs₀_q₁]
          · change (s₀ * g.1.1 * s₀⁻¹) q₂' = s₀ (g.1.1 q₂)
            simp [q₂']
        · rintro ⟨h, hh⟩
          refine ⟨⟨⟨s₀⁻¹ * h.1.1 * s₀, G'.mul_mem (G'.mul_mem (G'.inv_mem hs₀_mem) h.1.2) hs₀_mem⟩, ?_⟩, ?_⟩
          · change s₀⁻¹ (h.1.1 (s₀ (⟦x₁⟧ : DiagSpace T k))) = ⟦x₁⟧
            rw [hs₀_q₁, show h.1.1 (⟦1⟧ : DiagSpace T k) = ⟦1⟧ from h.property, Perm.inv_eq_iff_eq]
            exact hs₀_q₁.symm
          · change s₀⁻¹ (h.1.1 (s₀ q₂)) = y
            have hh' : h.1.1 q₂' = s₀ y := hh
            change s₀⁻¹ (h.1.1 q₂') = y
            rw [hh']
            exact s₀.left_inv y
      let e : MulAction.orbit (MulAction.stabilizer G' (⟦x₁⟧ : DiagSpace T k)) q₂ ≃
          MulAction.orbit (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) q₂' :=
        { toFun := fun y => ⟨s₀ y.1, (horb_iff y.1).1 y.2⟩
          invFun := fun z => ⟨s₀⁻¹ z.1, (horb_iff (s₀⁻¹ z.1)).2 (by simpa using z.2)⟩
          left_inv := fun y => Subtype.ext (s₀.left_inv y.1)
          right_inv := fun z => Subtype.ext (s₀.right_inv z.1) }
      exact Nat.card_congr e
    rw [hadj_iff, horb_eq]
    constructor
    · intro hle
      by_contra hnot_adj
      -- Normalize `q₂' = ⟦x⟧` and count distinct `A_k`-images using maximal fiber `F` of `x`.
      rcases Quotient.exists_rep q₂' with ⟨x, hx⟩
      rw [← hx] at hle hne' hnot_adj
      let fib (c : T) : Finset (Fin k) := Finset.univ.filter fun i => x i = c
      have hfib_lt : ∀ c : T, (fib c).card ≤ k - 2 := by
        intro c
        by_contra hge
        have hcard_ge : k - 1 ≤ (fib c).card := by omega
        rcases eq_or_lt_of_le (Finset.card_le_univ (fib c)) with hfull | hlt
        · rw [Fintype.card_fin] at hfull
          have hconst : ∀ i, x i = c := fun i => by
            have : i ∈ fib c := by
              rw [Finset.eq_univ_of_card (fib c) (by simpa [Fintype.card_fin] using hfull)]
              exact Finset.mem_univ i
            exact (Finset.mem_filter.1 this).2
          apply hne'
          rw [eq_comm, diagSpace_mk_eq_mk_iff]
          exact ⟨c⁻¹, fun i => by simp [hconst i]⟩
        · have hcomp : (Finset.univ \ fib c).card = 1 := by
            rw [Fintype.card_fin] at hlt
            rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
              Fintype.card_fin]
            omega
          obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hcomp
          have hi₀_ne : x i₀ ≠ c := by
            have hm : i₀ ∈ Finset.univ \ fib c := by rw [hi₀]; exact Finset.mem_singleton_self i₀
            exact fun h => (Finset.mem_sdiff.1 hm).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          apply hnot_adj
          rw [sdAdj_mk_one_iff (by omega)]
          refine ⟨i₀, x i₀ * c⁻¹, fun h1 => hi₀_ne (eq_of_mul_inv_eq_one h1), ?_⟩
          change (⟦x⟧ : DiagSpace T k) = ⟦coordElem i₀ (x i₀ * c⁻¹)⟧
          rw [diagSpace_mk_eq_mk_iff]
          refine ⟨c⁻¹, fun u => ?_⟩
          by_cases hu : u = i₀
          · subst hu; rw [coordElem_apply_self]
          · have hmem : u ∈ fib c := by
              by_contra hnm
              have hdiff : u ∈ Finset.univ \ fib c := by simp [hnm]
              rw [hi₀, Finset.mem_singleton] at hdiff
              exact hu hdiff
            simp [coordElem_apply_ne hu, (Finset.mem_filter.1 hmem).2]
      have hex_max : ∃ c₀ : T, 3 ≤ (fib c₀).card := by
        by_contra hall
        push Not at hall
        have hsum : ∑ c : T, (fib c).card = k := by
          have hpart := Finset.card_biUnion (s := (Finset.univ : Finset T))
            (t := fib) (fun a _ b _ hab => Finset.disjoint_left.2 fun i ha hb =>
              hab (((Finset.mem_filter.1 ha).2).symm.trans (Finset.mem_filter.1 hb).2))
          have huniv : Finset.univ.biUnion fib = (Finset.univ : Finset (Fin k)) := by
            ext i; simp [fib]
          rw [huniv, Finset.card_univ, Fintype.card_fin] at hpart
          exact hpart.symm
        have hle_sum : ∑ c : T, (fib c).card ≤ 2 * t := by
          calc ∑ c : T, (fib c).card ≤ ∑ _c : T, 2 := Finset.sum_le_sum fun c _ => by
                have := hall c; omega
            _ = 2 * t := by simp [t, Nat.card_eq_fintype_card, mul_comm]
        omega
      obtain ⟨c₀, hc₀⟩ := hex_max
      set m₀ := (fib c₀).card
      have hm₀_le : m₀ ≤ k - 2 := hfib_lt c₀
      -- `A_k` acts transitively on `m₀`-subsets of `Fin k` (since `2 ≤ m₀ ≤ k - 2` and `5 ≤ k`).
      let S₀ : Finset (Finset (Fin k)) :=
        Finset.univ.filter fun S => S.card = m₀ ∧ ∃ c : T, S = fib c
      have hS₀_pos : 1 ≤ S₀.card := Finset.card_pos.2
        ⟨fib c₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, c₀, rfl⟩⟩
      have hS₀_mul : S₀.card * m₀ ≤ k := by
        have hdisj : (S₀ : Set (Finset (Fin k))).PairwiseDisjoint id := by
          intro A hA B hB hAB
          simp only [Finset.mem_coe, S₀, Finset.mem_filter] at hA hB
          obtain ⟨cA, rfl⟩ := hA.2.2
          obtain ⟨cB, rfl⟩ := hB.2.2
          rw [Function.onFun, id_eq, Finset.disjoint_left]
          intro i hiA hiB
          apply hAB
          have hcc : cA = cB := ((Finset.mem_filter.1 hiA).2).symm.trans (Finset.mem_filter.1 hiB).2
          rw [hcc]
        have hsum := Finset.card_biUnion (s := S₀) (t := id) hdisj
        simp only [id_eq] at hsum
        have hsum_eq : (∑ S ∈ S₀, S.card) = S₀.card * m₀ := by
          rw [Finset.sum_congr rfl fun S hS => (Finset.mem_filter.1 hS).2.1,
            Finset.sum_const, smul_eq_mul]
        rw [hsum_eq] at hsum
        calc S₀.card * m₀ = (S₀.biUnion id).card := hsum.symm
          _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
          _ = k := Fintype.card_fin k
      -- Map each `m₀`-subset `S ⊆ Fin k` to some `σ ∈ A_k` with `σ '' (fib c₀) = S`.
      have htrans_sub : ∀ S : Finset (Fin k), S.card = m₀ →
          ∃ σ : alternatingGroup (Fin k), (fib c₀).map σ.1.toEmbedding = S := by
        intro S hSc
        let F := fib c₀
        have hF : F.card = m₀ := rfl
        have hFcomp : (Finset.univ \ F).card = k - m₀ := by
          rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin]
        have hScomp : (Finset.univ \ S).card = k - m₀ := by
          rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin, hSc]
        let e₁ := Finset.equivOfCardEq (hF.trans hSc.symm)
        let e₂ := Finset.equivOfCardEq (hFcomp.trans hScomp.symm)
        let τ : Perm (Fin k) :=
          { toFun := fun i => if hi : i ∈ F then (e₁ ⟨i, hi⟩).1 else (e₂ ⟨i, by simp [hi]⟩).1
            invFun := fun j => if hj : j ∈ S then (e₁.symm ⟨j, hj⟩).1 else (e₂.symm ⟨j, by simp [hj]⟩).1
            left_inv := fun i => by
              by_cases hi : i ∈ F
              · simp [hi, (e₁ ⟨i, hi⟩).2]
              · have hns : (e₂ ⟨i, by simp [hi]⟩).1 ∉ S := by
                  have hm := (e₂ ⟨i, by simp [hi]⟩).2
                  simp only [Finset.mem_sdiff] at hm
                  exact hm.2
                simp [hi, hns]
            right_inv := fun j => by
              by_cases hj : j ∈ S
              · simp [hj, (e₁.symm ⟨j, hj⟩).2]
              · have hnf : (e₂.symm ⟨j, by simp [hj]⟩).1 ∉ F := by
                  have hm := (e₂.symm ⟨j, by simp [hj]⟩).2
                  simp only [Finset.mem_sdiff] at hm
                  exact hm.2
                simp [hj, hnf] }
        have hτ_map : F.map τ.toEmbedding = S := by
          ext j
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨i, hi, rfl⟩
            simp [τ, hi, (e₁ ⟨i, hi⟩).2]
          · intro hj
            refine ⟨(e₁.symm ⟨j, hj⟩).1, (e₁.symm ⟨j, hj⟩).2, ?_⟩
            simp [τ, (e₁.symm ⟨j, hj⟩).2]
        by_cases hs : Equiv.Perm.sign τ = 1
        · exact ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.2 hs⟩, hτ_map⟩
        · have hs_neg : Equiv.Perm.sign τ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
            · exact absurd h hs
            · exact h
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
          let σ : Perm (Fin k) := τ * Equiv.swap a b
          have hσA : σ ∈ alternatingGroup (Fin k) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab, hs_neg]
            norm_num
          have hσ_map : F.map σ.toEmbedding = S := by
            rw [← hτ_map]
            ext j
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, σ, Equiv.Perm.mul_apply]
            constructor
            · rintro ⟨i, hi, rfl⟩
              refine ⟨Equiv.swap a b i, ?_, rfl⟩
              by_cases hia : i = a
              · subst hia; simpa using hb
              · by_cases hib : i = b
                · subst hib; simpa using ha
                · simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi
            · rintro ⟨i, hi, rfl⟩
              refine ⟨Equiv.swap a b i, ?_, by simp⟩
              by_cases hia : i = a
              · subst hia; simpa using hb
              · by_cases hib : i = b
                · subst hib; simpa using ha
                · simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi
          exact ⟨⟨σ, hσA⟩, hσ_map⟩
      -- For every `q` in the `Stab_{G'}(⟦1⟧)`-orbit of `⟦x⟧`, associate the fibers of `q` of size `m₀`.
      let orbSet : Set (DiagSpace T k) := MulAction.orbit (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) (⟦x⟧ : DiagSpace T k)
      -- Also any two representations `⟦y₁⟧ = ⟦y₂⟧` have the SAME set of size-`m₀` fibers.
      let qFibs (q : DiagSpace T k) : Finset (Finset (Fin k)) :=
        Quotient.lift (fun y => Finset.univ.filter fun S => S.card = m₀ ∧ ∃ c : T, Finset.univ.filter (fun i => y i = c) = S)
          (fun y₁ y₂ h => by
            have h' : (⟦y₁⟧ : DiagSpace T k) = ⟦y₂⟧ := Quotient.sound h
            rw [diagSpace_mk_eq_mk_iff] at h'
            obtain ⟨d, hd⟩ := h'
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
            intro _
            constructor
            · rintro ⟨c, hc⟩
              refine ⟨c * d, ?_⟩
              rw [← hc]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd i]
              exact ⟨fun h => mul_right_cancel h, fun h => by rw [h]⟩
            · rintro ⟨c, hc⟩
              refine ⟨c * d⁻¹, ?_⟩
              rw [← hc]
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd i]
              exact ⟨fun h => by rw [h]; group, fun h => by rw [← h]; group⟩)
          q
      have hqFibs_card : ∀ σ : alternatingGroup (Fin k),
          (qFibs (sdPerm (1 : Fin k → T) (MulEquiv.refl T) σ.1 (⟦x⟧ : DiagSpace T k))).card = S₀.card := by
        intro σ
        rw [sdPerm_mk]
        simp only [MulEquiv.refl_apply, Pi.one_apply, one_mul, qFibs, Quotient.lift_mk]
        let mapS : Finset (Fin k) → Finset (Fin k) := fun S => S.map σ.1.toEmbedding
        have hbij : ∀ S ∈ S₀, mapS S ∈ Finset.univ.filter fun S => S.card = m₀ ∧
            ∃ c : T, Finset.univ.filter (fun i => x (σ.1⁻¹ i) = c) = S := by
          intro S hS
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
          obtain ⟨hSc, c, rfl⟩ := hS
          refine ⟨by simp [mapS, hSc], c, ?_⟩
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mapS, Finset.mem_map,
            Equiv.coe_toEmbedding]
          constructor
          · intro h; exact ⟨σ.1⁻¹ j, by simpa [fib] using h, by simp⟩
          · rintro ⟨i, hi, rfl⟩
            rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            exact (Finset.mem_filter.1 hi).2
        refine (Finset.card_bij (fun S _ => mapS S) hbij ?_ ?_).symm
        · intro A _ B _ hAB
          ext i
          have : σ.1 i ∈ mapS A ↔ σ.1 i ∈ mapS B := by rw [hAB]
          simpa [mapS] using this
        · intro S' hS'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS'
          obtain ⟨hSc, c, rfl⟩ := hS'
          refine ⟨fib c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, c, rfl⟩, ?_⟩
          · rw [← hSc]
            refine Finset.card_bij (fun i _ => σ.1 i) (fun i hi => by simpa [fib] using hi)
              (fun _ _ _ _ h => σ.1.injective h) fun j hj =>
                ⟨σ.1⁻¹ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [fib] using hj⟩, by simp⟩
          · ext j
            simp only [mapS, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
              Finset.mem_univ, true_and, fib]
            exact ⟨fun ⟨i, hi, hij⟩ => by rw [← hij]; simpa using hi,
                   fun hj => ⟨σ.1⁻¹ j, hj, by simp⟩⟩
      have hF_orb2 : ∀ S : Finset (Fin k), S.card = m₀ →
          ∃ q ∈ orbSet, S ∈ qFibs q ∧ (qFibs q).card = S₀.card := by
        intro S hSc
        obtain ⟨σ, hσ⟩ := htrans_sub S hSc
        let gσ : G' := ⟨sdPerm (1 : Fin k → T) (MulEquiv.refl T) σ.1,
          hCore ⟨1, σ.1, σ.2, rfl⟩⟩
        have hg_mem : gσ ∈ MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k) := by
          rw [MulAction.mem_stabilizer_iff]
          change gσ.1 (⟦1⟧ : DiagSpace T k) = ⟦1⟧
          simp [gσ, sdPerm_mk]
          rfl
        let q := (⟨gσ, hg_mem⟩ :
          MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) • (⟦x⟧ : DiagSpace T k)
        have hq_eq : q = sdPerm (1 : Fin k → T) (MulEquiv.refl T) σ.1 (⟦x⟧ : DiagSpace T k) := rfl
        refine ⟨q, ⟨⟨gσ, hg_mem⟩, rfl⟩, ?_, by rw [hq_eq]; exact hqFibs_card σ⟩
        rw [hq_eq, sdPerm_mk]
        simp only [MulEquiv.refl_apply, Pi.one_apply, one_mul, qFibs, Quotient.lift_mk,
          Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hSc, c₀, ?_⟩
        ext j
        rw [← hσ]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, fib]
        exact ⟨fun hj => ⟨σ.1⁻¹ j, hj, by simp⟩, fun ⟨i, hi, hij⟩ => by rw [← hij]; simpa using hi⟩
      have _ : Fintype (DiagSpace T k) := Fintype.ofFinite _
      have hOrb_fin : orbSet.toFinset.card = Nat.card orbSet := by
        rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      let allSubs : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard m₀
      have hallSubs_card : allSubs.card = Nat.choose k m₀ := by
        simp [allSubs]
      have hle_sum : allSubs.card ≤ orbSet.toFinset.card * S₀.card := by
        have hsub : allSubs ⊆ orbSet.toFinset.biUnion (fun q =>
            if h : (qFibs q).card = S₀.card then qFibs q else ∅) := by
          intro S hS
          simp only [allSubs, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
          obtain ⟨q, hq, hSq, hqc⟩ := hF_orb2 S hS
          rw [Finset.mem_biUnion]
          refine ⟨q, Set.mem_toFinset.2 hq, ?_⟩
          rw [dif_pos hqc]
          exact hSq
        calc allSubs.card
            ≤ (orbSet.toFinset.biUnion (fun q =>
                if h : (qFibs q).card = S₀.card then qFibs q else ∅)).card := Finset.card_le_card hsub
          _ ≤ ∑ q ∈ orbSet.toFinset, (if h : (qFibs q).card = S₀.card then qFibs q else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ orbSet.toFinset, S₀.card := by
              refine Finset.sum_le_sum fun q _ => ?_
              split_ifs with h
              · exact h.le
              · exact Nat.zero_le _
          _ = orbSet.toFinset.card * S₀.card := by simp
      have hmul_k : k * Nat.choose (k - 1) (m₀ - 1) ≤ Nat.card orbSet * k := by
        have hid : m₀ * Nat.choose k m₀ = k * Nat.choose (k - 1) (m₀ - 1) := by
          have h := Nat.add_one_mul_choose_eq (k - 1) (m₀ - 1)
          rw [show k - 1 + 1 = k by omega, show m₀ - 1 + 1 = m₀ by omega,
            mul_comm (Nat.choose k m₀) m₀] at h
          exact h.symm
        calc k * Nat.choose (k - 1) (m₀ - 1)
            = m₀ * allSubs.card := by rw [hallSubs_card, hid]
          _ ≤ m₀ * (orbSet.toFinset.card * S₀.card) := Nat.mul_le_mul_left m₀ hle_sum
          _ = orbSet.toFinset.card * (S₀.card * m₀) := by ring
          _ ≤ orbSet.toFinset.card * k := Nat.mul_le_mul_left _ hS₀_mul
          _ = Nat.card orbSet * k := by rw [hOrb_fin]
      have hchoose_le : Nat.choose (k - 1) (m₀ - 1) ≤ Nat.card orbSet := by
        rw [mul_comm k _] at hmul_k
        exact Nat.le_of_mul_le_mul_right hmul_k (by omega)
      have h2_le : Nat.choose (k - 1) 2 ≤ Nat.choose (k - 1) (m₀ - 1) := by
        have hm1 : 2 ≤ m₀ - 1 := by omega
        have hm2 : m₀ - 1 ≤ (k - 1) - 2 := by omega
        -- `choose n r` is symmetric (`choose n r = choose n (n - r)`) and monotone on `r ≤ n / 2`!
        by_cases hhalf : m₀ - 1 ≤ (k - 1) / 2
        · exact choose_mono_le_half hm1 hhalf
        · rw [← Nat.choose_symm (by omega : m₀ - 1 ≤ k - 1)]
          exact choose_mono_le_half (by omega) (by omega)
      have h2_val : Nat.choose (k - 1) 2 = (k - 1) * (k - 2) / 2 := Nat.choose_two_right (k - 1)
      have hpar : ∃ q : ℕ, (k - 1) * (k - 2) = 2 * q := by
        rcases Nat.even_or_odd (k - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m * (k - 2), by rw [hm]; ring⟩
        · have hk2 : k - 2 = 2 * m := by omega
          exact ⟨(k - 1) * m, by rw [hk2]; ring⟩
      obtain ⟨q, hq_even⟩ := hpar
      have hlt_bound : k * (t - 1) < (k - 1) * (k - 2) / 2 := by
        have h2le : 2 * (k * (t - 1)) < 2 * q := by
          have hk_ge : 2 * (t - 1) ≤ k - 3 := by omega
          calc 2 * (k * (t - 1)) = k * (2 * (t - 1)) := by ring
            _ ≤ k * (k - 3) := Nat.mul_le_mul_left k hk_ge
            _ < (k - 1) * (k - 2) := by
                have hk5 : 5 ≤ k := hk
                zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]
                nlinarith
            _ = 2 * q := hq_even
        rw [hq_even, Nat.mul_div_right _ (by decide)]
        omega
      have horb_ge : (k - 1) * (k - 2) / 2 ≤ Nat.card orbSet := h2_val ▸ h2_le.trans hchoose_le
      change Nat.card orbSet ≤ k * (t - 1) at hle
      omega
    · intro hadj
      let W₁ : Set (DiagSpace T k) := {q | sdAdj (⟦1⟧ : DiagSpace T k) q}
      have hsub : MulAction.orbit (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) q₂' ⊆ W₁ := by
        rintro q ⟨⟨⟨g, hgG⟩, hg1⟩, rfl⟩
        change sdAdj (⟦1⟧ : DiagSpace T k) (g q₂')
        have hg1' : g (⟦1⟧ : DiagSpace T k) = ⟦1⟧ := hg1
        rw [← hg1']
        obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgG
        rw [hgt, sdPerm_preserves_sdAdj]
        exact hadj
      have hW₁_card : Nat.card W₁ ≤ k * (t - 1) := by
        let f : Fin k × {a : T // a ≠ 1} → W₁ := fun p =>
          ⟨⟦coordElem p.1 p.2.1⟧, (sdAdj_mk_one_iff (by omega) _).2 ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
        have hsurj : Function.Surjective f := by
          rintro ⟨q, hq⟩
          obtain ⟨i, a, ha, rfl⟩ := (sdAdj_mk_one_iff (by omega) q).1 hq
          exact ⟨⟨i, ⟨a, ha⟩⟩, rfl⟩
        have hle := Nat.card_le_card_of_surjective f hsurj
        have hcard_a : Nat.card {a : T // a ≠ 1} = t - 1 := by
          have : ({a : T // a ≠ 1} : Type) ≃ ({a : T // a ∈ (Finset.univ.erase (1 : T))} : Type) :=
            ⟨fun x => ⟨x.1, Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩⟩,
             fun x => ⟨x.1, (Finset.mem_erase.1 x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
          rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, hcard_a] at hle
        exact hle
      exact (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)).trans hW₁_card

/-- Symmetrized orbital graph degree separation (**Lemma A.2(1)** for `symOrbitalGraphsP`):
if `q₁ ≠ q₂` and `Γ` is a `G'`-invariant symmetric graph whose edges from `q₁` are
`(G'_{q₁} • q₂) ∪ (G'_{q₁} • q₂)^T`, its degree at `q₁` is `≤ k * (|T| - 1)` iff `sdAdj q₁ q₂`. -/
theorem sd_symm_orbital_deg_lt_iff {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k : ℕ} (hk : 5 ≤ k) (h60 : 60 ≤ Nat.card T) (h2tk : 2 * Nat.card T < k)
    {G' : Subgroup (Perm (DiagSpace T k))}
    (hCore : sdNormalCore T k ≤ G') (hTop : G' ≤ sdTop T k)
    {q₁ q₂ : DiagSpace T k} (hne : q₁ ≠ q₂) :
    let symOrb := {q | (∃ g ∈ G', g q₁ = q₁ ∧ g q₂ = q) ∨ (∃ g ∈ G', g q₂ = q₁ ∧ g q₁ = q)}
    Nat.card symOrb ≤ k * (Nat.card T - 1) ↔ sdAdj q₁ q₂ := by
  intro symOrb
  set t := Nat.card T
  constructor
  · intro hle
    have hsub : MulAction.orbit (MulAction.stabilizer G' q₁) q₂ ⊆ symOrb := by
      rintro q ⟨⟨⟨g, hgG⟩, hg1⟩, rfl⟩
      exact Or.inl ⟨g, hgG, hg1, rfl⟩
    have h1 := (Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)).trans hle
    exact (sd_weight_one_orbit_iff hk h60 h2tk hCore hTop hne).1 h1
  · intro hadj
    have hsub : symOrb ⊆ {q | sdAdj q₁ q} := by
      rintro q (⟨g, hgG, hg1, rfl⟩ | ⟨g, hgG, hg2, rfl⟩)
      · obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgG
        have h1 : sdAdj (g q₁) (g q₂) := by rw [hgt, sdPerm_preserves_sdAdj]; exact hadj
        change sdAdj q₁ (g q₂)
        rwa [hg1] at h1
      · obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgG
        have h1 : sdAdj (g q₂) (g q₁) := by rw [hgt, sdPerm_preserves_sdAdj]; exact sdAdj_symm hadj
        change sdAdj q₁ (g q₁)
        rwa [hg2] at h1
    have h1 := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    -- `{q | sdAdj q₁ q}` has size `≤ k * (t - 1)` by shifting `q₁` to `⟦1⟧`
    induction q₁ using Quotient.inductionOn with
    | h x₁ =>
      let s₀ : Perm (DiagSpace T k) := sdPerm (fun i => (x₁ i)⁻¹) (MulEquiv.refl T) 1
      have hs₀_q₁ : s₀ (⟦x₁⟧ : DiagSpace T k) = ⟦1⟧ := by
        simp only [s₀, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
        congr 1; funext i; simp
      let W₁ : Set (DiagSpace T k) := {q | sdAdj (⟦1⟧ : DiagSpace T k) q}
      have hbij : ({q | sdAdj (⟦x₁⟧ : DiagSpace T k) q} : Type) ≃ W₁ :=
        { toFun := fun q => ⟨s₀ q.1, by
            change sdAdj (⟦1⟧ : DiagSpace T k) (s₀ q.1)
            rw [← hs₀_q₁]
            exact (sdPerm_preserves_sdAdj (fun i => (x₁ i)⁻¹) (MulEquiv.refl T) 1 (⟦x₁⟧) q.1).2 q.2⟩
          invFun := fun q => ⟨s₀⁻¹ q.1, by
            change sdAdj (⟦x₁⟧ : DiagSpace T k) (s₀⁻¹ q.1)
            rw [← sdPerm_preserves_sdAdj (fun i => (x₁ i)⁻¹) (MulEquiv.refl T) 1 (⟦x₁⟧) (s₀⁻¹ q.1)]
            change sdAdj (s₀ (⟦x₁⟧ : DiagSpace T k)) (s₀ (s₀⁻¹ q.1))
            rw [hs₀_q₁, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
            exact q.2⟩
          left_inv := fun q => Subtype.ext (s₀.left_inv q.1)
          right_inv := fun q => Subtype.ext (s₀.right_inv q.1) }
      have _ : Fintype T := Fintype.ofFinite T
      have hW₁_card : Nat.card W₁ ≤ k * (t - 1) := by
        let f : Fin k × {a : T // a ≠ 1} → W₁ := fun p =>
          ⟨⟦coordElem p.1 p.2.1⟧, (sdAdj_mk_one_iff (by omega) _).2 ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
        have hsurj : Function.Surjective f := by
          rintro ⟨q, hq⟩
          obtain ⟨i, a, ha, rfl⟩ := (sdAdj_mk_one_iff (by omega) q).1 hq
          exact ⟨⟨i, ⟨a, ha⟩⟩, rfl⟩
        have hle2 := Nat.card_le_card_of_surjective f hsurj
        have hcard_a : Nat.card {a : T // a ≠ 1} = t - 1 := by
          have : ({a : T // a ≠ 1} : Type) ≃ ({a : T // a ∈ (Finset.univ.erase (1 : T))} : Type) :=
            ⟨fun x => ⟨x.1, Finset.mem_erase.2 ⟨x.2, Finset.mem_univ _⟩⟩,
             fun x => ⟨x.1, (Finset.mem_erase.1 x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
          rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card]
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, hcard_a] at hle2
        exact hle2
      exact h1.trans ((Nat.card_congr hbij).le.trans hW₁_card)

/-- Coordinate-line stabilizer orbit-size separation (**Lemma A.2(2)**):
for `5 ≤ k`, `2 * |T| < k`, `sdNormalCore T k ≤ G' ≤ sdTop T k`, and `q₂ ∈ sdLine q₁ i`
with `q₂ ≠ q₁`, a point `q₃ ≠ q₁, q₂` lies on `sdLine q₁ i` iff its orbit under
`G'_{q₁, q₂}` has size `< k - 1`. -/
theorem sd_line_orbit_iff {T : Type} [Group T] [Finite T] [DecidableEq T]
    {k : ℕ} (hk : 5 ≤ k) (h2tk : 2 * Nat.card T < k)
    {G' : Subgroup (Perm (DiagSpace T k))}
    (hCore : sdNormalCore T k ≤ G') (hTop : G' ≤ sdTop T k)
    {q₁ q₂ q₃ : DiagSpace T k} (h12 : q₁ ≠ q₂) {i : Fin k} (hi : q₂ ∈ sdLine q₁ i)
    (h13 : q₃ ≠ q₁) (h23 : q₃ ≠ q₂) :
    let G₁₂ := MulAction.stabilizer (MulAction.stabilizer G' q₁) q₂
    Nat.card (MulAction.orbit G₁₂ q₃) < k - 1 ↔ q₃ ∈ sdLine q₁ i := by
  classical
  have _ : Fintype T := Fintype.ofFinite T
  set t := Nat.card T
  intro G₁₂
  induction q₁ using Quotient.inductionOn with
  | h x₁ =>
    let s₀ : Perm (DiagSpace T k) := sdPerm (fun u => (x₁ u)⁻¹) (MulEquiv.refl T) 1
    have hs₀_mem : s₀ ∈ G' := hCore ⟨fun u => (x₁ u)⁻¹, 1, (alternatingGroup (Fin k)).one_mem, rfl⟩
    have hs₀_q₁ : s₀ (⟦x₁⟧ : DiagSpace T k) = ⟦1⟧ := by
      simp only [s₀, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
      congr 1; funext u; simp
    let q₂' := s₀ q₂
    let q₃' := s₀ q₃
    have hi' : q₂' ∈ sdLine (⟦1⟧ : DiagSpace T k) i := by
      have him := sdPerm_maps_sdLine (fun u => (x₁ u)⁻¹) (MulEquiv.refl T) 1 (⟦x₁⟧) i
      rw [hs₀_q₁, Equiv.Perm.one_apply] at him
      rw [← him]
      exact ⟨q₂, hi, rfl⟩
    have hq₃_iff : q₃ ∈ sdLine (⟦x₁⟧ : DiagSpace T k) i ↔ q₃' ∈ sdLine (⟦1⟧ : DiagSpace T k) i := by
      have him := sdPerm_maps_sdLine (fun u => (x₁ u)⁻¹) (MulEquiv.refl T) 1 (⟦x₁⟧) i
      rw [hs₀_q₁, Equiv.Perm.one_apply] at him
      rw [← him]
      exact ⟨fun h => ⟨q₃, h, rfl⟩, fun ⟨w, hw, hweq⟩ => by rwa [← s₀.injective hweq]⟩
    let G₁₂' := MulAction.stabilizer (MulAction.stabilizer G' (⟦1⟧ : DiagSpace T k)) q₂'
    have horb_eq : Nat.card (MulAction.orbit G₁₂ q₃) = Nat.card (MulAction.orbit G₁₂' q₃') := by
      have horb_iff : ∀ y, y ∈ MulAction.orbit G₁₂ q₃ ↔ s₀ y ∈ MulAction.orbit G₁₂' q₃' := by
        intro y
        constructor
        · rintro ⟨g, rfl⟩
          refine ⟨⟨⟨⟨s₀ * g.1.1.1 * s₀⁻¹,
              G'.mul_mem (G'.mul_mem hs₀_mem g.1.1.2) (G'.inv_mem hs₀_mem)⟩, ?_⟩, ?_⟩, ?_⟩
          · change s₀ (g.1.1.1 (s₀⁻¹ (⟦1⟧ : DiagSpace T k))) = ⟦1⟧
            have hinv : s₀⁻¹ (⟦1⟧ : DiagSpace T k) = ⟦x₁⟧ := by
              rw [Perm.inv_eq_iff_eq]; exact hs₀_q₁.symm
            rw [hinv, show g.1.1.1 (⟦x₁⟧ : DiagSpace T k) = ⟦x₁⟧ from g.1.property, hs₀_q₁]
          · change (s₀ * g.1.1.1 * s₀⁻¹) q₂' = q₂'
            simp [q₂', show g.1.1.1 q₂ = q₂ from g.property]
          · change (s₀ * g.1.1.1 * s₀⁻¹) q₃' = s₀ (g.1.1.1 q₃)
            simp [q₃']
        · rintro ⟨h, hh⟩
          refine ⟨⟨⟨⟨s₀⁻¹ * h.1.1.1 * s₀,
              G'.mul_mem (G'.mul_mem (G'.inv_mem hs₀_mem) h.1.1.2) hs₀_mem⟩, ?_⟩, ?_⟩, ?_⟩
          · change s₀⁻¹ (h.1.1.1 (s₀ (⟦x₁⟧ : DiagSpace T k))) = ⟦x₁⟧
            rw [hs₀_q₁, show h.1.1.1 (⟦1⟧ : DiagSpace T k) = ⟦1⟧ from h.1.property, Perm.inv_eq_iff_eq]
            exact hs₀_q₁.symm
          · change (s₀⁻¹ * h.1.1.1 * s₀) q₂ = q₂
            have h2 := show h.1.1.1 q₂' = q₂' from h.property
            simp [q₂', h2]
          · change (s₀⁻¹ * h.1.1.1 * s₀) q₃ = y
            have hh' : h.1.1.1 q₃' = s₀ y := hh
            simp [q₃', hh']
      let e : MulAction.orbit G₁₂ q₃ ≃ MulAction.orbit G₁₂' q₃' :=
        { toFun := fun y => ⟨s₀ y.1, (horb_iff y.1).1 y.2⟩
          invFun := fun z => ⟨s₀⁻¹ z.1, (horb_iff (s₀⁻¹ z.1)).2 (by simpa using z.2)⟩
          left_inv := fun y => Subtype.ext (s₀.left_inv y.1)
          right_inv := fun z => Subtype.ext (s₀.right_inv z.1) }
      exact Nat.card_congr e
    rw [hq₃_iff, horb_eq]
    rw [sdLine_mk] at hi'
    obtain ⟨a, haq⟩ := hi'
    have ha1 : a ≠ 1 := by
      rintro rfl
      apply h12
      apply s₀.injective
      change s₀ (⟦x₁⟧ : DiagSpace T k) = q₂'
      rw [hs₀_q₁, haq]
      congr 1; funext u; simp [coordElem]
    constructor
    · intro hlt
      by_contra hq₃_not
      rcases Quotient.exists_rep q₃' with ⟨x, hx⟩
      -- Normalize representative `x` so `x i = 1`
      let x' : Fin k → T := fun u => x u * (x i)⁻¹
      have hx'_eq : (⟦x⟧ : DiagSpace T k) = ⟦x'⟧ := by
        rw [diagSpace_mk_eq_mk_iff]
        exact ⟨(x i)⁻¹, fun _ => rfl⟩
      have hq₃'_eq : q₃' = ⟦x'⟧ := hx.symm.trans hx'_eq
      have hx'i : x' i = 1 := by simp [x']
      -- Since `⟦x'⟧ ∉ sdLine ⟦1⟧ i`, `x'` is not constant on `{u | u ≠ i}`.
      have hnc : ∃ u₁ u₂ : Fin k, u₁ ≠ i ∧ u₂ ≠ i ∧ x' u₁ ≠ x' u₂ := by
        by_contra hall
        push Not at hall
        apply hq₃_not
        rw [hq₃'_eq, sdLine_mk]
        obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin k, u₀ ≠ i := by
          by_cases hi0 : i.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        have hconst : ∀ u : Fin k, u ≠ i → x' u = x' u₀ := fun u hu => hall u u₀ hu hu₀
        refine ⟨(x' u₀)⁻¹, ?_⟩
        rw [diagSpace_mk_eq_mk_iff]
        refine ⟨(x' u₀)⁻¹, fun u => ?_⟩
        by_cases hu : u = i
        · rw [hu, hx'i, Pi.one_apply, one_mul, coordElem_apply_self, one_mul]
        · rw [Pi.one_apply, coordElem_apply_ne hu, one_mul, hconst u hu, mul_inv_cancel]
      obtain ⟨u₁, u₂, hu₁, hu₂, hne12⟩ := hnc
      -- Every `σ ∈ A_k` fixing `i` defines `sdPerm 1 1 σ ∈ G₁₂'` and sends `x'` to `x' ∘ σ⁻¹`.
      let F : Finset (Fin k) := Finset.univ.filter fun u => u ≠ i ∧ x' u = x' u₁
      have hu₁F : u₁ ∈ F := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₁, rfl⟩
      have hu₂F : u₂ ∉ F := by simp [F, hu₂, hne12.symm]
      have hiF : i ∉ F := by simp [F]
      have hF_pos : 1 ≤ F.card := Finset.card_pos.2 ⟨u₁, hu₁F⟩
      have hF_le : F.card ≤ k - 2 := by
        have hsub : F ⊆ (Finset.univ \ {i, u₂}) := by
          intro u hu
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or]
          exact ⟨hu.1, fun h => hu₂F (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hu.1, hu.2⟩)⟩
        have hcard2 : ({i, u₂} : Finset (Fin k)).card = 2 := Finset.card_pair hu₂.symm
        calc F.card ≤ (Finset.univ \ {i, u₂} : Finset (Fin k)).card := Finset.card_le_card hsub
          _ = k - 2 := by
              rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
                Fintype.card_fin, hcard2]
      let allSubs : Finset (Finset (Fin k)) :=
        (Finset.univ.erase i).powersetCard F.card
      have hall_card : allSubs.card = Nat.choose (k - 1) F.card := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      have hex_σ : ∀ S ∈ allSubs, ∃ σ : alternatingGroup (Fin k),
          σ.1 i = i ∧ F.map σ.1.toEmbedding = S := by
        intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨hSi, hSc⟩ := hS
        let U := Finset.univ.erase i
        have hFU : F ⊆ U := fun u hu => Finset.mem_erase.2 ⟨(Finset.mem_filter.1 hu).2.1, Finset.mem_univ _⟩
        have hFUc : (U \ F).card = (U \ S).card := by
          have h1 := Finset.card_sdiff_add_card_eq_card hFU
          have h2 := Finset.card_sdiff_add_card_eq_card hSi
          dsimp only [U] at h1
          rw [← h2, hSc] at h1
          exact Nat.add_right_cancel h1
        let e₁ := Finset.equivOfCardEq hSc.symm
        let e₂ := Finset.equivOfCardEq hFUc
        let τ : Perm (Fin k) :=
          { toFun := fun u => if hu : u = i then i else if hF : u ∈ F then (e₁ ⟨u, hF⟩).1
              else (e₂ ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩, hF⟩⟩).1
            invFun := fun v => if hv : v = i then i else if hSv : v ∈ S then (e₁.symm ⟨v, hSv⟩).1
              else (e₂.symm ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩, hSv⟩⟩).1
            left_inv := fun u => by
              by_cases hu : u = i
              · simp [hu]
              · by_cases hF : u ∈ F
                · have hv : (e₁ ⟨u, hF⟩).1 ∈ S := (e₁ ⟨u, hF⟩).2
                  have hvi : (e₁ ⟨u, hF⟩).1 ≠ i := (Finset.mem_erase.1 (hSi hv)).1
                  simp [hu, hF, hv, hvi]
                · have hm := (e₂ ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩, hF⟩⟩).2
                  simp only [U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hm
                  dsimp only
                  rw [dif_neg hu, dif_neg hF, dif_neg hm.1, dif_neg hm.2]
                  exact congrArg Subtype.val
                    (e₂.left_inv ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hu, Finset.mem_univ _⟩, hF⟩⟩)
            right_inv := fun v => by
              by_cases hv : v = i
              · simp [hv]
              · by_cases hSv : v ∈ S
                · have hu : (e₁.symm ⟨v, hSv⟩).1 ∈ F := (e₁.symm ⟨v, hSv⟩).2
                  have hui : (e₁.symm ⟨v, hSv⟩).1 ≠ i := (Finset.mem_filter.1 hu).2.1
                  simp [hv, hSv, hu, hui]
                · have hm := (e₂.symm ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩, hSv⟩⟩).2
                  simp only [U, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true] at hm
                  dsimp only
                  rw [dif_neg hv, dif_neg hSv, dif_neg hm.1, dif_neg hm.2]
                  exact congrArg Subtype.val
                    (e₂.right_inv ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩, hSv⟩⟩) }
        have hτi : τ i = i := by simp [τ]
        have hτ_map : F.map τ.toEmbedding = S := by
          ext v
          simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hui : u ≠ i := (Finset.mem_filter.1 hu).2.1
            simp [τ, hui, hu, (e₁ ⟨u, hu⟩).2]
          · intro hv
            refine ⟨(e₁.symm ⟨v, hv⟩).1, (e₁.symm ⟨v, hv⟩).2, ?_⟩
            have hui : (e₁.symm ⟨v, hv⟩).1 ≠ i := (Finset.mem_filter.1 (e₁.symm ⟨v, hv⟩).2).2.1
            simp [τ, hui, (e₁.symm ⟨v, hv⟩).2]
        by_cases hs : Equiv.Perm.sign τ = 1
        · exact ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.2 hs⟩, hτi, hτ_map⟩
        · have hs_neg : Equiv.Perm.sign τ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
            · exact absurd h hs
            · exact h
          -- Swap inside `U \ F` if `(U \ F).card ≥ 2`, else inside `F` (since `(k - 1) ≥ 4`, one has size `≥ 2`!).
          have hchoose_swap : ∃ a b : Fin k, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ (a ∈ F ↔ b ∈ F) := by
            by_cases h2 : 2 ≤ F.card
            · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < F.card)
              exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2.1, (Finset.mem_filter.1 hb).2.1,
                iff_of_true ha hb⟩
            · have hUc : 2 ≤ (U \ F).card := by
                have hdiff := Finset.card_sdiff_add_card_eq_card hFU
                have hUc' : U.card = k - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
                omega
              obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < (U \ F).card)
              simp only [Finset.mem_sdiff, U, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb
              exact ⟨a, b, hab, ha.1, hb.1, iff_of_false ha.2 hb.2⟩
          obtain ⟨a, b, hab, hai, hbi, habF⟩ := hchoose_swap
          let σ : Perm (Fin k) := τ * Equiv.swap a b
          have hσA : σ ∈ alternatingGroup (Fin k) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab, hs_neg]
            norm_num
          have hσi : σ i = i := by
            simp [σ, Equiv.swap_apply_of_ne_of_ne hai.symm hbi.symm, hτi]
          have hσ_map : F.map σ.toEmbedding = S := by
            rw [← hτ_map]
            ext v
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, σ, Equiv.Perm.mul_apply]
            have hswap : ∀ u : Fin k, Equiv.swap a b u ∈ F ↔ u ∈ F := fun u => by
              by_cases hua : u = a
              · subst hua; simpa using habF.symm
              · by_cases hub : u = b
                · subst hub; simpa using habF
                · simp [Equiv.swap_apply_of_ne_of_ne hua hub]
            constructor
            · rintro ⟨u, hu, rfl⟩
              exact ⟨Equiv.swap a b u, (hswap u).2 hu, rfl⟩
            · rintro ⟨u, hu, rfl⟩
              exact ⟨Equiv.swap a b u, (hswap u).2 hu, by simp⟩
          exact ⟨⟨σ, hσA⟩, hσi, hσ_map⟩
      -- Build an injection `allSubs → MulAction.orbit G₁₂' q₃'`!
      choose σ_of hσ_fix hσ_map using fun S : allSubs => hex_σ S.1 S.2
      let fOrb : allSubs → MulAction.orbit G₁₂' q₃' := fun S =>
        ⟨sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S).1 q₃',
         ⟨⟨⟨⟨sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S).1,
              hCore ⟨1, (σ_of S).1, (σ_of S).2, rfl⟩⟩, by
              rw [MulAction.mem_stabilizer_iff]
              change sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S).1 (⟦1⟧ : DiagSpace T k) = ⟦1⟧
              simp [sdPerm_mk]
              rfl⟩, by
            change sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S).1 q₂' = q₂'
            rw [haq, sdPerm_mk]
            congr 1; funext u
            by_cases hu : u = i
            · rw [hu]
              have hinv : (σ_of S).1⁻¹ i = i := by
                rw [Perm.inv_eq_iff_eq]; exact (hσ_fix S).symm
              simp [hinv]
            · have hinv : (σ_of S).1⁻¹ u ≠ i :=
                fun h => hu (by rw [← hσ_fix S, ← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
              simp only [Equiv.Perm.inv_def] at hinv ⊢
              simp [coordElem_apply_ne hu, coordElem_apply_ne hinv]⟩, rfl⟩⟩
      have hinj : Function.Injective fOrb := by
        intro S₁ S₂ hS
        have hval : sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S₁).1 (⟦x'⟧ : DiagSpace T k) =
            sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ_of S₂).1 (⟦x'⟧ : DiagSpace T k) := by
          have h1 := congrArg Subtype.val hS
          simpa [fOrb, hq₃'_eq] using h1
        simp only [sdPerm_mk, MulEquiv.refl_apply, Pi.one_apply, one_mul] at hval
        rw [diagSpace_mk_eq_mk_iff] at hval
        obtain ⟨d, hd⟩ := hval
        have hdi := hd i
        have hi1 : (σ_of S₁).1⁻¹ i = i := by rw [Perm.inv_eq_iff_eq]; exact (hσ_fix S₁).symm
        have hi2 : (σ_of S₂).1⁻¹ i = i := by rw [Perm.inv_eq_iff_eq]; exact (hσ_fix S₂).symm
        rw [hi1, hi2, hx'i] at hdi
        have hd1 : d = 1 := (mul_left_cancel (a := (1 : T)) (by simpa using hdi.symm))
        rw [hd1] at hd
        apply Subtype.ext
        rw [← hσ_map S₁, ← hσ_map S₂]
        ext j
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, F, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, ⟨hu, hux⟩, rfl⟩
          have h2 := hd ((σ_of S₁).1 u)
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, mul_one] at h2
          refine ⟨(σ_of S₂).1⁻¹ ((σ_of S₁).1 u), ⟨fun h => hu ((σ_of S₁).1.injective (by
            have := congrArg (σ_of S₂).1 h
            simpa [hσ_fix S₂, hσ_fix S₁, Equiv.Perm.inv_def] using this)), ?_⟩, by simp⟩
          simp only [Equiv.Perm.inv_def] at h2 ⊢
          rw [h2, hux]
        · rintro ⟨u, ⟨hu, hux⟩, rfl⟩
          have h1 := hd ((σ_of S₂).1 u)
          simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, mul_one] at h1
          refine ⟨(σ_of S₁).1⁻¹ ((σ_of S₂).1 u), ⟨fun h => hu ((σ_of S₂).1.injective (by
            have := congrArg (σ_of S₁).1 h
            simpa [hσ_fix S₁, hσ_fix S₂, Equiv.Perm.inv_def] using this)), ?_⟩, by simp⟩
          simp only [Equiv.Perm.inv_def]
          rw [← h1, hux]
      have hcard_le := Nat.card_le_card_of_injective fOrb hinj
      rw [Nat.card_eq_fintype_card (α := allSubs), Fintype.card_coe, hall_card] at hcard_le
      have hk1_le : k - 1 ≤ Nat.choose (k - 1) F.card := by
        calc k - 1 = Nat.choose (k - 1) 1 := (Nat.choose_one_right (k - 1)).symm
          _ ≤ Nat.choose (k - 1) F.card := by
              by_cases hhalf : F.card ≤ (k - 1) / 2
              · exact choose_mono_le_half hF_pos hhalf
              · rw [← Nat.choose_symm (by omega : F.card ≤ k - 1)]
                exact choose_mono_le_half (by omega) (by omega)
      omega
    · intro hq₃_line
      have hsub : MulAction.orbit G₁₂' q₃' ⊆ sdLine (⟦1⟧ : DiagSpace T k) i := by
        rintro q ⟨⟨⟨⟨g, hgG⟩, hg1⟩, hg2⟩, rfl⟩
        have hg1' : g (⟦1⟧ : DiagSpace T k) = ⟦1⟧ := hg1
        have hg2' : g q₂' = q₂' := hg2
        obtain ⟨t₀, α₀, τ₀, hgt⟩ := hTop hgG
        have him : g '' sdLine (⟦1⟧ : DiagSpace T k) i = sdLine (g ⟦1⟧) (τ₀ i) := by
          rw [hgt]; exact sdPerm_maps_sdLine t₀ α₀ τ₀ (⟦1⟧) i
        have hτi : τ₀ i = i := by
          have hgq₂ : q₂' ∈ sdLine (⟦1⟧ : DiagSpace T k) (τ₀ i) := by
            rw [← hg2']
            change g q₂' ∈ sdLine (⟦1⟧ : DiagSpace T k) (τ₀ i)
            rw [← hg1', ← him]
            exact ⟨q₂', by rw [sdLine_mk]; exact ⟨a, haq⟩, rfl⟩
          have hne2 : (⟦1⟧ : DiagSpace T k) ≠ q₂' := by
            intro heq; apply h12; apply s₀.injective; rw [hs₀_q₁]; exact heq
          exact (sdLine_eq_of_mem_ne (by omega) hne2 (by rw [sdLine_mk]; exact ⟨a, haq⟩) hgq₂).symm
        have hmem : g q₃' ∈ g '' sdLine (⟦1⟧ : DiagSpace T k) i := ⟨q₃', hq₃_line, rfl⟩
        rw [him, hg1', hτi] at hmem
        exact hmem
      have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
      rw [sdLine_card (by omega)] at hle
      omega

/-- **Lemma A.3(3)**: For `5 ≤ k` and nontrivial `T`, any permutation of `DiagSpace T k`
that preserves the coordinate-line system `{sdLine q i}` lies in `sdTop T k`. -/
theorem sd_aut_lines_eq_sdTop {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 5 ≤ k)
    (φ : Perm (DiagSpace T k))
    (hpres : ∀ (q : DiagSpace T k) (i : Fin k), ∃ j : Fin k, φ '' sdLine q i = sdLine (φ q) j) :
    φ ∈ sdTop T k := by
  classical
  -- Step 1: Normalize `φ (⟦1⟧) = ⟦1⟧` via `sdSocle T k ≤ sdTop T k`.
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin k → T, φ (⟦1⟧ : DiagSpace T k) = ⟦t₀⟧ :=
    Quotient.inductionOn (φ (⟦1⟧ : DiagSpace T k)) fun t₀ => ⟨t₀, rfl⟩
  let g₁ := sdPerm (fun i => (t₀ i)⁻¹) (MulEquiv.refl T) 1
  have hg₁_top : g₁ ∈ sdTop T k := ⟨_, MulEquiv.refl T, 1, rfl⟩
  let φ₁ := g₁ * φ
  have hφ₁_1 : φ₁ (⟦1⟧ : DiagSpace T k) = ⟦1⟧ := by
    simp only [φ₁, Perm.mul_apply, ht₀, g₁, sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply,
      _root_.inv_one]
    congr 1; funext i; simp
  have hpres₁ : ∀ q i, ∃ j, φ₁ '' sdLine q i = sdLine (φ₁ q) j := by
    intro q i
    obtain ⟨j, hj⟩ := hpres q i
    refine ⟨j, ?_⟩
    have him : φ₁ '' sdLine q i = g₁ '' (φ '' sdLine q i) := Set.image_comp g₁ φ _
    rw [him, hj]
    have him2 := sdPerm_maps_sdLine (fun i => (t₀ i)⁻¹) (MulEquiv.refl T) 1 (φ q) j
    change g₁ '' sdLine (φ q) j = sdLine (φ₁ q) j
    simpa [g₁, φ₁] using him2
  -- Step 2: Normalize the line permutation at `⟦1⟧` using `τ₀ ∈ Perm (Fin k)`.
  choose τfun hτfun using fun i : Fin k => hpres₁ (⟦1⟧ : DiagSpace T k) i
  have hτ_inj : Function.Injective τfun := by
    intro i j hij
    obtain ⟨c, hc⟩ := exists_ne (1 : T)
    let q := (⟦coordElem i c⟧ : DiagSpace T k)
    have hq_mem : q ∈ sdLine (⟦1⟧ : DiagSpace T k) i := by
      rw [sdLine_mk]
      exact ⟨c, congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (funext fun u => (one_mul _).symm)⟩
    have hq_ne : q ≠ ⟦1⟧ := by
      intro heq
      have h1 : (⟦coordElem i c⟧ : DiagSpace T k) = ⟦coordElem i 1⟧ :=
        heq.trans (congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (coordElem_one i).symm)
      exact hc (sdLine_inj_coord_one (by omega) i h1)
    have h1 : φ₁ q ∈ sdLine (⟦1⟧ : DiagSpace T k) (τfun i) := by
      rw [← hφ₁_1, ← hτfun i]; exact ⟨q, hq_mem, rfl⟩
    have h2 : φ₁ q ∈ sdLine (⟦1⟧ : DiagSpace T k) (τfun j) := by rw [← hij]; exact h1
    have h3 : (⟦coordElem j c⟧ : DiagSpace T k) ∈ sdLine (⟦1⟧ : DiagSpace T k) j := by
      rw [sdLine_mk]
      exact ⟨c, congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (funext fun u => (one_mul _).symm)⟩
    have heq_line : sdLine (⟦1⟧ : DiagSpace T k) (τfun i) = sdLine (⟦1⟧ : DiagSpace T k) (τfun j) := by
      rw [hij]
    -- Use `hτfun i` and `hτfun j`: `sdLine (⟦1⟧) (τfun i) = φ₁ '' sdLine (⟦1⟧) i`
    have him : φ₁ q ∈ φ₁ '' sdLine (⟦1⟧ : DiagSpace T k) j := by
      rw [hτfun j, hφ₁_1, ← hij, ← hφ₁_1, ← hτfun i]
      exact ⟨q, hq_mem, rfl⟩
    obtain ⟨w, hw, hwq⟩ := him
    have hw' : w = q := φ₁.injective hwq
    subst hw'
    exact sdLine_eq_of_mem_ne (by omega) hq_ne.symm hq_mem hw
  have hτ_bij : Function.Bijective τfun :=
    (Fintype.bijective_iff_injective_and_card τfun).2 ⟨hτ_inj, rfl⟩
  let τ₀ : Perm (Fin k) := Equiv.ofBijective τfun hτ_bij
  let g₂ := sdPerm (1 : Fin k → T) (MulEquiv.refl T) τ₀⁻¹
  have hg₂_top : g₂ ∈ sdTop T k := ⟨1, MulEquiv.refl T, τ₀⁻¹, rfl⟩
  let ψ := g₂ * φ₁
  have hψ_1 : ψ (⟦1⟧ : DiagSpace T k) = ⟦1⟧ := by
    simp [ψ, hφ₁_1, g₂, sdPerm_mk]
    rfl
  have hψ_pres : ∀ q i, ∃ j, ψ '' sdLine q i = sdLine (ψ q) j := by
    intro q i
    obtain ⟨j, hj⟩ := hpres₁ q i
    refine ⟨τ₀⁻¹ j, ?_⟩
    have him : ψ '' sdLine q i = g₂ '' (φ₁ '' sdLine q i) := Set.image_comp g₂ φ₁ _
    rw [him, hj]
    exact sdPerm_maps_sdLine 1 (MulEquiv.refl T) τ₀⁻¹ (φ₁ q) j
  have hψ_line1 : ∀ i : Fin k, ψ '' sdLine (⟦1⟧ : DiagSpace T k) i = sdLine (⟦1⟧ : DiagSpace T k) i := by
    intro i
    have him : ψ '' sdLine (⟦1⟧ : DiagSpace T k) i = g₂ '' (φ₁ '' sdLine (⟦1⟧ : DiagSpace T k) i) :=
      Set.image_comp g₂ φ₁ _
    rw [him, hτfun i, hφ₁_1]
    have hm := sdPerm_maps_sdLine (1 : Fin k → T) (MulEquiv.refl T) τ₀⁻¹ (⟦1⟧ : DiagSpace T k) (τfun i)
    have hg21 : g₂ (⟦1⟧ : DiagSpace T k) = ⟦1⟧ := by simp [g₂, sdPerm_mk]; rfl
    have hτeq : τ₀⁻¹ (τfun i) = i := τ₀.left_inv i
    rw [hg21, hτeq] at hm
    exact hm
  -- Step 3: Propagate `ψ '' sdLine q i = sdLine (ψ q) i` along all edges of `sdAdj`,
  -- first proving it for any `q`, `q'` adjacent via `sd_grid_rectangle_unique_right`.
  have hψ_line_prop : ∀ {q q' : DiagSpace T k} {l : Fin k},
      (∀ i : Fin k, ψ '' sdLine q i = sdLine (ψ q) i) →
      q ≠ q' → q' ∈ sdLine q l →
      ∀ i : Fin k, ψ '' sdLine q' i = sdLine (ψ q') i := by
    intro q q' l hq hne hq' i
    by_cases hil : i = l
    · subst hil
      have hline : sdLine q' i = sdLine q i := sdLine_eq_of_mem hq'
      have hline2 : sdLine (ψ q') i = sdLine (ψ q) i := by
        apply sdLine_eq_of_mem
        rw [← hq i]
        exact ⟨q', hq', rfl⟩
      rw [hline, hline2, hq i]
    · obtain ⟨r, hr⟩ := hψ_pres q' i
      suffices r = i by rw [this] at hr; exact hr
      obtain ⟨c, hc⟩ := exists_ne (1 : T)
      induction q using Quotient.inductionOn with
      | h x =>
        rw [sdLine_mk] at hq'
        obtain ⟨a, rfl⟩ := hq'
        have ha1 : a ≠ 1 := by
          rintro rfl; apply hne; congr 1; funext u; simp
        let q'' : DiagSpace T k := ⟦fun u => x u * coordElem i c u⟧
        have hq'' : q'' ∈ sdLine (⟦x⟧ : DiagSpace T k) i := by rw [sdLine_mk]; exact ⟨c, rfl⟩
        have hq''_ne : q'' ≠ ⟦x⟧ := by
          intro h; apply hc
          exact sdLine_inj_coord (by omega) x i (by simpa [q''] using h)
        let p : DiagSpace T k := ⟦fun u => x u * coordElem l a u * coordElem i c u⟧
        have hp1 : p ∈ sdLine (⟦fun u => x u * coordElem l a u⟧ : DiagSpace T k) i := by
          rw [sdLine_mk]; exact ⟨c, rfl⟩
        have hp2 : p ∈ sdLine q'' l := by
          rw [sdLine_mk]
          refine ⟨a, ?_⟩
          dsimp only [p, q'']
          congr 1; funext u
          by_cases hul : u = l <;> by_cases hui : u = i
          · subst hul; exact absurd hui (Ne.symm hil)
          · subst hul; simp [coordElem_apply_self, coordElem_apply_ne hui]
          · subst hui; simp [coordElem_apply_self, coordElem_apply_ne hul]
          · simp [coordElem_apply_ne hul, coordElem_apply_ne hui]
        obtain ⟨s, hs⟩ := hψ_pres q'' l
        -- Write `ψ ⟦x⟧ = ⟦y⟧`, `ψ q' = ⟦y * e_l(a')⟧`, `ψ q'' = ⟦y * e_i(c')⟧`
        rcases Quotient.exists_rep (ψ (⟦x⟧ : DiagSpace T k)) with ⟨y, hy⟩
        have hψq'_mem : ψ (⟦fun u => x u * coordElem l a u⟧ : DiagSpace T k) ∈ sdLine (⟦y⟧ : DiagSpace T k) l := by
          rw [hy, ← hq l]; exact ⟨_, by rw [sdLine_mk]; exact ⟨a, rfl⟩, rfl⟩
        have hψq''_mem : ψ q'' ∈ sdLine (⟦y⟧ : DiagSpace T k) i := by
          rw [hy, ← hq i]; exact ⟨q'', hq'', rfl⟩
        rw [sdLine_mk] at hψq'_mem hψq''_mem
        obtain ⟨a', ha'⟩ := hψq'_mem
        obtain ⟨c', hc'⟩ := hψq''_mem
        have ha'1 : a' ≠ 1 := by
          rintro rfl; apply hne; apply ψ.injective; rw [ha', ← hy]; congr 1; funext u; simp
        have hc'1 : c' ≠ 1 := by
          rintro rfl; apply hq''_ne; apply ψ.injective; rw [hc', ← hy]; congr 1; funext u; simp
        have hp_r : ψ p ∈ sdLine (ψ (⟦fun u => x u * coordElem l a u⟧ : DiagSpace T k)) r := by
          rw [← hr]; exact ⟨p, hp1, rfl⟩
        have hp_s : ψ p ∈ sdLine (ψ q'') s := by
          rw [← hs]; exact ⟨p, hp2, rfl⟩
        rw [ha', sdLine_mk] at hp_r
        rw [hc', sdLine_mk] at hp_s
        obtain ⟨c₀, hc₀⟩ := hp_r
        obtain ⟨d₀, hd₀⟩ := hp_s
        rw [hc₀, eq_comm, diagSpace_mk_eq_mk_iff] at hd₀
        obtain ⟨t₀, ht₀⟩ := hd₀
        have heq : ∀ u : Fin k, coordElem l a' u * coordElem r c₀ u =
            (coordElem i c' u * coordElem s d₀ u) * t₀ := fun u => by
          have h := ht₀ u
          have hyu := congrArg ((y u)⁻¹ * ·) h
          simpa [mul_assoc] using hyu
        obtain ⟨ht1, hrect⟩ := sd_grid_rectangle_unique_right hk (Ne.symm hil) ha'1 hc'1 heq
        rcases hrect with ⟨hr_eq, -, -, -⟩ | ⟨hr_eq, -, ha'c₀, -⟩
        · exact hr_eq
        · exfalso
          have hp_eq : ψ p = ⟦y⟧ := by
            rw [hc₀, hr_eq]
            congr 1; funext u
            by_cases hul : u = l
            · subst hul; simp [coordElem_apply_self, mul_assoc, ha'c₀]
            · simp [coordElem_apply_ne hul]
          have hp_eq' : p = ⟦x⟧ := ψ.injective (hp_eq.trans hy)
          have hp_ne : p ≠ ⟦x⟧ := by
            intro h
            rw [diagSpace_mk_eq_mk_iff] at h
            obtain ⟨d, hd⟩ := h
            obtain ⟨u₀, hu₀l, hu₀i⟩ : ∃ u₀ : Fin k, u₀ ≠ l ∧ u₀ ≠ i := by
              let S : Finset (Fin k) := {l, i}
              have hlt : S.card < (Finset.univ : Finset (Fin k)).card := by
                have : S.card ≤ 2 := Finset.card_le_two
                rw [Finset.card_univ, Fintype.card_fin]; omega
              obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              exact ⟨u₀, fun h => hu₀ (by simp [S, h]), fun h => hu₀ (by simp [S, h])⟩
            have hd1 : d = 1 := by
              have h := hd u₀
              simp only [coordElem_apply_ne hu₀l, coordElem_apply_ne hu₀i, mul_one] at h
              exact mul_left_cancel (a := x u₀) (by simpa using h.symm)
            have hl' := hd l
            simp only [coordElem_apply_self, coordElem_apply_ne (Ne.symm hil), mul_one, hd1] at hl'
            exact ha1 (mul_left_cancel (a := x l) (by simpa using hl'.symm))
          exact hp_ne hp_eq'
  have hψ_line_all : ∀ (q : DiagSpace T k) (i : Fin k), ψ '' sdLine q i = sdLine (ψ q) i := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      -- Connect `⟦1⟧` to `⟦x⟧` by replacing coordinates `0, 1, ..., k-1` in `Finset` induction.
      suffices hgen : ∀ (S : Finset (Fin k)) (y : Fin k → T),
          (∀ j ∉ S, y j = 1) → ∀ i : Fin k, ψ '' sdLine (⟦y⟧ : DiagSpace T k) i = sdLine (ψ ⟦y⟧) i by
        exact hgen Finset.univ x (fun _ h => absurd (Finset.mem_univ _) h)
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro y hy
        have hy1 : (⟦y⟧ : DiagSpace T k) = ⟦1⟧ := by
          congr 1; funext j; exact hy j (Finset.notMem_empty j)
        rw [hy1, hψ_1]; exact hψ_line1
      | @insert a S ha ih =>
        intro y hy
        let y' : Fin k → T := fun u => if u = a then 1 else y u
        have hy'_eq : ∀ j ∉ S, y' j = 1 := fun j hj => by
          by_cases hja : j = a
          · simp [y', hja]
          · simp [y', hja, hy j (by simp [Finset.mem_insert, hja, hj])]
        have ih' := ih y' hy'_eq
        by_cases hya : y a = 1
        · have heq : y = y' := funext fun u => by by_cases hu : u = a <;> simp [y', hu, hya]
          rw [heq]; exact ih'
        · have hne : (⟦y'⟧ : DiagSpace T k) ≠ ⟦y⟧ := by
            intro h
            exact hya (by
              have hinj := sdLine_inj_coord (by omega) y' a
              have hy_step : y = fun u => y' u * coordElem a (y a) u := funext fun u => by
                by_cases hu : u = a <;> simp [y', hu, coordElem]
              exact (hinj (by simpa [← hy_step] using h)).symm)
          have hmem : (⟦y⟧ : DiagSpace T k) ∈ sdLine (⟦y'⟧ : DiagSpace T k) a := by
            rw [sdLine_mk]
            refine ⟨y a, ?_⟩
            congr 1; funext u
            by_cases hu : u = a <;> simp [y', hu, coordElem]
          exact hψ_line_prop ih' hne hmem
  -- Step 4: Recover coordinate bijections `α : Fin k → T → T`, show `α i = α 0` is a
  -- group automorphism `β : T ≃* T`, and show `ψ = sdPerm 1 β 1`.
  have hα_exists : ∀ (i : Fin k) (a : T), ∃ b : T,
      ψ (⟦coordElem i a⟧ : DiagSpace T k) = ⟦coordElem i b⟧ := by
    intro i a
    have hmem : ψ (⟦coordElem i a⟧ : DiagSpace T k) ∈ sdLine (⟦1⟧ : DiagSpace T k) i := by
      rw [← hψ_line1 i]
      exact ⟨⟦coordElem i a⟧, by rw [sdLine_mk]; exact ⟨a, by congr 1; funext u; simp⟩, rfl⟩
    rw [sdLine_mk] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, by rw [hb]; congr 1; funext u; simp⟩
  choose α hα using hα_exists
  have hα_one : ∀ i : Fin k, α i 1 = 1 := fun i => by
    have h := hα i 1
    rw [coordElem_one, show (⟦fun _ => (1 : T)⟧ : DiagSpace T k) = ⟦1⟧ from rfl, hψ_1] at h
    have h1 : (⟦coordElem i 1⟧ : DiagSpace T k) = ⟦coordElem i (α i 1)⟧ :=
      (congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (coordElem_one i)).trans h
    exact (sdLine_inj_coord_one (by omega) i h1).symm
  have hα_inj : ∀ i : Fin k, Function.Injective (α i) := fun i a b hab => by
    have h : ψ (⟦coordElem i a⟧ : DiagSpace T k) = ψ (⟦coordElem i b⟧ : DiagSpace T k) := by
      rw [hα i a, hab, hα i b]
    exact sdLine_inj_coord_one (by omega) i (ψ.injective h)
  have hα_surj : ∀ i : Fin k, Function.Surjective (α i) := fun i b => by
    have hmem : (⟦coordElem i b⟧ : DiagSpace T k) ∈ ψ '' sdLine (⟦1⟧ : DiagSpace T k) i := by
      rw [hψ_line1 i, sdLine_mk]; exact ⟨b, by congr 1; funext u; simp⟩
    obtain ⟨q, hq, hqb⟩ := hmem
    rw [sdLine_mk] at hq
    obtain ⟨a, rfl⟩ := hq
    have hqa : (⟦fun u => (1 : Fin k → T) u * coordElem i a u⟧ : DiagSpace T k) = ⟦coordElem i a⟧ := by
      congr 1; funext u; simp
    rw [hqa, hα i a] at hqb
    exact ⟨a, sdLine_inj_coord_one (by omega) i hqb⟩
  -- Weight-2 formula: `ψ ⟦coordElem i a * coordElem j b⟧ = ⟦coordElem i (α i a) * coordElem j (α j b)⟧`
  have hψ_w2 : ∀ {i j : Fin k} (hij : i ≠ j) (a b : T),
      ψ (⟦fun u => coordElem i a u * coordElem j b u⟧ : DiagSpace T k) =
        ⟦fun u => coordElem i (α i a) u * coordElem j (α j b) u⟧ := by
    intro i j hij a b
    by_cases ha : a = 1
    · subst ha; simp [hα_one, coordElem_one]; simpa using hα j b
    by_cases hb : b = 1
    · subst hb; simp [hα_one, coordElem_one]; simpa using hα i a
    let q₁ : DiagSpace T k := ⟦coordElem i a⟧
    let q₂ : DiagSpace T k := ⟦coordElem j b⟧
    let p : DiagSpace T k := ⟦fun u => coordElem i a u * coordElem j b u⟧
    have hp1 : p ∈ sdLine q₁ j := by rw [sdLine_mk]; exact ⟨b, rfl⟩
    have hp2 : p ∈ sdLine q₂ i := by
      rw [sdLine_mk]; refine ⟨a, ?_⟩; dsimp only [p, q₂]; congr 1; funext u
      by_cases hui : u = i <;> by_cases huj : u = j
      · subst hui; exact absurd huj hij
      · subst hui; simp [coordElem_apply_self, coordElem_apply_ne huj]
      · subst huj; simp [coordElem_apply_self, coordElem_apply_ne hui]
      · simp [coordElem_apply_ne hui, coordElem_apply_ne huj]
    have hψp1 : ψ p ∈ sdLine (⟦coordElem i (α i a)⟧ : DiagSpace T k) j := by
      rw [← hα i a, ← hψ_line_all q₁ j]; exact ⟨p, hp1, rfl⟩
    have hψp2 : ψ p ∈ sdLine (⟦coordElem j (α j b)⟧ : DiagSpace T k) i := by
      rw [← hα j b, ← hψ_line_all q₂ i]; exact ⟨p, hp2, rfl⟩
    rw [sdLine_mk] at hψp1 hψp2
    obtain ⟨c, hc⟩ := hψp1
    obtain ⟨d', hd'⟩ := hψp2
    rw [hc, eq_comm, diagSpace_mk_eq_mk_iff] at hd'
    obtain ⟨t₀, ht₀⟩ := hd'
    have heq : ∀ u : Fin k, coordElem i (α i a) u * coordElem j c u =
        (coordElem j (α j b) u * coordElem i d' u) * t₀ := fun u => ht₀ u
    have ha' : α i a ≠ 1 := fun h => ha (hα_inj i (h.trans (hα_one i).symm))
    have hb' : α j b ≠ 1 := fun h => hb (hα_inj j (h.trans (hα_one j).symm))
    obtain ⟨-, hrect⟩ := sd_grid_rectangle_unique_right hk hij ha' hb' heq
    rcases hrect with ⟨-, -, hc_eq, -⟩ | ⟨hji, -, -, -⟩
    · rw [hc, hc_eq]
    · exact absurd hji hij.symm
  -- Step 5: Prove `ψ ⟦x⟧ = ⟦fun u => α u (x u)⟧` for all `x` of weight `≤ k - 2`,
  -- then deduce `α i = α 0` and `α 0 (b * a) = α 0 b * α 0 a` from `sd_mult_table_recovery_right`!
  have hψ_weight_le : ∀ (w : ℕ), w ≤ k - 2 → ∀ x : Fin k → T,
      (Finset.univ.filter fun u => x u ≠ 1).card = w →
      ψ (⟦x⟧ : DiagSpace T k) = ⟦fun u => α u (x u)⟧ := by
    intro w hw x hx_w
    induction w using Nat.strong_induction_on generalizing x with
    | ind w ih =>
      by_cases hw0 : w = 0
      · subst hw0
        have hx1 : x = 1 := funext fun u => by
          by_contra hne
          have hm : u ∈ Finset.univ.filter (fun u => x u ≠ 1) := Finset.mem_filter.2 ⟨Finset.mem_univ u, hne⟩
          rw [Finset.card_eq_zero.1 hx_w] at hm
          simp at hm
        rw [hx1, hψ_1]
        congr 1; funext u; exact (hα_one u).symm
      by_cases hw1 : w = 1
      · subst hw1
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hx_w
        have hx_eq : x = coordElem i (x i) := funext fun u => by
          by_cases hu : u = i
          · subst hu; simp [coordElem_apply_self]
          · simp only [coordElem_apply_ne hu]
            by_contra hne
            have hm : u ∈ ({i} : Finset (Fin k)) := hi ▸ Finset.mem_filter.2 ⟨Finset.mem_univ u, hne⟩
            exact hu (Finset.mem_singleton.1 hm)
        rw [hx_eq, hα i (x i)]
        congr 1; funext u
        by_cases hu : u = i
        · subst hu; simp
        · simp [coordElem_apply_ne hu, hα_one u]
      have hw2 : 2 ≤ w := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ.filter fun u => x u ≠ 1).card)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      let x₁ : Fin k → T := fun u => if u = j then 1 else x u
      let x₂ : Fin k → T := fun u => if u = i then 1 else x u
      have hx₁_card : (Finset.univ.filter fun u => x₁ u ≠ 1).card = w - 1 := by
        have heq : Finset.univ.filter (fun u => x₁ u ≠ 1) =
            (Finset.univ.filter fun u => x u ≠ 1).erase j := by
          ext u; by_cases hu : u = j <;> simp [x₁, hu]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩), hx_w]
      have hx₂_card : (Finset.univ.filter fun u => x₂ u ≠ 1).card = w - 1 := by
        have heq : Finset.univ.filter (fun u => x₂ u ≠ 1) =
            (Finset.univ.filter fun u => x u ≠ 1).erase i := by
          ext u; by_cases hu : u = i <;> simp [x₂, hu]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩), hx_w]
      have hψx₁ := ih (w - 1) (by omega) (by omega) x₁ hx₁_card
      have hψx₂ := ih (w - 1) (by omega) (by omega) x₂ hx₂_card
      have hx_mem1 : (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦x₁⟧ : DiagSpace T k) j := by
        rw [sdLine_mk]; refine ⟨x j, ?_⟩
        congr 1; funext u; by_cases hu : u = j <;> simp [x₁, hu, coordElem]
      have hx_mem2 : (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦x₂⟧ : DiagSpace T k) i := by
        rw [sdLine_mk]; refine ⟨x i, ?_⟩
        congr 1; funext u; by_cases hu : u = i <;> simp [x₂, hu, coordElem]
      have h1 : ψ (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦fun u => α u (x₁ u)⟧ : DiagSpace T k) j := by
        rw [← hψx₁, ← hψ_line_all (⟦x₁⟧) j]; exact ⟨⟦x⟧, hx_mem1, rfl⟩
      have h2 : ψ (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦fun u => α u (x₂ u)⟧ : DiagSpace T k) i := by
        rw [← hψx₂, ← hψ_line_all (⟦x₂⟧) i]; exact ⟨⟦x⟧, hx_mem2, rfl⟩
      rw [sdLine_mk] at h1 h2
      obtain ⟨c, hc⟩ := h1
      obtain ⟨d', hd'⟩ := h2
      rw [hc, diagSpace_mk_eq_mk_iff] at hd'
      obtain ⟨t₀, ht₀⟩ := hd'
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin k, x u₀ = 1 := by
        have hlt : (Finset.univ.filter fun u => x u ≠ 1).card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hu₀
        exact ⟨u₀, hu₀⟩
      have hu₀i : u₀ ≠ i := fun h => hi (h ▸ hu₀)
      have hu₀j : u₀ ≠ j := fun h => hj (h ▸ hu₀)
      have ht1 : t₀ = 1 := by
        have h := ht₀ u₀
        simp [x₁, x₂, hu₀, hu₀i, hu₀j, hα_one, coordElem_apply_ne hu₀i, coordElem_apply_ne hu₀j] at h
        exact h.symm
      have hc_eq : c = α j (x j) := by
        have h := ht₀ j
        simp [x₁, x₂, hij.symm, ht1, hα_one, coordElem_apply_self, coordElem_apply_ne hij.symm] at h
        exact h.symm
      rw [hc, hc_eq]
      congr 1; funext u
      by_cases hu : u = j
      · subst hu; simp [x₁, hα_one]
      · simp [x₁, hu, coordElem_apply_ne hu]
  -- Also extend `ψ ⟦x⟧ = ⟦fun u => α u (x u)⟧` to weight `k - 1` when `∃ u₀, x u₀ = 1`:
  have hψ_w_k1 : ∀ x : Fin k → T, (∃ u₀ : Fin k, x u₀ = 1) →
      ψ (⟦x⟧ : DiagSpace T k) = ⟦fun u => α u (x u)⟧ := by
    intro x ⟨u₀, hu₀⟩
    set S := Finset.univ.filter fun u => x u ≠ 1
    by_cases hle : S.card ≤ k - 2
    · exact hψ_weight_le S.card hle x rfl
    · have hu₀_nmem : u₀ ∉ S := by simp [S, hu₀]
      have hcard_le : S.card ≤ k - 1 := by
        have hsub : S ⊆ Finset.univ.erase u₀ := fun u hu => Finset.mem_erase.2 ⟨fun h => hu₀_nmem (h ▸ hu), Finset.mem_univ _⟩
        calc S.card ≤ (Finset.univ.erase u₀ : Finset (Fin k)).card := Finset.card_le_card hsub
          _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hSk1 : S.card = k - 1 := by omega
      have hSequ : S = Finset.univ.erase u₀ := Finset.eq_of_subset_of_card_le
        (fun u hu => Finset.mem_erase.2 ⟨fun h => hu₀_nmem (h ▸ hu), Finset.mem_univ _⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
      have huc : 2 ≤ S.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      let x₁ : Fin k → T := fun u => if u = j then 1 else x u
      let x₂ : Fin k → T := fun u => if u = i then 1 else x u
      have hx₁_card : (Finset.univ.filter fun u => x₁ u ≠ 1).card = S.card - 1 := by
        have heq : Finset.univ.filter (fun u => x₁ u ≠ 1) = S.erase j := by
          ext u; by_cases hu : u = j <;> simp [x₁, S, hu]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)]
      have hx₂_card : (Finset.univ.filter fun u => x₂ u ≠ 1).card = S.card - 1 := by
        have heq : Finset.univ.filter (fun u => x₂ u ≠ 1) = S.erase i := by
          ext u; by_cases hu : u = i <;> simp [x₂, S, hu]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)]
      have hψx₁ := hψ_weight_le (S.card - 1) (by omega) x₁ hx₁_card
      have hψx₂ := hψ_weight_le (S.card - 1) (by omega) x₂ hx₂_card
      have hx_mem1 : (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦x₁⟧ : DiagSpace T k) j := by
        rw [sdLine_mk]; refine ⟨x j, ?_⟩
        congr 1; funext u; by_cases hu : u = j <;> simp [x₁, hu, coordElem]
      have hx_mem2 : (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦x₂⟧ : DiagSpace T k) i := by
        rw [sdLine_mk]; refine ⟨x i, ?_⟩
        congr 1; funext u; by_cases hu : u = i <;> simp [x₂, hu, coordElem]
      have h1 : ψ (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦fun u => α u (x₁ u)⟧ : DiagSpace T k) j := by
        rw [← hψx₁, ← hψ_line_all (⟦x₁⟧) j]; exact ⟨⟦x⟧, hx_mem1, rfl⟩
      have h2 : ψ (⟦x⟧ : DiagSpace T k) ∈ sdLine (⟦fun u => α u (x₂ u)⟧ : DiagSpace T k) i := by
        rw [← hψx₂, ← hψ_line_all (⟦x₂⟧) i]; exact ⟨⟦x⟧, hx_mem2, rfl⟩
      rw [sdLine_mk] at h1 h2
      obtain ⟨c, hc⟩ := h1
      obtain ⟨d', hd'⟩ := h2
      rw [hc, diagSpace_mk_eq_mk_iff] at hd'
      obtain ⟨t₀, ht₀⟩ := hd'
      have hu₀i : u₀ ≠ i := fun h => hi (h ▸ hu₀)
      have hu₀j : u₀ ≠ j := fun h => hj (h ▸ hu₀)
      have ht1 : t₀ = 1 := by
        have h := ht₀ u₀
        simp [x₁, x₂, hu₀, hu₀i, hu₀j, hα_one, coordElem_apply_ne hu₀i, coordElem_apply_ne hu₀j] at h
        exact h.symm
      have hc_eq : c = α j (x j) := by
        have h := ht₀ j
        simp [x₁, x₂, hij.symm, ht1, hα_one, coordElem_apply_self, coordElem_apply_ne hij.symm] at h
        exact h.symm
      rw [hc, hc_eq]
      congr 1; funext u
      by_cases hu : u = j
      · subst hu; simp [x₁, hα_one]
      · simp [x₁, hu, coordElem_apply_ne hu]
  -- Now compare `⟦(a⁻¹, b, 1, ..., 1)⟧ = ⟦(1, b * a, a, ..., a)⟧`!
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hα_const_and_mul : (∀ (u : Fin k) (a : T), u ≠ i0 → u ≠ i1 → α u a = α i2 a) ∧
      (∀ (a b : T), α i1 (b * a) = α i1 b * α i2 a) ∧
      (∀ (a : T), α i0 a⁻¹ = (α i2 a)⁻¹) ∧
      (∀ (a : T), α i1 a = α i2 a) := by
    have hmain : ∀ a b : T,
        let z : Fin k → T := fun u => (if u.val = 1 then b else 1) * coordElem i0 a⁻¹ u
        let z' : Fin k → T := fun u => z u * a
        (⟦fun u => α u (z u)⟧ : DiagSpace T k) = ⟦fun u => α u (z' u)⟧ := by
      intro a b z z'
      have hz_eq : (⟦z⟧ : DiagSpace T k) = ⟦z'⟧ := by
        rw [diagSpace_mk_eq_mk_iff]; exact ⟨a, fun _ => rfl⟩
      have h1 := hψ_w_k1 z ⟨i2, by simp [z, i2, coordElem_apply_ne (Ne.symm h02)]⟩
      have h2 := hψ_w_k1 z' ⟨i0, by simp [z', z, coordElem_apply_self]⟩
      rw [← h1, ← h2, hz_eq]
    have h1 : ∀ u : Fin k, u ≠ i0 → u ≠ i1 → ∀ a : T, α u a = α i2 a := by
      intro u hu0 hu1 a
      have hm := hmain a 1
      rw [diagSpace_mk_eq_mk_iff] at hm
      obtain ⟨d, hd⟩ := hm
      have h2 := hd i2
      have hu' := hd u
      have hu1' : u.val ≠ 1 := fun h => hu1 (Fin.ext h)
      have h2val : i2.val ≠ 1 := by simp [i2]
      dsimp only at h2 hu'
      simp only [h2val, ↓reduceIte, hu1', coordElem_apply_ne (Ne.symm h02),
        coordElem_apply_ne hu0, one_mul, mul_one, hα_one] at h2 hu'
      exact hu'.trans h2.symm
    have h23 : ∀ a b : T, α i1 (b * a) = α i1 b * α i2 a ∧ α i0 a⁻¹ = (α i2 a)⁻¹ := by
      intro a b
      have hm := hmain a b
      rw [diagSpace_mk_eq_mk_iff] at hm
      obtain ⟨d, hd⟩ := hm
      have h_i2 := hd i2
      have h_i0 := hd i0
      have h_i1 := hd i1
      dsimp only at h_i2 h_i0 h_i1
      have h2val : i2.val ≠ 1 := by simp [i2]
      have h0val : i0.val ≠ 1 := by simp [i0]
      have h1val : i1.val = 1 := rfl
      simp only [h2val, h0val, h1val, ↓reduceIte, coordElem_apply_ne (Ne.symm h02),
        coordElem_apply_ne (Ne.symm h01), coordElem_apply_self,
        one_mul, mul_one, inv_mul_cancel, hα_one] at h_i2 h_i0 h_i1
      have hd_eq : d = α i2 a := h_i2.symm
      rw [hd_eq] at h_i0 h_i1
      exact ⟨h_i1, eq_inv_of_mul_eq_one_left h_i0.symm⟩
    have h4 : ∀ a : T, α i1 a = α i2 a := fun a => by
      have := (h23 a 1).1
      simpa [hα_one] using this
    exact ⟨fun u a hu0 hu1 => h1 u hu0 hu1 a, fun a b => (h23 a b).1, fun a => (h23 a 1).2, h4⟩
  -- Symmetrize `(0, 1)` -> `(1, 0)` to get `α i0 = α i2` too!
  have hα0_eq : ∀ a : T, α i0 a = α i2 a := by
    have hsym : ∀ a : T,
        let z : Fin k → T := fun u => coordElem i1 a⁻¹ u
        let z' : Fin k → T := fun u => z u * a
        (⟦fun u => α u (z u)⟧ : DiagSpace T k) = ⟦fun u => α u (z' u)⟧ := by
      intro a z z'
      have hz_eq : (⟦z⟧ : DiagSpace T k) = ⟦z'⟧ := by
        rw [diagSpace_mk_eq_mk_iff]; exact ⟨a, fun _ => rfl⟩
      have h1 := hψ_w_k1 z ⟨i2, by simp [z, coordElem_apply_ne (Ne.symm h12)]⟩
      have h2 := hψ_w_k1 z' ⟨i1, by simp [z', z, coordElem_apply_self]⟩
      rw [← h1, ← h2, hz_eq]
    intro a
    have hm := hsym a
    rw [diagSpace_mk_eq_mk_iff] at hm
    obtain ⟨d, hd⟩ := hm
    have h_i2 := hd i2
    have h_i0 := hd i0
    dsimp only at h_i2 h_i0
    simp only [coordElem_apply_ne (Ne.symm h12), coordElem_apply_ne h01, hα_one, one_mul] at h_i2 h_i0
    exact h_i0.trans h_i2.symm
  have hα_all : ∀ (u : Fin k) (a : T), α u a = α i2 a := by
    intro u a
    by_cases hu0 : u = i0
    · subst hu0; exact hα0_eq a
    · by_cases hu1 : u = i1
      · subst hu1; exact hα_const_and_mul.2.2.2 a
      · exact hα_const_and_mul.1 u a hu0 hu1
  have hβ_mul : ∀ a b : T, α i2 (a * b) = α i2 a * α i2 b := by
    intro a b
    have h := hα_const_and_mul.2.1 b a
    rwa [hα_const_and_mul.2.2.2, hα_const_and_mul.2.2.2] at h
  let β : T ≃* T :=
    { toFun := α i2
      invFun := Equiv.ofBijective (α i2) ⟨hα_inj i2, hα_surj i2⟩ |>.symm
      left_inv := (Equiv.ofBijective (α i2) ⟨hα_inj i2, hα_surj i2⟩).left_inv
      right_inv := (Equiv.ofBijective (α i2) ⟨hα_inj i2, hα_surj i2⟩).right_inv
      map_mul' := hβ_mul }
  have hψ_eq : ψ = sdPerm (1 : Fin k → T) β 1 := by
    ext q
    induction q using Quotient.inductionOn with
    | h x =>
      let i_fix : Fin k := ⟨0, by omega⟩
      let x' : Fin k → T := fun u => x u * (x i_fix)⁻¹
      have hx' : (⟦x⟧ : DiagSpace T k) = ⟦x'⟧ := by
        rw [diagSpace_mk_eq_mk_iff]; exact ⟨(x i_fix)⁻¹, fun _ => rfl⟩
      conv_lhs => rw [hx', hψ_w_k1 x' ⟨i_fix, by simp [x']⟩]
      rw [sdPerm_mk, diagSpace_mk_eq_mk_iff]
      refine ⟨β (x i_fix), fun u => ?_⟩
      simp only [_root_.inv_one, Perm.one_apply, Pi.one_apply, one_mul, hα_all u (x' u)]
      change β (x u) = β (x u * (x i_fix)⁻¹) * β (x i_fix)
      rw [← map_mul]
      simp
  -- Undo `ψ = g₂ * g₁ * φ`
  have hφ_eq : φ = g₁⁻¹ * g₂⁻¹ * sdPerm 1 β 1 := by
    rw [← hψ_eq]
    dsimp only [ψ, φ₁]
    group
  rw [hφ_eq]
  exact (sdTop T k).mul_mem ((sdTop T k).mul_mem ((sdTop T k).inv_mem hg₁_top)
    ((sdTop T k).inv_mem hg₂_top)) ⟨1, β, 1, rfl⟩

end SDGeometry

/-! ## 4. Normal Core Closure, Generating-Pair Orbit `sdOGenSet`, and Foliations -/

section SDInvariants

/-- Every element of `sdSocle T k` is generated by single-coordinate shifts `coordElem i t₁`,
`coordElem i t₂` whenever `Subgroup.closure {t₁, t₂} = ⊤`. -/
theorem sd_socle_eq_closure_coordGens {T : Type*} [Group T] {k : ℕ} (t₁ t₂ : T)
    (hgen : Subgroup.closure {t₁, t₂} = ⊤) :
    sdSocle T k = Subgroup.closure
      ({g | ∃ i : Fin k, g = sdPerm (coordElem i t₁) (MulEquiv.refl T) 1} ∪
       {g | ∃ i : Fin k, g = sdPerm (coordElem i t₂) (MulEquiv.refl T) 1}) := by
  let S := Subgroup.closure
    ({g | ∃ i : Fin k, g = sdPerm (coordElem i t₁) (MulEquiv.refl T) 1} ∪
     {g | ∃ i : Fin k, g = sdPerm (coordElem i t₂) (MulEquiv.refl T) 1})
  apply le_antisymm
  · have hcoord : ∀ (i : Fin k) (a : T), sdPerm (coordElem i a) (MulEquiv.refl T) 1 ∈ S := by
      intro i a
      have ha : a ∈ Subgroup.closure {t₁, t₂} := by rw [hgen]; exact Subgroup.mem_top a
      induction ha using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
        · exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
      | one =>
        have h1 : sdPerm (coordElem i (1 : T)) (MulEquiv.refl T) 1 = 1 := by
          ext q; induction q using Quotient.inductionOn with | h x => simp [sdPerm_mk]
        rw [h1]; exact S.one_mem
      | mul x y _ _ ihx ihy =>
        have hm : sdPerm (coordElem i (x * y)) (MulEquiv.refl T) 1 =
            sdPerm (coordElem i x) (MulEquiv.refl T) 1 * sdPerm (coordElem i y) (MulEquiv.refl T) 1 := by
          rw [sdPerm_mul]
          congr 1
          funext u; by_cases hu : u = i <;> simp [coordElem, hu]
        rw [hm]; exact S.mul_mem ihx ihy
      | inv x _ ihx =>
        have hi : sdPerm (coordElem i x⁻¹) (MulEquiv.refl T) 1 =
            (sdPerm (coordElem i x) (MulEquiv.refl T) 1)⁻¹ := by
          rw [sdPerm_inv]; congr 1
          funext u; by_cases hu : u = i <;> simp [coordElem, hu]
        rw [hi]; exact S.inv_mem ihx
    rintro g ⟨s, rfl⟩
    suffices hfin : ∀ (U : Finset (Fin k)) (s' : Fin k → T), (∀ u ∉ U, s' u = 1) →
        sdPerm s' (MulEquiv.refl T) 1 ∈ S by
      exact hfin Finset.univ s (fun _ h => absurd (Finset.mem_univ _) h)
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro s' hs'
      have h1 : sdPerm s' (MulEquiv.refl T) 1 = 1 := by
        ext q; induction q using Quotient.inductionOn with
        | h x =>
          simp only [sdPerm_mk, MulEquiv.refl_apply, Perm.one_apply, _root_.inv_one]
          congr 1; funext u; simp [hs' u (Finset.notMem_empty u)]
      rw [h1]; exact S.one_mem
    | @insert i U hi ih =>
      intro s' hs'
      let s'' : Fin k → T := fun u => if u = i then 1 else s' u
      have hs'' : ∀ u ∉ U, s'' u = 1 := fun u hu => by
        by_cases hui : u = i
        · simp [s'', hui]
        · simp [s'', hui, hs' u (by simp [Finset.mem_insert, hui, hu])]
      have hprod : sdPerm (coordElem i (s' i)) (MulEquiv.refl T) 1 *
          sdPerm s'' (MulEquiv.refl T) 1 = sdPerm s' (MulEquiv.refl T) 1 := by
        rw [sdPerm_mul]
        congr 1
        funext u; by_cases hu : u = i <;> simp [s'', coordElem, hu]
      rw [← hprod]
      exact S.mul_mem (hcoord i (s' i)) (ih s'' hs'')
  · rw [Subgroup.closure_le]
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨coordElem i t₁, rfl⟩
    · exact ⟨coordElem i t₂, rfl⟩

/-- `sdNormalCore T k` is generated by the coordinate generators `coordElem i t₁`,
`coordElem i t₂` and the 3-cycles `(threeCyclesL k)` acting on coordinates (`k ≥ 3`). -/
theorem sd_normalCore_eq_closure {T : Type*} [Group T] {k : ℕ} (t₁ t₂ : T)
    (hgen : Subgroup.closure {t₁, t₂} = ⊤) :
    sdNormalCore T k = Subgroup.closure
      ({g | ∃ i : Fin k, g = sdPerm (coordElem i t₁) (MulEquiv.refl T) 1} ∪
       {g | ∃ i : Fin k, g = sdPerm (coordElem i t₂) (MulEquiv.refl T) 1} ∪
       {g | ∃ τ ∈ threeCyclesL k, g = sdPerm 1 (MulEquiv.refl T) τ}) := by
  let S := Subgroup.closure
    ({g | ∃ i : Fin k, g = sdPerm (coordElem i t₁) (MulEquiv.refl T) 1} ∪
     {g | ∃ i : Fin k, g = sdPerm (coordElem i t₂) (MulEquiv.refl T) 1} ∪
     {g | ∃ τ ∈ threeCyclesL k, g = sdPerm 1 (MulEquiv.refl T) τ})
  apply le_antisymm
  · have hsoc : sdSocle T k ≤ S := by
      rw [sd_socle_eq_closure_coordGens t₁ t₂ hgen, Subgroup.closure_le]
      rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    have halt : ∀ τ ∈ alternatingGroup (Fin k), sdPerm 1 (MulEquiv.refl T) τ ∈ S := by
      have hcl : alternatingGroup (Fin k) = Subgroup.closure {σ : Perm (Fin k) | σ.IsThreeCycle} :=
        (Equiv.Perm.closure_three_cycles_eq_alternating (α := Fin k)).symm
      suffices h : ∀ τ ∈ Subgroup.closure {σ : Perm (Fin k) | σ.IsThreeCycle},
          sdPerm 1 (MulEquiv.refl T) τ ∈ S from fun τ hτ => h τ (hcl ▸ hτ)
      intro τ hτ'
      induction hτ' using Subgroup.closure_induction with
      | mem σ hσ =>
        exact Subgroup.subset_closure (Or.inr ⟨σ, mem_threeCyclesL.2 hσ, rfl⟩)
      | one =>
        have h1 : sdPerm (1 : Fin k → T) (MulEquiv.refl T) 1 = 1 := by
          ext q; induction q using Quotient.inductionOn with | h x => simp
        rw [h1]; exact S.one_mem
      | mul σ₁ σ₂ _ _ ih₁ ih₂ =>
        have hm : sdPerm (1 : Fin k → T) (MulEquiv.refl T) (σ₁ * σ₂) =
            sdPerm 1 (MulEquiv.refl T) σ₁ * sdPerm 1 (MulEquiv.refl T) σ₂ := by
          rw [sdPerm_mul]; congr 1; funext u; simp
        rw [hm]; exact S.mul_mem ih₁ ih₂
      | inv σ _ ih =>
        have hi : sdPerm (1 : Fin k → T) (MulEquiv.refl T) σ⁻¹ =
            (sdPerm (1 : Fin k → T) (MulEquiv.refl T) σ)⁻¹ := by
          rw [sdPerm_inv]; congr 1; funext u; simp
        rw [hi]; exact S.inv_mem ih
    rintro g ⟨s, σ, hσ, rfl⟩
    have hprod : sdPerm s (MulEquiv.refl T) 1 * sdPerm 1 (MulEquiv.refl T) σ =
        sdPerm s (MulEquiv.refl T) σ := by
      rw [sdPerm_mul]; congr 1; funext u; simp
    rw [← hprod]
    exact S.mul_mem (hsoc ⟨s, rfl⟩) (halt σ hσ)
  · rw [Subgroup.closure_le]
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨τ, hτ, rfl⟩)
    · exact ⟨coordElem i t₁, 1, (alternatingGroup (Fin k)).one_mem, rfl⟩
    · exact ⟨coordElem i t₂, 1, (alternatingGroup (Fin k)).one_mem, rfl⟩
    · exact ⟨1, τ, (mem_threeCyclesL.1 hτ).mem_alternatingGroup, rfl⟩

/-- The `sdNormalCore`-invariant generating-pair triple set `O_α` (`O_gen` when `α = id`),
permuted regularly by `Out(T) = Aut(T) / Inn(T)` (`|O_α| = |DiagSpace T k| * k * |T|`). -/
def sdOGenSet (T : Type*) [Group T] (k : ℕ) (t₁ t₂ : T) (α : MulAut T) :
    Set (Fin 3 → DiagSpace T k) :=
  {v | ∃ (x : Fin k → T) (i : Fin k) (a : T),
    v 0 = ⟦x⟧ ∧
    v 1 = ⟦fun u => x u * coordElem i (α (a⁻¹ * t₁ * a)) u⟧ ∧
    v 2 = ⟦fun u => x u * coordElem i (α (a⁻¹ * t₂ * a)) u⟧}

theorem sd_perm_sdOGenSet {T : Type*} [Group T] {k : ℕ} (t₁ t₂ : T) (α β : MulAut T)
    (t : Fin k → T) (τ : Perm (Fin k)) (v : Fin 3 → DiagSpace T k) :
    (fun r => sdPerm t β τ (v r)) ∈ sdOGenSet T k t₁ t₂ (β * α) ↔
      v ∈ sdOGenSet T k t₁ t₂ α := by
  constructor
  · rintro ⟨y, j, b, hv0, hv1, hv2⟩
    -- Apply `(sdPerm t β τ)⁻¹ = sdPerm (fun u => β.symm (t (τ u))⁻¹) β.symm τ⁻¹`
    have h0 : v 0 = (sdPerm t β τ)⁻¹ (⟦y⟧) := by rw [← hv0]; exact ((sdPerm t β τ).left_inv _).symm
    have h1 : v 1 = (sdPerm t β τ)⁻¹ (⟦fun u => y u * coordElem j ((β * α) (b⁻¹ * t₁ * b)) u⟧) := by
      rw [← hv1]; exact ((sdPerm t β τ).left_inv _).symm
    have h2 : v 2 = (sdPerm t β τ)⁻¹ (⟦fun u => y u * coordElem j ((β * α) (b⁻¹ * t₂ * b)) u⟧) := by
      rw [← hv2]; exact ((sdPerm t β τ).left_inv _).symm
    rw [sdPerm_inv, sdPerm_mk] at h0 h1 h2
    simp only [inv_inv] at h0 h1 h2
    have hβ : ∀ z : T, β.symm ((β * α) z) = α z := fun z => β.symm_apply_apply (α z)
    refine ⟨fun u => β.symm (t (τ u))⁻¹ * β.symm (y (τ u)), τ⁻¹ j, b, h0, ?_, ?_⟩
    · rw [h1]; congr 1; funext u
      by_cases hu : u = τ⁻¹ j
      · rw [hu]
        have hτu : τ (τ⁻¹ j) = j := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        simp only [hτu, coordElem_apply_self]
        rw [map_mul, hβ, ← mul_assoc]
      · have hτu : τ u ≠ j := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
        simp only [Equiv.Perm.inv_def] at hu hτu ⊢
        simp [coordElem_apply_ne hu, coordElem_apply_ne hτu]
    · rw [h2]; congr 1; funext u
      by_cases hu : u = τ⁻¹ j
      · rw [hu]
        have hτu : τ (τ⁻¹ j) = j := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        simp only [hτu, coordElem_apply_self]
        rw [map_mul, hβ, ← mul_assoc]
      · have hτu : τ u ≠ j := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
        simp only [Equiv.Perm.inv_def] at hu hτu ⊢
        simp [coordElem_apply_ne hu, coordElem_apply_ne hτu]
  · rintro ⟨x, i, a, hv0, hv1, hv2⟩
    refine ⟨fun u => t u * β (x (τ⁻¹ u)), τ i, a, ?_, ?_, ?_⟩
    · dsimp only; rw [hv0, sdPerm_mk]
    · dsimp only; rw [hv1, sdPerm_mk]
      congr 1; funext u
      by_cases hu : u = τ i
      · rw [hu]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, coordElem_apply_self, map_mul, mul_assoc]
        rfl
      · have hτu : τ⁻¹ u ≠ i := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
        simp only [Equiv.Perm.inv_def] at hτu ⊢
        simp [coordElem_apply_ne hu, coordElem_apply_ne hτu]
    · dsimp only; rw [hv2, sdPerm_mk]
      congr 1; funext u
      by_cases hu : u = τ i
      · rw [hu]
        simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, coordElem_apply_self, map_mul, mul_assoc]
        rfl
      · have hτu : τ⁻¹ u ≠ i := fun h => hu (by rw [← h, Equiv.Perm.inv_def, Equiv.apply_symm_apply])
        simp only [Equiv.Perm.inv_def] at hτu ⊢
        simp [coordElem_apply_ne hu, coordElem_apply_ne hτu]

theorem sd_stab_sdOGenSet_eq {T : Type*} [Group T] [Nontrivial T] {k : ℕ} (hk : 3 ≤ k)
    {t₁ t₂ : T} (hgen : Subgroup.closure {t₁, t₂} = ⊤)
    (α₁ α₂ : MulAut T) :
    (sdOGenSet T k t₁ t₂ α₁ = sdOGenSet T k t₁ t₂ α₂) ↔
      (QuotientGroup.mk α₁ : MulAut T ⧸ innAut T) = QuotientGroup.mk α₂ := by
  constructor
  · intro heq
    let i0 : Fin k := ⟨0, by omega⟩
    let v : Fin 3 → DiagSpace T k := fun r =>
      if r = 0 then ⟦1⟧ else if r = 1 then ⟦coordElem i0 (α₁ t₁)⟧ else ⟦coordElem i0 (α₁ t₂)⟧
    have hv1 : v ∈ sdOGenSet T k t₁ t₂ α₁ :=
      ⟨1, i0, 1, rfl, by simp [v], by simp [v]⟩
    have hv2 : v ∈ sdOGenSet T k t₁ t₂ α₂ := heq ▸ hv1
    obtain ⟨x, j, a, h0, h1, h2⟩ := hv2
    dsimp only [v] at h0 h1 h2
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    change (⟦1⟧ : DiagSpace T k) = ⟦x⟧ at h0
    rw [diagSpace_mk_eq_mk_iff] at h0
    obtain ⟨d, hd⟩ := h0
    have hxd : ∀ u, x u = d := fun u => by simpa using hd u
    have h1' : (⟦coordElem i0 (α₁ t₁)⟧ : DiagSpace T k) =
        ⟦coordElem j (d * α₂ (a⁻¹ * t₁ * a) * d⁻¹)⟧ := by
      rw [h1, diagSpace_mk_eq_mk_iff]
      refine ⟨d⁻¹, fun u => ?_⟩
      by_cases hu : u = j
      · subst hu; simp [hxd, coordElem_apply_self, mul_assoc]
      · simp [hxd, coordElem_apply_ne hu, mul_assoc]
    have h2' : (⟦coordElem i0 (α₁ t₂)⟧ : DiagSpace T k) =
        ⟦coordElem j (d * α₂ (a⁻¹ * t₂ * a) * d⁻¹)⟧ := by
      rw [h2, diagSpace_mk_eq_mk_iff]
      refine ⟨d⁻¹, fun u => ?_⟩
      by_cases hu : u = j
      · subst hu; simp [hxd, coordElem_apply_self, mul_assoc]
      · simp [hxd, coordElem_apply_ne hu, mul_assoc]
    have ht1_ne : α₁ t₁ ≠ 1 ∨ α₁ t₂ ≠ 1 := by
      by_contra hboth
      push Not at hboth
      have ht1 : t₁ = 1 := α₁.injective (hboth.1.trans (map_one α₁).symm)
      have ht2 : t₂ = 1 := α₁.injective (hboth.2.trans (map_one α₁).symm)
      have htriv : Subgroup.closure ({t₁, t₂} : Set T) = ⊥ := by
        rw [ht1, ht2]; simp
      rw [hgen] at htriv
      obtain ⟨c, hc⟩ := exists_ne (1 : T)
      have : c ∈ (⊥ : Subgroup T) := htriv ▸ Subgroup.mem_top c
      exact hc (Subgroup.mem_bot.1 this)
    have hji : j = i0 := by
      rcases ht1_ne with hne | hne
      · have hq_ne : (⟦coordElem i0 (α₁ t₁)⟧ : DiagSpace T k) ≠ ⟦1⟧ := fun h =>
          hne (sdLine_inj_coord_one (by omega) i0 (h.trans (congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (coordElem_one i0).symm)))
        refine (sdLine_eq_of_mem_ne (by omega) hq_ne.symm ?_ ?_).symm
        · rw [sdLine_mk]; exact ⟨α₁ t₁, by congr 1; funext u; simp⟩
        · rw [h1', sdLine_mk]; exact ⟨d * α₂ (a⁻¹ * t₁ * a) * d⁻¹, by congr 1; funext u; simp⟩
      · have hq_ne : (⟦coordElem i0 (α₁ t₂)⟧ : DiagSpace T k) ≠ ⟦1⟧ := fun h =>
          hne (sdLine_inj_coord_one (by omega) i0 (h.trans (congrArg (fun f => (⟦f⟧ : DiagSpace T k)) (coordElem_one i0).symm)))
        refine (sdLine_eq_of_mem_ne (by omega) hq_ne.symm ?_ ?_).symm
        · rw [sdLine_mk]; exact ⟨α₁ t₂, by congr 1; funext u; simp⟩
        · rw [h2', sdLine_mk]; exact ⟨d * α₂ (a⁻¹ * t₂ * a) * d⁻¹, by congr 1; funext u; simp⟩
    subst hji
    have he1 := sdLine_inj_coord_one (by omega) i0 h1'
    have he2 := sdLine_inj_coord_one (by omega) i0 h2'
    let γ : MulAut T := α₁⁻¹ * α₂
    let c₀ : T := α₁.symm (d * (α₂ a)⁻¹)
    have hconj : ∀ t₀ : T, α₁ t₀ = d * α₂ (a⁻¹ * t₀ * a) * d⁻¹ → γ t₀ = c₀⁻¹ * t₀ * c₀ := by
      intro t₀ ht₀
      have h1 : α₁ t₀ = (d * (α₂ a)⁻¹) * α₂ t₀ * (d * (α₂ a)⁻¹)⁻¹ := by
        have ha2 : α₂ (a⁻¹ * t₀ * a) = (α₂ a)⁻¹ * α₂ t₀ * α₂ a := by simp [map_mul, map_inv]
        rw [ha2] at ht₀
        simpa [mul_assoc, mul_inv_rev] using ht₀
      have h2 := congrArg α₁.symm h1
      simp only [MulEquiv.symm_apply_apply, map_mul, map_inv] at h2
      have h3 : t₀ = c₀ * γ t₀ * c₀⁻¹ := by simpa [c₀, γ] using h2
      have h4 := congrArg (fun z => c₀⁻¹ * z * c₀) h3
      simpa [mul_assoc] using h4.symm
    obtain ⟨c, hc⟩ := (sd_generating_pair_stab hgen γ).1
      ⟨c₀, hconj t₁ he1, hconj t₂ he2⟩
    have hmem : α₁⁻¹ * α₂ ∈ innAut T := ⟨c⁻¹, by
      ext x
      change c⁻¹ * x * (c⁻¹)⁻¹ = γ x
      simpa using (hc x).symm⟩
    exact QuotientGroup.eq.2 hmem
  · intro hq
    rw [QuotientGroup.eq] at hq
    obtain ⟨d, hd⟩ := hq
    have hα₂ : α₂ = α₁ * innAutHom T d := by
      calc α₂ = α₁ * (α₁⁻¹ * α₂) := by group
        _ = α₁ * innAutHom T d := by rw [hd]
    ext v
    have hiff : ∀ (β₁ β₂ : MulAut T), (∃ c, β₂ = β₁ * innAutHom T c) →
        v ∈ sdOGenSet T k t₁ t₂ β₁ → v ∈ sdOGenSet T k t₁ t₂ β₂ := by
      rintro β₁ β₂ ⟨c, rfl⟩ ⟨x, i, a, h0, h1, h2⟩
      refine ⟨x, i, a * c, h0, ?_, ?_⟩
      · rw [h1]; congr 1; funext u
        by_cases hu : u = i
        · subst hu
          simp only [coordElem_apply_self]
          have hconj : β₁ (a⁻¹ * t₁ * a) = (β₁ * innAutHom T c) ((a * c)⁻¹ * t₁ * (a * c)) := by
            simp [innAutHom, mul_assoc]
          rw [hconj]
        · simp [coordElem_apply_ne hu]
      · rw [h2]; congr 1; funext u
        by_cases hu : u = i
        · subst hu
          simp only [coordElem_apply_self]
          have hconj : β₁ (a⁻¹ * t₂ * a) = (β₁ * innAutHom T c) ((a * c)⁻¹ * t₂ * (a * c)) := by
            simp [innAutHom, mul_assoc]
          rw [hconj]
        · simp [coordElem_apply_ne hu]
    exact ⟨hiff α₁ α₂ ⟨d, hα₂⟩, hiff α₂ α₁ ⟨d⁻¹, by
      have : α₁ = α₂ * innAutHom T d⁻¹ := by
        rw [hα₂, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
      exact this⟩⟩

/-- The coordinate foliation `F_i` of distinct pairs lying on a common `i`-line. -/
def sdFoliationSet (T : Type*) [Group T] (k : ℕ) (i : Fin k) :
    Set (Fin 2 → DiagSpace T k) :=
  {v | v 0 ≠ v 1 ∧ v 1 ∈ sdLine (v 0) i}

theorem sd_perm_sdFoliationSet {T : Type*} [Group T] {k : ℕ} (t : Fin k → T) (α : T ≃* T)
    (τ : Perm (Fin k)) (i : Fin k) (v : Fin 2 → DiagSpace T k) :
    (fun r => sdPerm t α τ (v r)) ∈ sdFoliationSet T k (τ i) ↔
      v ∈ sdFoliationSet T k i := by
  simp only [sdFoliationSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h => hne (congrArg _ h), ?_⟩
    rw [← sdPerm_maps_sdLine t α τ (v 0) i] at hmem
    obtain ⟨w, hw, hwv⟩ := hmem
    rwa [← (sdPerm t α τ).injective hwv]
  · rintro ⟨hne, hmem⟩
    refine ⟨fun h => hne ((sdPerm t α τ).injective h), ?_⟩
    rw [← sdPerm_maps_sdLine t α τ (v 0) i]
    exact ⟨v 1, hmem, rfl⟩

theorem sd_foliation_disjoint {T : Type*} [Group T] {k : ℕ} (hk : 3 ≤ k) {i j : Fin k}
    (hij : i ≠ j) : Disjoint (sdFoliationSet T k i) (sdFoliationSet T k j) := by
  rw [Set.disjoint_left]
  intro v hi hj
  exact hij (sdLine_eq_of_mem_ne hk hi.1 hi.2 hj.2)

end SDInvariants

end

end GaloisGroups.E2E.Primitive

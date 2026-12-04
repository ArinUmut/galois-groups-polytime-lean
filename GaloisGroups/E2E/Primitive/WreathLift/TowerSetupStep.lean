import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.TowerSetupNode

/-!
# Maximal subfield-chain tower setup: step validity, full tower specification, and cost

This module completes the specification of `buildTowerP` (`Full_B_Algorithm.md` §1.1) on top of
`TowerSetupBase` and `TowerSetupNode`, exporting the complete Wave 2 tower API:

1. `buildTowerStepP_spec`: given consecutive valid nodes `base`, `top` whose subfields satisfy
   `F_i(α_x) ⋖ F_{i+1}(α_x)` for all `x`, `buildTowerStepP` returns `some step` satisfying
   `TowerStepValid f a ℓ step` (bijective refinement coordinates, valid base fields `F_c`, monic
   irreducible **primitive** relative minimal polynomials `h_c ∈ F_c[X]`, root approximations
   `relApprox c`, and surjective fiber Galois correspondence).
2. `buildTowerP_spec`: on any `GoodInput f a ℓ` (`0 < f.natDegree`), under `Level0Spec O`,
   `buildTowerP f a` returns `some tower` satisfying `TowerValid f a ℓ tower` with
   `tower.steps.length ≤ Nat.log 2 f.natDegree`.
3. `TowerStepSizeBound` and `buildTowerP_cost`: under `Level0Spec O` and `AnsSizeBound O`,
   `(buildTowerP f a).cost O ≤ K * (inSize f a + 2) ^ K`, and every step `st ∈ tower.steps`
   satisfies a uniform polynomial size bound independent of the layer index (zero height
   compounding).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Step specification (`buildTowerStepP_spec`) -/

section StepSpec

/-- Helper: an automorphism `φ` of `L` fixing `a : L` fixes every element of `ℚ⟮a⟯`. -/
theorem adjoin_fixed_of_eq {L : Type*} [Field L] [Algebra ℚ L]
    (φ : L ≃ₐ[ℚ] L) (a : L) (ha : φ a = a) :
    ∀ z ∈ IntermediateField.adjoin ℚ ({a} : Set L), φ z = z := by
  intro z hz
  have hle : IntermediateField.adjoin ℚ ({a} : Set L) ≤
      IntermediateField.fixedField (Subgroup.closure {φ}) := by
    rw [IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff.1 hw]
    change a ∈ IntermediateField.fixedField (Subgroup.closure {φ})
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem g hg' => rw [Set.mem_singleton_iff.1 hg']; exact ha
    | one => rfl
    | mul x y _ _ hx hy => change x (y a) = a; rw [hy, hx]
    | inv x _ hx =>
      change x.symm a = a
      exact x.symm_apply_eq.2 hx.symm
  have hzF := hle hz
  rw [IntermediateField.mem_fixedField_iff] at hzF
  exact hzF φ (Subgroup.subset_closure rfl)

/-- Helper: `aeval (ℓ x : ℂ) p ∈ rootField (fQ f) ℂ`. -/
theorem aeval_mem_rootField {f : ℤ[X]} (ℓ : Labelling f) (p : ℚ[X])
    (x : Fin f.natDegree) : aeval (ℓ x : ℂ) p ∈ rootField (fQ f) ℂ :=
  (IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (mem_rootField _ ℂ (ℓ x).2)))
    (IntermediateField.algebra_adjoin_le_adjoin ℚ _
      (Polynomial.aeval_mem_adjoin_singleton ℚ (ℓ x : ℂ) (p := p)))

/-- Helper: if `F_b(x) ≤ F_t(x)` for all `x`, then `γ_t(ℓ x) = γ_t(ℓ y)` implies
`γ_b(ℓ x) = γ_b(ℓ y)`. -/
private theorem block_refines_of_field_le {f : ℤ[X]} {ℓ : Labelling f}
    (hm : f.Monic) (hirr : Irreducible f) {γ_b γ_t : List ℚ}
    (hle : ∀ x : Fin f.natDegree,
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_b)} ≤
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)})
    {x y : Fin f.natDegree}
    (hEq : aeval (ℓ x : ℂ) (listToPoly γ_t) = aeval (ℓ y : ℂ) (listToPoly γ_t)) :
    aeval (ℓ x : ℂ) (listToPoly γ_b) = aeval (ℓ y : ℂ) (listToPoly γ_b) := by
  obtain ⟨π, hπ, hπx⟩ := galLab_transitive ℓ hm hirr x y
  obtain ⟨φ, -, hφp⟩ := galLab_aut_aeval_rat hπ
  let L := rootField (fQ f) ℂ
  have hfix_t : φ ⟨aeval (ℓ x : ℂ) (listToPoly γ_t), aeval_mem_rootField ℓ _ x⟩ =
      ⟨aeval (ℓ x : ℂ) (listToPoly γ_t), aeval_mem_rootField ℓ _ x⟩ := by
    apply Subtype.ext
    rw [hφp (listToPoly γ_t) x (aeval_mem_rootField ℓ _ x), hπx]
    exact hEq.symm
  have hb_in_t : (⟨aeval (ℓ x : ℂ) (listToPoly γ_b), aeval_mem_rootField ℓ _ x⟩ : L) ∈
      IntermediateField.adjoin ℚ
        ({⟨aeval (ℓ x : ℂ) (listToPoly γ_t), aeval_mem_rootField ℓ _ x⟩} : Set L) := by
    have hb_in : aeval (ℓ x : ℂ) (listToPoly γ_b) ∈
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)} :=
      hle x (IntermediateField.mem_adjoin_simple_self ℚ _)
    have hmap : (IntermediateField.adjoin ℚ
        ({⟨aeval (ℓ x : ℂ) (listToPoly γ_t), aeval_mem_rootField ℓ _ x⟩} : Set L)).map L.val =
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)} := by
      simp [IntermediateField.adjoin_map]
    rw [← hmap] at hb_in
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).1 hb_in
    have hweq : w = ⟨aeval (ℓ x : ℂ) (listToPoly γ_b), aeval_mem_rootField ℓ _ x⟩ := Subtype.ext hwv
    exact hweq ▸ hw
  have hfix_b := congrArg Subtype.val (adjoin_fixed_of_eq φ _ hfix_t _ hb_in_t)
  rw [hφp (listToPoly γ_b) x (aeval_mem_rootField ℓ _ x), hπx] at hfix_b
  exact hfix_b.symm

/-- Helper: if `F_b(0) < F_t(0)` and `F_b(x) ≤ F_t(x)` for all `x`, then `base.deg < top.deg`. -/
private theorem baseDeg_lt_topDeg_of_lt {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) {γ_b γ_t : List ℚ}
    {base top : TowerNode f.natDegree}
    (hBase : TowerNodeValid f a ℓ γ_b base) (hTop : TowerNodeValid f a ℓ γ_t top)
    (hle_all : ∀ x : Fin f.natDegree,
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_b)} ≤
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)})
    (hLt : IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ_b)} <
      IntermediateField.adjoin ℚ {aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ_t)}) :
    base.deg < top.deg := by
  by_contra hge
  push Not at hge
  obtain ⟨-, -, hBne, hBpart, hBeqv, -⟩ := hBase
  obtain ⟨-, -, hTne, hTpart, hTeqv, -⟩ := hTop
  let fMap : Fin top.blocks.length → Fin base.blocks.length := fun k =>
    (hBpart (top.blocks[k].head (hTne _ (List.getElem_mem _)).1)).choose
  have hfMap_mem : ∀ (k : Fin top.blocks.length) (x : Fin f.natDegree),
      x ∈ top.blocks[k] → x ∈ base.blocks[fMap k] := by
    intro k x hx
    let x₀ := top.blocks[k].head (hTne _ (List.getElem_mem _)).1
    have hx₀T : x₀ ∈ top.blocks[k] := List.head_mem _
    have hx₀B : x₀ ∈ base.blocks[fMap k] := (hBpart x₀).choose_spec.1
    have htEq := (hTeqv k k x x₀ hx hx₀T).1 rfl
    have hbEq := block_refines_of_field_le hg.1 hg.2.1 hle_all htEq
    obtain ⟨c, hc, -⟩ := hBpart x
    have hceq : c = fMap k := (hBeqv c (fMap k) x x₀ hc hx₀B).2 hbEq
    exact hceq ▸ hc
  have hsurj : Function.Surjective fMap := by
    intro c
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil base.blocks[c] (hBne _ (List.getElem_mem _)).1
    obtain ⟨k, hk, -⟩ := hTpart x
    refine ⟨k, (hBpart x).unique (hfMap_mem k x hk) hx⟩
  have hcard_le : base.blocks.length ≤ top.blocks.length := by
    simpa using Fintype.card_le_of_surjective fMap hsurj
  have hcard_eq : top.blocks.length = base.blocks.length := by
    have hbL := base.hLen; have htL := top.hLen; omega
  have hinj : Function.Injective fMap := by
    have hbij : Function.Bijective (fMap ∘ finCongr hcard_eq.symm) :=
      (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj.comp (finCongr hcard_eq.symm).surjective, rfl⟩
    intro k₁ k₂ heq
    have := hbij.1 (show (fMap ∘ finCongr hcard_eq.symm) (finCongr hcard_eq k₁) =
        (fMap ∘ finCongr hcard_eq.symm) (finCongr hcard_eq k₂) by simpa using heq)
    exact (finCongr hcard_eq).injective this
  let L := rootField (fQ f) ℂ
  have hsep_f : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  have : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep_f (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  let A₁ : IntermediateField ℚ L :=
    IntermediateField.adjoin ℚ {⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ_b), aeval_mem_rootField ℓ _ _⟩}
  let A₂ : IntermediateField ℚ L :=
    IntermediateField.adjoin ℚ {⟨aeval (ℓ ⟨0, hn⟩ : ℂ) (listToPoly γ_t), aeval_mem_rootField ℓ _ _⟩}
  have hfix : A₁.fixingSubgroup = A₂.fixingSubgroup := by
    ext φ
    rw [IntermediateField.mem_fixingSubgroup_iff, IntermediateField.mem_fixingSubgroup_iff]
    have hiff : ∀ (p : ℚ[X]), (∀ z ∈ IntermediateField.adjoin ℚ
        ({⟨aeval (ℓ ⟨0, hn⟩ : ℂ) p, aeval_mem_rootField ℓ p ⟨0, hn⟩⟩} : Set L), φ z = z) ↔
        aeval (ℓ (permOfAut (fQ f) ℂ ℓ φ ⟨0, hn⟩) : ℂ) p = aeval (ℓ ⟨0, hn⟩ : ℂ) p := by
      intro p
      have hφv : (φ ⟨aeval (ℓ ⟨0, hn⟩ : ℂ) p, aeval_mem_rootField ℓ p ⟨0, hn⟩⟩ : ℂ) =
          aeval (ℓ (permOfAut (fQ f) ℂ ℓ φ ⟨0, hn⟩) : ℂ) p := by
        have h1 : (⟨aeval (ℓ ⟨0, hn⟩ : ℂ) p, aeval_mem_rootField ℓ p ⟨0, hn⟩⟩ : L) =
            aeval (labL ℓ ⟨0, hn⟩) p := by
          apply Subtype.ext
          change aeval (ℓ ⟨0, hn⟩ : ℂ) p = L.val (aeval (labL ℓ ⟨0, hn⟩) p)
          rw [← Polynomial.aeval_algHom_apply]; rfl
        rw [h1]
        change L.val (φ.toAlgHom (aeval (labL ℓ ⟨0, hn⟩) p)) = _
        rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply]
        congr 2; exact (coe_permOfAut (fQ f) ℂ ℓ φ ⟨0, hn⟩).symm
      constructor
      · intro h
        have := congrArg Subtype.val (h _ (IntermediateField.mem_adjoin_simple_self ℚ _))
        rwa [hφv] at this
      · intro h
        exact adjoin_fixed_of_eq φ _ (Subtype.ext (hφv.trans h))
    rw [hiff (listToPoly γ_b), hiff (listToPoly γ_t)]
    let y := permOfAut (fQ f) ℂ ℓ φ ⟨0, hn⟩
    obtain ⟨k₁, hk₁, -⟩ := hTpart y
    obtain ⟨k₀, hk₀, -⟩ := hTpart ⟨0, hn⟩
    rw [← hBeqv (fMap k₁) (fMap k₀) y ⟨0, hn⟩ (hfMap_mem k₁ y hk₁) (hfMap_mem k₀ _ hk₀),
        ← hTeqv k₁ k₀ y ⟨0, hn⟩ hk₁ hk₀]
    exact ⟨fun h => hinj h, fun h => congrArg fMap h⟩
  have hA_eq : A₁ = A₂ :=
    IsGalois.intermediateFieldEquivSubgroup.injective (congrArg OrderDual.toDual hfix)
  have hmap_eq := congrArg (IntermediateField.map L.val) hA_eq
  simp only [A₁, A₂, IntermediateField.adjoin_map, Set.image_singleton] at hmap_eq
  exact hLt.ne hmap_eq

/-- Helper: `buildRefinementCoords` succeeds with uniform branching `m = top.deg / base.deg ≥ 2`
between consecutive valid nodes `base`, `top` with `F_b(x) ⋖ F_t(x)`. -/
private theorem buildRefinementCoords_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) {γ_b γ_t : List ℚ}
    {base top : TowerNode f.natDegree}
    (hBase : TowerNodeValid f a ℓ γ_b base) (hTop : TowerNodeValid f a ℓ γ_t top)
    (hCov : ∀ x : Fin f.natDegree,
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_b)} ⋖
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)}) :
    ∃ (m : ℕ) (hm : 2 ≤ m) (hmul : base.deg * m = top.deg)
      (children : Fin base.deg → Fin m → Fin top.deg)
      (parent : Fin top.deg → Fin base.deg × Fin m),
      buildRefinementCoords hn base top = some ⟨m, hm, hmul, children, parent⟩ ∧
      (∀ c x, parent (children c x) = (c, x)) ∧
      (∀ k, children (parent k).1 (parent k).2 = k) ∧
      (∀ (c : Fin base.deg) (x : Fin m) (r : Fin f.natDegree),
        r ∈ top.blocks[finCongr top.hLen.symm (children c x)] →
          r ∈ base.blocks[finCongr base.hLen.symm c]) ∧
      (∀ (c : Fin base.deg) (k : Fin top.deg),
        (∃ r : Fin f.natDegree, r ∈ top.blocks[finCongr top.hLen.symm k] ∧
          r ∈ base.blocks[finCongr base.hLen.symm c]) ↔ ∃ x : Fin m, children c x = k) := by
  have hBase' := hBase
  obtain ⟨hBpos, -, hBne, hBpart, hBeqv, -⟩ := hBase'
  have hTop' := hTop
  obtain ⟨hTpos, -, hTne, hTpart, hTeqv, -⟩ := hTop'
  have hle_all : ∀ x, IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_b)} ≤
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)} := fun x => (hCov x).le
  have hLtDeg : base.deg < top.deg :=
    baseDeg_lt_topDeg_of_lt hg hn hBase hTop hle_all (hCov ⟨0, hn⟩).lt
  have hBaseNe0 : base.deg ≠ 0 := by omega
  let chLists : Fin base.deg → List (Fin top.deg) := fun c =>
    (List.finRange top.deg).filter fun k =>
      decide ((top.blocks[finCongr top.hLen.symm k]).headD ⟨0, hn⟩ ∈ base.blocks[finCongr base.hLen.symm c])
  have hheadD : ∀ k : Fin top.deg,
      (top.blocks[finCongr top.hLen.symm k]).headD ⟨0, hn⟩ ∈ top.blocks[finCongr top.hLen.symm k] := by
    intro k
    have hne := (hTne (top.blocks[finCongr top.hLen.symm k]) (List.getElem_mem _)).1
    cases hL : top.blocks[finCongr top.hLen.symm k] with
    | nil => exact absurd hL hne
    | cons hd tl => simp
  have hch_iff : ∀ (c : Fin base.deg) (k : Fin top.deg),
      k ∈ chLists c ↔
        ∀ r, r ∈ top.blocks[finCongr top.hLen.symm k] → r ∈ base.blocks[finCongr base.hLen.symm c] := by
    intro c k
    simp only [chLists, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro hrep r hr
      have ht := (hTeqv _ _ r _ hr (hheadD k)).1 rfl
      have hb := block_refines_of_field_le hg.1 hg.2.1 hle_all ht
      obtain ⟨c', hc', -⟩ := hBpart r
      have hceq : c' = finCongr base.hLen.symm c := (hBeqv c' _ r _ hc' hrep).2 hb
      exact hceq ▸ hc'
    · intro hall; exact hall _ (hheadD k)
  have hch_ex : ∀ (c : Fin base.deg) (k : Fin top.deg),
      k ∈ chLists c ↔
        ∃ r, r ∈ top.blocks[finCongr top.hLen.symm k] ∧ r ∈ base.blocks[finCongr base.hLen.symm c] := by
    intro c k
    constructor
    · intro hk; exact ⟨_, hheadD k, (hch_iff c k).1 hk _ (hheadD k)⟩
    · rintro ⟨r, hrT, hrB⟩
      rw [hch_iff]
      intro r' hr'T
      have ht := (hTeqv _ _ r' r hr'T hrT).1 rfl
      have hb := block_refines_of_field_le hg.1 hg.2.1 hle_all ht
      obtain ⟨c', hc', -⟩ := hBpart r'
      have hceq : c' = finCongr base.hLen.symm c := (hBeqv c' _ r' r hc' hrB).2 hb
      exact hceq ▸ hc'
  have hch_nd : ∀ c : Fin base.deg, (chLists c).Nodup := fun c =>
    (List.nodup_finRange top.deg).filter _
  have hch_part : ∀ k : Fin top.deg, ∃! c : Fin base.deg, k ∈ chLists c := by
    intro k
    obtain ⟨c0, hc0, huniq⟩ := hBpart ((top.blocks[finCongr top.hLen.symm k]).headD ⟨0, hn⟩)
    refine ⟨finCongr base.hLen c0, ?_, fun c hc => ?_⟩
    · simp only [chLists, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      simpa using hc0
    · simp only [chLists, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc
      exact (finCongr base.hLen.symm).injective (by simpa using huniq _ hc)
  have hle_fiber : ∀ c₁ c₂ : Fin base.deg, (chLists c₁).length ≤ (chLists c₂).length := by
    intro c₁ c₂
    obtain ⟨r₁, hr₁⟩ := List.exists_mem_of_ne_nil base.blocks[finCongr base.hLen.symm c₁]
      (hBne _ (List.getElem_mem _)).1
    obtain ⟨r₂, hr₂⟩ := List.exists_mem_of_ne_nil base.blocks[finCongr base.hLen.symm c₂]
      (hBne _ (List.getElem_mem _)).1
    obtain ⟨π, hπ, hπr⟩ := galLab_transitive ℓ hg.1 hg.2.1 r₁ r₂
    obtain ⟨-, -, -, -, -, hBdeg, ℓ_b, -, -, -, hBforw, -⟩ := hBase
    obtain ⟨-, -, -, -, -, hTdeg, ℓ_t, -, -, -, hTforw, -⟩ := hTop
    obtain ⟨τ_b, -, -, hτb_blk⟩ := hBforw π hπ
    obtain ⟨τ_t, -, -, hτt_blk⟩ := hTforw π hπ
    let σ_b : Perm (Fin base.deg) := (finCongr hBdeg).permCongr τ_b
    let σ_t : Perm (Fin top.deg) := (finCongr hTdeg).permCongr τ_t
    have hσb_eq : σ_b c₁ = c₂ := by
      have h1 : π r₁ ∈ base.blocks[finCongr base.hLen.symm (σ_b c₁)] := by
        simpa [σ_b, Equiv.permCongr_apply] using hτb_blk c₁ r₁ hr₁
      rw [hπr] at h1
      exact (finCongr base.hLen.symm).injective ((hBpart r₂).unique h1 hr₂)
    have hmap : ∀ k ∈ chLists c₁, σ_t k ∈ chLists c₂ := by
      intro k hk
      obtain ⟨r, hrT, hrB⟩ := (hch_ex c₁ k).1 hk
      rw [hch_ex]
      refine ⟨π r, ?_, ?_⟩
      · simpa [σ_t, Equiv.permCongr_apply] using hτt_blk k r hrT
      · rw [← hσb_eq]; simpa [σ_b, Equiv.permCongr_apply] using hτb_blk c₁ r hrB
    rw [← List.toFinset_card_of_nodup (hch_nd c₁), ← List.toFinset_card_of_nodup (hch_nd c₂)]
    calc (chLists c₁).toFinset.card
        = ((chLists c₁).toFinset.image σ_t).card := (Finset.card_image_of_injective _ σ_t.injective).symm
      _ ≤ (chLists c₂).toFinset.card := Finset.card_le_card fun y hy => by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
          exact List.mem_toFinset.2 (hmap k (List.mem_toFinset.1 hk))
  have hlen_eq : ∀ c₁ c₂ : Fin base.deg, (chLists c₁).length = (chLists c₂).length :=
    fun c₁ c₂ => le_antisymm (hle_fiber c₁ c₂) (hle_fiber c₂ c₁)
  set m₀ := (chLists ⟨0, hBpos⟩).length
  have hsum_card : ∑ c : Fin base.deg, (chLists c).toFinset.card = top.deg := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun c : Fin base.deg => (chLists c).toFinset) = Finset.univ := by
        ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, List.mem_toFinset, true_and, iff_true]
        obtain ⟨c, hc, -⟩ := hch_part k; exact ⟨c, hc⟩
      rw [huniv]; simp
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      exact hne ((hch_part k).unique (List.mem_toFinset.1 hk₁) (List.mem_toFinset.1 hk₂))
  have hmul₀ : base.deg * m₀ = top.deg := by
    have : ∑ c : Fin base.deg, (chLists c).toFinset.card = base.deg * m₀ := by
      calc ∑ c : Fin base.deg, (chLists c).toFinset.card
          = ∑ c : Fin base.deg, (chLists c).length :=
            Finset.sum_congr rfl fun c _ => List.toFinset_card_of_nodup (hch_nd c)
        _ = ∑ _c : Fin base.deg, m₀ := Finset.sum_congr rfl fun c _ => hlen_eq c ⟨0, hBpos⟩
        _ = base.deg * m₀ := by simp
    omega
  have hm_eq : top.deg / base.deg = m₀ := by
    rw [← hmul₀, Nat.mul_div_cancel_left m₀ hBpos]
  have hm : 2 ≤ top.deg / base.deg := by rw [hm_eq]; nlinarith
  have hmul : base.deg * (top.deg / base.deg) = top.deg := by rw [hm_eq]; exact hmul₀
  have hLens : ∀ c : Fin base.deg, (chLists c).length = top.deg / base.deg := fun c => by
    rw [hm_eq]; exact hlen_eq c ⟨0, hBpos⟩
  let children : Fin base.deg → Fin (top.deg / base.deg) → Fin top.deg := fun c x =>
    (chLists c)[x.1]'(by rw [hLens c]; exact x.isLt)
  let parent : Fin top.deg → Fin base.deg × Fin (top.deg / base.deg) := fun k =>
    match (List.finRange base.deg).find? fun c => decide (k ∈ chLists c) with
    | none => (⟨0, Nat.pos_of_ne_zero hBaseNe0⟩, ⟨0, by omega⟩)
    | some c =>
      match (List.finRange (top.deg / base.deg)).find? fun x => decide (children c x = k) with
      | none => (c, ⟨0, by omega⟩)
      | some x => (c, x)
  have hL : ∀ c x, parent (children c x) = (c, x) := by
    intro c x
    have hmem : children c x ∈ chLists c := List.getElem_mem _
    have hfindC : ((List.finRange base.deg).find? fun c' => decide (children c x ∈ chLists c')) = some c := by
      cases hf : (List.finRange base.deg).find? fun c' => decide (children c x ∈ chLists c') with
      | none =>
        have := List.find?_eq_none.1 hf c (List.mem_finRange c)
        simp [hmem] at this
      | some c' =>
        have hc' := List.find?_some hf
        simp only [decide_eq_true_eq] at hc'
        rw [(hch_part (children c x)).unique hc' hmem]
    have hfindX : ((List.finRange (top.deg / base.deg)).find? fun x' =>
        decide (children c x' = children c x)) = some x := by
      cases hf : (List.finRange (top.deg / base.deg)).find? fun x' =>
          decide (children c x' = children c x) with
      | none =>
        have := List.find?_eq_none.1 hf x (List.mem_finRange x)
        simp at this
      | some x' =>
        have hx' := List.find?_some hf
        simp only [decide_eq_true_eq] at hx'
        have hidx : (⟨x'.1, by rw [hLens c]; exact x'.isLt⟩ : Fin (chLists c).length) =
            ⟨x.1, by rw [hLens c]; exact x.isLt⟩ :=
          (List.nodup_iff_injective_getElem.1 (hch_nd c)) hx'
        have : x' = x := Fin.ext (congrArg (Fin.val : Fin (chLists c).length → ℕ) hidx)
        rw [this]
    simp only [parent, hfindC, hfindX]
  have hR : ∀ k, children (parent k).1 (parent k).2 = k := by
    intro k
    obtain ⟨c, hc, -⟩ := hch_part k
    obtain ⟨i, hi, hki⟩ := List.mem_iff_getElem.1 hc
    have hi' : i < top.deg / base.deg := (hLens c) ▸ hi
    have hch : children c ⟨i, hi'⟩ = k := hki
    rw [← hch, hL c ⟨i, hi'⟩]
  refine ⟨top.deg / base.deg, hm, hmul, children, parent, ?_, hL, hR, ?_, ?_⟩
  · unfold buildRefinementCoords
    rw [dif_neg hBaseNe0, dif_pos hm, dif_pos hmul]
    dsimp only
    rw [dif_pos hLens]
    split_ifs with hBij
    · congr 1
      refine PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq (PSigma.ext rfl (heq_of_eq ?_)))))
      refine Prod.ext rfl ?_
      funext k
      dsimp only [parent, children, chLists]
      split
      · rename_i hfc; simp only [hfc]
      · rename_i c hfc; simp only [hfc]
        split
        · rename_i hfx; simp only [hfx]
        · rename_i x hfx; simp only [hfx]
    · exfalso; apply hBij
      constructor
      · intro c x
        rw [← hL c x]
        dsimp only [parent, children, chLists]
        split
        · rename_i hfc; simp only [hfc]
        · rename_i c' hfc; simp only [hfc]
          split
          · rename_i hfx; simp only [hfx]
          · rename_i x' hfx; simp only [hfx]
      · intro k
        have heq_p : ∀ p₁ p₂ : Fin base.deg × Fin (top.deg / base.deg), p₁ = p₂ →
            children p₁.1 p₁.2 = children p₂.1 p₂.2 := fun _ _ h => h ▸ rfl
        refine (heq_p _ (parent k) ?_).trans (hR k)
        dsimp only [parent, children, chLists]
        split
        · rename_i hfc; simp only [hfc]
        · rename_i c hfc; simp only [hfc]
          split
          · rename_i hfx; simp only [hfx]
          · rename_i x hfx; simp only [hfx]
  · intro c x r hr
    exact (hch_iff c (children c x)).1 (List.getElem_mem _) r hr
  · intro c k
    rw [← hch_ex]
    constructor
    · intro hk
      obtain ⟨i, hi, hki⟩ := List.mem_iff_getElem.1 hk
      exact ⟨⟨i, (hLens c) ▸ hi⟩, hki⟩
    · rintro ⟨x, rfl⟩; exact List.getElem_mem _

/-- Helper: verify `SymPolyNFSpec` for every fiber `c` in `buildTowerStepP`. -/
private theorem symPolyNFSpec_of_towerStep {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {γ_b γ_t : List ℚ} {base top : TowerNode f.natDegree}
    (hBase : TowerNodeValid f a ℓ γ_b base) (hTop : TowerNodeValid f a ℓ γ_t top)
    {m : ℕ} {children : Fin base.deg → Fin m → Fin top.deg}
    {parent : Fin top.deg → Fin base.deg × Fin m}
    (hL : ∀ c x, parent (children c x) = (c, x))
    (hParent : ∀ (c : Fin base.deg) (k : Fin top.deg),
      (∃ r : Fin f.natDegree, r ∈ top.blocks[finCongr top.hLen.symm k] ∧
        r ∈ base.blocks[finCongr base.hLen.symm c]) ↔ ∃ x : Fin m, children c x = k)
    (c : Fin base.deg) :
    let others := (List.finRange base.deg).filter fun c' => decide (c' ≠ c)
    let mkPair : Fin base.deg → SLP f.natDegree × List (SLP f.natDegree) := fun c' =>
      (base.rootSLPs c', (List.finRange m).map fun x => top.rootSLPs (children c' x))
    SymPolyNFSpec f a ℓ (base.nfBase c) (mkPair c :: others.map mkPair) := by
  intro others mkPair
  obtain ⟨-, -, hBne, hBpart, -, hBdeg, ℓ_b, -, hBval, hBnf, hBforw, -⟩ := hBase
  obtain ⟨-, -, -, -, -, hTdeg, ℓ_t, -, hTval, -, hTforw, -⟩ := hTop
  have hBval_inj : Function.Injective fun c' : Fin base.deg => slpVal ℓ (base.rootSLPs c') := by
    intro c₁ c₂ heq; dsimp only at heq; rw [← hBval c₁, ← hBval c₂] at heq
    exact (finCongr hBdeg.symm).injective (ℓ_b.injective (Subtype.ext heq))
  have hChInj : ∀ c', Function.Injective (children c') := fun c' x₁ x₂ h =>
    congrArg Prod.snd ((hL c' x₁).symm.trans ((congrArg parent h).trans (hL c' x₂)))
  have hgal_compat : ∀ (π : Perm (Fin f.natDegree)) (_ : π ∈ GalLab f ℓ),
      ∃ (σ_b : Perm (Fin base.deg)) (σ_t : Perm (Fin top.deg)),
        (∀ c', slpVal ℓ ((base.rootSLPs c').relabel π) = slpVal ℓ (base.rootSLPs (σ_b c'))) ∧
        (∀ k, slpVal ℓ ((top.rootSLPs k).relabel π) = slpVal ℓ (top.rootSLPs (σ_t k))) ∧
        (∀ c' x, ∃ x', σ_t (children c' x) = children (σ_b c') x') := by
    intro π hπ
    obtain ⟨τ_b, -, hτb_slp, hτb_blk⟩ := hBforw π hπ
    obtain ⟨τ_t, -, hτt_slp, hτt_blk⟩ := hTforw π hπ
    let σ_b : Perm (Fin base.deg) := (finCongr hBdeg).permCongr τ_b
    let σ_t : Perm (Fin top.deg) := (finCongr hTdeg).permCongr τ_t
    refine ⟨σ_b, σ_t,
      fun c' => by simpa [σ_b, Equiv.permCongr_apply] using hτb_slp c',
      fun k => by simpa [σ_t, Equiv.permCongr_apply] using hτt_slp k,
      fun c' x => ?_⟩
    obtain ⟨r, hrT, hrB⟩ := (hParent c' (children c' x)).2 ⟨x, rfl⟩
    have h1 : π r ∈ top.blocks[finCongr top.hLen.symm (σ_t (children c' x))] := by
      simpa [σ_t, Equiv.permCongr_apply] using hτt_blk (children c' x) r hrT
    have h2 : π r ∈ base.blocks[finCongr base.hLen.symm (σ_b c')] := by
      simpa [σ_b, Equiv.permCongr_apply] using hτb_blk c' r hrB
    obtain ⟨x', hx'⟩ := (hParent (σ_b c') (σ_t (children c' x))).1 ⟨π r, h1, h2⟩
    exact ⟨x', hx'.symm⟩
  -- Helper: a `π ∈ GalLab f ℓ` sending `c ↦ c'` maps the fiber `children c` bijectively to `children c'`
  have hfiber_mset : ∀ (π : Perm (Fin f.natDegree)) (hπ : π ∈ GalLab f ℓ) (c' : Fin base.deg),
      slpVal ℓ ((base.rootSLPs c).relabel π) = slpVal ℓ (base.rootSLPs c') →
      (((mkPair c').2.map (slpVal ℓ) : List ℂ) : Multiset ℂ) =
        (((mkPair c).2.map fun Q => slpVal ℓ (Q.relabel π) : List ℂ) : Multiset ℂ) := by
    intro π hπ c' hcc'
    obtain ⟨σ_b, σ_t, hσb, hσt, hcompat⟩ := hgal_compat π hπ
    have hσbc : σ_b c = c' := hBval_inj ((hσb c).symm.trans hcc')
    let f_x : Fin m → Fin m := fun x => (hcompat c x).choose
    have hf_spec : ∀ x, σ_t (children c x) = children c' (f_x x) := fun x => by
      rw [← hσbc]
      exact (hcompat c x).choose_spec
    have hf_inj : Function.Injective f_x := fun x₁ x₂ h => by
      have h1 : σ_t (children c x₁) = σ_t (children c x₂) := by rw [hf_spec, hf_spec, h]
      exact hChInj c (σ_t.injective h1)
    have hf_bij : Function.Bijective f_x := (Fintype.bijective_iff_injective_and_card f_x).2 ⟨hf_inj, rfl⟩
    let e_x : Perm (Fin m) := Equiv.ofBijective f_x hf_bij
    have he_eq : ∀ x, slpVal ℓ ((top.rootSLPs (children c x)).relabel π) =
        slpVal ℓ (top.rootSLPs (children c' (e_x x))) := fun x => by
      rw [hσt, hf_spec]; rfl
    simp only [mkPair, List.map_map]
    rw [← univ_map_eq_finRange_map, ← univ_map_eq_finRange_map]
    have hfun : (fun x : Fin m => slpVal ℓ ((top.rootSLPs (children c x)).relabel π)) =
        (fun x : Fin m => slpVal ℓ (top.rootSLPs (children c' (e_x x)))) := funext he_eq
    change Multiset.map (fun x => slpVal ℓ (top.rootSLPs (children c' x))) Finset.univ.val =
      Multiset.map (fun x => slpVal ℓ ((top.rootSLPs (children c x)).relabel π)) Finset.univ.val
    rw [hfun]
    have huniv : (Finset.univ : Finset (Fin m)).val = (Finset.univ : Finset (Fin m)).val.map e_x := by
      have := congrArg Finset.val (Finset.map_univ_equiv e_x)
      simp only [Finset.map_val] at this; exact this.symm
    conv_lhs => rw [huniv]
    rw [Multiset.map_map]; rfl
  -- Verify all conjuncts of `SymPolyNFSpec`
  have hnf_c := hBnf c
  have hothers_nd : (c :: others).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, (List.nodup_finRange base.deg).filter _⟩
    simp [others]
  have hothers_len : (c :: others).length = base.deg := by
    have hsub : (c :: others).toFinset = Finset.univ := by
      ext c'; simp only [List.mem_toFinset, List.mem_cons, others, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_univ, iff_true]
      tauto
    rw [← List.toFinset_card_of_nodup hothers_nd, hsub]; simp
  refine ⟨hg, hnf_c.1, ?_, mkPair c, List.mem_cons_self .., rfl, hnf_c.2.2.1.symm, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_cons, List.length_map]
    rw [hnf_c.2.1, hBdeg]
    simpa using hothers_len
  · intro π hπ hfix
    exact (hfiber_mset π hπ c (hfix.trans hnf_c.2.2.1)).symm
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · rfl
    · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'
      simp [mkPair]
  · have hmap : ((mkPair c :: others.map mkPair).map fun p => slpVal ℓ p.1) =
        (c :: others).map (fun c' => slpVal ℓ (base.rootSLPs c')) := by
      simp [mkPair, List.map_map]
    rw [hmap]
    exact hothers_nd.map hBval_inj
  · intro p hp
    have hex : ∃ c' : Fin base.deg, p = mkPair c' := by
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨c, rfl⟩
      · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'; exact ⟨c', rfl⟩
    obtain ⟨c', rfl⟩ := hex
    rw [hnf_c.2.1, ← hBval c']
    exact (ℓ_b (finCongr hBdeg.symm c')).2
  · intro p hp
    have hex : ∃ c' : Fin base.deg, p = mkPair c' := by
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨c, rfl⟩
      · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'; exact ⟨c', rfl⟩
    obtain ⟨c', rfl⟩ := hex
    obtain ⟨r₀, hr₀⟩ := List.exists_mem_of_ne_nil base.blocks[finCongr base.hLen.symm c]
      (hBne _ (List.getElem_mem _)).1
    obtain ⟨r', hr'⟩ := List.exists_mem_of_ne_nil base.blocks[finCongr base.hLen.symm c']
      (hBne _ (List.getElem_mem _)).1
    obtain ⟨π, hπ, hπr⟩ := galLab_transitive ℓ hg.1 hg.2.1 r₀ r'
    obtain ⟨τ_b, -, hτb_slp, hτb_blk⟩ := hBforw π hπ
    have hmem : r' ∈ base.blocks[finCongr base.hLen.symm (finCongr hBdeg (τ_b (finCongr hBdeg.symm c)))] :=
      hπr ▸ hτb_blk c r₀ hr₀
    have hceq : finCongr hBdeg (τ_b (finCongr hBdeg.symm c)) = c' :=
      (finCongr base.hLen.symm).injective ((hBpart r').unique hmem hr')
    have hrel : slpVal ℓ ((base.rootSLPs c).relabel π) = slpVal ℓ (base.rootSLPs c') := by
      rw [hτb_slp c, hceq]
    exact ⟨π, hπ, hrel, hfiber_mset π hπ c' hrel⟩

/-- `buildTowerStepP` constructs a valid `TowerStep` with monic irreducible **primitive** relative
minimal polynomials `h_c ∈ F_c[X]` and exact fiber Galois correspondence. -/
theorem buildTowerStepP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn : 0 < f.natDegree) {γ_b γ_t : List ℚ} {base top : TowerNode f.natDegree}
    (hBase : TowerNodeValid f a ℓ γ_b base) (hTop : TowerNodeValid f a ℓ γ_t top)
    (hCov : ∀ x : Fin f.natDegree,
      IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_b)} ⋖
        IntermediateField.adjoin ℚ {aeval (ℓ x : ℂ) (listToPoly γ_t)}) :
    ∃ step, (buildTowerStepP f a hn base top).run O = some step ∧
      TowerStepValid f a ℓ step ∧
      ∃ (hb : step.baseDeg = base.deg) (ht : step.topDeg = top.deg),
        step.basePoly = base.poly ∧ step.baseApprox = base.approx ∧
        step.topPoly = top.poly ∧ step.topApprox = top.approx ∧
        (∀ c : Fin step.baseDeg, step.baseSLPs c = base.rootSLPs (finCongr hb c)) ∧
        (∀ k : Fin step.topDeg, step.topSLPs k = top.rootSLPs (finCongr ht k)) := by
  obtain ⟨m, hm, hmul, children, parent, hRef, hL, hR, hChSub, hParent⟩ :=
    buildRefinementCoords_spec hg hn hBase hTop hCov
  let mkConj : Fin base.deg → List (SLP f.natDegree × List (SLP f.natDegree)) := fun c =>
    let others := (List.finRange base.deg).filter fun c' => decide (c' ≠ c)
    let mkPair : Fin base.deg → SLP f.natDegree × List (SLP f.natDegree) := fun c' =>
      (base.rootSLPs c', (List.finRange m).map fun x => top.rootSLPs (children c' x))
    mkPair c :: others.map mkPair
  let relList := ((List.finRange base.deg).mapM fun c => symPolyNFP f a (base.nfBase c) (mkConj c)).run O
  let step : TowerStep f.natDegree :=
    { baseDeg := base.deg
      fiberDeg := m
      topDeg := top.deg
      hm := hm
      hmul := hmul
      children := children
      parent := parent
      baseNF := base.nfBase
      relPoly := fun c => relList.getD c.1 []
      relApprox := fun c => (List.finRange m).map fun x => top.approx.getD (children c x).1 (0, 0)
      baseSLPs := base.rootSLPs
      topSLPs := top.rootSLPs
      basePoly := base.poly
      baseApprox := base.approx
      topPoly := top.poly
      topApprox := top.approx }
  have hrun_step : (buildTowerStepP f a hn base top).run O = some step := by
    unfold buildTowerStepP
    simp only [Prog.run_bind, hRef, Prog.run_pure']
    rfl
  have hrel_get : ∀ c : Fin base.deg,
      step.relPoly c = (symPolyNFP f a (base.nfBase c) (mkConj c)).run O := by
    intro c
    have hmapM := Prog.run_mapM O (fun c' => symPolyNFP f a (base.nfBase c') (mkConj c'))
      (List.finRange base.deg)
    change relList.getD c.1 [] = _
    rw [show relList = (List.finRange base.deg).map fun c' =>
      (symPolyNFP f a (base.nfBase c') (mkConj c')).run O from hmapM]
    rw [List.getD_eq_getElem _ _ (by simp [c.isLt]), List.getElem_map, List.getElem_finRange]
    rfl
  have hBase' := hBase
  obtain ⟨-, -, hBne, hBpart, -, hBdeg, ℓ_b, hBgood, hBval, hBnf, hBforw, -⟩ := hBase'
  have hTop' := hTop
  obtain ⟨-, -, hTne, hTpart, -, hTdeg, ℓ_t, hTgood, hTval, hTnf, hTforw, hTback⟩ := hTop'
  have hChInj : ∀ c, Function.Injective (children c) := fun c x₁ x₂ h =>
    congrArg Prod.snd ((hL c x₁).symm.trans ((congrArg parent h).trans (hL c x₂)))
  have hTval_inj : Function.Injective fun k : Fin top.deg => slpVal ℓ (top.rootSLPs k) := by
    intro k₁ k₂ heq; dsimp only at heq; rw [← hTval k₁, ← hTval k₂] at heq
    exact (finCongr hTdeg.symm).injective (ℓ_t.injective (Subtype.ext heq))
  refine ⟨step, hrun_step, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨hL, hR, hBdeg, hTdeg, ℓ_b, ℓ_t, hBgood, hTgood, hBval, hTval, ?_, hTback, fun c => ?_⟩
  · -- Compatible Galois restriction on `base` and `top`
    intro π hπ
    obtain ⟨τ_b, hτb_mem, hτb_slp, hτb_blk⟩ := hBforw π hπ
    obtain ⟨τ_t, hτt_mem, hτt_slp, hτt_blk⟩ := hTforw π hπ
    refine ⟨τ_b, hτb_mem, τ_t, hτt_mem, hτb_slp, hτt_slp, fun c x => ?_⟩
    obtain ⟨r, hrT, hrB⟩ := (hParent c (children c x)).2 ⟨x, rfl⟩
    have h1 := hτt_blk (children c x) r hrT
    have h2 := hτb_blk c r hrB
    obtain ⟨x', hx'⟩ := (hParent (finCongr hBdeg (τ_b (finCongr hBdeg.symm c)))
      (finCongr hTdeg (τ_t (finCongr hTdeg.symm (children c x))))).1 ⟨π r, h1, h2⟩
    change (parent (finCongr hTdeg (τ_t (finCongr hTdeg.symm (children c x))))).1 = _
    rw [← hx', hL]
  · -- Per-fiber base field, monic irreducible primitive `h_c`, root labelling, and fiber Galois lift
    have hsym := symPolyNF_spec hO (symPolyNFSpec_of_towerStep hg hBase hTop hL hParent c)
    rw [← hrel_get c] at hsym
    obtain ⟨hh_mon, hh_prod_list⟩ := hsym
    have hh_prod : ((step.relPoly c).toK (base.nfBase c)).map (algebraMap (base.nfBase c).field ℂ) =
        ∏ x : Fin m, (X - C (slpVal ℓ (top.rootSLPs (children c x)))) := by
      rw [NFPoly.map_toK]
      simp only [List.head?_cons, Option.map_some, Option.getD_some, List.map_map] at hh_prod_list
      rw [hh_prod_list, Finset.prod_eq_multiset_prod, ← Multiset.prod_coe, ← univ_map_eq_finRange_map]
      rfl
    have hv_inj : Function.Injective fun x : Fin m => slpVal ℓ (top.rootSLPs (children c x)) :=
      hTval_inj.comp (hChInj c)
    have hvL : ∀ x : Fin m, slpVal ℓ (top.rootSLPs (children c x)) ∈ rootField (fQ f) ℂ := fun x => by
      rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _
    have hKL : (base.nfBase c).field ≤ rootField (fQ f) ℂ := by
      rw [NFData.field, (hBnf c).2.2.1, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _
    have hh_deg : ((step.relPoly c).toK (base.nfBase c)).natDegree = m := by
      have h1 := congrArg Polynomial.natDegree hh_prod
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (base.nfBase c).field ℂ).injective,
        Polynomial.natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at h1
      simpa using h1
    have horb_c : ∀ x : Fin m, ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
        (∀ a : (base.nfBase c).field, (φ ⟨a.1, hKL a.2⟩ : ℂ) = a.1) ∧
        (φ ⟨slpVal ℓ (top.rootSLPs (children c ⟨0, by omega⟩)), hvL _⟩ : ℂ) =
          slpVal ℓ (top.rootSLPs (children c x)) := by
      intro x
      obtain ⟨r₀, hr₀T, hr₀B⟩ := (hParent c (children c ⟨0, by omega⟩)).2 ⟨⟨0, by omega⟩, rfl⟩
      obtain ⟨rx, hrxT, hrxB⟩ := (hParent c (children c x)).2 ⟨x, rfl⟩
      obtain ⟨π, hπ, hπr⟩ := galLab_transitive ℓ hg.1 hg.2.1 r₀ rx
      obtain ⟨φ, hφ_roots⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
      have hφ_perm : permOfAut (fQ f) ℂ ℓ φ = π :=
        Equiv.ext fun k => ℓ.injective (Subtype.ext (by rw [coe_permOfAut (fQ f) ℂ ℓ φ k]; exact hφ_roots k))
      obtain ⟨τ_b, -, hτb_slp, hτb_blk⟩ := hBforw π hπ
      obtain ⟨τ_t, -, hτt_slp, hτt_blk⟩ := hTforw π hπ
      have hτb_fix : finCongr hBdeg (τ_b (finCongr hBdeg.symm c)) = c := by
        have hmem := hπr ▸ hτb_blk c r₀ hr₀B
        exact (finCongr base.hLen.symm).injective ((hBpart rx).unique hmem hrxB)
      have hτt_img : finCongr hTdeg (τ_t (finCongr hTdeg.symm (children c ⟨0, by omega⟩))) = children c x := by
        have hmem := hπr ▸ hτt_blk (children c ⟨0, by omega⟩) r₀ hr₀T
        exact (finCongr top.hLen.symm).injective ((hTpart rx).unique hmem hrxT)
      have hφ_slp : ∀ (P : SLP f.natDegree) (hmP : slpVal ℓ P ∈ rootField (fQ f) ℂ),
          (φ ⟨slpVal ℓ P, hmP⟩ : ℂ) = slpVal ℓ (P.relabel π) := by
        intro P hmP
        have hv1 : (⟨slpVal ℓ P, hmP⟩ : rootField (fQ f) ℂ) = MvPolynomial.aeval (labL ℓ) P.toMvPolynomial := by
          apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
        rw [hv1, algEquiv_aeval_labL, hφ_perm, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
      refine ⟨φ, fun a => ?_, ?_⟩
      · have hgen_mem : (base.nfBase c).gen ∈ rootField (fQ f) ℂ := by
          rw [(hBnf c).2.2.1, slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _
        have hfix_gen : φ ⟨(base.nfBase c).gen, hgen_mem⟩ = ⟨(base.nfBase c).gen, hgen_mem⟩ := by
          apply Subtype.ext
          have h1 : (⟨(base.nfBase c).gen, hgen_mem⟩ : rootField (fQ f) ℂ) =
              ⟨slpVal ℓ (base.rootSLPs c), (hBnf c).2.2.1 ▸ hgen_mem⟩ := Subtype.ext (hBnf c).2.2.1
          rw [h1, hφ_slp, hτb_slp c, hτb_fix]
        have ha_adj : (⟨a.1, hKL a.2⟩ : rootField (fQ f) ℂ) ∈
            IntermediateField.adjoin ℚ ({⟨(base.nfBase c).gen, hgen_mem⟩} : Set (rootField (fQ f) ℂ)) := by
          have hmap : (IntermediateField.adjoin ℚ
              ({⟨(base.nfBase c).gen, hgen_mem⟩} : Set (rootField (fQ f) ℂ))).map (rootField (fQ f) ℂ).val =
              (base.nfBase c).field := by
            simp [NFData.field, IntermediateField.adjoin_map]
          have ha2 : a.1 ∈ (IntermediateField.adjoin ℚ
              ({⟨(base.nfBase c).gen, hgen_mem⟩} : Set (rootField (fQ f) ℂ))).map (rootField (fQ f) ℂ).val :=
            hmap.symm ▸ a.2
          obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).1 ha2
          have : w = ⟨a.1, hKL a.2⟩ := Subtype.ext hwv
          exact this ▸ hw
        exact congrArg Subtype.val (adjoin_fixed_of_eq φ _ hfix_gen _ ha_adj)
      · rw [hφ_slp, hτt_slp, hτt_img]
    have hh_irr : Irreducible ((step.relPoly c).toK (base.nfBase c)) :=
      irreducible_over_nf_of_aut_orbit hKL (by omega : 1 ≤ m)
        (fun x => slpVal ℓ (top.rootSLPs (children c x))) hv_inj hh_mon hh_prod hvL horb_c
    -- Build root bijection `e_c` and verify `LabelledBy`, primitivity, and fiber Galois lift
    let h_c := (step.relPoly c).toK (base.nfBase c)
    have hh_sep : h_c.Separable := hh_irr.separable
    have hroots_mem : ∀ x : Fin m, slpVal ℓ (top.rootSLPs (children c x)) ∈ h_c.rootSet ℂ := fun x => by
      rw [Polynomial.mem_rootSet]
      refine ⟨hh_mon.ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hh_prod, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)
    let e_c : Fin m ≃ h_c.rootSet ℂ :=
      prodLabel h_c (fun x => slpVal ℓ (top.rootSLPs (children c x))) hv_inj hh_prod
    have he_c_val : ∀ x : Fin m, (e_c x : ℂ) = slpVal ℓ (top.rootSLPs (children c x)) := fun _ => rfl
    have hprim : MulAction.IsPreprimitive h_c.Gal (h_c.rootSet ℂ) := by
      let y₀ : h_c.rootSet ℂ := e_c ⟨0, by omega⟩
      rw [Core.isPreprimitive_iff_no_intermediate h_c ℂ hh_irr hh_sep y₀]
      intro M hM
      obtain ⟨r₀, hr₀T, hr₀B⟩ := (hParent c (children c ⟨0, by omega⟩)).2 ⟨⟨0, by omega⟩, rfl⟩
      have hK_eq : (base.nfBase c).field =
          IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_b)} :=
        (hBnf c).2.2.2 r₀ hr₀B
      have hY_eq : ℚ⟮(y₀ : ℂ)⟯ = IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)} := by
        have h := (hTnf (children c ⟨0, by omega⟩)).2.2.2 r₀ hr₀T
        rw [NFData.field, (hTnf _).2.2.1] at h
        exact h
      have hbot_rs : (⊥ : IntermediateField (base.nfBase c).field ℂ).restrictScalars ℚ =
          IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_b)} := by
        ext z; simp [hK_eq]
      have hK_le : (base.nfBase c).field ≤
          IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)} :=
        hK_eq.symm ▸ (hCov r₀).le
      let FtQ := IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)}
      let FtK : IntermediateField (base.nfBase c).field ℂ :=
        { carrier := (FtQ : Set ℂ)
          mul_mem' := FtQ.mul_mem'
          one_mem' := FtQ.one_mem'
          add_mem' := FtQ.add_mem'
          zero_mem' := FtQ.zero_mem'
          inv_mem' := FtQ.inv_mem'
          algebraMap_mem' := fun a => hK_le a.2 }
      have htop_rs : ((base.nfBase c).field⟮(y₀ : ℂ)⟯).restrictScalars ℚ =
          IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)} := by
        apply le_antisymm
        · have h1 : (base.nfBase c).field⟮(y₀ : ℂ)⟯ ≤ FtK := by
            rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
            change (y₀ : ℂ) ∈ IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)}
            rw [← hY_eq]
            exact IntermediateField.mem_adjoin_simple_self ℚ _
          intro z hz; exact h1 hz
        · rw [← hY_eq, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
          exact IntermediateField.mem_adjoin_simple_self (base.nfBase c).field (y₀ : ℂ)
      have hbot_le : IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_b)} ≤
          M.restrictScalars ℚ := by
        rw [← hbot_rs]; intro z hz; exact (bot_le : (⊥ : IntermediateField _ ℂ) ≤ M) hz
      have hle_top : M.restrictScalars ℚ ≤
          IntermediateField.adjoin ℚ {aeval (ℓ r₀ : ℂ) (listToPoly γ_t)} := by
        rw [← htop_rs]; intro z hz; exact hM hz
      rcases (hCov r₀).eq_or_eq hbot_le hle_top with hEqBot | hEqTop
      · left; ext z
        have := SetLike.ext_iff.1 (hEqBot.trans hbot_rs.symm) z
        exact this
      · right; ext z
        have := SetLike.ext_iff.1 (hEqTop.trans htop_rs.symm) z
        exact this
    refine ⟨(hBnf c).1, (hBnf c).2.2.1, hh_mon, hh_irr, hh_deg,
      (NFPoly.map_toK _ _).symm.trans hh_prod, hprim, e_c, he_c_val, ?_, ?_⟩
    · -- `LabelledBy h_c (step.relApprox c) e_c`
      refine ⟨by simp [step], fun i j hij => ?_⟩
      have hTopLab := hTgood.2.2
      have hget : ∀ x : Fin m, (step.relApprox c).getD x.1 (0, 0) =
          top.approx.getD (children c x).1 (0, 0) := fun x => by
        rw [List.getD_eq_getElem _ _ (by simp [step, x.isLt])]
        simp [step]
      rw [hget i, he_c_val i, he_c_val j, ← hTval (children c i), ← hTval (children c j)]
      have hne : finCongr hTdeg.symm (children c i) ≠ finCongr hTdeg.symm (children c j) :=
        fun h => hij (hChInj c ((finCongr hTdeg.symm).injective h))
      simpa using hTopLab.2 (finCongr hTdeg.symm (children c i)) (finCongr hTdeg.symm (children c j)) hne
    · -- Fiber Galois lift via `lift_rel_aut_to_rootField`
      intro σ hσ
      obtain ⟨ψ, hψ⟩ := (mem_galPermGroup_iff_adjoin h_c ℂ e_c σ).1 hσ
      have hRL : (rootField h_c ℂ).restrictScalars ℚ ≤ rootField (fQ f) ℂ := by
        let LQ := rootField (fQ f) ℂ
        let LK : IntermediateField (base.nfBase c).field ℂ :=
          { carrier := (LQ : Set ℂ)
            mul_mem' := LQ.mul_mem'
            one_mem' := LQ.one_mem'
            add_mem' := LQ.add_mem'
            zero_mem' := LQ.zero_mem'
            inv_mem' := LQ.inv_mem'
            algebraMap_mem' := fun a => hKL a.2 }
        have hsub : rootField h_c ℂ ≤ LK := by
          rw [rootField, IntermediateField.adjoin_le_iff]
          intro z hz
          obtain ⟨x, hx⟩ := e_c.surjective ⟨z, hz⟩
          have hzx : z = slpVal ℓ (top.rootSLPs (children c x)) :=
            (congrArg Subtype.val hx).symm.trans (he_c_val x)
          change z ∈ rootField (fQ f) ℂ
          rw [hzx]; exact hvL x
        intro z hz; exact hsub hz
      obtain ⟨φ, hfixK, hφ⟩ := lift_rel_aut_to_rootField (f := f) hKL hRL ψ
      set π := permOfAut (fQ f) ℂ ℓ φ
      refine ⟨π, permOfAut_mem (fQ f) ℂ ℓ φ, ?_, fun x => ?_⟩
      · have hφ_slp : slpVal ℓ ((base.rootSLPs c).relabel π) =
            (φ ⟨slpVal ℓ (base.rootSLPs c), by rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _⟩ : ℂ) := by
          have hv1 : (⟨slpVal ℓ (base.rootSLPs c), by rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _⟩ :
              rootField (fQ f) ℂ) = MvPolynomial.aeval (labL ℓ) (base.rootSLPs c).toMvPolynomial := by
            apply Subtype.ext
            change slpVal ℓ (base.rootSLPs c) = _
            rw [coe_aeval_labL, slpVal_eq_exprVal]
          rw [hv1, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
        rw [hφ_slp]
        have hmemK : slpVal ℓ (base.rootSLPs c) ∈ (base.nfBase c).field := by
          rw [← (hBnf c).2.2.1]; exact IntermediateField.mem_adjoin_simple_self ℚ _
        exact hfixK ⟨slpVal ℓ (base.rootSLPs c), hmemK⟩
      · have hφ_slp : slpVal ℓ ((top.rootSLPs (children c x)).relabel π) =
            (φ ⟨slpVal ℓ (top.rootSLPs (children c x)), hvL x⟩ : ℂ) := by
          have hv1 : (⟨slpVal ℓ (top.rootSLPs (children c x)), hvL x⟩ : rootField (fQ f) ℂ) =
              MvPolynomial.aeval (labL ℓ) (top.rootSLPs (children c x)).toMvPolynomial := by
            apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
          rw [hv1, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
        rw [hφ_slp]
        have h2 := hφ ⟨e_c x, mem_rootField h_c ℂ (e_c x).2⟩
        rw [hψ x] at h2
        exact h2

end StepSpec

end GaloisGroups.E2E.Primitive

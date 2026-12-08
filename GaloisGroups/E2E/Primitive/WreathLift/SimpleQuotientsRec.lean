import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBase
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsSmall
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPrim
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsLift
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsHelpers

/-!
# Recursive Nonabelian Simple Quotient Enumeration: Algorithm, Soundness & Completeness

Defines `findSimpleQuotientsAuxP` and `findSimpleQuotientsP`, and proves:
- `findSimpleQuotientsAuxP_sound_and_count`, `findSimpleQuotientsP_sound_and_count`
- `findSimpleQuotientsAuxP_complete`, `findSimpleQuotientsP_complete`

The `2^{O(d)} poly(target.qDeg, |gGens|)` cost theorem lives in `WreathLift/SimpleQuotients.lean`.
-/

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv GaloisGroups.E2E.Primitive

/-! ## 1. Reusable list, algebraic, and polynomial-domination helpers -/

section AuxHelpers

lemma cost_mapM_sum_le (O : GOracle) {α β : Type} (f : α → GProg β)
    (bound : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, (f x).cost O ≤ bound x) →
      (l.mapM f).cost O ≤ (l.map bound).sum := by
  intro l h
  rw [Prog.cost_mapM]
  exact List.sum_le_sum fun x hx => h x hx

lemma filterMap_id_length_le {α : Type*} (l : List (Option α)) :
    (l.filterMap id).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a with
    | none =>
      change (l.filterMap id).length ≤ l.length + 1
      omega
    | some x =>
      change (x :: l.filterMap id).length ≤ l.length + 1
      simp only [List.length_cons]
      omega

lemma mem_le_map_length_sum {α : Type*} :
    ∀ {l : List (List α)} {pts : List α}, pts ∈ l → pts.length ≤ (l.map List.length).sum
  | [], _, h => by cases h
  | a :: l, pts, h => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | hmem
    · omega
    · exact (mem_le_map_length_sum hmem).trans (by omega)

lemma mem_lt_map_length_sum_of_two_le {α : Type*} {l : List (List α)}
    (hlen : 2 ≤ l.length) (hne : ∀ o ∈ l, 1 ≤ o.length) {pts : List α} (hmem : pts ∈ l) :
    pts.length < (l.map List.length).sum := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    cases rest with
    | nil => simp at hlen
    | cons b tail =>
      simp only [List.map_cons, List.sum_cons]
      have ha : 1 ≤ a.length := hne a List.mem_cons_self
      have hb : 1 ≤ b.length := hne b (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_cons.1 hmem with rfl | hrest
      · omega
      · have hle := mem_le_map_length_sum hrest
        simp only [List.map_cons, List.sum_cons] at hle
        omega

lemma filter_map_length_sum_le {α : Type*} (p : List α → Bool) :
    ∀ l : List (List α), ((l.filter p).map List.length).sum ≤ (l.map List.length).sum
  | [] => by simp
  | a :: l => by
    have ih := filter_map_length_sum_le p l
    by_cases h : p a = true
    · simp only [List.filter_cons_of_pos h, List.map_cons, List.sum_cons]; omega
    · simp only [List.filter_cons_of_neg h, List.map_cons, List.sum_cons]; omega

lemma five_le_of_target {d : ℕ} {gGens : List (Perm (Fin d))}
    {target : SimpleTarget} {M : Subgroup (Perm (Fin d))}
    [(M.subgroupOf (genGroup gGens)).Normal]
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens))) :
    5 ≤ d := by
  have h60 : 60 ≤ Nat.card (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) :=
    isSimpleNonabelianTarget_card_ge_60 target hTarg
  have hq : Nat.card (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) ≤ Nat.card (genGroup gGens) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf (genGroup gGens))
    have hpos : 0 < Nat.card (M.subgroupOf (genGroup gGens)) := Nat.card_pos
    nlinarith
  have hg : Nat.card (genGroup gGens) ≤ Nat.card (Perm (Fin d)) :=
    Nat.card_le_card_of_injective (genGroup gGens).subtype Subtype.val_injective
  have hsym : Nat.card (Perm (Fin d)) = d.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hfac : 60 ≤ d.factorial := by omega
  by_contra hlt
  have hd4 : d ≤ 4 := by omega
  have hf4 : d.factorial ≤ Nat.factorial 4 := Nat.factorial_le hd4
  have h24 : Nat.factorial 4 = 24 := by decide
  omega

lemma normal_of_genGroup_eq {d : ℕ} {gGens reds : List (Perm (Fin d))}
    (heq : genGroup reds = genGroup gGens) {M : Subgroup (Perm (Fin d))}
    (hM : (M.subgroupOf (genGroup gGens)).Normal) :
    (M.subgroupOf (genGroup reds)).Normal := by
  constructor
  intro ⟨n, hn⟩ hnM ⟨g, hg⟩
  have hn' : (⟨n, heq ▸ hn⟩ : genGroup gGens) ∈ M.subgroupOf (genGroup gGens) := hnM
  have hconj := hM.conj_mem ⟨n, heq ▸ hn⟩ hn' ⟨g, heq ▸ hg⟩
  exact Subgroup.mem_subgroupOf.2 (by simpa [Subgroup.mem_subgroupOf] using hconj)

lemma isSimpleNonabelianTarget_of_genGroup_eq {d : ℕ}
    {gGens reds : List (Perm (Fin d))} (heq : genGroup reds = genGroup gGens)
    {M : Subgroup (Perm (Fin d))}
    [(M.subgroupOf (genGroup gGens)).Normal] [(M.subgroupOf (genGroup reds)).Normal]
    {target : SimpleTarget}
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens))) :
    IsSimpleNonabelianTarget target (genGroup reds ⧸ M.subgroupOf (genGroup reds)) := by
  let iso : genGroup gGens ≃* genGroup reds := MulEquiv.subgroupCongr heq.symm
  let φ : genGroup gGens →* (genGroup reds ⧸ M.subgroupOf (genGroup reds)) :=
    (QuotientGroup.mk' (M.subgroupOf (genGroup reds))).comp iso.toMonoidHom
  have hφ_surj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp iso.surjective
  have hφ_ker : φ.ker = M.subgroupOf (genGroup gGens) := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk' (M.subgroupOf (genGroup reds)) ⟨x, heq.symm ▸ hx⟩ = 1 ↔ x ∈ M
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    rfl
  let e : (genGroup reds ⧸ M.subgroupOf (genGroup reds)) ≃*
      (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) :=
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hφ_ker)
  exact isSimpleNonabelianTarget_of_mulEquiv e target hTarg

lemma genGroup_map_hom_eq_range {d q : ℕ} (gens : List (Perm (Fin d)))
    (proj : Perm (Fin d) → Perm (Fin q))
    (φ : genGroup gens →* Perm (Fin q)) (hφ : ∀ g (hg : g ∈ genGroup gens), φ ⟨g, hg⟩ = proj g) :
    genGroup (gens.map proj) = φ.range := by
  ext y
  constructor
  · intro hy
    unfold genGroup at hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases List.mem_map.1 hz with ⟨g, hg, rfl⟩
      have hgG := mem_genGroup_of_mem hg
      exact ⟨⟨g, hgG⟩, hφ g hgG⟩
    | one => exact ⟨1, map_one φ⟩
    | mul x y _ _ ihx ihy => exact φ.range.mul_mem ihx ihy
    | inv x _ ihx => exact φ.range.inv_mem ihx
  · rintro ⟨⟨g, hg⟩, rfl⟩
    rw [hφ g hg]
    have hmap : ∀ g (hg : g ∈ genGroup gens), proj g ∈ genGroup (gens.map proj) := by
      intro g hg
      unfold genGroup at hg
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
      | one =>
        have h1' : φ ⟨1, (genGroup gens).one_mem⟩ = 1 := map_one φ
        have h1 : proj 1 = 1 := (hφ 1 (genGroup gens).one_mem).symm.trans h1'
        rw [h1]; exact (genGroup _).one_mem
      | mul x y hx hy ihx ihy =>
        have hmul : proj (x * y) = proj x * proj y := by
          rw [← hφ _ ((genGroup gens).mul_mem hx hy), ← hφ x hx, ← hφ y hy]
          change φ (⟨x, hx⟩ * ⟨y, hy⟩) = _
          exact map_mul φ _ _
        rw [hmul]; exact (genGroup _).mul_mem ihx ihy
      | inv x hx ihx =>
        have hinv : proj x⁻¹ = (proj x)⁻¹ := by
          rw [← hφ _ ((genGroup gens).inv_mem hx), ← hφ x hx]
          change φ (⟨x, hx⟩⁻¹) = _
          exact map_inv φ _
        rw [hinv]; exact (genGroup _).inv_mem ihx
    exact hmap g hg

lemma map_subgroupOf_le_of_range_eq {d q : ℕ} {G : Subgroup (Perm (Fin d))}
    {φ : G →* Perm (Fin q)} {qGens : List (Perm (Fin q))} (hrange : genGroup qGens = φ.range)
    (M : Subgroup (Perm (Fin d))) :
    (M.subgroupOf G).map φ ≤ genGroup qGens := by
  rw [hrange]
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, rfl⟩

lemma map_subgroupOf_normal_of_range_eq {d q : ℕ} {G : Subgroup (Perm (Fin d))}
    {φ : G →* Perm (Fin q)} {qGens : List (Perm (Fin q))} (hrange : genGroup qGens = φ.range)
    (M : Subgroup (Perm (Fin d))) [hM : (M.subgroupOf G).Normal] :
    (((M.subgroupOf G).map φ).subgroupOf (genGroup qGens)).Normal := by
  constructor
  intro ⟨n, hn⟩ hnM ⟨y, hy⟩
  have hy_rng : y ∈ φ.range := hrange ▸ hy
  rcases hy_rng with ⟨g, rfl⟩
  rcases hnM with ⟨m, hmM, rfl⟩
  refine ⟨g * m * g⁻¹, hM.conj_mem m hmM g, ?_⟩
  rw [map_mul, map_mul, map_inv]
  rfl

lemma mem_map_subgroupOf_iff_of_ker_le {d q : ℕ} {G : Subgroup (Perm (Fin d))}
    {φ : G →* Perm (Fin q)} {M : Subgroup (Perm (Fin d))} (hker : φ.ker ≤ M.subgroupOf G)
    (g : G) :
    φ g ∈ (M.subgroupOf G).map φ ↔ g.1 ∈ M := by
  constructor
  · rintro ⟨m, hmM, hφm⟩
    have hinv_ker : m⁻¹ * g ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hφm, inv_mul_cancel]
    have hinv_M : m⁻¹ * g ∈ M.subgroupOf G := hker hinv_ker
    have hg_mem : m * (m⁻¹ * g) ∈ M.subgroupOf G := (M.subgroupOf G).mul_mem hmM hinv_M
    have hmul_eq : m * (m⁻¹ * g) = g := by group
    rw [hmul_eq] at hg_mem
    exact Subgroup.mem_subgroupOf.1 hg_mem
  · intro hgM
    exact ⟨g, hgM, rfl⟩

lemma isSimpleNonabelianTarget_of_hom_ker_le {d q : ℕ} {G : Subgroup (Perm (Fin d))}
    {φ : G →* Perm (Fin q)} {qGens : List (Perm (Fin q))} (hrange : genGroup qGens = φ.range)
    {M : Subgroup (Perm (Fin d))} [(M.subgroupOf G).Normal]
    (hker : φ.ker ≤ M.subgroupOf G)
    [(((M.subgroupOf G).map φ).subgroupOf (genGroup qGens)).Normal]
    (target : SimpleTarget)
    (hTarg : IsSimpleNonabelianTarget target (G ⧸ M.subgroupOf G)) :
    IsSimpleNonabelianTarget target
      (genGroup qGens ⧸ ((M.subgroupOf G).map φ).subgroupOf (genGroup qGens)) := by
  let M₂ := (M.subgroupOf G).map φ
  let φ_cod : G →* genGroup qGens := φ.codRestrict (genGroup qGens) fun g => hrange ▸ ⟨g, rfl⟩
  let ψ : G →* (genGroup qGens ⧸ M₂.subgroupOf (genGroup qGens)) :=
    (QuotientGroup.mk' (M₂.subgroupOf (genGroup qGens))).comp φ_cod
  have hψ_surj : Function.Surjective ψ := by
    intro qbar
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk'_surjective (M₂.subgroupOf (genGroup qGens)) qbar
    have hy_rng : y ∈ φ.range := hrange ▸ hy
    rcases hy_rng with ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  have hψ_ker : ψ.ker = M.subgroupOf G := by
    ext g
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk' (M₂.subgroupOf (genGroup qGens)) (φ_cod g) = 1 ↔ g.1 ∈ M
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact mem_map_subgroupOf_iff_of_ker_le hker g
  let e : (genGroup qGens ⧸ M₂.subgroupOf (genGroup qGens)) ≃* (G ⧸ M.subgroupOf G) :=
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hψ_ker)
  exact isSimpleNonabelianTarget_of_mulEquiv e target hTarg

lemma transitive_of_computeOrbitsP_not_two {O : GOracle} {d : ℕ} (hd : 1 ≤ d)
    {gens : List (Perm (Fin d))} (horb : ¬ 2 ≤ ((computeOrbitsP d gens).run O).length) :
    ∀ x y : Fin d, ∃ g ∈ genGroup gens, g x = y := by
  have hspec := computeOrbitsP_spec O hd gens
  set orbs := (computeOrbitsP d gens).run O
  cases horbs_eq : orbs with
  | nil => exact absurd horbs_eq hspec.1
  | cons pts rest =>
    cases rest with
    | cons _ _ =>
      exfalso; apply horb; simp [orbs, horbs_eq]
    | nil =>
      have hpts_mem : pts ∈ orbs := by simp [orbs, horbs_eq]
      have hcov := hspec.2.2.2.1
      have htrans_pts := (hspec.2.1 pts hpts_mem).2.2.2
      intro x y
      obtain ⟨ox, hox, hxin⟩ := hcov x
      obtain ⟨oy, hoy, hyin⟩ := hcov y
      simp only [orbs, horbs_eq, List.mem_singleton] at hox hoy
      subst hox hoy
      exact htrans_pts x y hxin hyin

lemma block_system_of_transitive {d : ℕ} (_hd : 2 ≤ d)
    {gens : List (Perm (Fin d))} {b0 : List (Fin d)} {rest : List (List (Fin d))}
    (h1q : 1 < (b0 :: rest).length) (hqd : (b0 :: rest).length < d)
    (hB : IsBlockSystemOf (b0 :: rest) gens)
    (hnd : ∀ blk ∈ b0 :: rest, blk.Nodup)
    (htrans : ∀ x y : Fin d, ∃ g ∈ genGroup gens, g x = y) :
    let B := b0 :: rest
    2 ≤ B.length ∧ B.length < d ∧ 2 ≤ b0.length ∧ b0.length < d ∧
    B.length * b0.length = d ∧ ∀ i : Fin B.length, B[i].length = b0.length := by
  let B := b0 :: rest
  have h0_lt : 0 < B.length := by simp [B]
  have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB
  have hlen_eq : ∀ i : Fin B.length, B[i].length = b0.length := by
    intro i
    obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (hB.1 ⟨0, h0_lt⟩)
    obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
    obtain ⟨g, hg, hgx₀⟩ := htrans x₀ y₀
    obtain ⟨j, hj⟩ := hB_sub.2.2 g hg ⟨0, h0_lt⟩
    have hj_eq : j = i := (hB.2.1 y₀).unique (hgx₀ ▸ hj x₀ hx₀) hy₀
    rw [hj_eq] at hj
    obtain ⟨j', hj'⟩ := hB_sub.2.2 g⁻¹ ((genGroup gens).inv_mem hg) i
    have hx₀' : g⁻¹ y₀ = x₀ := by
      rw [← hgx₀, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hj'_eq : j' = ⟨0, h0_lt⟩ := (hB.2.1 x₀).unique (hx₀' ▸ hj' y₀ hy₀) hx₀
    rw [hj'_eq] at hj'
    have hnd0 : b0.Nodup := hnd b0 List.mem_cons_self
    set blk_i := B[i.1]'i.isLt
    have hndi : blk_i.Nodup := hnd blk_i (List.getElem_mem i.isLt)
    have hcard1 : b0.toFinset.card ≤ blk_i.toFinset.card :=
      Finset.card_le_card_of_injOn (fun x => g x)
        (fun x hx => by
          simp only [Finset.mem_coe, List.mem_toFinset] at hx ⊢
          exact hj x hx)
        (fun x _ y _ hxy => g.injective hxy)
    have hcard2 : blk_i.toFinset.card ≤ b0.toFinset.card :=
      Finset.card_le_card_of_injOn (fun y => g⁻¹ y)
        (fun y hy => by
          simp only [Finset.mem_coe, List.mem_toFinset] at hy ⊢
          exact hj' y hy)
        (fun x _ y _ hxy => g⁻¹.injective hxy)
    have hle1 : b0.length ≤ blk_i.length := by
      rw [← List.toFinset_card_of_nodup hnd0, ← List.toFinset_card_of_nodup hndi]
      exact hcard1
    have hle2 : blk_i.length ≤ b0.length := by
      rw [← List.toFinset_card_of_nodup hnd0, ← List.toFinset_card_of_nodup hndi]
      exact hcard2
    change b0.length ≤ B[i].length at hle1
    change B[i].length ≤ b0.length at hle2
    omega
  have hsum_all : ∀ l : List (List (Fin d)), (∀ blk ∈ l, blk.length = b0.length) →
      (l.map List.length).sum = l.length * b0.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hl
      have ha : a.length = b0.length := hl a List.mem_cons_self
      have ht := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, ha, ht, Nat.succ_mul]
      omega
  have hprod : B.length * b0.length = d := by
    have hsum1 := sum_length_eq_of_isBlockSystemOf hB hnd
    have hmem_len : ∀ blk ∈ B, blk.length = b0.length := by
      intro blk hblk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hblk
      exact hlen_eq ⟨i, hi⟩
    rw [hsum_all B hmem_len] at hsum1
    exact hsum1
  have hb2 : 2 ≤ b0.length := by
    by_contra hlt
    have hb1 : b0.length ≤ 1 := by omega
    dsimp only [B] at hprod
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb1 with hb0 | hb1'
    · rw [hb0, mul_zero] at hprod; omega
    · rw [hb1', mul_one] at hprod; omega
  have hbd : b0.length < d := by
    dsimp only [B] at hprod
    have h2b : 2 * b0.length ≤ (b0 :: rest).length * b0.length :=
      Nat.mul_le_mul_right b0.length (by omega)
    omega
  exact ⟨h1q, hqd, hb2, hbd, hprod, hlen_eq⟩

lemma kBlk_stabilizes_blocks {O : GOracle} {d : ℕ} {reds : List (Perm (Fin d))}
    {B : List (List (Fin d))} (hB : IsBlockSystemOf B reds)
    {k : Perm (Fin d)} (hk : k ∈ genGroup ((computeBlockKernelP d reds B).run O))
    (i : Fin B.length) :
    ∀ x ∈ B[i], k x ∈ B[i] := by
  have hspec := computeBlockKernelP_spec O reds hB
  obtain ⟨hkG, hkind⟩ := hspec.2.2.1 k hk
  have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB
  obtain ⟨j, hj⟩ := hB_sub.2.2 k hkG i
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (hB.1 i)
  have h1 : k x₀ ∈ B[j] := hj x₀ hx₀
  have h2 : k x₀ ∈ B[blockPermOf B k i] := blockPermOf_spec hB_sub hkG i x₀ hx₀
  have hbp : blockPermOf B k i = i := by
    have hhom := (induceOnBlocks_eq_hom hB_sub hkG).symm.trans hkind
    exact congrFun (congrArg DFunLike.coe hhom) i
  have h2' : k x₀ ∈ B[i] := by
    have heqb : B[blockPermOf B k i] = B[i] := congrArg (fun idx : Fin B.length => B[idx]) hbp
    exact heqb ▸ h2
  have hji : j = i := (hB.2.1 (k x₀)).unique h1 h2'
  intro x hx
  have heqb : B[i] = B[j] := congrArg (fun idx : Fin B.length => B[idx]) hji.symm
  rw [heqb]
  exact hj x (heqb ▸ hx)

lemma restrictPerm_mul {d : ℕ} {pts : List (Fin d)} (hnd : pts.Nodup)
    {G : Subgroup (Perm (Fin d))} (hinv : ∀ g ∈ G, ∀ y ∈ pts, g y ∈ pts)
    {g₁ g₂ : Perm (Fin d)} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    restrictPerm pts (g₁ * g₂) = restrictPerm pts g₁ * restrictPerm pts g₂ := by
  let φ := restrictPermHom pts hnd G hinv
  simpa [φ, restrictPermHom] using map_mul φ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩

lemma induceOnBlocks_mul_sub {d : ℕ} {B : List (List (Fin d))} {G : Subgroup (Perm (Fin d))}
    (hB_sub : IsBlockSystemSubgroup B G) {g₁ g₂ : Perm (Fin d)} (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) :
    induceOnBlocks B (g₁ * g₂) = induceOnBlocks B g₁ * induceOnBlocks B g₂ := by
  let φ := induceOnBlocksHom B G hB_sub
  have h1 : induceOnBlocks B (g₁ * g₂) = φ ⟨g₁ * g₂, G.mul_mem hg₁ hg₂⟩ :=
    induceOnBlocks_eq_hom hB_sub (G.mul_mem hg₁ hg₂)
  have h2 : induceOnBlocks B g₁ = φ ⟨g₁, hg₁⟩ := induceOnBlocks_eq_hom hB_sub hg₁
  have h3 : induceOnBlocks B g₂ = φ ⟨g₂, hg₂⟩ := induceOnBlocks_eq_hom hB_sub hg₂
  have hm : φ (⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩) = φ ⟨g₁, hg₁⟩ * φ ⟨g₂, hg₂⟩ :=
    φ.map_mul ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
  have hmul : (⟨g₁, hg₁⟩ * ⟨g₂, hg₂⟩ : G) = ⟨g₁ * g₂, G.mul_mem hg₁ hg₂⟩ := rfl
  rw [hmul] at hm
  rw [h1, h2, h3]
  exact hm

lemma induceOnBlocks_mul {d : ℕ} {B : List (List (Fin d))} {gens : List (Perm (Fin d))}
    (hB : IsBlockSystemOf B gens) {g₁ g₂ : Perm (Fin d)}
    (hg₁ : g₁ ∈ genGroup gens) (hg₂ : g₂ ∈ genGroup gens) :
    induceOnBlocks B (g₁ * g₂) = induceOnBlocks B g₁ * induceOnBlocks B g₂ :=
  induceOnBlocks_mul_sub (isBlockSystemSubgroup_of_isBlockSystemOf hB) hg₁ hg₂

lemma restrictPerm_eq_one_iff {d : ℕ} {pts : List (Fin d)} (hnd : pts.Nodup)
    {g : Perm (Fin d)} (hg_inv : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts) :
    restrictPerm pts g = 1 ↔ ∀ x ∈ pts, g x = x := by
  constructor
  · intro hres x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have happ := restrictPerm_apply hnd hg_inv ⟨j, hj⟩
    have hfin : restrictPerm pts g ⟨j, hj⟩ = ⟨j, hj⟩ := by
      rw [hres, Perm.one_apply]
    have hval := congrArg (fun k : Fin pts.length => pts[k]) hfin
    exact (hval.symm.trans happ).symm
  · intro hfix
    apply Perm.ext; intro i
    have happ := restrictPerm_apply hnd hg_inv i
    have hgi : g pts[i] = pts[i] := hfix _ (List.getElem_mem i.isLt)
    rw [hgi] at happ
    have hinj := List.nodup_iff_injective_getElem.1 hnd
    have heq_idx := hinj (by simpa using happ)
    have h1_apply : ((1 : Perm (Fin pts.length)) i) = i := Perm.one_apply i
    rw [h1_apply]
    exact heq_idx

lemma ker_block0_le_of_normal {d : ℕ} {reds : List (Perm (Fin d))}
    {b0 : List (Fin d)} {rest : List (List (Fin d))}
    (hB : IsBlockSystemOf (b0 :: rest) reds)
    (htrans : ∀ x y : Fin d, ∃ g ∈ genGroup reds, g x = y)
    {K M : Subgroup (Perm (Fin d))} (hKG : K ≤ genGroup reds)
    (hK_norm : ∀ g ∈ genGroup reds, ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    [(M.subgroupOf (genGroup reds)).Normal]
    (i₀ : Fin (b0 :: rest).length)
    (hi₀ : ∀ k' ∈ K, (∀ y ∈ (b0 :: rest)[i₀], k' y = y) → k' ∈ M)
    {k : Perm (Fin d)} (hk : k ∈ K) (hk0 : ∀ x ∈ b0, k x = x) :
    k ∈ M := by
  let B := b0 :: rest
  have h0_lt : 0 < B.length := by simp [B]
  have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hB
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (hB.1 ⟨0, h0_lt⟩)
  obtain ⟨y₀, hy₀⟩ := List.exists_mem_of_ne_nil _ (hB.1 i₀)
  obtain ⟨g, hg, hgx₀⟩ := htrans x₀ y₀
  have hginv_blk : ∀ y ∈ B[i₀], g⁻¹ y ∈ b0 := by
    obtain ⟨j, hj⟩ := hB_sub.2.2 g⁻¹ ((genGroup reds).inv_mem hg) i₀
    have hx₀' : g⁻¹ y₀ = x₀ := by
      rw [← hgx₀, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hj_eq : j = ⟨0, h0_lt⟩ := (hB.2.1 x₀).unique (hx₀' ▸ hj y₀ hy₀) hx₀
    rw [hj_eq] at hj
    exact hj
  let k' := g * k * g⁻¹
  have hk'_K : k' ∈ K := hK_norm g hg k hk
  have hk'_fix : ∀ y ∈ B[i₀], k' y = y := by
    intro y hy
    change g (k (g⁻¹ y)) = y
    rw [hk0 (g⁻¹ y) (hginv_blk y hy), ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have hk'_M : k' ∈ M := hi₀ k' hk'_K hk'_fix
  have hk'_G : k' ∈ genGroup reds := hKG hk'_K
  have hconj := ‹(M.subgroupOf (genGroup reds)).Normal›.conj_mem
    ⟨k', hk'_G⟩ hk'_M ⟨g⁻¹, (genGroup reds).inv_mem hg⟩
  have heq : g⁻¹ * k' * g = k := by simp only [k']; group
  simpa [Subgroup.mem_subgroupOf, heq] using hconj

lemma poly_sq_bound (a b Q d : ℕ) (hd : 2 ≤ d) :
    a * (d * d) + b * d + Q + 4 ≤ (a + b + 1) * (Q + d + 2) ^ 2 := by
  have hd_X : d ≤ Q + d + 2 := by omega
  have hQ_X : Q + 4 ≤ Q + d + 2 := by omega
  have hX_sq : Q + d + 2 ≤ (Q + d + 2) * (Q + d + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdd : d * d ≤ (Q + d + 2) * (Q + d + 2) := Nat.mul_le_mul hd_X hd_X
  have hd2 : d ≤ (Q + d + 2) * (Q + d + 2) := hd_X.trans hX_sq
  have hQ2 : Q + 4 ≤ (Q + d + 2) * (Q + d + 2) := hQ_X.trans hX_sq
  rw [sq]
  nlinarith

lemma poly_sq_bound_two (Q d : ℕ) (hd : 2 ≤ d) :
    d * d + d + 2 ≤ 2 * (Q + d + 2) ^ 2 := by
  have hd_X : d ≤ Q + d + 2 := by omega
  have hX_sq : Q + d + 2 ≤ (Q + d + 2) * (Q + d + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdd : d * d ≤ (Q + d + 2) * (Q + d + 2) := Nat.mul_le_mul hd_X hd_X
  have hd2 : d + 2 ≤ (Q + d + 2) * (Q + d + 2) := (by omega : d + 2 ≤ Q + d + 2).trans hX_sq
  rw [sq]
  nlinarith

end AuxHelpers

/-! ## 2. Algorithm: `findSimpleQuotientsAuxP` and `findSimpleQuotientsP` -/

section Algorithm

/-- Structural-fuel recursive finder for all `SimpleQuotCand d target` of `⟨gGens⟩`. -/
def findSimpleQuotientsAuxP (fuel d : ℕ) (gGens : List (Perm (Fin d)))
    (target : SimpleTarget) : GProg (List (SimpleQuotCand d target)) := do
  match fuel with
  | 0 => pure []
  | fuel' + 1 =>
    if _hd : 2 ≤ d then
      let reds ← simsReduceP gGens
      let orbs ← computeOrbitsP d reds
      if _horbs : 2 ≤ orbs.length then
        let bigOrbs := orbs.filter fun pts => decide (2 ≤ pts.length)
        let candLists ← bigOrbs.mapM fun pts => do
          let cGens ← pointStabChainP d reds pts
          let subGens := reds.map (restrictPerm pts)
          let subCands ← findSimpleQuotientsAuxP fuel' pts.length subGens target
          subCands.mapM (pullbackQuotMapP d pts.length reds cGens (restrictPerm pts) target)
        pure candLists.flatten
      else
        match ← findBlockSystemP d reds with
        | none => primitiveSimpleQuotientsP d reds target
        | some B =>
          match B with
          | [] => pure []
          | b0 :: _ =>
            let q := B.length
            let b := b0.length
            let kBlkGens ← computeBlockKernelP d reds B
            let topSubGens := reds.map (induceOnBlocks B)
            let topSubCands ← findSimpleQuotientsAuxP fuel' q topSubGens target
            let topCands ← topSubCands.mapM
              (pullbackQuotMapP d q reds kBlkGens (induceOnBlocks B) target)
            let k1KerGens ← pointStabChainP d kBlkGens b0
            let botSubGens := kBlkGens.map (restrictPerm b0)
            let botSubCands ← findSimpleQuotientsAuxP fuel' b botSubGens target
            let botKCands ← botSubCands.mapM
              (pullbackQuotMapP d b kBlkGens k1KerGens (restrictPerm b0) target)
            let botLiftOpts ← botKCands.mapM (liftNormalSimpleQuotP d reds kBlkGens target)
            pure (topCands ++ botLiftOpts.filterMap id)
    else
      pure []

/-- Enumerate all nonabelian simple quotients of `⟨gGens⟩` matching `target`. -/
def findSimpleQuotientsP (d : ℕ) (gGens : List (Perm (Fin d))) (target : SimpleTarget) :
    GProg (List (SimpleQuotCand d target)) :=
  findSimpleQuotientsAuxP d d gGens target

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findSimpleQuotientsAuxP
#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findSimpleQuotientsP

end Algorithm

/-! ## 3. Soundness, `diagGens` bound, and candidate count `≤ d / 2` -/

section Soundness

theorem findSimpleQuotientsAuxP_sound_and_count (O : GOracle) :
    ∀ (fuel d : ℕ) (gGens : List (Perm (Fin d))) (target : SimpleTarget),
      d ≤ fuel →
      let res := (findSimpleQuotientsAuxP fuel d gGens target).run O
      (∀ cand ∈ res, cand.Valid gGens ∧ cand.diagGens.length ≤ 2 * d * d + 2) ∧
      res.length ≤ d / 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d gGens target hle
    have hd0 : d = 0 := by omega
    subst hd0
    simp [findSimpleQuotientsAuxP]
  | succ fuel' ih =>
    intro d gGens target hle
    dsimp only [findSimpleQuotientsAuxP]
    by_cases hd : 2 ≤ d
    · rw [dite_eq_left hd, Prog.run_bind]
      set reds := (simsReduceP gGens).run O
      have hreds_spec := simsReduceP_spec O gGens
      have hreds_eq : genGroup reds = genGroup gGens := hreds_spec.1
      have hreds_len : reds.length ≤ d * d := hreds_spec.2
      rw [Prog.run_bind]
      set orbs := (computeOrbitsP d reds).run O
      have horbs_spec := computeOrbitsP_spec O (by omega : 1 ≤ d) reds
      by_cases horbs : 2 ≤ orbs.length
      · rw [dite_eq_left horbs, Prog.run_bind, Prog.run_pure']
        set bigOrbs := orbs.filter fun pts => decide (2 ≤ pts.length)
        have hbig_elem : ∀ pts ∈ bigOrbs,
            pts ∈ orbs ∧ 2 ≤ pts.length ∧ pts.length < d ∧
            pts.Nodup ∧ (∀ g ∈ genGroup reds, ∀ y ∈ pts, g y ∈ pts) := by
          intro pts hpts
          obtain ⟨horb_m, hdec⟩ := List.mem_filter.1 hpts
          have hpts_len2 : 2 ≤ pts.length := of_decide_eq_true hdec
          have hpts_lt : pts.length < d := calc
            pts.length < (orbs.map List.length).sum := mem_lt_map_length_sum_of_two_le horbs
              (fun o ho => List.length_pos_of_ne_nil (horbs_spec.2.1 o ho).1) horb_m
            _ = d := horbs_spec.2.2.2.2
          have ho := horbs_spec.2.1 pts horb_m
          exact ⟨horb_m, hpts_len2, hpts_lt, ho.2.1, ho.2.2.1⟩
        let stepProg := fun pts : List (Fin d) => do
          let cGens ← pointStabChainP d reds pts
          let subGens := reds.map (restrictPerm pts)
          let subCands ← findSimpleQuotientsAuxP fuel' pts.length subGens target
          subCands.mapM (pullbackQuotMapP d pts.length reds cGens (restrictPerm pts) target)
        have hstep_ok : ∀ pts ∈ bigOrbs,
            let cs := (stepProg pts).run O
            (∀ cand ∈ cs, cand.Valid gGens ∧ cand.diagGens.length ≤ 2 * d * d + 2) ∧
            cs.length ≤ pts.length / 2 := by
          intro pts hpts
          obtain ⟨_, hpts2, hpts_lt, hnd, hinv⟩ := hbig_elem pts hpts
          have hpts_fuel : pts.length ≤ fuel' := by omega
          have hsub_ih := ih pts.length (reds.map (restrictPerm pts)) target hpts_fuel
          set cGens := (pointStabChainP d reds pts).run O
          set subCands := (findSimpleQuotientsAuxP fuel' pts.length (reds.map (restrictPerm pts)) target).run O
          have hcStab := pointStabChainP_spec O d reds pts
          have hC_le : genGroup cGens ≤ genGroup reds := by
            change genGroup ((pointStabChainP d reds pts).run O) ≤ genGroup reds
            rw [hcStab.1]; exact inf_le_left
          have hHom : ∀ g₁ ∈ genGroup reds, ∀ g₂ ∈ genGroup reds,
              restrictPerm pts (g₁ * g₂) = restrictPerm pts g₁ * restrictPerm pts g₂ :=
            fun g₁ hg₁ g₂ hg₂ => restrictPerm_mul hnd hinv hg₁ hg₂
          have hKer : ∀ g ∈ genGroup reds, restrictPerm pts g = 1 ↔ g ∈ genGroup cGens := by
            intro g hg
            change restrictPerm pts g = 1 ↔ g ∈ genGroup ((pointStabChainP d reds pts).run O)
            have hinv_g : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts := fun y hy =>
              ⟨hinv g hg y hy, hinv g⁻¹ ((genGroup reds).inv_mem hg) y hy⟩
            rw [hcStab.1, Subgroup.mem_inf, restrictPerm_eq_one_iff hnd hinv_g]
            constructor
            · intro hfix
              refine ⟨hg, ?_⟩
              rw [Subgroup.mem_iInf]; intro x
              rw [Subgroup.mem_iInf]; intro hx
              exact hfix x hx
            · rintro ⟨_, hfix⟩ x hx
              exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hfix x) hx
          dsimp only [stepProg]
          rw [Prog.run_bind, Prog.run_bind, Prog.run_mapM]
          refine ⟨?_, ?_⟩
          · intro cand hcand
            rcases List.mem_map.1 hcand with ⟨subCand, hsub_mem, rfl⟩
            have hpb := pullbackQuotMapP_spec O hC_le hHom hKer (hsub_ih.1 subCand hsub_mem).1
            refine ⟨valid_of_genGroup_eq hreds_eq hpb.1, ?_⟩
            have hdl := hpb.2.1
            nlinarith [hreds_len, hdl]
          · simp only [List.length_map]
            exact hsub_ih.2
        rw [Prog.run_mapM]
        refine ⟨?_, ?_⟩
        · intro cand hcand
          rw [List.mem_flatten] at hcand
          rcases hcand with ⟨cs, hcs, hcand_mem⟩
          rcases List.mem_map.1 hcs with ⟨pts, hpts, rfl⟩
          exact (hstep_ok pts hpts).1 cand hcand_mem
        · rw [List.length_flatten, List.map_map]
          have hsum_step : (bigOrbs.map fun pts => ((stepProg pts).run O).length).sum ≤
              (bigOrbs.map fun x => x.length / 2).sum :=
            List.sum_le_sum fun pts hpts => (hstep_ok pts hpts).2
          have hdiv := div_two_sum_le (bigOrbs.map List.length)
          rw [List.map_map] at hdiv
          have hbig_le_d : (bigOrbs.map List.length).sum ≤ d :=
            (filter_map_length_sum_le _ orbs).trans_eq horbs_spec.2.2.2.2
          dsimp only [Function.comp_def] at hdiv ⊢
          dsimp only [stepProg] at hsum_step
          omega
      · rw [dite_eq_right horbs, Prog.run_bind]
        cases hBS : (findBlockSystemP d reds).run O with
        | none =>
          simp only []
          have hprim := primitiveSimpleQuotientsP_sound_and_count O d reds target
          have hdiag := primitiveSimpleQuotientsP_diag_len_le O d reds target
          refine ⟨fun cand hc => ⟨valid_of_genGroup_eq hreds_eq (hprim.1 cand hc), ?_⟩, hprim.2⟩
          have hdl := hdiag cand hc
          nlinarith [hreds_len, hdl]
        | some B =>
          cases B with
          | nil =>
            exfalso
            have hlt := (findBlockSystemP_sound O hBS).1
            simp at hlt
          | cons b0 rest =>
            simp only []
            set B := b0 :: rest
            have hsound := findBlockSystemP_sound O hBS
            have hnd := findBlockSystemP_nodup O hBS
            have htrans := transitive_of_computeOrbitsP_not_two (O := O) (by omega : 1 ≤ d) horbs
            have hblk := block_system_of_transitive hd hsound.1 hsound.2.1 hsound.2.2 hnd htrans
            have hq_fuel : B.length ≤ fuel' := by omega
            have hb_fuel : b0.length ≤ fuel' := by omega
            rw [Prog.run_bind]
            set kBlkGens := (computeBlockKernelP d reds B).run O
            have hk_spec := computeBlockKernelP_spec O reds hsound.2.2
            have hk_le : genGroup kBlkGens ≤ genGroup reds := fun k hk => (hk_spec.2.2.1 k hk).1
            rw [Prog.run_bind]
            set topSubCands := (findSimpleQuotientsAuxP fuel' B.length
              (reds.map (induceOnBlocks B)) target).run O
            have htop_ih := ih B.length (reds.map (induceOnBlocks B)) target hq_fuel
            rw [Prog.run_bind]
            set topCands := (topSubCands.mapM
              (pullbackQuotMapP d B.length reds kBlkGens (induceOnBlocks B) target)).run O
            have hHom_top : ∀ g₁ ∈ genGroup reds, ∀ g₂ ∈ genGroup reds,
                induceOnBlocks B (g₁ * g₂) = induceOnBlocks B g₁ * induceOnBlocks B g₂ :=
              fun g₁ hg₁ g₂ hg₂ => induceOnBlocks_mul hsound.2.2 hg₁ hg₂
            have hKer_top : ∀ g ∈ genGroup reds,
                induceOnBlocks B g = 1 ↔ g ∈ genGroup kBlkGens := fun g hg =>
              ⟨fun h => hk_spec.2.2.2.1 g hg h, fun h => (hk_spec.2.2.1 g h).2⟩
            have htopCands_eq : topCands = topSubCands.map
                (fun sc => (pullbackQuotMapP d B.length reds kBlkGens (induceOnBlocks B) target sc).run O) :=
              Prog.run_mapM O _ topSubCands
            have htop_ok : ∀ cand ∈ topCands,
                cand.Valid gGens ∧ cand.diagGens.length ≤ 2 * d * d + 2 := by
              intro cand hcand
              rw [htopCands_eq, List.mem_map] at hcand
              rcases hcand with ⟨sc, hsc, rfl⟩
              have hpb := pullbackQuotMapP_spec O hk_le hHom_top hKer_top (htop_ih.1 sc hsc).1
              exact ⟨valid_of_genGroup_eq hreds_eq hpb.1, by nlinarith [hreds_len, hpb.2.1]⟩
            rw [Prog.run_bind]
            set k1KerGens := (pointStabChainP d kBlkGens b0).run O
            rw [Prog.run_bind]
            set botSubCands := (findSimpleQuotientsAuxP fuel' b0.length
              (kBlkGens.map (restrictPerm b0)) target).run O
            have hbot_ih := ih b0.length (kBlkGens.map (restrictPerm b0)) target hb_fuel
            rw [Prog.run_bind]
            set botKCands := (botSubCands.mapM
              (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target)).run O
            have hbotKCands_eq : botKCands = botSubCands.map
                (fun sc => (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target sc).run O) :=
              Prog.run_mapM O _ botSubCands
            have hk1Stab := pointStabChainP_spec O d kBlkGens b0
            have hC_bot_le : genGroup k1KerGens ≤ genGroup kBlkGens := by
              change genGroup ((pointStabChainP d kBlkGens b0).run O) ≤ genGroup kBlkGens
              rw [hk1Stab.1]; exact inf_le_left
            have hb0_nd : b0.Nodup := hnd b0 List.mem_cons_self
            have hb0_inv : ∀ k ∈ genGroup kBlkGens, ∀ x ∈ b0, k x ∈ b0 := fun k hk =>
              kBlk_stabilizes_blocks hsound.2.2 hk ⟨0, by simp [B]⟩
            have hHom_bot : ∀ k₁ ∈ genGroup kBlkGens, ∀ k₂ ∈ genGroup kBlkGens,
                restrictPerm b0 (k₁ * k₂) = restrictPerm b0 k₁ * restrictPerm b0 k₂ :=
              fun k₁ hk₁ k₂ hk₂ => restrictPerm_mul hb0_nd hb0_inv hk₁ hk₂
            have hKer_bot : ∀ k ∈ genGroup kBlkGens,
                restrictPerm b0 k = 1 ↔ k ∈ genGroup k1KerGens := by
              intro k hk
              change restrictPerm b0 k = 1 ↔ k ∈ genGroup ((pointStabChainP d kBlkGens b0).run O)
              have hinv_k : ∀ y ∈ b0, k y ∈ b0 ∧ k⁻¹ y ∈ b0 := fun y hy =>
                ⟨hb0_inv k hk y hy, hb0_inv k⁻¹ ((genGroup kBlkGens).inv_mem hk) y hy⟩
              rw [hk1Stab.1, Subgroup.mem_inf, restrictPerm_eq_one_iff hb0_nd hinv_k]
              constructor
              · intro hfix
                refine ⟨hk, ?_⟩
                rw [Subgroup.mem_iInf]; intro x
                rw [Subgroup.mem_iInf]; intro hx
                exact hfix x hx
              · rintro ⟨_, hfix⟩ x hx
                exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hfix x) hx
            rw [Prog.run_bind, Prog.run_pure', Prog.run_mapM]
            refine ⟨?_, ?_⟩
            · intro cand hcand
              rcases List.mem_append.1 hcand with htop_m | hbot_m
              · exact htop_ok cand htop_m
              · rw [List.mem_filterMap] at hbot_m
                rcases hbot_m with ⟨opt, hopt, hid⟩
                rcases List.mem_map.1 hopt with ⟨bk, hbk, rfl⟩
                rw [hbotKCands_eq, List.mem_map] at hbk
                rcases hbk with ⟨sc, hsc, rfl⟩
                have hpb := pullbackQuotMapP_spec O hC_bot_le hHom_bot hKer_bot (hbot_ih.1 sc hsc).1
                simp only [id_eq] at hid
                have hlft := liftNormalSimpleQuotP_sound O hk_le hpb.1 hid
                exact ⟨valid_of_genGroup_eq hreds_eq hlft.1, by nlinarith [hreds_len, hlft.2.2]⟩
            · rw [List.length_append, htopCands_eq, List.length_map]
              have hflt_le : ((botKCands.map (fun x =>
                  (liftNormalSimpleQuotP d reds kBlkGens target x).run O)).filterMap id).length ≤
                  botSubCands.length := by
                calc _ ≤ (botKCands.map (fun x =>
                    (liftNormalSimpleQuotP d reds kBlkGens target x).run O)).length :=
                    filterMap_id_length_le _
                  _ = botKCands.length := List.length_map _
                  _ = botSubCands.length := by rw [hbotKCands_eq, List.length_map]
              have hq_div := htop_ih.2
              have hb_div := hbot_ih.2
              dsimp only [topSubCands, botSubCands] at hflt_le ⊢
              have hsum_qb : B.length + b0.length ≤ d := by
                have hq2 := hblk.1
                have hb2 := hblk.2.2.1
                have hprod : B.length * b0.length = d := hblk.2.2.2.2.1
                nlinarith
              omega
    · rw [dite_eq_right hd, Prog.run_pure']
      constructor
      · intro _ hc
        cases hc
      · simp

theorem findSimpleQuotientsP_sound_and_count (O : GOracle) (d : ℕ)
    (gGens : List (Perm (Fin d))) (target : SimpleTarget) :
    let res := (findSimpleQuotientsP d gGens target).run O
    (∀ cand ∈ res, cand.Valid gGens ∧ cand.diagGens.length ≤ 2 * d * d + 2) ∧
    res.length ≤ d / 2 :=
  findSimpleQuotientsAuxP_sound_and_count O d d gGens target le_rfl

end Soundness

/-! ## 4. Completeness (unconditional for any `d`) -/

section Completeness

private lemma branch3B_complete {O : GOracle} {fuel' d : ℕ}
    (ih : ∀ d' : ℕ, ∀ (gGens' : List (Perm (Fin d'))) (target : SimpleTarget)
      (M' : Subgroup (Perm (Fin d'))), [(M'.subgroupOf (genGroup gGens')).Normal] →
      M' ≤ genGroup gGens' →
      IsSimpleNonabelianTarget target (genGroup gGens' ⧸ M'.subgroupOf (genGroup gGens')) →
      d' ≤ fuel' →
      ∃ cand ∈ (findSimpleQuotientsAuxP fuel' d' gGens' target).run O, genGroup cand.kerGens = M')
    {reds : List (Perm (Fin d))} {b0 : List (Fin d)} {rest : List (List (Fin d))}
    (hB : IsBlockSystemOf (b0 :: rest) reds)
    (hnd : ∀ blk ∈ b0 :: rest, blk.Nodup)
    (htrans : ∀ x y : Fin d, ∃ g ∈ genGroup reds, g x = y)
    (hb_fuel : b0.length ≤ fuel')
    {target : SimpleTarget} {M : Subgroup (Perm (Fin d))}
    [(M.subgroupOf (genGroup reds)).Normal] (hMG : M ≤ genGroup reds)
    (hTarg : IsSimpleNonabelianTarget target (genGroup reds ⧸ M.subgroupOf (genGroup reds)))
    (hNotK : ¬ genGroup ((computeBlockKernelP d reds (b0 :: rest)).run O) ≤ M) :
    let B := b0 :: rest
    let kBlkGens := (computeBlockKernelP d reds B).run O
    let k1KerGens := (pointStabChainP d kBlkGens b0).run O
    let botSubGens := kBlkGens.map (restrictPerm b0)
    let botSubCands := (findSimpleQuotientsAuxP fuel' b0.length botSubGens target).run O
    let botKCands := (botSubCands.mapM
      (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target)).run O
    let botLiftOpts := (botKCands.mapM (liftNormalSimpleQuotP d reds kBlkGens target)).run O
    ∃ cand ∈ botLiftOpts.filterMap id, genGroup cand.kerGens = M := by
  classical
  intro B kBlkGens k1KerGens botSubGens botSubCands botKCands botLiftOpts
  set G := genGroup reds
  set K := genGroup kBlkGens
  have hk_spec := computeBlockKernelP_spec O reds hB
  have hK_le : K ≤ G := fun k hk => (hk_spec.2.2.1 k hk).1
  have hK_norm : ∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K := hk_spec.2.2.2.2
  have hTarg_sim := isSimpleNonabelianTarget_simple_and_perf target hTarg
  have hQ60 : 60 ≤ Nat.card (G ⧸ M.subgroupOf G) :=
    isSimpleNonabelianTarget_card_ge_60 target hTarg
  have hQ_nontriv : (⊤ : Subgroup (G ⧸ M.subgroupOf G)) ≠ ⊥ := by
    intro htop
    have hc : Nat.card (G ⧸ M.subgroupOf G) = 1 := by
      rw [← Subgroup.card_top, htop, Subgroup.card_bot]
    omega
  let πG : G →* (G ⧸ M.subgroupOf G) := QuotientGroup.mk' (M.subgroupOf G)
  let ψ : K →* (G ⧸ M.subgroupOf G) := πG.comp (Subgroup.inclusion hK_le)
  have hKG_norm : ((K.subgroupOf G).map πG).Normal := by
    have : (K.subgroupOf G).Normal := ⟨fun ⟨k, hkG⟩ hkK ⟨g, hgG⟩ => hK_norm g hgG k hkK⟩
    exact Subgroup.Normal.map this πG (QuotientGroup.mk'_surjective (M.subgroupOf G))
  have hψ_range_ne_bot : (K.subgroupOf G).map πG ≠ ⊥ := by
    intro hbot
    apply hNotK
    intro k hk
    have hmem : πG ⟨k, hK_le hk⟩ ∈ (⊥ : Subgroup (G ⧸ M.subgroupOf G)) :=
      hbot ▸ ⟨⟨k, hK_le hk⟩, hk, rfl⟩
    rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hmem
    exact hmem
  have hψ_map_top : (K.subgroupOf G).map πG = ⊤ :=
    (hTarg_sim.1.eq_bot_or_eq_top_of_normal _).resolve_left hψ_range_ne_bot
  have hψ_surj : Function.Surjective ψ := by
    intro qbar
    have hq_mem : qbar ∈ (K.subgroupOf G).map πG := hψ_map_top.symm ▸ Subgroup.mem_top qbar
    rcases hq_mem with ⟨⟨k, hkG⟩, hkK, rfl⟩
    exact ⟨⟨k, hkK⟩, rfl⟩
  have hψ_ker : ψ.ker = (M ⊓ K).subgroupOf K := by
    ext ⟨k, hk⟩
    rw [MonoidHom.mem_ker]
    change πG ⟨k, hK_le hk⟩ = 1 ↔ k ∈ M ⊓ K
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact ⟨fun hm => ⟨hm, hk⟩, fun hmk => hmk.1⟩
  have hMK_norm : ((M ⊓ K).subgroupOf K).Normal := by rw [← hψ_ker]; infer_instance
  let eKQ : (K ⧸ (M ⊓ K).subgroupOf K) ≃* (G ⧸ M.subgroupOf G) :=
    (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have hTarg_K : IsSimpleNonabelianTarget target (K ⧸ (M ⊓ K).subgroupOf K) :=
    isSimpleNonabelianTarget_of_mulEquiv eKQ target hTarg
  have hTarg_K_sim := isSimpleNonabelianTarget_simple_and_perf target hTarg_K
  have hQ_K_nontriv : (⊤ : Subgroup (K ⧸ (M ⊓ K).subgroupOf K)) ≠ ⊥ := by
    intro htop
    have hc : Nat.card (K ⧸ (M ⊓ K).subgroupOf K) = 1 := by
      rw [← Subgroup.card_top, htop, Subgroup.card_bot]
    have hec := Nat.card_congr eKQ.toEquiv
    omega
  have hB_pos : 0 < B.length := List.length_pos_of_ne_nil (by simp [B])
  let K_blk : Fin B.length → Subgroup K := fun i =>
    (restrictPermHom B[i] (hnd B[i.1] (List.getElem_mem i.isLt)) K (fun k hk =>
      kBlk_stabilizes_blocks hB hk i)).ker
  have hK_blk_norm : ∀ i : Fin B.length, (K_blk i).Normal := fun i => inferInstance
  have hK_inf : ⨅ i : Fin B.length, K_blk i = ⊥ := by
    rw [eq_bot_iff]
    intro ⟨k, hk⟩ hmem
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨i, hxi, _⟩ := hB.2.1 x
    have hi_ker : (⟨k, hk⟩ : K) ∈ K_blk i := Subgroup.mem_iInf.1 hmem i
    rw [MonoidHom.mem_ker] at hi_ker
    have hinv_k : ∀ y ∈ B[i], k y ∈ B[i] ∧ k⁻¹ y ∈ B[i] := fun y hy =>
      ⟨kBlk_stabilizes_blocks hB hk i y hy,
       kBlk_stabilizes_blocks hB (K.inv_mem hk) i y hy⟩
    have hfix := (restrictPerm_eq_one_iff (hnd B[i.1] (List.getElem_mem i.isLt)) hinv_k).1 hi_ker
    exact hfix x hxi
  obtain ⟨m, hm_len⟩ : ∃ m : ℕ, B.length = m + 1 := ⟨B.length - 1, by omega⟩
  let fCongr := finCongr hm_len.symm
  let πK : K →* (K ⧸ (M ⊓ K).subgroupOf K) := QuotientGroup.mk' ((M ⊓ K).subgroupOf K)
  have hex := exists_ker_le_of_nonabelian_simple m (fun a => K_blk (fCongr a))
    (fun a => hK_blk_norm (fCongr a))
    (by
      rw [eq_bot_iff]; intro x hx; rw [← hK_inf, Subgroup.mem_iInf]
      intro i
      have hx' := Subgroup.mem_iInf.1 hx (fCongr.symm i)
      simpa [fCongr] using hx')
    πK (QuotientGroup.mk'_surjective _) hQ_K_nontriv
    (fun N hN => hTarg_K_sim.1.eq_bot_or_eq_top_of_normal N) hTarg_K_sim.2
  rcases hex with ⟨a₀, ha₀⟩
  let i₀ := fCongr a₀
  have hi₀_fix : ∀ k' ∈ K, (∀ y ∈ B[i₀], k' y = y) → k' ∈ M := by
    intro k' hk' hfix
    have hk'_blk : (⟨k', hk'⟩ : K) ∈ K_blk i₀ := by
      rw [MonoidHom.mem_ker]
      have hinv_k : ∀ y ∈ B[i₀], k' y ∈ B[i₀] ∧ k'⁻¹ y ∈ B[i₀] := fun y hy =>
        ⟨kBlk_stabilizes_blocks hB hk' i₀ y hy,
         kBlk_stabilizes_blocks hB (K.inv_mem hk') i₀ y hy⟩
      exact (restrictPerm_eq_one_iff (hnd B[i₀.1] (List.getElem_mem i₀.isLt)) hinv_k).2 hfix
    have hmem_pi : (⟨k', hk'⟩ : K) ∈ πK.ker := ha₀ hk'_blk
    rw [QuotientGroup.ker_mk'] at hmem_pi
    exact hmem_pi.1
  have hker0 : K_blk ⟨0, hB_pos⟩ ≤ (M ⊓ K).subgroupOf K := by
    rintro ⟨k, hk⟩ hk_blk
    rw [MonoidHom.mem_ker] at hk_blk
    have hk_fix0 : ∀ x ∈ b0, k x = x := by
      have hinv_k : ∀ y ∈ b0, k y ∈ b0 ∧ k⁻¹ y ∈ b0 := fun y hy =>
        ⟨kBlk_stabilizes_blocks hB hk ⟨0, hB_pos⟩ y hy,
         kBlk_stabilizes_blocks hB (K.inv_mem hk) ⟨0, hB_pos⟩ y hy⟩
      exact (restrictPerm_eq_one_iff (hnd b0 List.mem_cons_self) hinv_k).1 hk_blk
    exact ⟨ker_block0_le_of_normal hB htrans hK_le hK_norm i₀ hi₀_fix hk hk_fix0, hk⟩
  have hb0_nd : b0.Nodup := hnd b0 List.mem_cons_self
  have hb0_inv : ∀ k ∈ K, ∀ x ∈ b0, k x ∈ b0 := fun k hk =>
    kBlk_stabilizes_blocks hB hk ⟨0, hB_pos⟩
  let ρ₀ : K →* Perm (Fin b0.length) := restrictPermHom b0 hb0_nd K hb0_inv
  have hrange_bot : genGroup botSubGens = ρ₀.range :=
    genGroup_map_hom_eq_range kBlkGens (restrictPerm b0) ρ₀ fun _ _ => rfl
  let M_bot : Subgroup (Perm (Fin b0.length)) := ((M ⊓ K).subgroupOf K).map ρ₀
  have hMbot_le : M_bot ≤ genGroup botSubGens := map_subgroupOf_le_of_range_eq hrange_bot (M ⊓ K)
  have hMbot_norm : (M_bot.subgroupOf (genGroup botSubGens)).Normal :=
    map_subgroupOf_normal_of_range_eq hrange_bot (M ⊓ K)
  have hTarg_bot : IsSimpleNonabelianTarget target (genGroup botSubGens ⧸ M_bot.subgroupOf (genGroup botSubGens)) :=
    isSimpleNonabelianTarget_of_hom_ker_le hrange_bot hker0 target hTarg_K
  obtain ⟨botSubCand, hbotSub_mem, hbotSub_ker⟩ :=
    ih b0.length botSubGens target M_bot hMbot_le hTarg_bot hb_fuel
  have hbotSub_valid : botSubCand.Valid botSubGens :=
    ((findSimpleQuotientsAuxP_sound_and_count O fuel' b0.length botSubGens target hb_fuel).1
      botSubCand hbotSub_mem).1
  have hk1Stab := pointStabChainP_spec O d kBlkGens b0
  have hC_bot_le : genGroup k1KerGens ≤ K := by
    change genGroup ((pointStabChainP d kBlkGens b0).run O) ≤ K
    rw [hk1Stab.1]; exact inf_le_left
  have hHom_bot : ∀ k₁ ∈ K, ∀ k₂ ∈ K,
      restrictPerm b0 (k₁ * k₂) = restrictPerm b0 k₁ * restrictPerm b0 k₂ :=
    fun k₁ hk₁ k₂ hk₂ => restrictPerm_mul hb0_nd hb0_inv hk₁ hk₂
  have hKer_bot : ∀ k ∈ K, restrictPerm b0 k = 1 ↔ k ∈ genGroup k1KerGens := by
    intro k hk
    change restrictPerm b0 k = 1 ↔ k ∈ genGroup ((pointStabChainP d kBlkGens b0).run O)
    have hinv_k : ∀ y ∈ b0, k y ∈ b0 ∧ k⁻¹ y ∈ b0 := fun y hy =>
      ⟨hb0_inv k hk y hy, hb0_inv k⁻¹ (K.inv_mem hk) y hy⟩
    rw [hk1Stab.1, Subgroup.mem_inf, restrictPerm_eq_one_iff hb0_nd hinv_k]
    constructor
    · intro hfix
      refine ⟨hk, ?_⟩
      rw [Subgroup.mem_iInf]; intro x
      rw [Subgroup.mem_iInf]; intro hx
      exact hfix x hx
    · rintro ⟨_, hfix⟩ x hx
      exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hfix x) hx
  set botKCand := (pullbackQuotMapP d b0.length kBlkGens k1KerGens (restrictPerm b0) target botSubCand).run O
  have hbotK_mem : botKCand ∈ botKCands := by
    dsimp only [botKCands]
    rw [Prog.run_mapM]
    exact List.mem_map_of_mem hbotSub_mem
  have hpb := pullbackQuotMapP_spec O hC_bot_le hHom_bot hKer_bot hbotSub_valid
  have hbotK_ker : M ⊓ K = genGroup botKCand.kerGens := by
    ext k
    rw [hpb.2.2, hbotSub_ker]
    constructor
    · rintro ⟨hkM, hkK⟩
      exact ⟨hkK, (mem_map_subgroupOf_iff_of_ker_le hker0 ⟨k, hkK⟩).2 ⟨hkM, hkK⟩⟩
    · rintro ⟨hkK, hmem⟩
      exact ((mem_map_subgroupOf_iff_of_ker_le hker0 ⟨k, hkK⟩).1 hmem)
  obtain ⟨cand, hcand_some, _, hcand_ker⟩ :=
    liftNormalSimpleQuotP_complete O hK_le hK_norm hpb.1 M hMG hNotK hTarg
      (by simpa [K, botKCand] using hbotK_ker)
  refine ⟨cand, List.mem_filterMap.2 ⟨some cand, ?_, rfl⟩, hcand_ker⟩
  dsimp only [botLiftOpts]
  rw [Prog.run_mapM, List.mem_map]
  exact ⟨botKCand, hbotK_mem, hcand_some⟩

theorem findSimpleQuotientsAuxP_complete (O : GOracle) (hlit : PrimitiveLiterature) :
    ∀ (fuel d : ℕ) (gGens : List (Perm (Fin d))) (target : SimpleTarget)
      (M : Subgroup (Perm (Fin d))) [(M.subgroupOf (genGroup gGens)).Normal],
      M ≤ genGroup gGens →
      IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) →
      d ≤ fuel →
      ∃ cand ∈ (findSimpleQuotientsAuxP fuel d gGens target).run O,
        genGroup cand.kerGens = M := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro d gGens target M _ hMG hTarg hle
    have hd5 := five_le_of_target hTarg
    omega
  | succ fuel' ih =>
    intro d gGens target M hM_norm hMG hTarg hle
    have hd5 := five_le_of_target hTarg
    have hd2 : 2 ≤ d := by omega
    dsimp only [findSimpleQuotientsAuxP]
    rw [dite_eq_left hd2, Prog.run_bind]
    set reds := (simsReduceP gGens).run O
    have hreds_eq : genGroup reds = genGroup gGens := (simsReduceP_spec O gGens).1
    have hM_norm_r : (M.subgroupOf (genGroup reds)).Normal := normal_of_genGroup_eq hreds_eq hM_norm
    have hMG_r : M ≤ genGroup reds := hreds_eq ▸ hMG
    have hTarg_r : IsSimpleNonabelianTarget target (genGroup reds ⧸ M.subgroupOf (genGroup reds)) :=
      isSimpleNonabelianTarget_of_genGroup_eq hreds_eq hTarg
    rw [Prog.run_bind]
    set orbs := (computeOrbitsP d reds).run O
    have horbs_spec := computeOrbitsP_spec O (by omega : 1 ≤ d) reds
    by_cases horbs : 2 ≤ orbs.length
    · rw [dite_eq_left horbs, Prog.run_bind, Prog.run_pure']
      set G := genGroup reds
      have hQ60 : 60 ≤ Nat.card (G ⧸ M.subgroupOf G) :=
        isSimpleNonabelianTarget_card_ge_60 target hTarg_r
      have hQ_sim := isSimpleNonabelianTarget_simple_and_perf target hTarg_r
      have hQ_nontriv : (⊤ : Subgroup (G ⧸ M.subgroupOf G)) ≠ ⊥ := by
        intro htop
        have hc : Nat.card (G ⧸ M.subgroupOf G) = 1 := by
          rw [← Subgroup.card_top, htop, Subgroup.card_bot]
        omega
      let K_orb : Fin orbs.length → Subgroup G := fun i =>
        (restrictPermHom orbs[i] (horbs_spec.2.1 orbs[i.1] (List.getElem_mem i.isLt)).2.1 G
          (horbs_spec.2.1 orbs[i.1] (List.getElem_mem i.isLt)).2.2.1).ker
      have hK_inf : ⨅ i : Fin orbs.length, K_orb i = ⊥ := by
        rw [eq_bot_iff]; intro ⟨g, hg⟩ hmem; rw [Subgroup.mem_bot]
        apply Subtype.ext; apply Perm.ext; intro x
        obtain ⟨pts, hpts, hx_pts⟩ := horbs_spec.2.2.2.1 x
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpts
        have hi_ker := Subgroup.mem_iInf.1 hmem ⟨i, hi⟩
        rw [MonoidHom.mem_ker] at hi_ker
        have ho := horbs_spec.2.1 orbs[i] (List.getElem_mem hi)
        have hinv_g : ∀ y ∈ orbs[i], g y ∈ orbs[i] ∧ g⁻¹ y ∈ orbs[i] := fun y hy =>
          ⟨ho.2.2.1 g hg y hy, ho.2.2.1 g⁻¹ (G.inv_mem hg) y hy⟩
        exact (restrictPerm_eq_one_iff ho.2.1 hinv_g).1 hi_ker x hx_pts
      have hne_orbs : 0 < orbs.length := List.length_pos_of_ne_nil horbs_spec.1
      obtain ⟨m, hm_len⟩ : ∃ m : ℕ, orbs.length = m + 1 := ⟨orbs.length - 1, by omega⟩
      let fCongr := finCongr hm_len.symm
      let πG : G →* (G ⧸ M.subgroupOf G) := QuotientGroup.mk' (M.subgroupOf G)
      obtain ⟨a₀, ha₀⟩ := exists_ker_le_of_nonabelian_simple m (fun a => K_orb (fCongr a))
        (fun _ => inferInstance)
        (by
          rw [eq_bot_iff]; intro x hx; rw [← hK_inf, Subgroup.mem_iInf]
          intro i
          have hx' := Subgroup.mem_iInf.1 hx (fCongr.symm i)
          simpa [fCongr] using hx')
        πG (QuotientGroup.mk'_surjective _) hQ_nontriv
        (fun N hN => hQ_sim.1.eq_bot_or_eq_top_of_normal N) hQ_sim.2
      let i₀ := fCongr a₀
      let pts := orbs[i₀]
      have hpts_mem : pts ∈ orbs := List.getElem_mem i₀.isLt
      have ho := horbs_spec.2.1 pts hpts_mem
      let φ := restrictPermHom pts ho.2.1 G ho.2.2.1
      have hker_le : φ.ker ≤ M.subgroupOf G := by
        intro g hg
        have : g ∈ πG.ker := ha₀ hg
        rwa [QuotientGroup.ker_mk'] at this
      have hpts_len5 : 5 ≤ pts.length := by
        have hcard_K : 60 ≤ Nat.card (G ⧸ φ.ker) := by
          have hq1 : Nat.card (G ⧸ M.subgroupOf G) ≤ Nat.card (G ⧸ φ.ker) := by
            let qMap : (G ⧸ φ.ker) →* (G ⧸ M.subgroupOf G) :=
              QuotientGroup.lift φ.ker (QuotientGroup.mk' (M.subgroupOf G)) fun x hx => by
                rw [QuotientGroup.ker_mk']
                exact hker_le hx
            have hqMap_surj : Function.Surjective qMap := by
              intro y
              obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (M.subgroupOf G) y
              exact ⟨QuotientGroup.mk g, rfl⟩
            have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup qMap.ker
            have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj).toEquiv
            have hpos : 0 < Nat.card qMap.ker := Nat.card_pos
            nlinarith
          omega
        have hcard_im : Nat.card (G ⧸ φ.ker) ≤ Nat.card (Perm (Fin pts.length)) := by
          have he := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
          rw [he]
          exact Nat.card_le_card_of_injective φ.range.subtype Subtype.val_injective
        have hsym : Nat.card (Perm (Fin pts.length)) = pts.length.factorial := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        by_contra hlt
        have hf4 : pts.length.factorial ≤ Nat.factorial 4 := Nat.factorial_le (by omega)
        have h24 : Nat.factorial 4 = 24 := by decide
        omega
      have hpts_big : pts ∈ orbs.filter fun o => decide (2 ≤ o.length) :=
        List.mem_filter.2 ⟨hpts_mem, decide_eq_true (by omega)⟩
      have hpts_lt : pts.length < d := calc
        pts.length < (orbs.map List.length).sum := mem_lt_map_length_sum_of_two_le horbs
          (fun o hm => List.length_pos_of_ne_nil (horbs_spec.2.1 o hm).1) hpts_mem
        _ = d := horbs_spec.2.2.2.2
      have hpts_fuel : pts.length ≤ fuel' := by omega
      set subGens := reds.map (restrictPerm pts)
      have hrange : genGroup subGens = φ.range :=
        genGroup_map_hom_eq_range reds (restrictPerm pts) φ fun _ _ => rfl
      let M_sub := (M.subgroupOf G).map φ
      have hMsub_le : M_sub ≤ genGroup subGens := map_subgroupOf_le_of_range_eq hrange M
      have hMsub_norm : (M_sub.subgroupOf (genGroup subGens)).Normal :=
        map_subgroupOf_normal_of_range_eq hrange M
      have hTarg_sub := isSimpleNonabelianTarget_of_hom_ker_le hrange hker_le target hTarg_r
      obtain ⟨subCand, hsub_mem, hsub_ker⟩ :=
        ih pts.length subGens target M_sub hMsub_le hTarg_sub hpts_fuel
      have hsub_valid : subCand.Valid subGens :=
        ((findSimpleQuotientsAuxP_sound_and_count O fuel' pts.length subGens target hpts_fuel).1
          subCand hsub_mem).1
      set cGens := (pointStabChainP d reds pts).run O
      have hcStab := pointStabChainP_spec O d reds pts
      have hC_le : genGroup cGens ≤ G := by
        change genGroup ((pointStabChainP d reds pts).run O) ≤ G
        rw [hcStab.1]; exact inf_le_left
      have hHom : ∀ g₁ ∈ G, ∀ g₂ ∈ G,
          restrictPerm pts (g₁ * g₂) = restrictPerm pts g₁ * restrictPerm pts g₂ :=
        fun g₁ hg₁ g₂ hg₂ => restrictPerm_mul ho.2.1 ho.2.2.1 hg₁ hg₂
      have hKer : ∀ g ∈ G, restrictPerm pts g = 1 ↔ g ∈ genGroup cGens := by
        intro g hg
        change restrictPerm pts g = 1 ↔ g ∈ genGroup ((pointStabChainP d reds pts).run O)
        have hinv_g : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts := fun y hy =>
          ⟨ho.2.2.1 g hg y hy, ho.2.2.1 g⁻¹ (G.inv_mem hg) y hy⟩
        rw [hcStab.1, Subgroup.mem_inf, restrictPerm_eq_one_iff ho.2.1 hinv_g]
        constructor
        · intro hfix
          refine ⟨hg, ?_⟩
          rw [Subgroup.mem_iInf]; intro x
          rw [Subgroup.mem_iInf]; intro hx
          exact hfix x hx
        · rintro ⟨_, hfix⟩ x hx
          exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hfix x) hx
      set cand := (pullbackQuotMapP d pts.length reds cGens (restrictPerm pts) target subCand).run O
      have hpb := pullbackQuotMapP_spec O hC_le hHom hKer hsub_valid
      have hcand_ker : genGroup cand.kerGens = M := by
        ext g
        rw [hpb.2.2, hsub_ker]
        constructor
        · rintro ⟨hgG, hmem⟩
          exact (mem_map_subgroupOf_iff_of_ker_le hker_le ⟨g, hgG⟩).1 hmem
        · intro hgM
          exact ⟨hMG_r hgM, (mem_map_subgroupOf_iff_of_ker_le hker_le ⟨g, hMG_r hgM⟩).2 hgM⟩
      refine ⟨cand, ?_, hcand_ker⟩
      rw [Prog.run_mapM, List.mem_flatten]
      refine ⟨_, List.mem_map.2 ⟨pts, hpts_big, rfl⟩, ?_⟩
      simp only [Prog.run_bind, Prog.run_mapM]
      exact List.mem_map.2 ⟨subCand, hsub_mem, rfl⟩
    · rw [dite_eq_right horbs, Prog.run_bind]
      have htrans := transitive_of_computeOrbitsP_not_two (O := O) (by omega : 1 ≤ d) horbs
      cases hBS : (findBlockSystemP d reds).run O with
      | none =>
        simp only []
        have hprim := isPreprimitive_of_findBlockSystemP_none hd2 htrans hBS
        exact primitiveSimpleQuotientsP_complete O hlit hd2 hprim target M hMG_r hTarg_r
      | some B =>
        cases B with
        | nil =>
          exfalso
          have hlt := (findBlockSystemP_sound O hBS).1
          simp at hlt
        | cons b0 rest =>
          simp only []
          set B := b0 :: rest
          have hsound := findBlockSystemP_sound O hBS
          have hnd := findBlockSystemP_nodup O hBS
          have hblk := block_system_of_transitive hd2 hsound.1 hsound.2.1 hsound.2.2 hnd htrans
          have hq_fuel : B.length ≤ fuel' := by omega
          have hb_fuel : b0.length ≤ fuel' := by omega
          rw [Prog.run_bind]
          set kBlkGens := (computeBlockKernelP d reds B).run O
          have hk_spec := computeBlockKernelP_spec O reds hsound.2.2
          have hk_le : genGroup kBlkGens ≤ genGroup reds := fun k hk => (hk_spec.2.2.1 k hk).1
          rw [Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind,
            Prog.run_pure']
          by_cases hK_le_M : genGroup kBlkGens ≤ M
          · have hB_sub := isBlockSystemSubgroup_of_isBlockSystemOf hsound.2.2
            let φB := induceOnBlocksHom B (genGroup reds) hB_sub
            have hrange : genGroup (reds.map (induceOnBlocks B)) = φB.range :=
              genGroup_map_hom_eq_range reds (induceOnBlocks B) φB fun g hg =>
                (induceOnBlocks_eq_hom hB_sub hg).symm
            have hker_le : φB.ker ≤ M.subgroupOf (genGroup reds) := by
              intro ⟨k, hkG⟩ hker
              rw [MonoidHom.mem_ker] at hker
              have hind : induceOnBlocks B k = 1 :=
                (induceOnBlocks_eq_hom hB_sub hkG).trans hker
              exact hK_le_M (hk_spec.2.2.2.1 k hkG hind)
            let M_top := (M.subgroupOf (genGroup reds)).map φB
            have hMtop_le : M_top ≤ genGroup (reds.map (induceOnBlocks B)) :=
              map_subgroupOf_le_of_range_eq hrange M
            have hMtop_norm : (M_top.subgroupOf (genGroup (reds.map (induceOnBlocks B)))).Normal :=
              map_subgroupOf_normal_of_range_eq hrange M
            have hTarg_top := isSimpleNonabelianTarget_of_hom_ker_le hrange hker_le target hTarg_r
            obtain ⟨topSubCand, htopSub_mem, htopSub_ker⟩ :=
              ih B.length (reds.map (induceOnBlocks B)) target M_top hMtop_le hTarg_top hq_fuel
            have htopSub_valid : topSubCand.Valid (reds.map (induceOnBlocks B)) :=
              ((findSimpleQuotientsAuxP_sound_and_count O fuel' B.length
                (reds.map (induceOnBlocks B)) target hq_fuel).1 topSubCand htopSub_mem).1
            have hHom_top : ∀ g₁ ∈ genGroup reds, ∀ g₂ ∈ genGroup reds,
                induceOnBlocks B (g₁ * g₂) = induceOnBlocks B g₁ * induceOnBlocks B g₂ :=
              fun g₁ hg₁ g₂ hg₂ => induceOnBlocks_mul hsound.2.2 hg₁ hg₂
            have hKer_top : ∀ g ∈ genGroup reds,
                induceOnBlocks B g = 1 ↔ g ∈ genGroup kBlkGens := fun g hg =>
              ⟨fun h => hk_spec.2.2.2.1 g hg h, fun h => (hk_spec.2.2.1 g h).2⟩
            set cand := (pullbackQuotMapP d B.length reds kBlkGens (induceOnBlocks B) target topSubCand).run O
            have hpb := pullbackQuotMapP_spec O hk_le hHom_top hKer_top htopSub_valid
            have hcand_ker : genGroup cand.kerGens = M := by
              ext g
              rw [hpb.2.2, htopSub_ker]
              constructor
              · rintro ⟨hgG, hmem⟩
                have hmem' : φB ⟨g, hgG⟩ ∈ M_top := by
                  rwa [← induceOnBlocks_eq_hom hB_sub hgG]
                exact (mem_map_subgroupOf_iff_of_ker_le hker_le ⟨g, hgG⟩).1 hmem'
              · intro hgM
                have hmem' : φB ⟨g, hMG_r hgM⟩ ∈ M_top :=
                  (mem_map_subgroupOf_iff_of_ker_le hker_le ⟨g, hMG_r hgM⟩).2 hgM
                refine ⟨hMG_r hgM, ?_⟩
                rwa [induceOnBlocks_eq_hom hB_sub (hMG_r hgM)]
            refine ⟨cand, List.mem_append_left _ ?_, hcand_ker⟩
            rw [Prog.run_mapM]
            exact List.mem_map_of_mem htopSub_mem
          · have hih_wrap : ∀ d' : ℕ, ∀ (gGens' : List (Perm (Fin d'))) (target' : SimpleTarget)
                (M' : Subgroup (Perm (Fin d'))), [(M'.subgroupOf (genGroup gGens')).Normal] →
                M' ≤ genGroup gGens' →
                IsSimpleNonabelianTarget target' (genGroup gGens' ⧸ M'.subgroupOf (genGroup gGens')) →
                d' ≤ fuel' →
                ∃ cand ∈ (findSimpleQuotientsAuxP fuel' d' gGens' target').run O,
                  genGroup cand.kerGens = M' :=
              fun d' gGens' target' M' _ hMG' hTarg' hd' =>
                ih d' gGens' target' M' hMG' hTarg' hd'
            obtain ⟨cand, hcand_mem, hcand_ker⟩ :=
              branch3B_complete hih_wrap hsound.2.2 hnd htrans hb_fuel hMG_r hTarg_r hK_le_M
            exact ⟨cand, List.mem_append_right _ hcand_mem, hcand_ker⟩

theorem findSimpleQuotientsP_complete (O : GOracle) (hlit : PrimitiveLiterature)
    {d : ℕ} (gGens : List (Perm (Fin d))) (target : SimpleTarget)
    (M : Subgroup (Perm (Fin d))) [(M.subgroupOf (genGroup gGens)).Normal]
    (hMG : M ≤ genGroup gGens)
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens))) :
    ∃ cand ∈ (findSimpleQuotientsP d gGens target).run O, genGroup cand.kerGens = M :=
  findSimpleQuotientsAuxP_complete O hlit d d gGens target M hMG hTarg le_rfl

end Completeness

end GaloisGroups.E2E.Primitive.SimpleQuotients

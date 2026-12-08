import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvFold
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvCase4b

/-!
# Helpers and Branch Specs for `NormalSubgroupInv` (`SubgroupInvRecHelpers`)

Provides shared group, action, and arithmetic helpers plus leaf and Subcase-4 branch
theorems used by `SubgroupInvRec`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Pure group, action, and arithmetic helpers -/

section RecHelpers

lemma subgroup_relIndex_congr {G : Type*} [Group G] {A A' B B' : Subgroup G}
    (hA : A = A') (hB : B = B') : A.relIndex B = A'.relIndex B' := by
  subst hA; subst hB; rfl

lemma normalSubInvInput_congr {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {g₁ g₂ u₁ u₂ : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (hg : genGroup g₁ = genGroup g₂) (hu : genGroup u₁ = genGroup u₂)
    (h : NormalSubInvInput f ℓ M_amb g₁ u₁ pts) :
    NormalSubInvInput f ℓ M_amb g₂ u₂ pts := by
  unfold NormalSubInvInput at h ⊢
  rw [← hg, ← hu]
  exact h

lemma normalSubInvOut_congr {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {g₁ g₂ u₁ u₂ : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    {z : SLP f.natDegree}
    (hg : genGroup g₁ = genGroup g₂) (hu : genGroup u₁ = genGroup u₂)
    (h : NormalSubInvOut f ℓ M_amb g₁ u₁ pts z) :
    NormalSubInvOut f ℓ M_amb g₂ u₂ pts z := by
  unfold NormalSubInvOut at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, ?_⟩
  · rw [subgroup_relIndex_congr hu.symm hg.symm]; exact h.2.2.2.1
  · rw [subgroup_relIndex_congr hu.symm hg.symm]; exact h.2.2.2.2.1
  · rw [← hg, ← hu]; exact h.2.2.2.2.2

lemma isLeftTransversal_self_one {n : ℕ} (G : Subgroup (Perm (Fin n))) :
    IsLeftTransversal G G [1] := by
  refine ⟨fun t ht => ?_, List.nodup_singleton 1, fun t₁ h1 t₂ h2 _ => ?_, fun g hg => ?_⟩
  · simp only [List.mem_singleton] at ht; subst ht; exact G.one_mem
  · simp only [List.mem_singleton] at h1 h2; rw [h1, h2]
  · exact ⟨1, List.mem_singleton.2 rfl, by simpa using hg⟩

lemma genGroup_eq_of_pts_len_le_one {f : ℤ[X]} {ℓ : Labelling f} {M_amb : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (hIn : NormalSubInvInput f ℓ M_amb gGens uGens pts) (hpts : pts.length ≤ 1) :
    genGroup uGens = genGroup gGens := by
  apply le_antisymm hIn.2.2.2.1
  intro g hg
  refine hIn.2.2.2.2.2.2.2 ⟨hg, fun x hx => ?_⟩
  rw [RootTree.leaves_star] at hx
  have hgx : g x ∈ pts := hIn.2.2.2.2.2.2.1 g hg x hx
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨iy, hiy, hgy⟩ := List.mem_iff_getElem.1 hgx
  have hidx : ix = iy := by omega
  subst hidx
  exact hgy.symm

lemma genGroup_restrictPerm_mem {n : ℕ} {S : List (Fin n)} (hnd : S.Nodup)
    {H : Subgroup (Perm (Fin n))} (hHpts : ∀ g ∈ H, ∀ x ∈ S, g x ∈ S)
    {hGens : List (Perm (Fin n))} (hhGens : genGroup hGens = H)
    {g : Perm (Fin n)} (hg : g ∈ H) :
    restrictPerm S g ∈ genGroup (hGens.map (restrictPerm S)) := by
  let φ := restrictPermHom S hnd H hHpts
  let K : Subgroup (Perm (Fin n)) :=
    { carrier := { x | ∃ hx : x ∈ H, φ ⟨x, hx⟩ ∈ genGroup (hGens.map (restrictPerm S)) }
      one_mem' := ⟨H.one_mem, by
        rw [show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one]
        exact Subgroup.one_mem _⟩
      mul_mem' := fun ha hb => ⟨H.mul_mem ha.1 hb.1, by
        rw [show (⟨_ * _, H.mul_mem ha.1 hb.1⟩ : H) = ⟨_, ha.1⟩ * ⟨_, hb.1⟩ from rfl, map_mul]
        exact Subgroup.mul_mem _ ha.2 hb.2⟩
      inv_mem' := fun ha => ⟨H.inv_mem ha.1, by
        rw [show (⟨_⁻¹, H.inv_mem ha.1⟩ : H) = ⟨_, ha.1⟩⁻¹ from rfl, map_inv]
        exact Subgroup.inv_mem _ ha.2⟩ }
  have hHK : H ≤ K := by
    rw [← hhGens, genGroup, Subgroup.closure_le]
    intro x hx
    change x ∈ hGens at hx
    exact ⟨hhGens ▸ mem_genGroup_of_mem hx, mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
  exact (hHK hg).2

lemma genGroup_restrictPerm_surj {n : ℕ} {S : List (Fin n)} (hnd : S.Nodup)
    {H : Subgroup (Perm (Fin n))} (hHpts : ∀ g ∈ H, ∀ x ∈ S, g x ∈ S)
    {hGens : List (Perm (Fin n))} (hhGens : genGroup hGens = H)
    {r : Perm (Fin S.length)} (hr : r ∈ genGroup (hGens.map (restrictPerm S))) :
    ∃ h ∈ H, restrictPerm S h = r := by
  let φ := restrictPermHom S hnd H hHpts
  have hle : genGroup (hGens.map (restrictPerm S)) ≤ (⊤ : Subgroup H).map φ := by
    rw [genGroup, Subgroup.closure_le]
    intro p hp
    change p ∈ hGens.map (restrictPerm S) at hp
    rcases List.mem_map.1 hp with ⟨h, hh, rfl⟩
    exact ⟨⟨h, hhGens ▸ mem_genGroup_of_mem hh⟩, Subgroup.mem_top _, rfl⟩
  obtain ⟨⟨h, hh⟩, _, hr_eq⟩ := hle hr
  exact ⟨h, hh, hr_eq⟩

lemma genGroup_map_blockPermOf_eq {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {H : Subgroup (Perm (Fin n))} (hHG : H ≤ G)
    {hGens : List (Perm (Fin n))} (hhGens : genGroup hGens = H) :
    genGroup (hGens.map (blockPermOf B)) =
      (H.subgroupOf G).map (induceOnPtsBlocksHom pts B G hB hGpts) := by
  let φ := induceOnPtsBlocksHom pts B G hB hGpts
  apply le_antisymm
  · rw [genGroup, Subgroup.closure_le]
    intro p hp
    change p ∈ hGens.map (blockPermOf B) at hp
    rcases List.mem_map.1 hp with ⟨h, hh, rfl⟩
    have hhH : h ∈ H := hhGens ▸ mem_genGroup_of_mem hh
    exact ⟨⟨h, hHG hhH⟩, hhH, rfl⟩
  · rw [Subgroup.map_le_iff_le_comap]
    intro x hx
    change φ x ∈ genGroup (hGens.map (blockPermOf B))
    have hxH : x.1 ∈ H := hx
    have hmem : ∀ h : Perm (Fin n), h ∈ genGroup hGens →
        ∀ hG : h ∈ G, φ ⟨h, hG⟩ ∈ genGroup (hGens.map (blockPermOf B)) := by
      intro h hhG
      induction hhG using Subgroup.closure_induction with
      | mem y hy =>
        intro hyG
        exact mem_genGroup_of_mem (List.mem_map.2 ⟨y, hy, rfl⟩)
      | one =>
        intro h1G
        rw [show (⟨1, h1G⟩ : G) = 1 from rfl, map_one]
        exact Subgroup.one_mem _
      | mul a b ha hb iha ihb =>
        intro habG
        have haH : a ∈ H := hhGens ▸ ha
        have hbH : b ∈ H := hhGens ▸ hb
        rw [show (⟨a * b, habG⟩ : G) = ⟨a, hHG haH⟩ * ⟨b, hHG hbH⟩ from rfl, map_mul]
        exact Subgroup.mul_mem _ (iha (hHG haH)) (ihb (hHG hbH))
      | inv a ha iha =>
        intro haG
        have haH : a ∈ H := hhGens ▸ ha
        rw [show (⟨a⁻¹, haG⟩ : G) = (⟨a, hHG haH⟩)⁻¹ from rfl, map_inv]
        exact Subgroup.inv_mem _ (iha (hHG haH))
    exact hmem x.1 (hhGens ▸ hxH) x.2

lemma blockPermOf_mem_exists {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {H : Subgroup (Perm (Fin n))} (hHG : H ≤ G)
    {hGens : List (Perm (Fin n))} (hhGens : genGroup hGens = H)
    {p : Perm (Fin B.length)} (hp : p ∈ genGroup (hGens.map (blockPermOf B))) :
    ∃ h ∈ H, blockPermOf B h = p := by
  have heq := genGroup_map_blockPermOf_eq hB hGpts hHG hhGens
  rw [heq] at hp
  obtain ⟨x, hx, hpx⟩ := hp
  exact ⟨x.1, hx, hpx⟩

lemma isLeftAction_blockPermOf {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {H : Subgroup (Perm (Fin n))} (hHG : H ≤ G) :
    IsLeftActionOn H (fun g (i : Fin B.length) => blockPermOf B g i) := by
  let φ := induceOnPtsBlocksHom pts B G hB hGpts
  refine ⟨fun i => ?_, fun g₁ g₂ hg₁ hg₂ i => ?_⟩
  · change (φ 1) i = i
    rw [map_one]; rfl
  · change (φ ⟨g₁ * g₂, G.mul_mem (hHG hg₁) (hHG hg₂)⟩) i =
      (φ ⟨g₁, hHG hg₁⟩) ((φ ⟨g₂, hHG hg₂⟩) i)
    rw [show (⟨g₁ * g₂, G.mul_mem (hHG hg₁) (hHG hg₂)⟩ : G) = ⟨g₁, hHG hg₁⟩ * ⟨g₂, hHG hg₂⟩ from rfl,
      map_mul]; rfl

lemma nodup_fin_cov_of_length_eq {d : ℕ} {α : Type*} {l : List (Fin d × α)}
    (hnd : (l.map Prod.fst).Nodup) (hlen : l.length = d) (i : Fin d) :
    ∃ p ∈ l, p.1 = i := by
  have hcard : (l.map Prod.fst).toFinset.card = Fintype.card (Fin d) := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen, Fintype.card_fin]
  have huniv : (l.map Prod.fst).toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hi : i ∈ (l.map Prod.fst).toFinset := huniv ▸ Finset.mem_univ i
  rw [List.mem_toFinset, List.mem_map] at hi
  exact hi

lemma nodup_length_eq_of_forall_mem {d : ℕ} {α : Type*} {l : List (Fin d × α)}
    (hnd : (l.map Prod.fst).Nodup) (hcov : ∀ i : Fin d, ∃ p ∈ l, p.1 = i) :
    l.length = d := by
  have huniv : (l.map Prod.fst).toFinset = Finset.univ := by
    ext i; simp only [List.mem_toFinset, List.mem_map, Finset.mem_univ, iff_true]
    exact hcov i
  have hcard : (l.map Prod.fst).length = Fintype.card (Fin d) := by
    rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ]
  simpa [List.length_map, Fintype.card_fin] using hcard

lemma transitive_of_orbits_lt_two {d : ℕ} {gens : List (Perm (Fin d))}
    {orbs : List (List (Fin d))}
    (hne : orbs ≠ [])
    (hsub : ∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ genGroup gens, ∀ y ∈ o, g y ∈ o) ∧
      (∀ x y : Fin d, x ∈ o → y ∈ o → ∃ g ∈ genGroup gens, g x = y))
    (hcov : ∀ x : Fin d, ∃ o ∈ orbs, x ∈ o)
    (hnd2 : ¬ 2 ≤ orbs.length) :
    ∀ x y : Fin d, ∃ g ∈ genGroup gens, g x = y := by
  rcases orbs with _ | ⟨o0, tl⟩
  · exact absurd rfl hne
  · rcases tl with _ | ⟨o1, tl'⟩
    · intro x y
      obtain ⟨ox, hox, hx⟩ := hcov x
      obtain ⟨oy, hoy, hy⟩ := hcov y
      simp only [List.mem_singleton] at hox hoy
      rw [hox] at hx
      rw [hoy] at hy
      exact (hsub o0 List.mem_cons_self).2.2.2 x y hx hy
    · exfalso; apply hnd2; simp

lemma blockPerm_transitive_of_onPts {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    {B : List (List (Fin n))} {G : Subgroup (Perm (Fin n))}
    (hB : IsPtsBlockSystem pts B G) (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    {gGens : List (Perm (Fin n))} (hgGens : genGroup gGens = G)
    (htrans : ∀ x y : Fin pts.length, ∃ r ∈ genGroup (gGens.map (restrictPerm pts)), r x = y)
    (i j : Fin B.length) :
    ∃ g ∈ G, blockPermOf B g i = j := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hB.2.1 _ (List.getElem_mem i.isLt)).1
  obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil B[j] (hB.2.1 _ (List.getElem_mem j.isLt)).1
  have hx_pts : x ∈ pts := (hB.2.1 _ (List.getElem_mem i.isLt)).2.2 x hx
  have hy_pts : y ∈ pts := (hB.2.1 _ (List.getElem_mem j.isLt)).2.2 y hy
  obtain ⟨kx, hkx, rfl⟩ := List.mem_iff_getElem.1 hx_pts
  obtain ⟨ky, hky, rfl⟩ := List.mem_iff_getElem.1 hy_pts
  obtain ⟨r, hr, hxy⟩ := htrans ⟨kx, hkx⟩ ⟨ky, hky⟩
  obtain ⟨g, hgG, rfl⟩ := genGroup_restrictPerm_surj hnd hGpts hgGens hr
  have hgx_eq : g pts[kx] = pts[ky] := by
    have ha := restrictPerm_apply hnd
      (fun z hz => ⟨hGpts g hgG z hz, hGpts g⁻¹ (G.inv_mem hgG) z hz⟩) ⟨kx, hkx⟩
    exact ha.symm.trans (congrArg (fun p : Fin pts.length => pts[p]) hxy)
  have hmem1 : g pts[kx] ∈ B[blockPermOf B g i] := blockPermOf_pts_spec hB hGpts hgG i pts[kx] hx
  rw [hgx_eq] at hmem1
  exact ⟨g, hgG, (hB.2.2.1 pts[ky] hy_pts).unique hmem1 hy⟩

lemma rec_prim_gd_le {d r q n : ℕ} (hdr : d ≤ r) (hq : 1 ≤ q) :
    40 * 4 ^ d * d * (n + 2) + 3 ≤ 400 * q * 16 ^ r * (n + 2) := by
  have hd_4 : d ≤ 4 ^ d := by
    calc d ≤ 2 ^ d := Nat.lt_two_pow_self.le
      _ ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
  have h4d_16 : 4 ^ d * d ≤ 16 ^ r := by
    have h16d : 4 ^ d * 4 ^ d = 16 ^ d := by
      rw [← mul_pow]; norm_num
    calc 4 ^ d * d ≤ 4 ^ d * 4 ^ d := Nat.mul_le_mul_left _ hd_4
      _ = 16 ^ d := h16d
      _ ≤ 16 ^ r := Nat.pow_le_pow_right (by decide) hdr
  have h16r : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have hn2 : 2 ≤ n + 2 := by omega
  have h3 : 3 ≤ 10 * 16 ^ r * (n + 2) := by nlinarith
  have h40 : 40 * 4 ^ d * d * (n + 2) ≤ 40 * 16 ^ r * (n + 2) := by
    have h40' : 40 * 4 ^ d * d ≤ 40 * 16 ^ r := by
      calc 40 * 4 ^ d * d = 40 * (4 ^ d * d) := by ring
        _ ≤ 40 * 16 ^ r := Nat.mul_le_mul_left 40 h4d_16
    exact Nat.mul_le_mul_right (n + 2) h40'
  have h50 : 50 * 16 ^ r * (n + 2) ≤ 400 * q * 16 ^ r * (n + 2) :=
    Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_right (16 ^ r) (Nat.mul_le_mul (by decide : 50 ≤ 400) hq))
  calc 40 * 4 ^ d * d * (n + 2) + 3 ≤ 40 * 16 ^ r * (n + 2) + 10 * 16 ^ r * (n + 2) :=
        Nat.add_le_add h40 h3
    _ = 50 * 16 ^ r * (n + 2) := by ring
    _ ≤ 400 * q * 16 ^ r * (n + 2) := h50

lemma rec_solv_gd_le {r q n : ℕ} (hq : 1 ≤ q) :
    200 * 16 ^ r + 3 ≤ 400 * q * 16 ^ r * (n + 2) := by
  have h16r : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have h2 : 200 * 16 ^ r + 3 ≤ 400 * 16 ^ r := by omega
  calc 200 * 16 ^ r + 3 ≤ 400 * 16 ^ r := h2
    _ ≤ 400 * 16 ^ r * 2 := Nat.le_mul_of_pos_right _ (by decide)
    _ ≤ 400 * q * 16 ^ r * (n + 2) := by
        rw [show 400 * 16 ^ r * 2 = 400 * 1 * 16 ^ r * 2 by ring]
        gcongr; omega

lemma rec_comb_gd_le {d r q₂ q n g₁ d₁ g₂ d₂ : ℕ}
    (hdr : d ≤ r) (hq2 : 2 ≤ q₂) (h2q2 : 2 * q₂ ≤ q)
    (hg₁ : g₁ ≤ 40 * 4 ^ d * d * (n + 2)) (hd₁ : d₁ ≤ 40 * 4 ^ d * d * (n + 2))
    (hg₂ : g₂ + 3 ≤ 400 * q₂ * 16 ^ r * (n + 2)) (hd₂ : d₂ ≤ 400 * q₂ * 16 ^ r * (n + 2)) :
    (g₁ + g₂ + 3) + 3 ≤ 400 * q * 16 ^ r * (n + 2) ∧
    max d₁ d₂ + 2 ≤ 400 * q * 16 ^ r * (n + 2) := by
  have h1 := rec_prim_gd_le (n := n) hdr (by decide : 1 ≤ 1)
  have h16r : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have hg_sum : (g₁ + g₂ + 3) + 3 ≤ 400 * q * 16 ^ r * (n + 2) := by
    calc (g₁ + g₂ + 3) + 3 = (g₁ + 3) + (g₂ + 3) := by ring
      _ ≤ 400 * 1 * 16 ^ r * (n + 2) + 400 * q₂ * 16 ^ r * (n + 2) :=
          Nat.add_le_add ((Nat.add_le_add_right hg₁ 3).trans h1) hg₂
      _ = 400 * (1 + q₂) * 16 ^ r * (n + 2) := by ring
      _ ≤ 400 * (2 * q₂) * 16 ^ r * (n + 2) := by gcongr; omega
      _ ≤ 400 * q * 16 ^ r * (n + 2) := by gcongr
  have hd_top : d₁ ≤ 400 * q₂ * 16 ^ r * (n + 2) := by
    calc d₁ ≤ 40 * 4 ^ d * d * (n + 2) := hd₁
      _ ≤ 400 * 1 * 16 ^ r * (n + 2) := (Nat.le_add_right _ 3).trans h1
      _ ≤ 400 * q₂ * 16 ^ r * (n + 2) := by gcongr; omega
  have h2_le : 2 ≤ 400 * 1 * 16 ^ r * (n + 2) := by nlinarith
  have hd_sum : max d₁ d₂ + 2 ≤ 400 * q * 16 ^ r * (n + 2) := by
    calc max d₁ d₂ + 2 ≤ 400 * q₂ * 16 ^ r * (n + 2) + 400 * 1 * 16 ^ r * (n + 2) :=
          Nat.add_le_add (max_le hd_top hd₂) h2_le
      _ = 400 * (q₂ + 1) * 16 ^ r * (n + 2) := by ring
      _ ≤ 400 * (2 * q₂) * 16 ^ r * (n + 2) := by gcongr; omega
      _ ≤ 400 * q * 16 ^ r * (n + 2) := by gcongr
  exact ⟨hg_sum, hd_sum⟩

lemma rec_pow_2_sub_one_le {E r : ℕ} (hE : 2 ≤ E) (hr : 1 ≤ r) :
    4 * 2 ^ (E * (r - 1)) ≤ 2 ^ (E * r) := by
  have hexp : E * (r - 1) + 2 ≤ E * r := by
    calc E * (r - 1) + 2 ≤ E * (r - 1) + E := by omega
      _ = E * (r - 1 + 1) := by ring
      _ = E * r := by rw [Nat.sub_add_cancel hr]
  calc 4 * 2 ^ (E * (r - 1)) = 2 ^ 2 * 2 ^ (E * (r - 1)) := by norm_num
    _ = 2 ^ (E * (r - 1) + 2) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ (E * r) := Nat.pow_le_pow_right (by decide) hexp

lemma rec_fold_body_le {C_loc E_loc F_loc C_rec E F q r osLen X₀ c_pre c_fold : ℕ}
    (hE2 : 2 ≤ E) (hEloc : E_loc ≤ E) (hFloc : F_loc + 1 ≤ F)
    (hr : 1 ≤ r) (hos : osLen ≤ X₀) (hq : 1 ≤ q) (hX1 : 1 ≤ X₀)
    (hC_rec : 2 * (c_pre + 2 * C_loc) ≤ C_rec)
    (hc_fold : c_fold ≤ C_loc * (q * osLen + 1) * 2 ^ (E_loc * r) * X₀ ^ F_loc +
      C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F)
    (hc_loc_part : ℕ)
    (hloc_bound : hc_loc_part ≤ c_pre * 2 ^ (E * r) * X₀ ^ F) :
    hc_loc_part + c_fold ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
  have hqX : q * osLen + 1 ≤ 2 * q * X₀ := by
    have h1 : q * osLen ≤ q * X₀ := Nat.mul_le_mul_left q hos
    have h2 : 1 ≤ q * X₀ := Nat.mul_pos hq hX1
    calc q * osLen + 1 ≤ q * X₀ + q * X₀ := Nat.add_le_add h1 h2
      _ = 2 * q * X₀ := by ring
  have h2loc : 2 ^ (E_loc * r) ≤ 2 ^ (E * r) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r hEloc)
  have hXloc : X₀ * X₀ ^ F_loc ≤ X₀ ^ F := by
    calc X₀ * X₀ ^ F_loc = X₀ ^ (F_loc + 1) := by rw [pow_succ']
      _ ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 hFloc
  have hfold_loc : C_loc * (q * osLen + 1) * 2 ^ (E_loc * r) * X₀ ^ F_loc ≤
      (2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F := by
    calc C_loc * (q * osLen + 1) * 2 ^ (E_loc * r) * X₀ ^ F_loc
        ≤ C_loc * (2 * q * X₀) * 2 ^ (E * r) * X₀ ^ F_loc := by gcongr
      _ = (2 * C_loc) * q * 2 ^ (E * r) * (X₀ * X₀ ^ F_loc) := by ring
      _ ≤ (2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F := by gcongr
  have hc_pre_q : hc_loc_part ≤ c_pre * q * 2 ^ (E * r) * X₀ ^ F :=
    hloc_bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hq)))
  calc hc_loc_part + c_fold
      ≤ c_pre * q * 2 ^ (E * r) * X₀ ^ F +
          ((2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F +
            C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F) := by
          exact Nat.add_le_add hc_pre_q (hc_fold.trans (Nat.add_le_add_right hfold_loc _))
    _ = ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F) +
          C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F := by ring
    _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
        have h1 : 2 * ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F +
            C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F) ≤
            2 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by
          have h4pow := rec_pow_2_sub_one_le hE2 hr
          have hrem : 2 * (C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F) ≤
              C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
            calc 2 * (C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F)
                = C_rec * (2 * (2 * q - 1)) * 2 ^ (E * (r - 1)) * X₀ ^ F := by ring
              _ ≤ C_rec * (4 * q) * 2 ^ (E * (r - 1)) * X₀ ^ F :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
                    ((Nat.mul_le_mul_left 2 (Nat.sub_le (2 * q) 1)).trans_eq (by ring))))
              _ = C_rec * q * (4 * 2 ^ (E * (r - 1))) * X₀ ^ F := by ring
              _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have hpre2 : 2 * ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F) ≤
              C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
            calc 2 * ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F)
                = (2 * (c_pre + 2 * C_loc)) * q * 2 ^ (E * r) * X₀ ^ F := by ring
              _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by gcongr
          calc 2 * ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F +
                  C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F)
              = 2 * ((c_pre + 2 * C_loc) * q * 2 ^ (E * r) * X₀ ^ F) +
                  2 * (C_rec * (2 * q - 1) * 2 ^ (E * (r - 1)) * X₀ ^ F) := by ring
            _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F + C_rec * q * 2 ^ (E * r) * X₀ ^ F :=
                Nat.add_le_add hpre2 hrem
            _ = 2 * (C_rec * q * 2 ^ (E * r) * X₀ ^ F) := by ring
        exact Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 2)

lemma rec_mul8_absorb {c_pre c_loc c_body c_rec q R : ℕ}
    (hq : 1 ≤ q) (_hR : 1 ≤ R)
    (hpre : c_pre ≤ c_loc * R)
    (hbody : 8 * c_body ≤ 8 * (c_loc * R) + 5 * (c_rec * q * R))
    (hC : 4 * (2 * c_loc) ≤ c_rec) :
    c_pre + c_body ≤ c_rec * q * R := by
  have h1 : 16 * c_loc * R ≤ 2 * c_rec * q * R := by
    calc 16 * c_loc * R ≤ (2 * c_rec) * R := Nat.mul_le_mul_right R (by omega)
      _ = 2 * c_rec * 1 * R := by ring
      _ ≤ 2 * c_rec * q * R := by gcongr
  have h2 : 8 * (c_pre + c_body) ≤ 8 * (c_rec * q * R) := by
    calc 8 * (c_pre + c_body) = 8 * c_pre + 8 * c_body := by ring
      _ ≤ 8 * (c_loc * R) + (8 * (c_loc * R) + 5 * (c_rec * q * R)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 8 hpre) hbody
      _ = 16 * c_loc * R + 5 * (c_rec * q * R) := by ring
      _ ≤ 2 * c_rec * q * R + 5 * (c_rec * q * R) := Nat.add_le_add_right h1 _
      _ = 7 * (c_rec * q * R) := by ring
      _ ≤ 8 * (c_rec * q * R) := by gcongr; decide
  omega

lemma rec_mul16_absorb {c_pre c_loc c_body c_rec q R : ℕ}
    (hq : 1 ≤ q) (_hR : 1 ≤ R)
    (hpre : c_pre ≤ c_loc * R)
    (hbody : 16 * c_body ≤ 16 * (c_loc * R) + 8 * (c_rec * q * R))
    (hC : 8 * c_loc ≤ c_rec) :
    c_pre + c_body ≤ c_rec * q * R := by
  have h1 : 32 * c_loc * R ≤ 4 * c_rec * q * R := by
    calc 32 * c_loc * R ≤ (4 * c_rec) * R := Nat.mul_le_mul_right R (by omega)
      _ = 4 * c_rec * 1 * R := by ring
      _ ≤ 4 * c_rec * q * R := by gcongr
  have h2 : 16 * (c_pre + c_body) ≤ 16 * (c_rec * q * R) := by
    calc 16 * (c_pre + c_body) = 16 * c_pre + 16 * c_body := by ring
      _ ≤ 16 * (c_loc * R) + (16 * (c_loc * R) + 8 * (c_rec * q * R)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 16 hpre) hbody
      _ = 32 * c_loc * R + 8 * (c_rec * q * R) := by ring
      _ ≤ 4 * c_rec * q * R + 8 * (c_rec * q * R) := Nat.add_le_add_right h1 _
      _ = 12 * (c_rec * q * R) := by ring
      _ ≤ 16 * (c_rec * q * R) := by gcongr; decide
  omega

lemma rec_comb_arg_le {a b c d e f g h r X : ℕ} (hr : 1 ≤ 16 ^ r)
    (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hd : d ≤ 16 ^ r * (8400 * X)) (he : e ≤ 16 ^ r * (8400 * X))
    (hf : f ≤ 16 ^ r * (400 * X)) (hg : g ≤ 16 ^ r * (400 * X)) (hh : h ≤ X) :
    a + b + c + d + e + f + g + h ≤ 16 ^ r * (20000 * X) := by
  have hX1 : a ≤ 16 ^ r * X := (Nat.one_mul X ▸ ha).trans (Nat.mul_le_mul_right X hr)
  have hX2 : b ≤ 16 ^ r * X := (Nat.one_mul X ▸ hb).trans (Nat.mul_le_mul_right X hr)
  have hX3 : c ≤ 16 ^ r * X := (Nat.one_mul X ▸ hc).trans (Nat.mul_le_mul_right X hr)
  have hX4 : h ≤ 16 ^ r * X := (Nat.one_mul X ▸ hh).trans (Nat.mul_le_mul_right X hr)
  have hsum : a + b + c + d + e + f + g + h ≤
      16 ^ r * X + 16 ^ r * X + 16 ^ r * X + 16 ^ r * (8400 * X) +
        16 ^ r * (8400 * X) + 16 ^ r * (400 * X) + 16 ^ r * (400 * X) + 16 ^ r * X :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hX1 hX2) hX3) hd) he) hf) hg) hX4
  calc a + b + c + d + e + f + g + h
      ≤ 16 ^ r * X + 16 ^ r * X + 16 ^ r * X + 16 ^ r * (8400 * X) +
          16 ^ r * (8400 * X) + 16 ^ r * (400 * X) + 16 ^ r * (400 * X) + 16 ^ r * X := hsum
    _ = 16 ^ r * (17604 * X) := by ring
    _ ≤ 16 ^ r * (20000 * X) := by gcongr; decide

end RecHelpers

/-! ## 2. Leaf and Subcase 4 branch theorems (`mb = none`, Subcase 4a/4b, `mb = some B0` with `U_B < G_B`) -/

section BranchLemmas

theorem rec_branch_mb_none {O : GOracle} (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {Kprim : ℕ}
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (primInvOnPtsP f a M B gGens gBGens uBGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ Kprim)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M_amb : ℕ} {pts : List (Fin f.natDegree)} (h2pts : 2 ≤ pts.length)
    {gReds uReds : List (Perm (Fin f.natDegree))}
    (hIn : NormalSubInvInput f ℓ M_amb gReds uReds pts)
    (hglen : gReds.length ≤ f.natDegree * f.natDegree)
    (hulen : uReds.length ≤ f.natDegree * f.natDegree)
    (hUne : genGroup uReds ≠ genGroup gReds)
    (hPrim0 : MulAction.IsPreprimitive (genGroup (gReds.map (restrictPerm pts))) (Fin pts.length)) :
    let B := pts.map fun x => [x]
    let prog := primInvOnPtsP f a M_amb B gReds (gReds.map (blockPermOf B)) (uReds.map (blockPermOf B))
    NormalSubInvOut f ℓ M_amb gReds uReds pts (prog.run O) ∧
    prog.cost O ≤ Kprim * 2 ^ (Kprim * pts.length) * (M_amb + inSize f a + 2) ^ (4 * Kprim) := by
  intro B prog
  let n := f.natDegree
  have hB_sing := isPtsBlockSystem_singleton hIn.2.1 hIn.2.2.2.2.2.2.1
  have hB : IsPtsBlockSystem pts B (genGroup gReds) := hB_sing.1
  have hBall : ∀ b ∈ B, b.length ≤ n := hB_sing.2.1
  have hBlen : B.length = pts.length := List.length_map _
  have hd2 : 2 ≤ B.length := hBlen ▸ h2pts
  have hGpts : ∀ g ∈ genGroup gReds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hK_le_U : ∀ g ∈ genGroup gReds, blockPermOf B g = 1 → g ∈ genGroup uReds := by
    intro g hgG hbp1
    refine hIn.2.2.2.2.2.2.2 ⟨hgG, fun x hx => ?_⟩
    rw [RootTree.leaves_star] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h1 := hB_sing.2.2 g hgG ⟨i, hi⟩
    rw [hbp1, Perm.one_apply] at h1
    have hinv : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts :=
      fun y hy => ⟨hGpts g hgG y hy, hGpts g⁻¹ ((genGroup gReds).inv_mem hgG) y hy⟩
    have hr := restrictPerm_apply hIn.2.1 hinv ⟨i, hi⟩
    have hri : restrictPerm pts g ⟨i, hi⟩ = ⟨i, hi⟩ := Fin.ext h1.symm
    exact hr.symm.trans (congrArg (fun p : Fin pts.length => pts[p]) hri)
  have hPrim : MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf B))) (Fin B.length) :=
    isPreprimitive_singleton_blocks hIn.2.1 hGpts rfl hPrim0
  have hBG : genGroup (gReds.map (blockPermOf B)) =
      (⊤ : Subgroup (genGroup gReds)).map (induceOnPtsBlocksHom pts B (genGroup gReds) hB hGpts) := by
    rw [← Subgroup.subgroupOf_self (genGroup gReds)]
    exact genGroup_map_blockPermOf_eq hB hGpts le_rfl rfl
  have hBU : genGroup (uReds.map (blockPermOf B)) =
      ((genGroup uReds).subgroupOf (genGroup gReds)).map
        (induceOnPtsBlocksHom pts B (genGroup gReds) hB hGpts) :=
    genGroup_map_blockPermOf_eq hB hGpts hIn.2.2.2.1 rfl
  have hsp := primInvOnPtsP_spec hO hPS hg hd2 hB hGpts hIn.2.2.1 hIn.2.2.2.1
    (normalSubInvInput_u_relIndex_gal hIn) hIn.2.2.2.2.2.1 hK_le_U hUne hPrim hBG hBU
  have hgd := rec_prim_gd_le (n := n) hBlen.le (relIndex_pos' (genGroup uReds) (genGroup gReds))
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, (Nat.add_le_add_right hsp.2.2.2.1 3).trans hgd,
    hsp.2.2.2.2.1.trans ((Nat.le_add_right _ 3).trans hgd), hsp.2.2.2.2.2⟩, ?_⟩
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hdn : B.length ≤ n := by
    rw [hBlen]
    simpa [Fintype.card_fin] using hIn.2.1.length_le_card
  have hnX : n ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
  have hnsq : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hnX hnX).trans_eq (sq X₀).symm
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have harg : M_amb + gReds.length + (gReds.map (blockPermOf B)).length +
      (uReds.map (blockPermOf B)).length + inSize f a + 2 ≤ X₀ ^ 4 := by
    simp only [List.length_map]
    calc M_amb + gReds.length + gReds.length + uReds.length + inSize f a + 2
        = (M_amb + inSize f a + 2) + (gReds.length + gReds.length + uReds.length) := by omega
      _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2) :=
          Nat.add_le_add hXsq (Nat.add_le_add (Nat.add_le_add (hglen.trans hnsq) (hglen.trans hnsq)) (hulen.trans hnsq))
      _ = 4 * X₀ ^ 2 := by ring
      _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
      _ = X₀ ^ 4 := by ring
  have h2pow : 2 ^ (Kprim * B.length) = 2 ^ (Kprim * pts.length) := by rw [hBlen]
  calc prog.cost O
      ≤ Kprim * 2 ^ (Kprim * B.length) *
          (M_amb + gReds.length + (gReds.map (blockPermOf B)).length +
            (uReds.map (blockPermOf B)).length + inSize f a + 2) ^ Kprim :=
        hKprim f a M_amb B gReds (gReds.map (blockPermOf B)) (uReds.map (blockPermOf B)) hBall hdn
    _ = Kprim * 2 ^ (Kprim * pts.length) *
          (M_amb + gReds.length + (gReds.map (blockPermOf B)).length +
            (uReds.map (blockPermOf B)).length + inSize f a + 2) ^ Kprim := by
        rw [h2pow]
    _ ≤ Kprim * 2 ^ (Kprim * pts.length) * (X₀ ^ 4) ^ Kprim := by
        gcongr
    _ = Kprim * 2 ^ (Kprim * pts.length) * X₀ ^ (4 * Kprim) := by
        rw [← pow_mul, mul_comm 4 Kprim]

set_option maxHeartbeats 400000 in
theorem rec_branch_sub4a_or_4b {O : GOracle} (hO : Level0Spec O) (_hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980)
    {C_4b E_4b F_4b Kst Ksub Ksq C_rec E F : ℕ}
    (hKst : ∀ (m : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin m) → α → α)
      (gens : List (Perm (Fin m))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Kst * (cap + m + gens.length + 2) ^ Kst)
    (hKsub : ∀ (m : ℕ) (hGens gGens : List (Perm (Fin m))),
      (isSubgroupGenP m hGens gGens).cost O ≤ Ksub * (m + hGens.length + gGens.length + 2) ^ Ksub)
    (hKsq : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens → genGroup uGens ≠ genGroup gGens →
      ∀ (_hNorm : ((genGroup uGens).subgroupOf (genGroup gGens)).Normal),
      (∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (solvableQuotInvP f a M gGens uGens pts).cost O ≤
        2 ^ (Ksq * pts.length) * (Ksq * (M + gGens.length + uGens.length + inSize f a + 2) ^ Ksq))
    (h4bSpec : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
      (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
      (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
      (G'_B0 : Subgroup (Perm (Fin f.natDegree))),
      1 ≤ E → GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb g'Reds uReds pts →
      g'Reds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds) →
      2 ≤ (b0 :: rest).length → 2 ≤ b0.length → b0.length * (b0 :: rest).length = pts.length →
      (∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree) →
      (∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧
        blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩) →
      genGroup g'B0Gens = G'_B0 → g'B0Gens.length ≤ f.natDegree * f.natDegree →
      genGroup uB0Gens = genGroup uReds ⊓ G'_B0 → uB0Gens.length ≤ f.natDegree * f.natDegree →
      ¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      (orbU.map Prod.fst).Nodup →
      (∀ p ∈ orbU, p.2 ∈ genGroup uReds ∧
        blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1) →
      (∀ i : Fin (b0 :: rest).length, ∃ p ∈ orbU, p.1 = i) →
      IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (orbU.map Prod.snd) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) ∧
      8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O ≤
        8 * (C_4b * 2 ^ (E_4b * pts.length) * (M_amb + inSize f a + 2) ^ F_4b) +
        5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
          2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M_amb : ℕ}
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
    (g'Reds uReds : List (Perm (Fin f.natDegree)))
    (hE1 : 1 ≤ E) (hIn : NormalSubInvInput f ℓ M_amb g'Reds uReds pts)
    (hg'len : g'Reds.length ≤ f.natDegree * f.natDegree)
    (hulen : uReds.length ≤ f.natDegree * f.natDegree)
    (hIs : IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds))
    (h2B : 2 ≤ (b0 :: rest).length) (hb0_len : 2 ≤ b0.length)
    (hB_mul : b0.length * (b0 :: rest).length = pts.length)
    (hBall_len : ∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree)
    (hUK_blk : ∀ g ∈ genGroup g'Reds, ∃ u ∈ genGroup uReds, blockPermOf (b0 :: rest) u = blockPermOf (b0 :: rest) g)
    (hUne : genGroup uReds ≠ genGroup g'Reds)
    (stU_1 : List (Perm (Fin f.natDegree)))
    (stU_2 : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
    (hactU : IsLeftActionOn (genGroup uReds) (fun g (i : Fin (b0 :: rest).length) => blockPermOf (b0 :: rest) g i))
    (hstU_eq : genGroup stU_1 = stabOfAct hactU ⟨0, Nat.zero_lt_succ _⟩)
    (hstU_len : stU_1.length ≤ f.natDegree * f.natDegree)
    (hstU_nd : (stU_2.map Prod.fst).Nodup)
    (hstU_val : ∀ p ∈ stU_2, p.2 ∈ genGroup uReds ∧
      blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1)
    (hstU_cov : ∀ i : Fin (b0 :: rest).length, ∃ p ∈ stU_2, p.1 = i)
    (hstU_tr : IsLeftTransversal (genGroup uReds) (stabOfAct hactU ⟨0, Nat.zero_lt_succ _⟩)
      (stU_2.map Prod.snd))
    (hrec : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
      (pts'.length < pts.length ∧
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
        (pts'.length = pts.length ∧
          2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
      NormalSubInvInput f ℓ M_amb g' u' pts' →
      g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
      NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
      (rec g' u' pts').cost O ≤
        C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
          (M_amb + inSize f a + 2) ^ F) :
    let B := b0 :: rest
    let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
    let prog : GProg (SLP f.natDegree) := do
      let stG' ← actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length
      let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))
      if b4a then
        solvableQuotInvP f a M_amb g'Reds uReds pts
      else
        subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2
    NormalSubInvOut f ℓ M_amb g'Reds uReds pts (prog.run O) ∧
    8 * prog.cost O ≤
      8 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (max Ksq E_4b * pts.length) *
        (M_amb + inSize f a + 2) ^ max (4 * Kst) (max (4 * Ksub) (max (4 * Ksq) F_4b))) +
      5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
        2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F) := by
  intro B idx0 prog
  let n := f.natDegree
  let X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have hnX : n ≤ X₀ := hn_in.trans (by omega)
  have hn2X : n + 2 ≤ X₀ := by dsimp [X₀]; omega
  have hnsq : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hnX hnX).trans_eq (sq X₀).symm
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hG'pts : ∀ g ∈ genGroup g'Reds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hactG' : IsLeftActionOn (genGroup g'Reds) (fun g (i : Fin B.length) => blockPermOf B g i) :=
    isLeftAction_blockPermOf hIs hG'pts le_rfl
  have hcapB : 1 ≤ B.length := Nat.le_trans (by decide : 1 ≤ 2) h2B
  have hn2X : n + 2 ≤ X₀ := by dsimp [X₀]; omega
  have hfinB : ∃ S : Finset (Fin B.length), S.card ≤ B.length ∧
      ∀ g ∈ genGroup g'Reds, blockPermOf B g idx0 ∈ S :=
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  have hstG'_spec := actionStabP_spec O hcapB hactG' hfinB
  set stG' := (actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length).run O
  let G'_B0 : Subgroup (Perm (Fin n)) := stabOfAct hactG' idx0
  have hG'B0_def : ∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧ blockPermOf B g idx0 = idx0 :=
    fun _ => Iff.rfl
  have hG'B0_eq : genGroup stG'.1 = G'_B0 := hstG'_spec.1
  have hG'B0_len : stG'.1.length ≤ n * n := hstG'_spec.2.1
  have hstabU_eq : stabOfAct hactU idx0 = genGroup uReds ⊓ G'_B0 := by
    ext g
    simp only [stabOfAct, Subgroup.mem_mk, Subgroup.mem_inf, hG'B0_def]
    exact ⟨fun hg => ⟨hg.1, hIn.2.2.2.1 hg.1, hg.2⟩, fun hg => ⟨hg.1, hg.2.2⟩⟩
  have huB0_eq : genGroup stU_1 = genGroup uReds ⊓ G'_B0 := hstU_eq.trans hstabU_eq
  have hstU_tr' : IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (stU_2.map Prod.snd) :=
    hstabU_eq ▸ hstU_tr
  have hc_st : (actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length).cost O ≤
      Kst * X₀ ^ (4 * Kst) := by
    have hB_X : B.length ≤ X₀ := by
      have := hBall_len b0 List.mem_cons_self
      have hBL : B.length * b0.length = pts.length := by rw [mul_comm, hB_mul]
      have hd_r : B.length ≤ pts.length := by
        calc B.length = B.length * 1 := (mul_one _).symm
          _ ≤ B.length * b0.length := Nat.mul_le_mul_left _ (by omega)
          _ = pts.length := hBL
      have hr_n : pts.length ≤ n := by simpa [Fintype.card_fin] using hIn.2.1.length_le_card
      exact (hd_r.trans hr_n).trans hnX
    have harg : B.length + n + g'Reds.length + 2 ≤ X₀ ^ 4 := by
      calc B.length + n + g'Reds.length + 2
          = B.length + (n + 2) + g'Reds.length := by omega
        _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (hB_X.trans hXsq) (hn2X.trans hXsq)) (hg'len.trans hnsq)
        _ ≤ 4 * X₀ ^ 2 := by omega
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    exact (hKst n (fun g i => blockPermOf B g i) g'Reds idx0 B.length).trans
      ((Nat.mul_le_mul_left Kst (Nat.pow_le_pow_left harg Kst)).trans_eq (by rw [← pow_mul, mul_comm 4 Kst]))
  have hc_b4a : (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).cost O ≤
      Ksub * X₀ ^ (4 * Ksub) := by
    have hb0_2X : b0.length + 2 ≤ X₀ := by
      have := hBall_len b0 List.mem_cons_self
      dsimp [X₀] at hn2X ⊢; omega
    have harg : b0.length + (stG'.1.map (restrictPerm b0)).length +
        (stU_1.map (restrictPerm b0)).length + 2 ≤ X₀ ^ 4 := by
      simp only [List.length_map]
      calc b0.length + stG'.1.length + stU_1.length + 2
          = (b0.length + 2) + stG'.1.length + stU_1.length := by omega
        _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (hb0_2X.trans hXsq) (hG'B0_len.trans hnsq))
              (hstU_len.trans hnsq)
        _ ≤ 4 * X₀ ^ 2 := by omega
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    exact (hKsub b0.length _ _).trans
      ((Nat.mul_le_mul_left Ksub (Nat.pow_le_pow_left harg Ksub)).trans_eq (by rw [← pow_mul, mul_comm 4 Ksub]))
  let E_loc := max Ksq E_4b
  let F_loc := max (4 * Kst) (max (4 * Ksub) (max (4 * Ksq) F_4b))
  let C_loc := Kst + Ksub + Ksq + C_4b
  have h1_pow : 1 ≤ 2 ^ (E_loc * pts.length) := Nat.one_le_pow _ 2 (by decide)
  have h1_X : 1 ≤ X₀ ^ F_loc := Nat.one_le_pow _ _ hX1
  have hc_st' : (actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length).cost O ≤
      Kst * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
    have hF1 : 4 * Kst ≤ F_loc := le_max_left _ _
    calc _ ≤ Kst * 1 * X₀ ^ (4 * Kst) := by simpa using hc_st
      _ ≤ Kst * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
          gcongr
  have hc_b4a' : (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).cost O ≤
      Ksub * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
    have hF2 : 4 * Ksub ≤ F_loc := (le_max_left _ _).trans (le_max_right _ _)
    calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hc_b4a
      _ ≤ Ksub * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
          gcongr
  have hrun_eq : prog.run O =
      ((if (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).run O then
        solvableQuotInvP f a M_amb g'Reds uReds pts
      else
        subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2).run O) := by
    simp only [prog, Prog.run_bind]; rfl
  have hcost_eq : prog.cost O =
      (actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length).cost O +
      ((isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).cost O +
      ((if (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).run O then
        solvableQuotInvP f a M_amb g'Reds uReds pts
      else
        subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2).cost O)) := by
    simp only [prog, Prog.cost_bind]; rfl
  cases hb4a : (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).run O with
  | true =>
    have hsub_le := (isSubgroupGenP_spec O b0.length _ _).1 hb4a
    have hb0_nd : b0.Nodup := (hIs.2.1 b0 List.mem_cons_self).2.1
    have hG'B0_pts : ∀ g ∈ G'_B0, ∀ x ∈ b0, g x ∈ b0 := by
      intro g hgG' x hx
      have h1 := blockPermOf_pts_spec hIs hG'pts ((hG'B0_def g).1 hgG').1 idx0 x hx
      have hbp : blockPermOf B g idx0 = idx0 := ((hG'B0_def g).1 hgG').2
      have heq : (b0 :: rest)[blockPermOf (b0 :: rest) g idx0] = (b0 :: rest)[idx0] :=
        congrArg (fun j : Fin (b0 :: rest).length => (b0 :: rest)[j]) hbp
      rw [heq] at h1
      exact h1
    have hUG'B0_pts : ∀ g ∈ genGroup uReds ⊓ G'_B0, ∀ x ∈ b0, g x ∈ b0 :=
      fun g hg x hx => hG'B0_pts g hg.2 x hx
    have heqB0 : ∀ g ∈ genGroup g'Reds, blockPermOf B g idx0 = idx0 →
        ∃ u ∈ genGroup uReds, blockPermOf B u idx0 = idx0 ∧ ∀ x ∈ b0, g x = u x := by
      intro g hgG' hbp0
      have hgB0 : g ∈ G'_B0 := (hG'B0_def g).2 ⟨hgG', hbp0⟩
      have hres_g : restrictPerm b0 g ∈ genGroup (stG'.1.map (restrictPerm b0)) :=
        genGroup_restrictPerm_mem hb0_nd hG'B0_pts hG'B0_eq hgB0
      obtain ⟨u, huB0, hu_eq⟩ := genGroup_restrictPerm_surj hb0_nd hUG'B0_pts huB0_eq (hsub_le hres_g)
      refine ⟨u, huB0.1, ((hG'B0_def u).1 huB0.2).2, fun x hx => ?_⟩
      obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.1 hx
      have hg_inv : ∀ y ∈ b0, g y ∈ b0 ∧ g⁻¹ y ∈ b0 :=
        fun y hy => ⟨hG'B0_pts g hgB0 y hy, hG'B0_pts g⁻¹ (G'_B0.inv_mem hgB0) y hy⟩
      have hu_inv : ∀ y ∈ b0, u y ∈ b0 ∧ u⁻¹ y ∈ b0 :=
        fun y hy => ⟨hUG'B0_pts u huB0 y hy, hUG'B0_pts u⁻¹ ((genGroup uReds ⊓ G'_B0).inv_mem huB0) y hy⟩
      have ha1 := restrictPerm_apply hb0_nd hg_inv ⟨ix, hix⟩
      have ha2 := restrictPerm_apply hb0_nd hu_inv ⟨ix, hix⟩
      have heq : b0[(restrictPerm b0 g) ⟨ix, hix⟩] = b0[(restrictPerm b0 u) ⟨ix, hix⟩] :=
        congrArg (fun r : Perm (Fin b0.length) => b0[r ⟨ix, hix⟩]) hu_eq.symm
      exact ha1.symm.trans (heq.trans ha2)
    have hU_trans : ∀ i : Fin B.length, ∃ u ∈ genGroup uReds, blockPermOf B u idx0 = i := by
      intro i
      obtain ⟨p, hp, rfl⟩ := hstU_cov i
      exact ⟨p.2, hstU_val p hp⟩
    have hNorm : ((genGroup uReds).subgroupOf (genGroup g'Reds)).Normal :=
      ⟨fun u hu g => by change g.1 * u.1 * g.1⁻¹ ∈ genGroup uReds; exact hIn.2.2.2.2.2.1 g.1 g.2 u.1 hu⟩
    have hSolv := subcase4a_solvable hIn.2.1 hIs hG'pts hIn.2.2.2.1 hIn.2.2.2.2.2.1 hIn.2.2.2.2.2.2.2
      hUK_blk hU_trans heqB0
    have hU_gal := normalSubInvInput_u_relIndex_gal hIn
    have hsq_spec := solvableQuotInvP_spec hO hPS hg hn hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hUne
      hNorm hSolv hG'pts hIn.2.2.2.2.2.2.2 hU_gal
    have hgd := rec_solv_gd_le (r := pts.length) (n := n) (relIndex_pos' (genGroup uReds) (genGroup g'Reds))
    have hcb : (solvableQuotInvP f a M_amb g'Reds uReds pts).run O |>.ConstBitsLe
        (10 * n + 4 * Nat.size (M_amb + 2) + 20) :=
      SLP.constBitsLe_mono (by omega) hsq_spec.2.2.2.2.1
    have hout : NormalSubInvOut f ℓ M_amb g'Reds uReds pts (prog.run O) := by
      rw [hrun_eq, hb4a]; simp only [↓reduceIte]
      exact ⟨hsq_spec.1, hsq_spec.2.1, hcb, (Nat.add_le_add_right hsq_spec.2.2.1 3).trans hgd,
        hsq_spec.2.2.2.1.trans ((Nat.le_add_right _ 3).trans hgd), hsq_spec.2.2.2.2.2⟩
    refine ⟨hout, ?_⟩
    have hc_sq : (solvableQuotInvP f a M_amb g'Reds uReds pts).cost O ≤
        Ksq * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
      have h1 := hKsq f a ℓ M_amb g'Reds uReds pts hg hn hIn.1 hIn.2.1 hIn.2.2.1 hIn.2.2.2.1 hUne
        hNorm hSolv hG'pts hIn.2.2.2.2.2.2.2 hU_gal
      have harg : M_amb + g'Reds.length + uReds.length + inSize f a + 2 ≤ X₀ ^ 4 := by
        calc M_amb + g'Reds.length + uReds.length + inSize f a + 2
            = (M_amb + inSize f a + 2) + g'Reds.length + uReds.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
              Nat.add_le_add (Nat.add_le_add hXsq (hg'len.trans hnsq)) (hulen.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      have hEsq : Ksq ≤ E_loc := le_max_left _ _
      have hFsq : 4 * Ksq ≤ F_loc :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      calc (solvableQuotInvP f a M_amb g'Reds uReds pts).cost O
          ≤ 2 ^ (Ksq * pts.length) * (Ksq * (X₀ ^ 4) ^ Ksq) :=
            h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksq)))
        _ = Ksq * 2 ^ (Ksq * pts.length) * X₀ ^ (4 * Ksq) := by
            rw [← pow_mul, mul_comm 4 Ksq]; ring
        _ ≤ Ksq * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by gcongr
    have hsum : prog.cost O ≤ C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by
      rw [hcost_eq, hb4a]; simp only [↓reduceIte]
      have hpre := Nat.add_le_add hc_st' (Nat.add_le_add hc_b4a' hc_sq)
      calc (actionStabP _ g'Reds idx0 B.length).cost O +
            ((isSubgroupGenP b0.length _ _).cost O + (solvableQuotInvP f a M_amb g'Reds uReds pts).cost O)
          ≤ Kst * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc +
              (Ksub * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc +
                Ksq * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) := hpre
        _ = (Kst + Ksub + Ksq) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by ring
        _ ≤ C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by gcongr; dsimp [C_loc]; omega
    calc 8 * prog.cost O ≤ 8 * (C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) :=
          Nat.mul_le_mul_left 8 hsum
      _ ≤ 8 * (C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
            5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) :=
          Nat.le_add_right _ _
  | false =>
    have hnot4a : ¬ genGroup (stG'.1.map (restrictPerm b0)) ≤ genGroup (stU_1.map (restrictPerm b0)) := by
      intro hle
      have hT := (isSubgroupGenP_spec O b0.length _ _).2 hle
      rw [hb4a] at hT; exact Bool.false_ne_true hT
    have h4b := h4bSpec C_rec E F f a ℓ M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2 G'_B0
      hE1 hg hn hIn hg'len hulen hIs h2B hb0_len hB_mul hBall_len hG'B0_def hG'B0_eq hG'B0_len
      huB0_eq hstU_len hnot4a hstU_nd hstU_val hstU_cov hstU_tr' hrec
    have hout : NormalSubInvOut f ℓ M_amb g'Reds uReds pts (prog.run O) := by
      rw [hrun_eq, hb4a]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact h4b.1
    refine ⟨hout, ?_⟩
    rw [hcost_eq, hb4a]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hE4 : E_4b ≤ E_loc := le_max_right _ _
    have hF4 : F_4b ≤ F_loc :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hc4b_loc : C_4b * 2 ^ (E_4b * pts.length) * X₀ ^ F_4b ≤
        C_4b * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc := by gcongr
    have hpre8 : 8 * ((actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length).cost O +
        (isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU_1.map (restrictPerm b0))).cost O) ≤
        8 * ((Kst + Ksub) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) := by
      have h1 := Nat.add_le_add hc_st' hc_b4a'
      rw [show Kst * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc + Ksub * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc =
        (Kst + Ksub) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc by ring] at h1
      exact Nat.mul_le_mul_left 8 h1
    have h4b_8 : 8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2).cost O ≤
        8 * (C_4b * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
        5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) :=
      h4b.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hc4b_loc) _)
    calc 8 * (_ + (_ + _))
        = 8 * ((actionStabP _ g'Reds idx0 B.length).cost O + (isSubgroupGenP b0.length _ _).cost O) +
          8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU_1 stU_2).cost O := by ring
      _ ≤ 8 * ((Kst + Ksub) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
            (8 * (C_4b * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
              5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F)) :=
          Nat.add_le_add hpre8 h4b_8
      _ ≤ 8 * (C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
            5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) := by
          have hcoef : Kst + Ksub + C_4b ≤ C_loc := by dsimp [C_loc]; omega
          calc _ = 8 * ((Kst + Ksub + C_4b) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
                5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) := by ring
            _ ≤ 8 * (C_loc * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc) +
                5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * pts.length) * X₀ ^ F) := by
                gcongr

set_option maxHeartbeats 400000 in
theorem rec_branch_mb_some_false {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980)
    {C_4b E_4b F_4b Kprim Khom Ksub Kst Ksq Kcomb C_rec E F : ℕ}
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (primInvOnPtsP f a M B gGens gBGens uBGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ Kprim)
    (hKhom : ∀ (m d : ℕ) (A_gens : List (Perm (Fin m))) (φ : Perm (Fin m) → Perm (Fin d))
      (H_gens : List (Perm (Fin d))) (cap : ℕ),
      (homPreimageP m d A_gens φ H_gens cap).cost O ≤
        Khom * (max cap 1) ^ Khom * (m + d + A_gens.length + H_gens.length + 2) ^ Khom)
    (hKsub : ∀ (m : ℕ) (hGens gGens : List (Perm (Fin m))),
      (isSubgroupGenP m hGens gGens).cost O ≤ Ksub * (m + hGens.length + gGens.length + 2) ^ Ksub)
    (hKst : ∀ (m : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin m) → α → α)
      (gens : List (Perm (Fin m))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Kst * (cap + m + gens.length + 2) ^ Kst)
    (hKsq : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens → genGroup uGens ≠ genGroup gGens →
      ∀ (_hNorm : ((genGroup uGens).subgroupOf (genGroup gGens)).Normal),
      (∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (solvableQuotInvP f a M gGens uGens pts).cost O ≤
        2 ^ (Ksq * pts.length) * (Ksq * (M + gGens.length + uGens.length + inSize f a + 2) ^ Ksq))
    (hKcomb : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (gReds uReds : List (Perm (Fin f.natDegree))) (zTop zSub : SLP f.natDegree),
      zTop.WellFormed → zSub.WellFormed → (genGroup uReds).relIndex (genGroup gReds) ≤ M →
      genGroup uReds ≤ genGroup gReds →
      (combineTopInvP f a M gReds uReds zTop zSub).cost O ≤
        Kcomb * (M + gReds.length + uReds.length + zTop.size + zSub.size +
          zTop.deg + zSub.deg + inSize f a + 2) ^ Kcomb)
    (h4bSpec : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
      (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
      (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
      (G'_B0 : Subgroup (Perm (Fin f.natDegree))),
      1 ≤ E → GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb g'Reds uReds pts →
      g'Reds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds) →
      2 ≤ (b0 :: rest).length → 2 ≤ b0.length → b0.length * (b0 :: rest).length = pts.length →
      (∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree) →
      (∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧
        blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩) →
      genGroup g'B0Gens = G'_B0 → g'B0Gens.length ≤ f.natDegree * f.natDegree →
      genGroup uB0Gens = genGroup uReds ⊓ G'_B0 → uB0Gens.length ≤ f.natDegree * f.natDegree →
      ¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      (orbU.map Prod.fst).Nodup →
      (∀ p ∈ orbU, p.2 ∈ genGroup uReds ∧
        blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1) →
      (∀ i : Fin (b0 :: rest).length, ∃ p ∈ orbU, p.1 = i) →
      IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (orbU.map Prod.snd) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) ∧
      8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O ≤
        8 * (C_4b * 2 ^ (E_4b * pts.length) * (M_amb + inSize f a + 2) ^ F_4b) +
        5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
          2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M_amb : ℕ}
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
    (gReds uReds : List (Perm (Fin f.natDegree)))
    (hE1 : 1 ≤ E) (hIn : NormalSubInvInput f ℓ M_amb gReds uReds pts)
    (hglen : gReds.length ≤ f.natDegree * f.natDegree)
    (hulen : uReds.length ≤ f.natDegree * f.natDegree)
    (hIs : IsPtsBlockSystem pts (b0 :: rest) (genGroup gReds))
    (h2B : 2 ≤ (b0 :: rest).length) (hb0_len : 2 ≤ b0.length)
    (hB_mul : b0.length * (b0 :: rest).length = pts.length)
    (hBall_len : ∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree)
    (hPrimB : MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf (b0 :: rest))))
      (Fin (b0 :: rest).length))
    (hbG'eq : (isSubgroupGenP (b0 :: rest).length (gReds.map (blockPermOf (b0 :: rest)))
      (uReds.map (blockPermOf (b0 :: rest)))).run O = false)
    (hrec : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
      (pts'.length < pts.length ∧
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds)) ∨
        (pts'.length = pts.length ∧
          2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds)) →
      NormalSubInvInput f ℓ M_amb g' u' pts' →
      g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
      NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
      (rec g' u' pts').cost O ≤
        C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
          (M_amb + inSize f a + 2) ^ F) :
    let n := f.natDegree
    let B := b0 :: rest
    let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
    let gBGens := gReds.map (blockPermOf B)
    let uBGens := uReds.map (blockPermOf B)
    let prog : GProg (SLP f.natDegree) := do
      let zTop ← primInvOnPtsP f a M_amb B gReds gBGens uBGens
      let prG' ← homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb
      let g'Reds := prG'.1
      let bG'U ← isSubgroupGenP n g'Reds uReds
      if bG'U then
        pure zTop
      else do
        let stU ← actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length
        let z'_U ←
          if !(stU.2.length == B.length) then
            rec g'Reds uReds pts
          else do
            let stG' ← actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length
            let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
            if b4a then
              solvableQuotInvP f a M_amb g'Reds uReds pts
            else
              subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU.1 stU.2
        combineTopInvP f a M_amb gReds uReds zTop z'_U
    let E_loc := max Kprim (max Ksq (max E_4b (4 * Kcomb)))
    let F_loc := max (4 * Kprim) (max (5 * Khom) (max (4 * Ksub)
      (max (4 * Kst) (max (4 * Ksq) (max F_4b (18 * Kcomb))))))
    let C_loc := (Kprim + Khom + Ksub + Kst + Kcomb) + (Kst + Ksub + Ksq + C_4b)
    NormalSubInvOut f ℓ M_amb gReds uReds pts (prog.run O) ∧
    16 * prog.cost O ≤
      16 * (C_loc * 2 ^ (E_loc * pts.length) * (M_amb + inSize f a + 2) ^ F_loc) +
      8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) *
        2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F) := by
  intro n B idx0 gBGens uBGens prog E_loc F_loc C_loc
  let X₀ := M_amb + inSize f a + 2
  let r := pts.length
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have hnX : n ≤ X₀ := hn_in.trans (by omega)
  have hn2X : n + 2 ≤ X₀ := by dsimp [X₀]; omega
  have hnsq : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hnX hnX).trans_eq (sq X₀).symm
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hr_n : r ≤ n := by simpa [r, Fintype.card_fin] using hIn.2.1.length_le_card
  have hd_r : B.length ≤ r := by
    calc B.length = 1 * B.length := (one_mul _).symm
      _ ≤ b0.length * B.length := Nat.mul_le_mul_right _ (by omega)
      _ = r := hB_mul
  have hd_n : B.length ≤ n := hd_r.trans hr_n
  have hGpts : ∀ g ∈ genGroup gReds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hU_gal := normalSubInvInput_u_relIndex_gal hIn
  have hU_G := normalSubInvInput_u_relIndex_g hIn
  let φ := induceOnPtsBlocksHom pts B (genGroup gReds) hIs hGpts
  let G'_sub : Subgroup (Perm (Fin n)) :=
    { carrier := { g | g ∈ genGroup gReds ∧ blockPermOf B g ∈ genGroup uBGens }
      one_mem' := ⟨(genGroup gReds).one_mem, by
        have h1 := φ.map_one
        change blockPermOf B 1 = 1 at h1
        rw [h1]; exact Subgroup.one_mem _⟩
      mul_mem' := fun ha hb => ⟨(genGroup gReds).mul_mem ha.1 hb.1, by
        have hm := φ.map_mul ⟨_, ha.1⟩ ⟨_, hb.1⟩
        change blockPermOf B (_ * _) = blockPermOf B _ * blockPermOf B _ at hm
        rw [hm]; exact Subgroup.mul_mem _ ha.2 hb.2⟩
      inv_mem' := fun ha => ⟨(genGroup gReds).inv_mem ha.1, by
        have hi := φ.map_inv ⟨_, ha.1⟩
        change blockPermOf B _⁻¹ = (blockPermOf B _)⁻¹ at hi
        rw [hi]; exact Subgroup.inv_mem _ ha.2⟩ }
  have hG'G : G'_sub ≤ genGroup gReds := fun _ hg => hg.1
  have huBG_eq : genGroup uBGens = ((genGroup uReds).subgroupOf (genGroup gReds)).map φ :=
    genGroup_map_blockPermOf_eq hIs hGpts hIn.2.2.2.1 rfl
  have hUG' : genGroup uReds ≤ G'_sub := by
    intro u hu
    refine ⟨hIn.2.2.2.1 hu, ?_⟩
    rw [huBG_eq]
    exact ⟨⟨u, hIn.2.2.2.1 hu⟩, hu, rfl⟩
  have hG'ne : G'_sub ≠ genGroup gReds := by
    intro heq
    have hle : genGroup gBGens ≤ genGroup uBGens := by
      rw [genGroup, Subgroup.closure_le]
      intro p hp
      change p ∈ gBGens at hp
      rcases List.mem_map.1 hp with ⟨g, hg, rfl⟩
      have hgG' : g ∈ G'_sub := heq.symm ▸ mem_genGroup_of_mem hg
      exact hgG'.2
    have hT := (isSubgroupGenP_spec O B.length gBGens uBGens).2 hle
    rw [hbG'eq] at hT
    exact Bool.false_ne_true hT
  have h2_q1 : 2 ≤ G'_sub.relIndex (genGroup gReds) := two_le_relIndex_of_lt hG'G hG'ne
  have hG'norm : ∀ g ∈ genGroup gReds, ∀ h ∈ G'_sub, g * h * g⁻¹ ∈ G'_sub := by
    intro g hg h hh
    refine ⟨(genGroup gReds).mul_mem ((genGroup gReds).mul_mem hg hh.1) ((genGroup gReds).inv_mem hg), ?_⟩
    have hh2 := hh.2
    rw [huBG_eq] at hh2
    obtain ⟨u, hu, hu_bp⟩ := hh2
    have hconj : blockPermOf B (g * h * g⁻¹) = blockPermOf B (g * u.1 * g⁻¹) := by
      have hc1 : blockPermOf B (g * h * g⁻¹) =
          φ ⟨g, hg⟩ * φ ⟨h, hh.1⟩ * (φ ⟨g, hg⟩)⁻¹ := by
        have hgh_inv : g * h * g⁻¹ ∈ genGroup gReds :=
          (genGroup gReds).mul_mem ((genGroup gReds).mul_mem hg hh.1) ((genGroup gReds).inv_mem hg)
        change φ ⟨g * h * g⁻¹, hgh_inv⟩ = _
        rw [show (⟨g * h * g⁻¹, hgh_inv⟩ : genGroup gReds) = ⟨g, hg⟩ * ⟨h, hh.1⟩ * (⟨g, hg⟩)⁻¹ from rfl,
          map_mul, map_mul, map_inv]
      have hc2 : blockPermOf B (g * u.1 * g⁻¹) =
          φ ⟨g, hg⟩ * φ u * (φ ⟨g, hg⟩)⁻¹ := by
        have hgu_inv : g * u.1 * g⁻¹ ∈ genGroup gReds :=
          (genGroup gReds).mul_mem ((genGroup gReds).mul_mem hg u.2) ((genGroup gReds).inv_mem hg)
        change φ ⟨g * u.1 * g⁻¹, hgu_inv⟩ = _
        rw [show (⟨g * u.1 * g⁻¹, hgu_inv⟩ : genGroup gReds) = ⟨g, hg⟩ * u * (⟨g, hg⟩)⁻¹ from rfl,
          map_mul, map_mul, map_inv]
      rw [hc1, hc2]
      have hu_eq : φ u = φ ⟨h, hh.1⟩ := hu_bp
      rw [hu_eq]
    rw [hconj]
    exact (hUG' (hIn.2.2.2.2.2.1 g hg u.1 hu)).2
  have hG'_rel_G : G'_sub.relIndex (genGroup gReds) ≤ M_amb := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) G'_sub (genGroup gReds) hUG' hG'G
    have h1 : G'_sub.relIndex (genGroup gReds) ≤ (genGroup uReds).relIndex (genGroup gReds) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) G'_sub)
    exact h1.trans hU_G
  have hG'_gal : G'_sub.relIndex (GalLab f ℓ) ≤ M_amb := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) G'_sub (GalLab f ℓ)
      hUG' (hG'G.trans hIn.2.2.1)
    have h1 : G'_sub.relIndex (GalLab f ℓ) ≤ (genGroup uReds).relIndex (GalLab f ℓ) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) G'_sub)
    exact h1.trans hU_gal
  -- Step 2: homPreimageP -> g'Reds generating G'_sub
  have hφ_mul : ∀ g₁ ∈ genGroup gReds, ∀ g₂ ∈ genGroup gReds,
      blockPermOf B (g₁ * g₂) = blockPermOf B g₁ * blockPermOf B g₂ := fun g₁ h1 g₂ h2 =>
    φ.map_mul ⟨g₁, h1⟩ ⟨g₂, h2⟩
  set prG' := (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).run O
  have hpr_spec := homPreimageP_spec O gReds (blockPermOf B) hφ_mul uBGens M_amb G'_sub hG'G
    (fun g hgG => ⟨fun h => h.2, fun h => ⟨hgG, h⟩⟩) hG'_rel_G
  let g'Reds := prG'.1
  have hg'eq : genGroup g'Reds = G'_sub := hpr_spec.1
  have hg'len : g'Reds.length ≤ n * n := hpr_spec.2.1
  have hc_hom : (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O ≤
      Khom * X₀ ^ (5 * Khom) := by
    have h1 := hKhom n B.length gReds (blockPermOf B) uBGens M_amb
    have hM1 : max M_amb 1 ≤ X₀ := max_le (by omega) hX1
    have harg : n + B.length + gReds.length + uBGens.length + 2 ≤ X₀ ^ 4 := by
      simp only [uBGens, List.length_map]
      have hBX : B.length ≤ X₀ := hd_n.trans hnX
      calc n + B.length + gReds.length + uReds.length + 2
          = (n + 2) + B.length + (gReds.length + uReds.length) := by omega
        _ ≤ X₀ ^ 2 + X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2) :=
            Nat.add_le_add (Nat.add_le_add (hn2X.trans hXsq) (hBX.trans hXsq))
              (Nat.add_le_add (hglen.trans hnsq) (hulen.trans hnsq))
        _ = 4 * X₀ ^ 2 := by ring
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    calc (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O
        ≤ Khom * X₀ ^ Khom * (X₀ ^ 4) ^ Khom := by
          refine h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1 _))
            (Nat.pow_le_pow_left harg _))
      _ = Khom * X₀ ^ (5 * Khom) := by
          rw [← pow_mul, mul_comm 4 Khom, mul_assoc, ← pow_add, show Khom + Khom * 4 = 5 * Khom by ring]
  -- Step 1: zTop ← primInvOnPtsP f a M_amb B gReds gBGens uBGens
  set zTop := (primInvOnPtsP f a M_amb B gReds gBGens uBGens).run O
  have hzTop_spec : zTop.WellFormed ∧ zTop.VarsIn pts ∧
      zTop.ConstBitsLe (10 * n + 4 * Nat.size (M_amb + 2) + 20) ∧
      zTop.gates.length ≤ 40 * 4 ^ B.length * B.length * (n + 2) ∧
      zTop.deg ≤ 40 * 4 ^ B.length * B.length * (n + 2) ∧
      (∀ g ∈ genGroup gReds, slpVal ℓ (zTop.relabel g) = slpVal ℓ zTop ↔ g ∈ G'_sub) := by
    have hK_le_G' : ∀ g ∈ genGroup gReds, blockPermOf B g = 1 → g ∈ genGroup g'Reds := by
      intro g hgG hbp1
      rw [hg'eq]
      exact ⟨hgG, hbp1 ▸ (genGroup uBGens).one_mem⟩
    have hBG : genGroup gBGens =
        (⊤ : Subgroup (genGroup gReds)).map φ := by
      rw [← Subgroup.subgroupOf_self (genGroup gReds)]
      exact genGroup_map_blockPermOf_eq hIs hGpts le_rfl rfl
    have hBU : genGroup uBGens = ((genGroup g'Reds).subgroupOf (genGroup gReds)).map φ := by
      rw [hg'eq, huBG_eq]
      apply le_antisymm
      · refine Subgroup.map_mono ?_
        intro x hx; exact hUG' hx
      · rintro p ⟨⟨g, hgG⟩, hgG', rfl⟩
        have hmem : φ ⟨g, hgG⟩ ∈ genGroup uBGens := hgG'.2
        rwa [huBG_eq] at hmem
    have hsp := primInvOnPtsP_spec hO hPS hg h2B hIs hGpts hIn.2.2.1 (hg'eq ▸ hG'G)
      (hg'eq ▸ hG'_gal) (fun g hgG u hu => hg'eq ▸ hG'norm g hgG u (hg'eq ▸ hu))
      hK_le_G' (hg'eq ▸ hG'ne) hPrimB hBG hBU
    simpa only [hg'eq] using hsp
  have hc_prim : (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O ≤
      Kprim * 2 ^ (Kprim * r) * X₀ ^ (4 * Kprim) := by
    have harg : M_amb + gReds.length + gBGens.length + uBGens.length + inSize f a + 2 ≤ X₀ ^ 4 := by
      simp only [gBGens, uBGens, List.length_map]
      calc M_amb + gReds.length + gReds.length + uReds.length + inSize f a + 2
          = (M_amb + inSize f a + 2) + (gReds.length + gReds.length + uReds.length) := by omega
        _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2) :=
            Nat.add_le_add hXsq (Nat.add_le_add (Nat.add_le_add (hglen.trans hnsq) (hglen.trans hnsq)) (hulen.trans hnsq))
        _ = 4 * X₀ ^ 2 := by ring
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    calc (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O
        ≤ Kprim * 2 ^ (Kprim * B.length) * (X₀ ^ 4) ^ Kprim :=
          (hKprim f a M_amb B gReds gBGens uBGens hBall_len hd_n).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      _ ≤ Kprim * 2 ^ (Kprim * r) * X₀ ^ (4 * Kprim) := by
          rw [← pow_mul, mul_comm 4 Kprim]
          gcongr
  -- Step 3: bG'U ← isSubgroupGenP n g'Reds uReds
  have hc_sub : (isSubgroupGenP n g'Reds uReds).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := by
    have harg : n + g'Reds.length + uReds.length + 2 ≤ X₀ ^ 4 := by
      calc n + g'Reds.length + uReds.length + 2
          = (n + 2) + g'Reds.length + uReds.length := by omega
        _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (hn2X.trans hXsq) (hg'len.trans hnsq)) (hulen.trans hnsq)
        _ ≤ 4 * X₀ ^ 2 := by omega
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    exact (hKsub n g'Reds uReds).trans
      ((Nat.mul_le_mul_left Ksub (Nat.pow_le_pow_left harg Ksub)).trans_eq (by rw [← pow_mul, mul_comm 4 Ksub]))
  have h1_pow : 1 ≤ 2 ^ (E_loc * r) := Nat.one_le_pow _ 2 (by decide)
  have h1_X : 1 ≤ X₀ ^ F_loc := Nat.one_le_pow _ _ hX1
  have h16_r : 1 ≤ 16 ^ r := Nat.one_le_pow r 16 (by decide)
  have hE_p : Kprim ≤ E_loc := le_max_left _ _
  have hF_p : 4 * Kprim ≤ F_loc := le_max_left _ _
  have hF_h : 5 * Khom ≤ F_loc := (le_max_left _ _).trans (le_max_right _ _)
  have hF_s : 4 * Ksub ≤ F_loc := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hc_prim' : (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O ≤
      Kprim * 2 ^ (E_loc * r) * X₀ ^ F_loc :=
    hc_prim.trans (by gcongr)
  have hc_hom' : (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O ≤
      Khom * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
    calc _ ≤ Khom * 1 * X₀ ^ (5 * Khom) := by simpa using hc_hom
      _ ≤ Khom * 2 ^ (E_loc * r) * X₀ ^ F_loc := by gcongr
  have hc_sub' : (isSubgroupGenP n g'Reds uReds).cost O ≤ Ksub * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
    calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hc_sub
      _ ≤ Ksub * 2 ^ (E_loc * r) * X₀ ^ F_loc := by gcongr
  cases hbG'U : (isSubgroupGenP n g'Reds uReds).run O with
  | true =>
    have hrun_t : prog.run O = zTop := by
      dsimp only [prog]
      rw [Prog.run_bind, Prog.run_bind, Prog.run_bind]
      rw [show (isSubgroupGenP n prG'.1 uReds).run O = true from hbG'U]
      simp only [↓reduceIte]; rfl
    have hcost_t : prog.cost O =
        (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
        ((homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
          (isSubgroupGenP n g'Reds uReds).cost O) := by
      dsimp only [prog]
      rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
      rw [show (isSubgroupGenP n prG'.1 uReds).run O = true from hbG'U]
      simp only [↓reduceIte, Prog.cost_pure', add_zero]; rfl
    have hG'leU : G'_sub ≤ genGroup uReds := by
      simpa only [hg'eq] using (isSubgroupGenP_spec O n g'Reds uReds).1 hbG'U
    have hG'eqU : G'_sub = genGroup uReds := le_antisymm hG'leU hUG'
    have hgd := rec_prim_gd_le (n := n) hd_r (relIndex_pos' (genGroup uReds) (genGroup gReds))
    have hout : NormalSubInvOut f ℓ M_amb gReds uReds pts (prog.run O) := by
      rw [hrun_t]
      refine ⟨hzTop_spec.1, hzTop_spec.2.1, hzTop_spec.2.2.1,
        (Nat.add_le_add_right hzTop_spec.2.2.2.1 3).trans hgd,
        hzTop_spec.2.2.2.2.1.trans ((Nat.le_add_right _ 3).trans hgd), ?_⟩
      intro g hgG; rw [← hG'eqU]; exact hzTop_spec.2.2.2.2.2 g hgG
    refine ⟨hout, ?_⟩
    rw [hcost_t]
    have hsum : (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
        ((homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
          (isSubgroupGenP n g'Reds uReds).cost O) ≤
        C_loc * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
      calc _ ≤ Kprim * 2 ^ (E_loc * r) * X₀ ^ F_loc +
              (Khom * 2 ^ (E_loc * r) * X₀ ^ F_loc + Ksub * 2 ^ (E_loc * r) * X₀ ^ F_loc) :=
            Nat.add_le_add hc_prim' (Nat.add_le_add hc_hom' hc_sub')
        _ = (Kprim + Khom + Ksub) * 2 ^ (E_loc * r) * X₀ ^ F_loc := by ring
        _ ≤ C_loc * 2 ^ (E_loc * r) * X₀ ^ F_loc := by gcongr; dsimp [C_loc]; omega
    exact (Nat.mul_le_mul_left 16 hsum).trans (Nat.le_add_right _ _)
  | false =>
    have hU_ne_G' : genGroup uReds ≠ G'_sub := by
      intro heq
      have hT := (isSubgroupGenP_spec O n g'Reds uReds).2 (by rw [hg'eq, heq])
      rw [hbG'U] at hT; exact Bool.false_ne_true hT
    have h2_q2 : 2 ≤ (genGroup uReds).relIndex G'_sub := two_le_relIndex_of_lt hUG' hU_ne_G'
    have hq_mul : (genGroup uReds).relIndex G'_sub * G'_sub.relIndex (genGroup gReds) =
        (genGroup uReds).relIndex (genGroup gReds) :=
      Subgroup.relIndex_mul_relIndex (genGroup uReds) G'_sub (genGroup gReds) hUG' hG'G
    have h2q2_q : 2 * (genGroup uReds).relIndex G'_sub ≤ (genGroup uReds).relIndex (genGroup gReds) := by
      rw [← hq_mul, mul_comm 2 _]; exact Nat.mul_le_mul_left _ h2_q1
    have hrel_q2 : (genGroup uReds).relIndex (genGroup g'Reds) = (genGroup uReds).relIndex G'_sub :=
      subgroup_relIndex_congr rfl hg'eq
    have hG'pts : ∀ g ∈ genGroup g'Reds, ∀ x ∈ pts, g x ∈ pts := fun g hg' x hx => by
      rw [hg'eq] at hg'; exact hGpts g hg'.1 x hx
    have hG'in : NormalSubInvInput f ℓ M_amb g'Reds uReds pts := by
      refine ⟨hIn.1, hIn.2.1, hg'eq ▸ hG'G.trans hIn.2.2.1, hg'eq ▸ hUG', hIn.2.2.2.2.1, ?_, hG'pts, ?_⟩
      · intro g hg' u hu; rw [hg'eq] at hg'; exact hIn.2.2.2.2.2.1 g hg'.1 u hu
      · intro g hg'; rw [hg'eq] at hg'; exact hIn.2.2.2.2.2.2.2 ⟨hg'.1.1, hg'.2⟩
    have hIs' : IsPtsBlockSystem pts B (genGroup g'Reds) :=
      ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun g hg' i => hIs.2.2.2 g (hG'G (hg'eq ▸ hg')) i⟩
    have hactU : IsLeftActionOn (genGroup uReds) (fun g (i : Fin B.length) => blockPermOf B g i) :=
      isLeftAction_blockPermOf hIs hGpts hIn.2.2.2.1
    have hcapB : 1 ≤ B.length := Nat.le_trans (by decide : 1 ≤ 2) h2B
    have hfinU : ∃ S : Finset (Fin B.length), S.card ≤ B.length ∧
        ∀ g ∈ genGroup uReds, blockPermOf B g idx0 ∈ S :=
      ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
    have hstU_spec := actionStabP_spec O hcapB hactU hfinU
    set stU := (actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).run O
    have hc_stU : (actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O ≤
        Kst * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
      have harg : B.length + n + uReds.length + 2 ≤ X₀ ^ 4 := by
        have hBX : B.length ≤ X₀ := hd_n.trans hnX
        calc B.length + n + uReds.length + 2
            = B.length + (n + 2) + uReds.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
              Nat.add_le_add (Nat.add_le_add (hBX.trans hXsq) (hn2X.trans hXsq)) (hulen.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      have hF_st : 4 * Kst ≤ F_loc :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hc0 := (hKst n (fun g i => blockPermOf B g i) uReds idx0 B.length).trans
        ((Nat.mul_le_mul_left Kst (Nat.pow_le_pow_left harg Kst)).trans_eq (by rw [← pow_mul]))
      calc _ ≤ Kst * 1 * X₀ ^ (4 * Kst) := by simpa using hc0
        _ ≤ Kst * 2 ^ (E_loc * r) * X₀ ^ F_loc := by gcongr
    let subProg : GProg (SLP n) := do
      let stG' ← actionStabP (fun g i => blockPermOf B g i) g'Reds idx0 B.length
      let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
      if b4a then solvableQuotInvP f a M_amb g'Reds uReds pts
      else subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds stG'.1 stU.1 stU.2
    let z'_U := if !(stU.2.length == B.length) then (rec g'Reds uReds pts).run O else subProg.run O
    have hrun_f : prog.run O = (combineTopInvP f a M_amb gReds uReds zTop z'_U).run O := by
      have hbG'U' : (isSubgroupGenP n (Prog.run O (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb)).1 uReds).run O = false := hbG'U
      dsimp only [prog, z'_U, subProg, zTop, g'Reds, prG', stU]
      rw [Prog.run_bind, Prog.run_bind, Prog.run_bind, hbG'U']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Prog.run_bind]
      split_ifs
      · rw [Prog.run_bind]
      · repeat rw [Prog.run_bind]
        split_ifs <;> rw [Prog.run_bind]
    have hcost_f : prog.cost O =
        (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
        ((homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
        ((isSubgroupGenP n g'Reds uReds).cost O +
        ((actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O +
        ((if !(stU.2.length == B.length) then (rec g'Reds uReds pts).cost O else subProg.cost O) +
         (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O)))) := by
      have hbG'U' : (isSubgroupGenP n (Prog.run O (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb)).1 uReds).run O = false := hbG'U
      dsimp only [prog, z'_U, subProg, zTop, g'Reds, prG', stU]
      rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, hbG'U']
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Prog.cost_bind]
      split_ifs
      · rw [Prog.cost_bind]
      · rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind,
          Prog.run_bind, Prog.run_bind]
        split_ifs <;> · rw [Prog.cost_bind]; simp only [add_assoc]
    have hz'_spec : NormalSubInvOut f ℓ M_amb g'Reds uReds pts z'_U ∧
        8 * (if !(stU.2.length == B.length) then (rec g'Reds uReds pts).cost O else subProg.cost O) ≤
          8 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
          8 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F) := by
      cases hstLen : (!(stU.2.length == B.length)) with
      | true =>
        have hr_call := hrec g'Reds uReds pts (Or.inr ⟨rfl, hrel_q2 ▸ h2q2_q⟩) hG'in hg'len hulen
        refine ⟨by dsimp [z'_U]; rw [hstLen]; simp only [↓reduceIte]; exact hr_call.1, ?_⟩
        simp only [↓reduceIte]
        exact (Nat.mul_le_mul_left 8 hr_call.2).trans (Nat.le_add_left _ _)
      | false =>
        have hstEq : stU.2.length = B.length := by simpa using hstLen
        have hstU_cov : ∀ i : Fin B.length, ∃ p ∈ stU.2, p.1 = i :=
          nodup_fin_cov_of_length_eq hstU_spec.2.2.1 hstEq
        have hUK_blk : ∀ g ∈ genGroup g'Reds, ∃ u ∈ genGroup uReds, blockPermOf B u = blockPermOf B g := by
          intro g hg'
          rw [hg'eq] at hg'
          exact blockPermOf_mem_exists hIs hGpts hIn.2.2.2.1 rfl hg'.2
        have hUne' : genGroup uReds ≠ genGroup g'Reds := by
          rw [hg'eq]; exact hU_ne_G'
        have hsub := rec_branch_sub4a_or_4b hO hA hPS hKst hKsub hKsq h4bSpec hg hn rec pts b0 rest
          g'Reds uReds hE1 hG'in hg'len hulen hIs' h2B hb0_len hB_mul hBall_len hUK_blk hUne'
          stU.1 stU.2 hactU hstU_spec.1 hstU_spec.2.1 hstU_spec.2.2.1 hstU_spec.2.2.2.2.1
          hstU_cov hstU_spec.2.2.2.2.2.2 fun g' u' pts' hdec hIn' hg'' hu'' => by
            refine hrec g' u' pts' ?_ hIn' hg'' hu''
            rcases hdec with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2.trans (by
                rw [hrel_q2]
                exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h2q2_q)⟩
            · exact Or.inr ⟨h1, h2.trans (by
                rw [hrel_q2]
                exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h2q2_q)⟩
        refine ⟨by dsimp [z'_U]; rw [hstLen]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hsub.1, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hE4b : max Ksq E_4b ≤ E_loc :=
          max_le ((le_max_left _ _).trans (le_max_right _ _))
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have hF4b : max (4 * Kst) (max (4 * Ksub) (max (4 * Ksq) F_4b)) ≤ F_loc :=
          max_le
            ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
            (max_le
              ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
              (max_le
                ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans (le_max_right _ _)))))
                ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
                  ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))
        have h8_le : 8 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (max Ksq E_4b * r) *
            X₀ ^ max (4 * Kst) (max (4 * Ksub) (max (4 * Ksq) F_4b))) ≤
            8 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) := by
          gcongr
        have h58 : 5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F) ≤
            8 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F) :=
          Nat.mul_le_mul_right _ (by decide)
        exact hsub.2.trans (Nat.add_le_add h8_le h58)
    obtain ⟨hz'W, hz'V, hz'CB, hz'G, hz'D, hz'Stab⟩ := hz'_spec.1
    have hB_cb : bitLen ((1 + M_amb : ℕ) : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 :=
      bitLen_constBound_of_add_one le_rfl
    have hcomb := combineTopInvP_spec hO hg hIn.2.2.1 (hg'eq ▸ hG'G) (hg'eq ▸ hUG') hU_gal
      hzTop_spec.1 hz'W hzTop_spec.2.1 hz'V hzTop_spec.2.2.1 hz'CB hB_cb
      (fun g hgG => hzTop_spec.2.2.2.2.2 g hgG)
      (fun g hg' => by rw [← hg'eq] at hg'; exact hz'Stab g hg')
    have hz'G' : z'_U.gates.length + 3 ≤ 400 * (genGroup uReds).relIndex G'_sub * 16 ^ r * (n + 2) := by
      rw [← hrel_q2]; exact hz'G
    have hz'D' : z'_U.deg ≤ 400 * (genGroup uReds).relIndex G'_sub * 16 ^ r * (n + 2) := by
      rw [← hrel_q2]; exact hz'D
    have hgd := rec_comb_gd_le hd_r h2_q2 h2q2_q hzTop_spec.2.2.2.1 hzTop_spec.2.2.2.2.1 hz'G' hz'D'
    have hout : NormalSubInvOut f ℓ M_amb gReds uReds pts (prog.run O) := by
      rw [hrun_f]
      exact ⟨hcomb.1, hcomb.2.1, hcomb.2.2.1, (hcomb.2.2.2.1).symm ▸ hgd.1, hcomb.2.2.2.2.1.trans hgd.2,
        hcomb.2.2.2.2.2⟩
    refine ⟨hout, ?_⟩
    have hc_comb : (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O ≤
        Kcomb * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
      have hzT_gd := rec_prim_gd_le (n := n) hd_r (relIndex_pos' G'_sub (genGroup gReds))
      have hzT_sd := slp_size_deg_le_of_out (a := a) (r := r) hG'_rel_G hzTop_spec.2.2.1
        ((Nat.add_le_add_right hzTop_spec.2.2.2.1 3).trans hzT_gd)
        (hzTop_spec.2.2.2.2.1.trans ((Nat.le_add_right _ 3).trans hzT_gd))
      have hq2_M : (genGroup uReds).relIndex (genGroup g'Reds) ≤ M_amb := by
        rw [hrel_q2]
        have hle_q : (genGroup uReds).relIndex G'_sub ≤ (genGroup uReds).relIndex (genGroup gReds) :=
          (Nat.le_mul_of_pos_left _ (by omega : 0 < 2)).trans h2q2_q
        exact hle_q.trans hU_G
      have hz'sd := slp_size_deg_le_of_out (a := a) (r := r) hq2_M hz'CB hz'G hz'D
      have hX23 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by decide)
      have hX13 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by decide)
      have harg : M_amb + gReds.length + uReds.length + zTop.size + z'_U.size +
          zTop.deg + z'_U.deg + inSize f a + 2 ≤ 16 ^ r * (20000 * X₀ ^ 3) := by
        have hM3 : M_amb ≤ X₀ ^ 3 := (by dsimp [X₀]; omega : M_amb ≤ X₀).trans hX13
        have hg3 : gReds.length ≤ X₀ ^ 3 := (hglen.trans hnsq).trans hX23
        have hu3 : uReds.length ≤ X₀ ^ 3 := (hulen.trans hnsq).trans hX23
        have hdgT : zTop.deg ≤ 16 ^ r * (400 * X₀ ^ 3) :=
          hzT_sd.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX23))
        have hdgS : z'_U.deg ≤ 16 ^ r * (400 * X₀ ^ 3) :=
          hz'sd.2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hX23))
        have hin3 : inSize f a + 2 ≤ X₀ ^ 3 := (by dsimp [X₀]; omega : inSize f a + 2 ≤ X₀).trans hX13
        simpa only [add_assoc] using
          rec_comb_arg_le h16_r hM3 hg3 hu3 hzT_sd.1 hz'sd.1 hdgT hdgS hin3
      have hEc : 4 * Kcomb ≤ E_loc :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hFc : 18 * Kcomb ≤ F_loc :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
      have hc0 := (hKcomb f a M_amb gReds uReds zTop z'_U hzTop_spec.1 hz'W hU_G hIn.2.2.2.1).trans
        ((Nat.mul_le_mul_left Kcomb (scale_16r_x3_pow_le hX2 harg)).trans_eq (mul_assoc _ _ _).symm)
      have h2pow : 2 ^ (4 * Kcomb * r) ≤ 2 ^ (E_loc * r) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r hEc)
      have hXpow : X₀ ^ (18 * Kcomb) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 hFc
      exact hc0.trans (Nat.mul_le_mul (Nat.mul_le_mul_left Kcomb h2pow) hXpow)
    rw [hcost_f]
    have hpre_loc : (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
        (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
        (isSubgroupGenP n g'Reds uReds).cost O +
        (actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O +
        (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O ≤
        (Kprim + Khom + Ksub + Kst + Kcomb) * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
      have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc_prim' hc_hom') hc_sub') hc_stU) hc_comb
      calc _ = (primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
              (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
              (isSubgroupGenP n g'Reds uReds).cost O +
              (actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O +
              (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O := by dsimp [z'_U]
        _ ≤ _ := h1
        _ = _ := by ring
    have h16_branch : 16 * (if !(stU.2.length == B.length) then (rec g'Reds uReds pts).cost O else subProg.cost O) ≤
        16 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
        8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) * 2 ^ (E * r) * X₀ ^ F) := by
      have h2 := Nat.mul_le_mul_left 2 hz'_spec.2
      have h8q : 16 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F) ≤
          8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) * 2 ^ (E * r) * X₀ ^ F) := by
        calc 16 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F)
            = 8 * (C_rec * (2 * (genGroup uReds).relIndex (genGroup g'Reds)) * 2 ^ (E * r) * X₀ ^ F) := by ring
          _ ≤ 8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) * 2 ^ (E * r) * X₀ ^ F) := by
              rw [hrel_q2]; gcongr
      calc 16 * _ = 2 * (8 * _) := by ring
        _ ≤ 2 * (8 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
              8 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F)) := h2
        _ = 16 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
              16 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) * 2 ^ (E * r) * X₀ ^ F) := by ring
        _ ≤ _ := Nat.add_le_add_left h8q _
    have hsplit : 16 * ((primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
          ((homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
          ((isSubgroupGenP n g'Reds uReds).cost O +
          ((actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O +
          ((if !(stU.2.length == B.length) then (rec g'Reds uReds pts).cost O else subProg.cost O) +
           (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O))))) =
        16 * ((primInvOnPtsP f a M_amb B gReds gBGens uBGens).cost O +
          (homPreimageP n B.length gReds (blockPermOf B) uBGens M_amb).cost O +
          (isSubgroupGenP n g'Reds uReds).cost O +
          (actionStabP (fun g i => blockPermOf B g i) uReds idx0 B.length).cost O +
          (combineTopInvP f a M_amb gReds uReds zTop z'_U).cost O) +
        16 * (if !(stU.2.length == B.length) then (rec g'Reds uReds pts).cost O else subProg.cost O) := by
      dsimp [z'_U]; ring
    rw [hsplit]
    have hCeq : C_loc = (Kprim + Khom + Ksub + Kst + Kcomb) + (Kst + Ksub + Ksq + C_4b) := rfl
    calc _ ≤ 16 * ((Kprim + Khom + Ksub + Kst + Kcomb) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
          (16 * ((Kst + Ksub + Ksq + C_4b) * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
            8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) * 2 ^ (E * r) * X₀ ^ F)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 16 hpre_loc) h16_branch
      _ = 16 * (C_loc * 2 ^ (E_loc * r) * X₀ ^ F_loc) +
            8 * (C_rec * (genGroup uReds).relIndex (genGroup gReds) * 2 ^ (E * r) * X₀ ^ F) := by
          rw [hCeq]; ring

end BranchLemmas

end GaloisGroups.E2E.Primitive

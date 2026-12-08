import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebraBase
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1CompRecogA

set_option autoImplicit false

/-!
# Orbital-Graph Primality for `PA-F1` (`PhaseB_PA_Cameron_F1/F1Primality.lean`)

Proves `isCoAtom_partStab_alt`, `f1_isPreprimitive_of_isF1PartitionAS`, and
`f1_isPrimeGraph_of_isF1PartitionAS`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv MulAction Finset BigOperators
open scoped Pointwise
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD

section F1Primality

private def c3 {d : ℕ} (x y z : Fin d) : Perm (Fin d) :=
  Equiv.swap x y * Equiv.swap y z

private lemma c3_eq_threeCycle {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    c3 x y z = Equiv.swap x z * Equiv.swap x y := by
  ext t
  by_cases ht1 : t = x
  · subst ht1; simp [c3, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · by_cases ht2 : t = y
    · subst ht2; simp [c3, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
    · by_cases ht3 : t = z
      · subst ht3; simp [c3, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
      · simp [c3, Equiv.swap_apply_def, ht1, ht2, ht3]

private lemma c3_mem_alt {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hyz : y ≠ z) :
    c3 x y z ∈ alternatingGroup (Fin d) :=
  Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨x, y, hxy, rfl⟩ ⟨y, z, hyz, rfl⟩

private lemma c3_apply_1 {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : c3 x y z x = y := by
  rw [c3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]

private lemma c3_apply_2 {d : ℕ} {x y z : Fin d}
    (hxz : x ≠ z) (hyz : y ≠ z) : c3 x y z y = z := by
  simp [c3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

private lemma c3_apply_3 {d : ℕ} (x y z : Fin d) : c3 x y z z = x := by
  simp [c3, Equiv.Perm.mul_apply]

private lemma c3_apply_of_ne {d : ℕ} {x y z t : Fin d}
    (hx : t ≠ x) (hy : t ≠ y) (hz : t ≠ z) : c3 x y z t = t := by
  simp [c3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy hz, Equiv.swap_apply_of_ne_of_ne hx hy]

private lemma c3_conj {d : ℕ} (g : Perm (Fin d)) (x y z : Fin d) :
    g * c3 x y z * g⁻¹ = c3 (g x) (g y) (g z) := by
  ext t
  obtain ⟨s, rfl⟩ := g.surjective t
  simp only [c3, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Equiv.swap_apply_def]
  simp only [apply_ite g, g.injective.eq_iff]
  split_ifs <;> simp_all

private lemma c3_inv_eq {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (c3 x y z)⁻¹ = c3 x z y := by
  have hmul : c3 x y z * c3 x z y = 1 := by
    apply Equiv.Perm.ext; intro t
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    rcases eq_or_ne t x with rfl | ht1
    · rw [c3_apply_1 hxz hxy hyz.symm, c3_apply_3]
    · rcases eq_or_ne t y with rfl | ht2
      · rw [c3_apply_3, c3_apply_1 hxy hxz hyz]
      · rcases eq_or_ne t z with rfl | ht3
        · rw [c3_apply_2 hxy hyz.symm, c3_apply_2 hxz hyz]
        · rw [c3_apply_of_ne ht1 ht3 ht2, c3_apply_of_ne ht1 ht2 ht3]
  calc (c3 x y z)⁻¹ = (c3 x y z)⁻¹ * 1 := (mul_one _).symm
    _ = (c3 x y z)⁻¹ * (c3 x y z * c3 x z y) := by rw [hmul]
    _ = c3 x z y := by rw [← mul_assoc, inv_mul_cancel, one_mul]

private lemma c3_cyc1 {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    c3 x y z = c3 y z x := by
  ext t
  rcases eq_or_ne t x with rfl | ht1
  · rw [c3_apply_1 hxy hxz hyz, c3_apply_3]
  · rcases eq_or_ne t y with rfl | ht2
    · rw [c3_apply_2 hxz hyz, c3_apply_1 hyz hxy.symm hxz.symm]
    · rcases eq_or_ne t z with rfl | ht3
      · rw [c3_apply_3, c3_apply_2 hxy.symm hxz.symm]
      · rw [c3_apply_of_ne ht1 ht2 ht3, c3_apply_of_ne ht2 ht3 ht1]

private lemma exists_two_ne_in_block {a b : ℕ} (ha : 3 ≤ a) (j : ℕ) (hj : j < b)
    (w : Fin (a * b)) :
    ∃ u₁ u₂ : Fin (a * b), u₁ ≠ u₂ ∧ u₁ ≠ w ∧ u₂ ≠ w ∧ u₁.1 / a = j ∧ u₂.1 / a = j := by
  have hk : ∀ r < a, j * a + r < a * b := fun r hr => by
    have hmul : j * a + a ≤ b * a := by
      have hja : (j + 1) * a ≤ b * a := Nat.mul_le_mul_right a hj
      simpa [Nat.succ_mul] using hja
    have : j * a + r < b * a := by omega
    rwa [Nat.mul_comm a b]
  have hdiv : ∀ r < a, (j * a + r) / a = j := fun r hr => by
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < a), Nat.div_eq_of_lt hr, zero_add]
  let k0 : Fin (a * b) := ⟨j * a, hk 0 (by omega)⟩
  let k1 : Fin (a * b) := ⟨j * a + 1, hk 1 (by omega)⟩
  let k2 : Fin (a * b) := ⟨j * a + 2, hk 2 (by omega)⟩
  have h01 : k0 ≠ k1 := fun h => by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have h02 : k0 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k0, k2] at this; omega
  have h12 : k1 ≠ k2 := fun h => by have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
  have hd0 : k0.1 / a = j := hdiv 0 (by omega)
  have hd1 : k1.1 / a = j := hdiv 1 (by omega)
  have hd2 : k2.1 / a = j := hdiv 2 (by omega)
  rcases eq_or_ne k0 w with rfl | h0w
  · exact ⟨k1, k2, h12, h01.symm, h02.symm, hd1, hd2⟩
  · rcases eq_or_ne k1 w with rfl | h1w
    · exact ⟨k0, k2, h02, h0w, h12.symm, hd0, hd2⟩
    · exact ⟨k0, k1, h01, h0w, h1w, hd0, hd1⟩

private lemma exists_in_block_ne {a b : ℕ} (ha : 3 ≤ a) (j : ℕ) (hj : j < b)
    (w₁ w₂ : Fin (a * b)) :
    ∃ u : Fin (a * b), u ≠ w₁ ∧ u ≠ w₂ ∧ u.1 / a = j := by
  obtain ⟨u₁, u₂, hne, h1w, h2w, hd1, hd2⟩ := exists_two_ne_in_block ha j hj w₁
  rcases eq_or_ne u₁ w₂ with rfl | h
  · exact ⟨u₂, h2w, hne.symm, hd2⟩
  · exact ⟨u₁, h1w, h, hd1⟩

private lemma mem_baseEquipartitionAB_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (u v : Fin (a * b)) :
    (∃ B ∈ (baseEquipartitionAB a b ha hb).1, u ∈ B ∧ v ∈ B) ↔ u.1 / a = v.1 / a := by
  constructor
  · rintro ⟨B, hB, hu, hv⟩
    simp only [baseEquipartitionAB, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨j, rfl⟩ := hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact hu.trans hv.symm
  · intro huv
    have hj : u.1 / a < b := Nat.div_lt_of_lt_mul u.2
    refine ⟨_, Finset.mem_image.2 ⟨⟨u.1 / a, hj⟩, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact huv.symm

private lemma partAct_base_eq_of_div {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (g : Perm (Fin (a * b)))
    (hg : ∀ u v : Fin (a * b), u.1 / a = v.1 / a → (g u).1 / a = (g v).1 / a) :
    partAct g (baseEquipartitionAB a b ha hb) = baseEquipartitionAB a b ha hb := by
  let P₀ := baseEquipartitionAB a b ha hb
  have hcard_blk : ∀ j : Fin b, (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j.1).card = a := by
    intro j
    have heq : (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j.1) =
        ((Finset.univ : Finset (Fin a)).map ⟨fun r => (finMulEquiv a b ha).symm (j, r),
          fun _ _ h => ((finMulEquiv a b ha).symm.injective h |> Prod.mk.inj).2⟩) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hz
        refine ⟨⟨z.1 % a, Nat.mod_lt _ (by omega)⟩, ?_⟩
        apply (finMulEquiv a b ha).injective
        change (finMulEquiv a b ha) ((finMulEquiv a b ha).symm (j, ⟨z.1 % a, Nat.mod_lt _ (by omega)⟩)) =
          (finMulEquiv a b ha) z
        rw [(finMulEquiv a b ha).apply_symm_apply]
        ext <;> simp [finMulEquiv, hz]
      · rintro ⟨r, rfl⟩
        have h' := (finMulEquiv a b ha).apply_symm_apply (j, r)
        exact congrArg (fun p : Fin b × Fin a => p.1.1) h'
    rw [heq, Finset.card_map, Finset.card_fin]
  have hblk_img : ∀ j : Fin b,
      ∃ k : Fin b, (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j.1).map g.toEmbedding =
        Finset.univ.filter fun z : Fin (a * b) => z.1 / a = k.1 := by
    intro j
    let u₀ : Fin (a * b) := (finMulEquiv a b ha).symm (j, ⟨0, by omega⟩)
    have hu₀ : u₀.1 / a = j.1 := by
      have h' := (finMulEquiv a b ha).apply_symm_apply (j, ⟨0, by omega⟩)
      exact congrArg (fun p : Fin b × Fin a => p.1.1) h'
    let k : Fin b := ⟨(g u₀).1 / a, Nat.div_lt_of_lt_mul (g u₀).2⟩
    refine ⟨k, Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_⟩
    · simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      obtain ⟨w, hw, rfl⟩ := hz
      exact hg w u₀ (hw.trans hu₀.symm)
    · rw [Finset.card_map, hcard_blk j, hcard_blk k]
  have hrel : ∀ u v : Fin (a * b), (∃ B ∈ (partAct g P₀).1, u ∈ B ∧ v ∈ B) ↔
      (∃ B ∈ P₀.1, u ∈ B ∧ v ∈ B) := by
    intro u v
    constructor
    · rintro ⟨B, hB, hu, hv⟩
      rw [partAct_swap_mem_iff] at hB
      obtain ⟨B₀, hB₀, rfl⟩ := hB
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hu hv
      obtain ⟨u', hu', hu''⟩ := hu
      obtain ⟨v', hv', hv''⟩ := hv
      rw [mem_baseEquipartitionAB_iff ha hb]
      have hdiv : u'.1 / a = v'.1 / a := (mem_baseEquipartitionAB_iff ha hb u' v').1 ⟨B₀, hB₀, hu', hv'⟩
      rw [← hu'', ← hv'']
      exact hg u' v' hdiv
    · intro huv
      obtain ⟨B₀, hB₀, hu, hv⟩ := huv
      simp only [P₀, baseEquipartitionAB, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
      obtain ⟨j, rfl⟩ := hB₀
      let j₁ : Fin b := ⟨(g⁻¹ u).1 / a, Nat.div_lt_of_lt_mul (g⁻¹ u).2⟩
      let j₂ : Fin b := ⟨(g⁻¹ v).1 / a, Nat.div_lt_of_lt_mul (g⁻¹ v).2⟩
      obtain ⟨k₁, hk₁⟩ := hblk_img j₁
      obtain ⟨k₂, hk₂⟩ := hblk_img j₂
      have hu_eq : u.1 / a = k₁.1 := by
        have hmem : u ∈ Finset.univ.filter fun z : Fin (a * b) => z.1 / a = k₁.1 := by
          rw [← hk₁, Finset.mem_map]
          exact ⟨g⁻¹ u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, by simp⟩
        exact (Finset.mem_filter.1 hmem).2
      have hv_eq : v.1 / a = k₂.1 := by
        have hmem : v ∈ Finset.univ.filter fun z : Fin (a * b) => z.1 / a = k₂.1 := by
          rw [← hk₂, Finset.mem_map]
          exact ⟨g⁻¹ v, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, by simp⟩
        exact (Finset.mem_filter.1 hmem).2
      have hj_eq : j₁ = j₂ := by
        by_contra hne
        have hdisj : Disjoint
            (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j₁.1)
            (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j₂.1) :=
          Finset.disjoint_left.2 fun z h1 h2 => hne <| Fin.ext <|
            (Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2
        have hmap_disj : Disjoint
            ((Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j₁.1).map g.toEmbedding)
            ((Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j₂.1).map g.toEmbedding) :=
          (Finset.disjoint_map g.toEmbedding).2 hdisj
        rw [hk₁, hk₂] at hmap_disj
        have hk12 : k₁ = k₂ := Fin.ext (hu_eq.symm.trans
          ((Finset.mem_filter.1 hu).2.trans ((Finset.mem_filter.1 hv).2.symm.trans hv_eq)))
        subst hk12
        have hne_empty : (Finset.univ.filter fun z : Fin (a * b) => z.1 / a = k₁.1).Nonempty :=
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu_eq⟩⟩
        exact absurd (_root_.disjoint_self.1 hmap_disj) hne_empty.ne_empty
      refine ⟨(Finset.univ.filter fun z : Fin (a * b) => z.1 / a = j₁.1).map g.toEmbedding,
        (partAct_swap_mem_iff P₀ g _).2 ⟨_, Finset.mem_image.2 ⟨j₁, Finset.mem_univ _, rfl⟩, rfl⟩,
        Finset.mem_map.2 ⟨g⁻¹ u, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, by simp⟩,
        Finset.mem_map.2 ⟨g⁻¹ v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj_eq ▸ rfl⟩, by simp⟩⟩
  exact equivar_same_of_rel ha hrel

private lemma swapBlockEven_mem {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (K : Subgroup (Perm (Fin (a * b))))
    (hstab : ∀ g ∈ alternatingGroup (Fin (a * b)),
      partAct g (baseEquipartitionAB a b (by omega) (by omega)) =
        baseEquipartitionAB a b (by omega) (by omega) → g ∈ K)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < b) (hi₂ : i₂ < b) :
    ∃ g ∈ K, ∀ u : Fin (a * b),
      (u.1 / a = i₁ → (g u).1 / a = i₂) ∧
      (u.1 / a = i₂ → (g u).1 / a = i₁) ∧
      (u.1 / a ≠ i₁ → u.1 / a ≠ i₂ → (g u).1 / a = u.1 / a) := by
  classical
  let eBA := finMulEquiv a b (by omega : 1 ≤ a)
  let τ : Perm (Fin b) := Equiv.swap ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
  let π₀ : Perm (Fin (a * b)) :=
    eBA.trans (τ.prodCongr (Equiv.refl (Fin a))) |>.trans eBA.symm
  have hπ₀_blk : ∀ u : Fin (a * b),
      (π₀ u).1 / a = (τ ⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩).1 := by
    intro u
    have h1 : eBA (π₀ u) = (τ (eBA u).1, (eBA u).2) := by
      dsimp [π₀]
      rw [Equiv.apply_symm_apply]
      rfl
    have hdiv : ∀ z : Fin (a * b), (eBA z).1.1 = z.1 / a := fun z => rfl
    rw [← hdiv (π₀ u), h1]
    exact congrArg Fin.val (congrArg τ (Fin.ext (hdiv u)))
  have hlt10 : i₁ * a < a * b := by
    calc i₁ * a < i₁ * a + a := by omega
      _ = (i₁ + 1) * a := (Nat.succ_mul i₁ a).symm
      _ ≤ b * a := Nat.mul_le_mul_right a hi₁
      _ = a * b := Nat.mul_comm b a
  have hlt11 : i₁ * a + 1 < a * b := by
    calc i₁ * a + 1 < i₁ * a + a := by omega
      _ = (i₁ + 1) * a := (Nat.succ_mul i₁ a).symm
      _ ≤ b * a := Nat.mul_le_mul_right a hi₁
      _ = a * b := Nat.mul_comm b a
  let fixSwap : Perm (Fin (a * b)) := Equiv.swap ⟨i₁ * a, hlt10⟩ ⟨i₁ * a + 1, hlt11⟩
  have hfixSwap_blk : ∀ u : Fin (a * b), (fixSwap u).1 / a = u.1 / a := by
    intro u
    have hd0 : (i₁ * a) / a = i₁ := Nat.mul_div_left i₁ (by omega)
    have hd1 : (i₁ * a + 1) / a = i₁ := by
      rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega : 1 < a), zero_add]
    simp only [fixSwap, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [Fin.ext_iff.1 h1, hd0, hd1]
    · rw [Fin.ext_iff.1 h2, hd0, hd1]
    · rfl
  let g : Perm (Fin (a * b)) := if π₀ ∈ alternatingGroup (Fin (a * b)) then π₀ else fixSwap * π₀
  have hg_alt : g ∈ alternatingGroup (Fin (a * b)) := by
    by_cases h : π₀ ∈ alternatingGroup (Fin (a * b))
    · simp [g, h]
    · simp only [g, h, ↓reduceIte, Equiv.Perm.mem_alternatingGroup, map_mul]
      have hne_pts : (⟨i₁ * a, hlt10⟩ : Fin (a * b)) ≠ ⟨i₁ * a + 1, hlt11⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
      have hsign1 : Equiv.Perm.sign fixSwap = -1 := Equiv.Perm.sign_swap hne_pts
      have hsign2 : Equiv.Perm.sign π₀ = -1 := by
        rw [Equiv.Perm.mem_alternatingGroup] at h
        rcases Int.units_eq_one_or (Equiv.Perm.sign π₀) with hs | hs
        · exact absurd hs h
        · exact hs
      rw [hsign1, hsign2]; decide
  have hg_div : ∀ u : Fin (a * b),
      (g u).1 / a = (τ ⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩).1 := by
    intro u
    by_cases h : π₀ ∈ alternatingGroup (Fin (a * b))
    · simp [g, h, hπ₀_blk]
    · simp [g, h, Equiv.Perm.mul_apply, hfixSwap_blk, hπ₀_blk]
  have hg_mem : g ∈ K := hstab g hg_alt (partAct_base_eq_of_div (by omega) (by omega) g fun u v huv => by
    rw [hg_div, hg_div]; congr 2; exact Fin.ext huv)
  refine ⟨g, hg_mem, fun u => ?_⟩
  have hgu := hg_div u
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
  · rw [hgu]; have : (⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩ : Fin b) = ⟨i₁, hi₁⟩ := Fin.ext h1
    rw [this]; simp [τ]
  · rw [hgu]; have : (⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩ : Fin b) = ⟨i₂, hi₂⟩ := Fin.ext h2
    rw [this]; simp [τ]
  · rw [hgu]
    have hn1 : (⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩ : Fin b) ≠ ⟨i₁, hi₁⟩ := fun h => h1 (congrArg Fin.val h)
    have hn2 : (⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩ : Fin b) ≠ ⟨i₂, hi₂⟩ := fun h => h2 (congrArg Fin.val h)
    simp [τ, Equiv.swap_apply_of_ne_of_ne hn1 hn2]

private lemma cross_c3_move_pair {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (K : Subgroup (Perm (Fin (a * b))))
    (hstab : ∀ g ∈ alternatingGroup (Fin (a * b)),
      partAct g (baseEquipartitionAB a b (by omega) (by omega)) =
        baseEquipartitionAB a b (by omega) (by omega) → g ∈ K)
    {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j)
    {p₀ q₀ r₀ : Fin (a * b)} (hp0 : p₀.1 / a = i) (hq0 : q₀.1 / a = i) (hr0 : r₀.1 / a = j)
    (hpq0 : p₀ ≠ q₀) (hc : c3 p₀ r₀ q₀ ∈ K)
    {p q r : Fin (a * b)} (hp : p.1 / a = i) (hq : q.1 / a = i) (hr : r.1 / a = j)
    (hpq : p ≠ q) :
    c3 p r q ∈ K := by
  obtain ⟨s₀, t₀, hst0, hs0r, ht0r, hs0d, ht0d⟩ := exists_two_ne_in_block ha j hj r₀
  have hpres_swap_i : ∀ x y : Fin (a * b), x.1 / a = i → y.1 / a = i →
      ∀ u : Fin (a * b), (Equiv.swap x y u).1 / a = u.1 / a := by
    intro x y hx hy u
    simp only [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [Fin.ext_iff.1 h1, hx, hy]
    · rw [Fin.ext_iff.1 h2, hx, hy]
    · rfl
  have hpres_swap_j : ∀ u : Fin (a * b), (Equiv.swap s₀ t₀ u).1 / a = u.1 / a := by
    intro u
    simp only [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [Fin.ext_iff.1 h1, hs0d, ht0d]
    · rw [Fin.ext_iff.1 h2, hs0d, ht0d]
    · rfl
  have hfix_r0 : Equiv.swap s₀ t₀ r₀ = r₀ := Equiv.swap_apply_of_ne_of_ne hs0r.symm ht0r.symm
  have hdiv_ne' : ∀ {x y : Fin (a * b)}, x.1 / a = i → y.1 / a = j → x ≠ y :=
    fun hx hy h => hij (hx.symm.trans ((congrArg (fun z : Fin (a * b) => z.1 / a) h).trans hy))
  have hstep1 : c3 p r₀ q ∈ K := by
    have hconj : ∃ g ∈ K, g p₀ = p ∧ g q₀ = q ∧ g r₀ = r₀ := by
      have hne_pr : p₀ ≠ r₀ := hdiv_ne' hp0 hr0
      have hne_qr : q₀ ≠ r₀ := hdiv_ne' hq0 hr0
      have hne_pr' : p ≠ r₀ := hdiv_ne' hp hr0
      have hne_qr' : q ≠ r₀ := hdiv_ne' hq hr0
      have hdiv_ne : ∀ {x y : Fin (a * b)}, x.1 / a = i → y.1 / a = j → x ≠ y :=
        fun hx hy h => hij (hx.symm.trans ((congrArg (fun z : Fin (a * b) => z.1 / a) h).trans hy))
      have hp0_s : p₀ ≠ s₀ := hdiv_ne hp0 hs0d
      have hp0_t : p₀ ≠ t₀ := hdiv_ne hp0 ht0d
      have hq0_s : q₀ ≠ s₀ := hdiv_ne hq0 hs0d
      have hq0_t : q₀ ≠ t₀ := hdiv_ne hq0 ht0d
      by_cases hp1 : p = p₀
      · by_cases hq1 : q = q₀
        · exact ⟨1, K.one_mem, hp1.symm, hq1.symm, rfl⟩
        · let g := Equiv.swap q₀ q * Equiv.swap s₀ t₀
          refine ⟨g, hstab g (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, Ne.symm hq1, rfl⟩ ⟨_, _, hst0, rfl⟩)
            (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, Equiv.Perm.mul_apply, hpres_swap_i _ _ hq0 hq, hpres_swap_j, huv]), ?_, ?_, ?_⟩
          · rw [hp1]; simp [g, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hp0_s hp0_t, Equiv.swap_apply_of_ne_of_ne hpq0 (hp1 ▸ hpq)]
          · simp [g, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hq0_s hq0_t, Equiv.swap_apply_left]
          · simp [g, Equiv.Perm.mul_apply, hfix_r0, Equiv.swap_apply_of_ne_of_ne hne_qr.symm hne_qr'.symm]
      · by_cases hq1 : q = q₀
        · let g := Equiv.swap p₀ p * Equiv.swap s₀ t₀
          refine ⟨g, hstab g (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, Ne.symm hp1, rfl⟩ ⟨_, _, hst0, rfl⟩)
            (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, Equiv.Perm.mul_apply, hpres_swap_i _ _ hp0 hp, hpres_swap_j, huv]), ?_, ?_, ?_⟩
          · simp [g, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hp0_s hp0_t, Equiv.swap_apply_left]
          · rw [hq1]; simp [g, Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne hq0_s hq0_t, Equiv.swap_apply_of_ne_of_ne hpq0.symm (hq1 ▸ hpq.symm)]
          · simp [g, Equiv.Perm.mul_apply, hfix_r0, Equiv.swap_apply_of_ne_of_ne hne_pr.symm hne_pr'.symm]
        · by_cases hp2 : p = q₀
          · by_cases hq2 : q = p₀
            · let g := Equiv.swap p₀ q₀ * Equiv.swap s₀ t₀
              refine ⟨g, hstab g (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, hpq0, rfl⟩ ⟨_, _, hst0, rfl⟩)
                (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, Equiv.Perm.mul_apply, hpres_swap_i _ _ hp0 hq0, hpres_swap_j, huv]), ?_, ?_, ?_⟩
              · rw [hp2]; simp [g, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne hp0_s hp0_t, Equiv.swap_apply_left]
              · rw [hq2]; simp [g, Equiv.Perm.mul_apply]
                rw [Equiv.swap_apply_of_ne_of_ne hq0_s hq0_t, Equiv.swap_apply_right]
              · simp [g, Equiv.Perm.mul_apply, hfix_r0, Equiv.swap_apply_of_ne_of_ne hne_pr.symm hne_qr.symm]
            · let g := c3 p₀ q₀ q
              refine ⟨g, hstab g (c3_mem_alt hpq0 (Ne.symm hq1))
                (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, c3, Equiv.Perm.mul_apply, hpres_swap_i _ _ hp0 hq0, hpres_swap_i _ _ hq0 hq, huv]), ?_, ?_, ?_⟩
              · rw [hp2]; exact c3_apply_1 hpq0 (Ne.symm hq2) (Ne.symm hq1)
              · exact c3_apply_2 (Ne.symm hq2) (Ne.symm hq1)
              · exact c3_apply_of_ne hne_pr.symm hne_qr.symm hne_qr'.symm
          · by_cases hq2 : q = p₀
            · let g := c3 q₀ p₀ p
              refine ⟨g, hstab g (c3_mem_alt hpq0.symm (Ne.symm hp1))
                (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, c3, Equiv.Perm.mul_apply, hpres_swap_i _ _ hq0 hp0, hpres_swap_i _ _ hp0 hp, huv]), ?_, ?_, ?_⟩
              · exact c3_apply_2 (Ne.symm hp2) (Ne.symm hp1)
              · rw [hq2]; exact c3_apply_1 hpq0.symm (Ne.symm hp2) (Ne.symm hp1)
              · exact c3_apply_of_ne hne_qr.symm hne_pr.symm hne_pr'.symm
            · let g := Equiv.swap q₀ q * Equiv.swap p₀ p
              refine ⟨g, hstab g (Equiv.Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, Ne.symm hq1, rfl⟩ ⟨_, _, Ne.symm hp1, rfl⟩)
                (partAct_base_eq_of_div _ _ g fun u v huv => by simp [g, Equiv.Perm.mul_apply, hpres_swap_i _ _ hp0 hp, hpres_swap_i _ _ hq0 hq, huv]), ?_, ?_, ?_⟩
              · simp [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hp2 hpq]
              · simp [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpq0.symm (Ne.symm hp2)]
              · simp [g, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_pr.symm hne_pr'.symm, Equiv.swap_apply_of_ne_of_ne hne_qr.symm hne_qr'.symm]
    obtain ⟨g, hgK, hgp, hgq, hgr⟩ := hconj
    have hres := K.mul_mem (K.mul_mem hgK hc) (K.inv_mem hgK)
    rwa [c3_conj, hgp, hgq, hgr] at hres
  by_cases hrr : r = r₀
  · subst hrr; exact hstep1
  · obtain ⟨r₂, hr20, hr2r, hr2d⟩ := exists_in_block_ne ha j hj r₀ r
    let h := c3 r₀ r r₂
    have hpres_swap_j2 : ∀ x y : Fin (a * b), x.1 / a = j → y.1 / a = j →
        ∀ u : Fin (a * b), (Equiv.swap x y u).1 / a = u.1 / a := by
      intro x y hx hy u
      simp only [Equiv.swap_apply_def]; split_ifs with h1 h2
      · rw [Fin.ext_iff.1 h1, hx, hy]
      · rw [Fin.ext_iff.1 h2, hx, hy]
      · rfl
    have hhK : h ∈ K := hstab h (c3_mem_alt (Ne.symm hrr) (Ne.symm hr2r))
      (partAct_base_eq_of_div _ _ h fun u v huv => by simp [h, c3, Equiv.Perm.mul_apply, hpres_swap_j2 _ _ hr0 hr, hpres_swap_j2 _ _ hr hr2d, huv])
    have hhp : h p = p := c3_apply_of_ne (hdiv_ne' hp hr0) (hdiv_ne' hp hr) (hdiv_ne' hp hr2d)
    have hhq : h q = q := c3_apply_of_ne (hdiv_ne' hq hr0) (hdiv_ne' hq hr) (hdiv_ne' hq hr2d)
    have hhr : h r₀ = r := c3_apply_1 (Ne.symm hrr) hr20.symm (Ne.symm hr2r)
    have hres := K.mul_mem (K.mul_mem hhK hstep1) (K.inv_mem hhK)
    rwa [c3_conj, hhp, hhq, hhr] at hres

/-- Point-stabilizer of `baseEquipartitionAB a b (a * b)` in `A_{a*b}` is maximal for `3 ≤ a, 2 ≤ b`. -/
theorem isCoAtom_partStab_alt {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (K : Subgroup (Perm (Fin (a * b)))) (hKA : K ≤ alternatingGroup (Fin (a * b)))
    (hstab : ∀ σ ∈ alternatingGroup (Fin (a * b)),
      partAct σ (baseEquipartitionAB a b (by omega) (by omega)) =
        baseEquipartitionAB a b (by omega) (by omega) → σ ∈ K)
    (hne_stab : ∃ σ₀ ∈ K,
      partAct σ₀ (baseEquipartitionAB a b (by omega) (by omega)) ≠
        baseEquipartitionAB a b (by omega) (by omega)) :
    K = alternatingGroup (Fin (a * b)) := by
  apply le_antisymm hKA
  obtain ⟨σ₀, hσ₀K, hσ₀_ne⟩ := hne_stab
  have hpres_swap : ∀ {i : ℕ} {x y : Fin (a * b)}, x.1 / a = i → y.1 / a = i →
      ∀ u : Fin (a * b), (Equiv.swap x y u).1 / a = u.1 / a := fun hx hy u => by
    simp only [Equiv.swap_apply_def]; split_ifs with h1 h2
    · rw [Fin.ext_iff.1 h1, hx, hy]
    · rw [Fin.ext_iff.1 h2, hx, hy]
    · rfl
  have hsame_blk_c3 : ∀ x y z : Fin (a * b), x.1 / a = y.1 / a → y.1 / a = z.1 / a →
      x ≠ y → y ≠ z → c3 x y z ∈ K := fun x y z hxy hyz h1 h2 =>
    hstab (c3 x y z) (c3_mem_alt h1 h2) (partAct_base_eq_of_div _ _ (c3 x y z) fun u v huv => by
      simp [c3, Equiv.Perm.mul_apply, hpres_swap rfl hxy.symm, hpres_swap rfl hyz.symm, huv])
  have hsplit : ∃ u v : Fin (a * b), u.1 / a = v.1 / a ∧ (σ₀ u).1 / a ≠ (σ₀ v).1 / a := by
    by_contra h
    push Not at h
    exact hσ₀_ne (partAct_base_eq_of_div _ _ σ₀ h)
  obtain ⟨u, v, huv_div, hσuv⟩ := hsplit
  have huv_ne : u ≠ v := fun heq => hσuv (heq ▸ rfl)
  have hu_lt : u.1 / a < b := Nat.div_lt_of_lt_mul u.2
  obtain ⟨w, hwu, hwv, hw_div⟩ := exists_in_block_ne ha (u.1 / a) hu_lt u v
  have hc_uvw : c3 u v w ∈ K := hsame_blk_c3 u v w huv_div (huv_div.symm.trans hw_div.symm) huv_ne hwv.symm
  let x' := σ₀ u; let y' := σ₀ v; let z' := σ₀ w
  have hc_xyz : c3 x' y' z' ∈ K := by
    have h := K.mul_mem (K.mul_mem hσ₀K hc_uvw) (K.inv_mem hσ₀K)
    rwa [c3_conj] at h
  have hxy' : x' ≠ y' := fun heq => huv_ne (σ₀.injective heq)
  have hxz' : x' ≠ z' := fun heq => hwu.symm (σ₀.injective heq)
  have hyz' : y' ≠ z' := fun heq => hwv.symm (σ₀.injective heq)
  have hcross_one : ∃ (i₀ j₀ : ℕ) (hi₀ : i₀ < b) (hj₀ : j₀ < b) (_ : i₀ ≠ j₀)
      (p₀ q₀ r₀ : Fin (a * b)), p₀.1 / a = i₀ ∧ q₀.1 / a = i₀ ∧ r₀.1 / a = j₀ ∧ p₀ ≠ q₀ ∧
      c3 p₀ r₀ q₀ ∈ K := by
    let i₁ := x'.1 / a; let j₁ := y'.1 / a
    have hi₁ : i₁ < b := Nat.div_lt_of_lt_mul x'.2
    have hj₁ : j₁ < b := Nat.div_lt_of_lt_mul y'.2
    have hij₁ : i₁ ≠ j₁ := hσuv
    by_cases hz : z'.1 / a = i₁
    · refine ⟨i₁, j₁, hi₁, hj₁, hij₁, z', x', y', hz, rfl, rfl, hxz'.symm, ?_⟩
      have hinv := K.inv_mem hc_xyz
      rw [c3_inv_eq hxy' hxz' hyz', c3_cyc1 hxz' hxy' hyz'.symm] at hinv
      exact hinv
    · obtain ⟨x₁, x₂, hx12, hx1x, hx2x, hx1d, hx2d⟩ := exists_two_ne_in_block ha i₁ hi₁ x'
      have hx1y : x₁ ≠ y' := fun heq => hij₁ (hx1d.symm.trans (heq ▸ rfl))
      have hx2y : x₂ ≠ y' := fun heq => hij₁ (hx2d.symm.trans (heq ▸ rfl))
      have hx1z : x₁ ≠ z' := fun heq => hz (heq ▸ hx1d)
      have hx2z : x₂ ≠ z' := fun heq => hz (heq ▸ hx2d)
      let h := c3 x' x₁ x₂
      have hhK : h ∈ K := hsame_blk_c3 x' x₁ x₂ hx1d.symm (hx1d.trans hx2d.symm) hx1x.symm hx12
      have h1 : h * c3 x' y' z' * h⁻¹ = c3 x₁ y' z' := by
        rw [c3_conj]
        have hhx : h x' = x₁ := c3_apply_1 hx1x.symm hx2x.symm hx12
        have hhy : h y' = y' := c3_apply_of_ne hxy'.symm hx1y.symm hx2y.symm
        have hhz : h z' = z' := c3_apply_of_ne hxz'.symm hx1z.symm hx2z.symm
        rw [hhx, hhy, hhz]
      have h2 : c3 x' y' z' * (h * c3 x' y' z' * h⁻¹)⁻¹ = c3 x' y' x₁ := by
        rw [h1, c3_inv_eq hx1y hx1z hyz']
        apply Equiv.Perm.ext; intro t
        rcases eq_or_ne t x' with rfl | ht1
        · rw [Equiv.Perm.mul_apply, c3_apply_of_ne hx1x.symm hxz' hxy', c3_apply_1 hxy' hxz' hyz', c3_apply_1 hxy' hx1x.symm hx1y.symm]
        · rcases eq_or_ne t y' with rfl | ht2
          · rw [Equiv.Perm.mul_apply, c3_apply_3, c3_apply_of_ne hx1x hx1y hx1z, c3_apply_2 hx1x.symm hx1y.symm]
          · rcases eq_or_ne t x₁ with rfl | ht3
            · rw [Equiv.Perm.mul_apply, c3_apply_1 hx1z hx1y hyz'.symm, c3_apply_3, c3_apply_3]
            · rcases eq_or_ne t z' with rfl | ht4
              · rw [Equiv.Perm.mul_apply, c3_apply_2 hx1y hyz'.symm, c3_apply_2 hxz' hyz', c3_apply_of_ne hxz'.symm hyz'.symm hx1z.symm]
              · rw [Equiv.Perm.mul_apply, c3_apply_of_ne ht3 ht4 ht2, c3_apply_of_ne ht1 ht2 ht4, c3_apply_of_ne ht1 ht2 ht3]
      exact ⟨i₁, j₁, hi₁, hj₁, hij₁, x', x₁, y', rfl, hx1d, rfl, hx1x.symm,
        h2 ▸ K.mul_mem hc_xyz (K.inv_mem (K.mul_mem (K.mul_mem hhK hc_xyz) (K.inv_mem hhK)))⟩
  obtain ⟨i₀, j₀, hi₀, hj₀, hij₀, p₀, q₀, r₀, hp0, hq0, hr0, hpq0, hc0⟩ := hcross_one
  have hcross_all : ∀ {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j)
      {p q r : Fin (a * b)}, p.1 / a = i → q.1 / a = i → r.1 / a = j → p ≠ q → c3 p r q ∈ K := by
    intro i j hi hj hij p q r hp hq hr hpq
    obtain ⟨g₁, hg₁K, hg₁_spec⟩ := swapBlockEven_mem ha hb K hstab hi₀ hi
    let j₁ := (g₁ r₀).1 / a
    have hj₁ : j₁ < b := Nat.div_lt_of_lt_mul (g₁ r₀).2
    have hp₁ : (g₁ p₀).1 / a = i := (hg₁_spec p₀).1 hp0
    have hq₁ : (g₁ q₀).1 / a = i := (hg₁_spec q₀).1 hq0
    have hij₁ : i ≠ j₁ := by
      intro heq
      by_cases hri : r₀.1 / a = i
      · have h1 : (g₁ r₀).1 / a = i₀ := (hg₁_spec r₀).2.1 hri
        exact hij₀ (hr0.symm.trans (hri.trans (heq.trans h1))).symm
      · have h1 : (g₁ r₀).1 / a = r₀.1 / a := (hg₁_spec r₀).2.2 (fun h => hij₀ (hr0.symm.trans h).symm) hri
        exact hri (h1.symm.trans heq.symm)
    obtain ⟨g₂, hg₂K, hg₂_spec⟩ := swapBlockEven_mem ha hb K hstab hj₁ hj
    let g := g₂ * g₁
    have hgK : g ∈ K := K.mul_mem hg₂K hg₁K
    have hgp : (g p₀).1 / a = i := by
      dsimp [g, Equiv.Perm.mul_apply]
      exact ((hg₂_spec (g₁ p₀)).2.2 (fun h => hij₁ (hp₁.symm.trans h)) (fun h => hij (hp₁.symm.trans h))).trans hp₁
    have hgq : (g q₀).1 / a = i := by
      dsimp [g, Equiv.Perm.mul_apply]
      exact ((hg₂_spec (g₁ q₀)).2.2 (fun h => hij₁ (hq₁.symm.trans h)) (fun h => hij (hq₁.symm.trans h))).trans hq₁
    have hgr : (g r₀).1 / a = j := (hg₂_spec (g₁ r₀)).1 rfl
    have hc1 : c3 (g p₀) (g r₀) (g q₀) ∈ K := by
      have h := K.mul_mem (K.mul_mem hgK hc0) (K.inv_mem hgK)
      rwa [c3_conj] at h
    exact cross_c3_move_pair ha hb K hstab hi hj hij hgp hgq hgr (fun h => hpq0 (g.injective h)) hc1 hp hq hr hpq
  intro σ hσ
  have hσ_mem : ∀ τ : alternatingGroup (Fin (a * b)), τ.1 ∈ K := by
    intro τ
    have htop : τ ∈ Subgroup.closure {x : alternatingGroup (Fin (a * b)) | x.1.IsThreeCycle} := by
      rw [alternatingGroup.closure_isThreeCycles_eq_top]; exact Subgroup.mem_top _
    induction htop using Subgroup.closure_induction with
    | mem x hx =>
      have hy : x.1.IsThreeCycle := hx
      have hσ_cyc : ∃ x₁ y₁ z₁ : Fin (a * b), x₁ ≠ y₁ ∧ x₁ ≠ z₁ ∧ y₁ ≠ z₁ ∧ x.1 = Equiv.swap x₁ z₁ * Equiv.swap x₁ y₁ := by
        have hne : x.1.support.Nonempty := Finset.card_pos.1 (by rw [hy.card_support]; omega)
        obtain ⟨x₀, hx₀⟩ := hne
        have hnodup := hy.nodup_iff_mem_support.2 hx₀
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnodup
        have hsupp := hy.support_eq_iff_mem_support.2 hx₀
        have hord : x.1 ^ 3 = 1 := by rw [← hy.orderOf, pow_orderOf_eq_one]
        have hg3 : ∀ t, x.1 (x.1 (x.1 t)) = t := fun t => by
          have := congrArg (fun f : Perm (Fin (a * b)) => f t) hord
          simpa [pow_succ, Equiv.Perm.mul_apply] using this
        refine ⟨x₀, x.1 x₀, x.1 (x.1 x₀), hnodup.1.1, hnodup.1.2, hnodup.2.1, ?_⟩
        ext t
        by_cases h1 : t = x₀
        · subst h1; simp [Equiv.swap_apply_def, hnodup.1.1, hnodup.1.2, hnodup.2.1, Ne.symm hnodup.1.1, Ne.symm hnodup.1.2, Ne.symm hnodup.2.1]
        · by_cases h2 : t = x.1 x₀
          · subst h2; simp [Equiv.swap_apply_def, hnodup.1.1, hnodup.1.2, hnodup.2.1, Ne.symm hnodup.1.1, Ne.symm hnodup.1.2, Ne.symm hnodup.2.1]
          · by_cases h3 : t = x.1 (x.1 x₀)
            · subst h3; rw [hg3]; simp [Equiv.swap_apply_def, hnodup.1.1, hnodup.1.2, hnodup.2.1, Ne.symm hnodup.1.1, Ne.symm hnodup.1.2, Ne.symm hnodup.2.1]
            · have hfix : x.1 t = t := Equiv.Perm.notMem_support.1 (by rw [hsupp]; simp [h1, h2, h3])
              rw [hfix]; simp [Equiv.swap_apply_def, h1, h2, h3]
      obtain ⟨x₁, y₁, z₁, hxy, hxz, hyz, hy_eq⟩ := hσ_cyc
      rw [hy_eq, ← c3_eq_threeCycle hxy hxz hyz]
      have hx_lt : x₁.1 / a < b := Nat.div_lt_of_lt_mul x₁.2
      have hy_lt : y₁.1 / a < b := Nat.div_lt_of_lt_mul y₁.2
      have hz_lt : z₁.1 / a < b := Nat.div_lt_of_lt_mul z₁.2
      by_cases hxyd : x₁.1 / a = y₁.1 / a
      · by_cases hyzd : y₁.1 / a = z₁.1 / a
        · exact hsame_blk_c3 x₁ y₁ z₁ hxyd hyzd hxy hyz
        · have hc_inv : c3 x₁ z₁ y₁ ∈ K := hcross_all hx_lt hz_lt (hxyd ▸ hyzd) rfl hxyd.symm rfl hxy
          rw [← c3_inv_eq hxz hxy hyz.symm]; exact K.inv_mem hc_inv
      · by_cases hxzd : x₁.1 / a = z₁.1 / a
        · exact hcross_all hx_lt hy_lt hxyd rfl hxzd.symm rfl hxz
        · by_cases hyzd : y₁.1 / a = z₁.1 / a
          · rw [c3_cyc1 hxy hxz hyz]
            have hc_inv : c3 y₁ x₁ z₁ ∈ K := hcross_all hy_lt hx_lt (Ne.symm hxyd) rfl hyzd.symm rfl hyz
            rw [← c3_inv_eq hxy.symm hyz hxz]; exact K.inv_mem hc_inv
          · obtain ⟨x', hx'x, -, hx'd⟩ := exists_in_block_ne ha (x₁.1 / a) hx_lt x₁ y₁
            have hx'y : x' ≠ y₁ := fun h => hxyd (hx'd.symm.trans ((congrArg (fun z : Fin _ => z.1 / a) h).trans rfl))
            have hx'z : x' ≠ z₁ := fun h => hxzd (hx'd.symm.trans ((congrArg (fun z : Fin _ => z.1 / a) h).trans rfl))
            have h1_inv : c3 x' z₁ x₁ ∈ K := hcross_all hx_lt hz_lt hxzd hx'd rfl rfl hx'x
            have h1 : c3 x' x₁ z₁ ∈ K := (c3_inv_eq hx'z hx'x hxz.symm) ▸ K.inv_mem h1_inv
            have h2 : c3 x' y₁ x₁ ∈ K := hcross_all hx_lt hy_lt hxyd hx'd rfl rfl hx'x
            have hconj : c3 x' x₁ z₁ * c3 x' y₁ x₁ * (c3 x' x₁ z₁)⁻¹ = c3 x₁ y₁ z₁ := by
              rw [c3_conj, c3_apply_1 hx'x hx'z hxz, c3_apply_of_ne hx'y.symm hxy.symm hyz, c3_apply_2 hx'z hxz]
            exact hconj ▸ K.mul_mem (K.mul_mem h1 h2) (K.inv_mem h1)
    | one => exact K.one_mem
    | mul _ _ _ _ ih1 ih2 => exact K.mul_mem ih1 ih2
    | inv _ _ ih => exact K.inv_mem ih
  exact hσ_mem ⟨σ, hσ⟩

/-- `IsF1PartitionAS` implies `H` acts preprimitively on `Fin m`. -/
theorem f1_isPreprimitive_of_isF1PartitionAS {m : ℕ} {H : Subgroup (Perm (Fin m))}
    (hF1 : IsF1PartitionAS H) :
    IsPreprimitive H (Fin m) := by
  obtain ⟨a, b, e, ha, hb, hd8, hAlt, hTop⟩ := hF1
  let d := a * b
  let P₀ := baseEquipartitionAB a b (by omega : 1 ≤ a) (by omega : 1 ≤ b)
  let A_eq := (alternatingGroup (Fin d)).map (partActHom a b d)
  have hprim_eq : IsPreprimitive A_eq (Equipartition a b d) := by
    have htr : IsPretransitive A_eq (Equipartition a b d) := ⟨fun P₁ P₂ => by
      obtain ⟨σ₁, hσ₁⟩ := partAct_transitive (by omega : 1 ≤ a) (by omega : 1 ≤ b) P₁
      obtain ⟨σ₂, hσ₂⟩ := partAct_transitive (by omega : 1 ≤ a) (by omega : 1 ≤ b) P₂
      let σ : Perm (Fin d) := σ₂ * σ₁⁻¹
      have hσ : partAct σ P₁ = P₂ := by
        rw [← hσ₁, ← hσ₂]
        change partActHom a b d (σ₂ * σ₁⁻¹) (partActHom a b d σ₁ P₀) = partActHom a b d σ₂ P₀
        rw [← Perm.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
      by_cases hs : σ ∈ alternatingGroup (Fin d)
      · exact ⟨⟨partActHom a b d σ, Subgroup.mem_map.2 ⟨σ, hs, rfl⟩⟩, hσ⟩
      · have hex : ∃ u v : Fin d, u ≠ v ∧ ∃ B ∈ P₁.1, u ∈ B ∧ v ∈ B := by
          obtain ⟨B, hB⟩ : P₁.1.Nonempty := Finset.card_pos.1 (by rw [P₁.2.1]; omega)
          have hBc : (B : Finset (Fin d)).card = a := P₁.2.2.1 B hB
          have h2lt : 1 < (B : Finset (Fin d)).card := by omega
          obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2lt
          exact ⟨u, v, huv, B, hB, hu, hv⟩
        obtain ⟨u, v, huv, B, hB, hu, hv⟩ := hex
        let τ := Equiv.swap u v
        have hmap_fix : ∀ B₀ ∈ P₁.1, B₀.map τ.toEmbedding = B₀ := fun B₀ hB₀ => by
          by_cases hBB : B₀ = B
          · subst hBB
            ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rcases eq_or_ne w u with rfl | hwu
              · simpa [τ] using hv
              · rcases eq_or_ne w v with rfl | hwv
                · simpa [τ] using hu
                · simpa [τ, Equiv.swap_apply_of_ne_of_ne hwu hwv] using hw
            · intro hz
              refine ⟨τ z, ?_, by simp [τ]⟩
              rcases eq_or_ne z u with rfl | hzu
              · simpa [τ] using hv
              · rcases eq_or_ne z v with rfl | hzv
                · simpa [τ] using hu
                · simpa [τ, Equiv.swap_apply_of_ne_of_ne hzu hzv] using hz
          · have hdisj := P₁.2.2.2.1 B₀ hB₀ B hB hBB
            have hu0 : u ∉ B₀ := fun h => (Finset.disjoint_left.1 hdisj) h hu
            have hv0 : v ∉ B₀ := fun h => (Finset.disjoint_left.1 hdisj) h hv
            ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            constructor
            · rintro ⟨w, hw, rfl⟩
              have hwu : w ≠ u := fun h => hu0 (h ▸ hw)
              have hwv : w ≠ v := fun h => hv0 (h ▸ hw)
              rwa [Equiv.swap_apply_of_ne_of_ne hwu hwv]
            · intro hz
              have hzu : z ≠ u := fun h => hu0 (h ▸ hz)
              have hzv : z ≠ v := fun h => hv0 (h ▸ hz)
              exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzu hzv⟩
        have hfixP1 : partAct τ P₁ = P₁ := Subtype.ext <| by
          ext B'; rw [partAct_swap_mem_iff]
          exact ⟨fun ⟨B₀, hB₀, hBeq⟩ => hBeq ▸ (hmap_fix B₀ hB₀).symm ▸ hB₀,
            fun hB' => ⟨B', hB', (hmap_fix B' hB').symm⟩⟩
        have hmem : σ * τ ∈ alternatingGroup (Fin d) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap huv]
          rw [Equiv.Perm.mem_alternatingGroup] at hs
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
          · exact absurd h1 hs
          · rw [h1]; decide
        refine ⟨⟨partActHom a b d (σ * τ), Subgroup.mem_map.2 ⟨_, hmem, rfl⟩⟩, ?_⟩
        change partAct (σ * τ) P₁ = P₂
        rw [show partAct (σ * τ) P₁ = partActHom a b d (σ * τ) P₁ from rfl, map_mul, Perm.mul_apply]
        change partAct σ (partAct τ P₁) = P₂
        rw [hfixP1]; exact hσ⟩
    refine { toIsPretransitive := htr, isTrivialBlock_of_isBlock := ?_ }
    intro B hB
    by_cases hBe : B = ∅
    · subst hBe; exact Or.inl Set.subsingleton_empty
    · have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.2 hBe
      obtain ⟨P₁, hP₁⟩ := hBne
      obtain ⟨α, hα⟩ := htr.exists_smul_eq P₁ P₀
      let B' := α • B
      have hB' : IsBlock A_eq B' := MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun g => by
        rcases (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hB) (α⁻¹ * g * α) with h | h
        · left
          rw [smul_smul]
          calc (g * α) • B = (α * (α⁻¹ * g * α)) • B := by congr 1; group
            _ = α • ((α⁻¹ * g * α) • B) := (smul_smul _ _ _).symm
            _ = α • B := by rw [h]
        · right; rw [Set.disjoint_iff]
          rintro z ⟨hz1, hz2⟩
          obtain ⟨u, huB', rfl⟩ := Set.mem_smul_set.1 hz1
          obtain ⟨u₀, hu₀, rfl⟩ := Set.mem_smul_set.1 huB'
          obtain ⟨v₀, hv₀, hv_eq⟩ := Set.mem_smul_set.1 hz2
          have hact : (α⁻¹ * g * α) • u₀ = v₀ := by
            have hinj : α • ((α⁻¹ * g * α) • u₀) = α • v₀ := by
              calc α • ((α⁻¹ * g * α) • u₀) = (α * (α⁻¹ * g * α)) • u₀ := smul_smul _ _ _
                _ = (g * α) • u₀ := by congr 1; group
                _ = g • (α • u₀) := (smul_smul _ _ _).symm
                _ = α • v₀ := hv_eq.symm
            exact (MulAction.injective α) hinj
          exact Set.disjoint_left.1 h (Set.mem_smul_set.2 ⟨u₀, hu₀, hact⟩) hv₀
      have hP₀B' : P₀ ∈ B' := ⟨P₁, hP₁, hα⟩
      let K : Subgroup (Perm (Fin d)) :=
        { carrier := {σ ∈ alternatingGroup (Fin d) | partAct σ P₀ ∈ B'}
          mul_mem' := fun {σ₁ σ₂} h1 h2 => ⟨(alternatingGroup (Fin d)).mul_mem h1.1 h2.1, by
            have hg₁ : partActHom a b d σ₁ ∈ A_eq := Subgroup.mem_map.2 ⟨σ₁, h1.1, rfl⟩
            have hinv := (MulAction.isBlock_iff_smul_eq_of_mem.1 hB') hP₀B'
              (show (⟨partActHom a b d σ₁, hg₁⟩ : A_eq) • P₀ ∈ B' from h1.2)
            change partAct (σ₁ * σ₂) P₀ ∈ B'
            rw [show partAct (σ₁ * σ₂) P₀ = (⟨partActHom a b d σ₁, hg₁⟩ : A_eq) • partAct σ₂ P₀ from by
              change partActHom a b d (σ₁ * σ₂) P₀ = partActHom a b d σ₁ (partActHom a b d σ₂ P₀)
              rw [map_mul, Perm.mul_apply]]
            exact hinv ▸ Set.smul_mem_smul_set (a := (⟨partActHom a b d σ₁, hg₁⟩ : A_eq)) h2.2⟩
          one_mem' := ⟨Subgroup.one_mem _, by
            change partActHom a b d 1 P₀ ∈ B'
            rwa [map_one, Perm.one_apply]⟩
          inv_mem' := fun {σ} hσ => ⟨(alternatingGroup (Fin d)).inv_mem hσ.1, by
            have hg : partActHom a b d σ ∈ A_eq := Subgroup.mem_map.2 ⟨σ, hσ.1, rfl⟩
            have hinv := (MulAction.isBlock_iff_smul_eq_of_mem.1 hB') hP₀B'
              (show (⟨partActHom a b d σ, hg⟩ : A_eq) • P₀ ∈ B' from hσ.2)
            have : P₀ ∈ (⟨partActHom a b d σ, hg⟩ : A_eq) • B' := hinv.symm ▸ hP₀B'
            obtain ⟨Q, hQB', hQeq⟩ := this
            have heq : Q = partAct σ⁻¹ P₀ := by
              rw [← hQeq]
              symm
              change partActHom a b d σ⁻¹ (partActHom a b d σ Q) = Q
              rw [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply]
            exact heq ▸ hQB'⟩ }
      have hKA : K ≤ alternatingGroup (Fin d) := fun _ h => h.1
      have hstab : ∀ σ ∈ alternatingGroup (Fin d), partAct σ P₀ = P₀ → σ ∈ K :=
        fun σ hσ heq => ⟨hσ, heq.symm ▸ hP₀B'⟩
      by_cases hsub : ∃ σ₀ ∈ K, partAct σ₀ P₀ ≠ P₀
      · have hKeq := isCoAtom_partStab_alt ha hb K hKA hstab hsub
        have huniv : B' = Set.univ := by
          ext P; refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
          obtain ⟨⟨g, hg⟩, hgp⟩ := htr.exists_smul_eq P₀ P
          obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 hg
          have hσK : σ ∈ K := hKeq.symm ▸ hσ
          exact hgp ▸ hσK.2
        have hunivB : B = Set.univ := by
          have : α.1⁻¹ • B' = α.1⁻¹ • (Set.univ : Set (Equipartition a b d)) := by rw [huniv]
          simpa [B'] using this
        exact Or.inr hunivB
      · push Not at hsub
        have hsubB' : B'.Subsingleton := by
          intro Q₁ hQ1 Q₂ hQ2
          obtain ⟨⟨g₁, hg₁⟩, hg1eq⟩ := htr.exists_smul_eq P₀ Q₁
          obtain ⟨⟨g₂, hg₂⟩, hg2eq⟩ := htr.exists_smul_eq P₀ Q₂
          obtain ⟨σ₁, hσ1, rfl⟩ := Subgroup.mem_map.1 hg₁
          obtain ⟨σ₂, hσ2, rfl⟩ := Subgroup.mem_map.1 hg₂
          have h1 : σ₁ ∈ K := ⟨hσ1, (show partAct σ₁ P₀ = Q₁ from hg1eq).symm ▸ hQ1⟩
          have h2 : σ₂ ∈ K := ⟨hσ2, (show partAct σ₂ P₀ = Q₂ from hg2eq).symm ▸ hQ2⟩
          rw [← hg1eq, ← hg2eq]
          exact (hsub σ₁ h1).trans (hsub σ₂ h2).symm
        exact Or.inl fun x hx y hy => α.1.injective (hsubB' (Set.smul_mem_smul_set (a := α) hx) (Set.smul_mem_smul_set (a := α) hy))
  have hprim' : IsPreprimitive (H.map (permCongrHom e).toMonoidHom) (Equipartition a b (a * b)) :=
    { toIsPretransitive := ⟨fun x y => let ⟨g, hg⟩ := hprim_eq.exists_smul_eq x y; ⟨⟨g.1, hAlt g.2⟩, hg⟩⟩
      isTrivialBlock_of_isBlock := fun hB => hprim_eq.isTrivialBlock_of_isBlock
        (MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun g =>
          (MulAction.isBlock_iff_smul_eq_or_disjoint.1 hB) ⟨g.1, hAlt g.2⟩) }
  have hHeq : (H.map (permCongrHom e).toMonoidHom).map (permCongrHom e.symm).toMonoidHom = H := by
    ext g; simp only [Subgroup.mem_map]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [show (permCongrHom e.symm).toMonoidHom ((permCongrHom e).toMonoidHom x) = x from
        Equiv.ext fun y => by simp [permCongrHom, Equiv.permCongr_apply]]
    · intro hg
      exact ⟨(permCongrHom e).toMonoidHom g, ⟨g, hg, rfl⟩,
        Equiv.ext fun y => by simp [permCongrHom, Equiv.permCongr_apply]⟩
  exact hHeq ▸ isPreprimitive_map_permCongr e.symm hprim'

/-- Every group satisfying `IsF1PartitionAS` has prime orbital graphs. -/
theorem f1_isPrimeGraph_of_isF1PartitionAS (hPrimLit : PrimitiveLiterature) {m : ℕ}
    {H : Subgroup (Perm (Fin m))} (hF1 : IsF1PartitionAS H)
    {x₀ y₀ : Fin m} (hne : x₀ ≠ y₀) :
    IsPrimeGraph (symOrbGraph H x₀ y₀ hne) := by
  classical
  have hprimH := f1_isPreprimitive_of_isF1PartitionAS hF1
  obtain ⟨a, b, e, ha, hb, hd8, hAlt, hTop⟩ := hF1
  let d := a * b
  let P₀ := baseEquipartitionAB a b (by omega : 1 ≤ a) (by omega : 1 ≤ b)
  let Γ := symOrbGraph H x₀ y₀ hne
  have hconn : Γ.Connected := by
    have hadj : Γ.Adj x₀ y₀ := Or.inl ⟨1, H.one_mem, rfl, rfl⟩
    let C : Set (Fin m) := {v | Γ.Reachable x₀ v}
    have hCblk : IsBlock H C := MulAction.isBlock_iff_smul_eq_or_disjoint.2 fun g_sub => by
      by_cases hne_d : ((g_sub • C) ∩ C).Nonempty
      · obtain ⟨w, hwg, hwC⟩ := hne_d
        obtain ⟨u, huC, rfl⟩ := hwg
        have hg := g_sub.2
        let gi : Perm (Fin m) := (g_sub⁻¹ : ↥H).1
        have hreach_g : ∀ z : Fin m, Γ.Reachable (g_sub.1 x₀) (g_sub.1 z) ↔ Γ.Reachable x₀ z := fun z =>
          ⟨fun ⟨wk⟩ => ⟨(wk.map ⟨gi, fun h => (symOrbGraph_aut hne (H.inv_mem hg) _ _).2 h⟩).copy
              (g_sub.1.symm_apply_apply x₀) (g_sub.1.symm_apply_apply z)⟩,
           fun ⟨wk⟩ => ⟨wk.map ⟨g_sub.1, fun h => (symOrbGraph_aut hne hg _ _).2 h⟩⟩⟩
        have hgx0 : Γ.Reachable x₀ (g_sub.1 x₀) := hwC.trans ((hreach_g u).2 huC).symm
        left; ext z; constructor
        · rintro ⟨v, hvC, hv_eq⟩; rw [← hv_eq]; exact hgx0.trans ((hreach_g v).2 hvC)
        · intro hz; exact ⟨gi z, (hreach_g (gi z)).1 (by simpa [gi, Equiv.Perm.inv_def] using hgx0.symm.trans hz),
            g_sub.1.apply_symm_apply z⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne_d; exact Or.inr (Set.disjoint_iff_inter_eq_empty.2 hne_d)
    have hCnontriv : ¬ C.Subsingleton := fun h => hne (h (SimpleGraph.Reachable.refl x₀) hadj.reachable)
    have hCuniv := (hprimH.isTrivialBlock_of_isBlock hCblk).resolve_left hCnontriv
    have : Nonempty (Fin m) := ⟨x₀⟩
    exact ⟨fun u v => by
      have hu : u ∈ C := hCuniv ▸ Set.mem_univ u
      have hv : v ∈ C := hCuniv ▸ Set.mem_univ v
      exact hu.symm.trans hv⟩
  have hnt : Nontrivial (Fin m) := ⟨⟨x₀, y₀, hne⟩⟩
  by_contra hnot
  obtain ⟨s, Δ, _, _, hs2, hΔ2, e₀, hHle_base⟩ :=
    productGroup_of_not_isPrimeGraph hprimH hconn hnt hnot fun h hh u v => symOrbGraph_aut hne hh u v
  let H' := H.map (permCongrHom e).toMonoidHom
  have hprimH' : IsPreprimitive H' (Equipartition a b d) := isPreprimitive_map_permCongr e hprimH
  let eW : Equipartition a b d ≃ (Fin s → Δ) := e.symm.trans e₀
  let H'' := H'.map (permCongrHom eW).toMonoidHom
  have hH''_eq : H'' = H.map (permCongrHom e₀).toMonoidHom := by
    simp [H'', H', Subgroup.map_map]; congr 1; ext g z; simp [eW, permCongrHom]
  have hH''_top : H'' ≤ productGroup (⊤ : Subgroup (Perm Δ)) s := hH''_eq ▸ hHle_base
  have hcardE : 2 ≤ Fintype.card (Equipartition a b d) := by
    have := card_le_equipartition ha hb (rfl : d = a * b)
    dsimp [d] at this ⊢; nlinarith
  have hntH' : Nontrivial H' := by
    obtain ⟨P₁, P₂, hP12⟩ := Fintype.one_lt_card_iff_nontrivial.1 (by omega : 1 < Fintype.card (Equipartition a b d))
    obtain ⟨g, hg⟩ := hprimH'.toIsPretransitive.exists_smul_eq P₁ P₂
    exact ⟨⟨1, g, fun h => hP12 (by simpa [← h] using hg)⟩⟩
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := H')
  have hN₀_trans : IsPretransitive (N₀.map H'.subtype) (Equipartition a b d) :=
    isPretransitive_of_minimalNormal hprimH' hN₀_min
  let φ : H' ≃* H'' := (permCongrHom eW).subgroupMap H'
  let N₀'' : Subgroup H'' := N₀.map φ.toMonoidHom
  have hN₀_min'' : IsMinimalNormal N₀'' := by
    refine ⟨hN₀_min.1.map φ.toMonoidHom φ.surjective, fun hbot => hN₀_min.2.1 ?_, fun M hM hMN => ?_⟩
    · exact eq_bot_iff.2 fun x hx => by
        have hx' : φ x ∈ N₀'' := Subgroup.mem_map.2 ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hx'
        exact Subgroup.mem_bot.2 (φ.injective (by simpa using hx'))
    · let M' := M.comap φ.toMonoidHom
      have hM'_norm : M'.Normal := hM.comap φ.toMonoidHom
      have hM'_le : M' ≤ N₀ := fun x hx => by
        obtain ⟨y, hyN, hyx⟩ := Subgroup.mem_map.1 (hMN hx)
        exact (φ.injective hyx) ▸ hyN
      rcases hN₀_min.2.2 M' hM'_norm hM'_le with hbot | htop
      · left; exact eq_bot_iff.2 fun y hy => by
          obtain ⟨x, rfl⟩ := φ.surjective y
          have hx : x ∈ M' := hy
          rw [hbot, Subgroup.mem_bot] at hx
          simp [hx]
      · right; exact le_antisymm hMN fun y hy => by
          obtain ⟨x, hxN, rfl⟩ := Subgroup.mem_map.1 hy
          have hxM' : x ∈ M' := htop.symm ▸ hxN
          exact hxM'
  have hN₀_trans'' : IsPretransitive (N₀''.map H''.subtype) (Fin s → Δ) := by
    have hmap : N₀''.map H''.subtype = (N₀.map H'.subtype).map (permCongrHom eW).toMonoidHom := by
      ext g; simp only [Subgroup.mem_map]
      constructor
      · rintro ⟨⟨y, hy⟩, hyN, rfl⟩
        obtain ⟨⟨x, hx⟩, hxN, hyx⟩ := Subgroup.mem_map.1 hyN
        refine ⟨x, ⟨⟨x, hx⟩, hxN, rfl⟩, ?_⟩
        exact congrArg Subtype.val hyx
      · rintro ⟨x, ⟨⟨x', hx'⟩, hxN, rfl⟩, rfl⟩
        exact ⟨φ ⟨x', hx'⟩, Subgroup.mem_map.2 ⟨⟨x', hx'⟩, hxN, rfl⟩, rfl⟩
    rw [hmap]
    exact ⟨fun u v => by
      obtain ⟨⟨g, hg⟩, hguv⟩ := hN₀_trans.exists_smul_eq (eW.symm u) (eW.symm v)
      exact ⟨⟨permCongrHom eW g, Subgroup.mem_map.2 ⟨g, hg, rfl⟩⟩,
        by change eW (g (eW.symm u)) = v; exact (congrArg eW hguv).trans (eW.apply_symm_apply v)⟩⟩
  have hN₀''_base := hPrimLit.bpsSocleInBase Δ ⊤ s H'' hΔ2 hs2 hH''_top N₀'' hN₀_min'' hN₀_trans''
  let A_eq : Subgroup (Perm (Equipartition a b d)) := (alternatingGroup (Fin d)).map (partActHom a b d)
  have hph_inj := partActHom_injective ha hb (rfl : d = a * b)
  let ePH : Perm (Fin d) ≃* (partActHom a b d).range :=
    MulEquiv.ofBijective (partActHom a b d).rangeRestrict
      ⟨fun _ _ h => hph_inj (congrArg Subtype.val h), (partActHom a b d).rangeRestrict_surjective⟩
  have hA_norm : (A_eq.subgroupOf H').Normal := ⟨fun ⟨g, hg⟩ hgA ⟨h, hh⟩ => by
    rw [Subgroup.mem_subgroupOf] at hgA ⊢
    obtain ⟨a₀, ha₀, ha₀eq⟩ := hgA
    obtain ⟨σh, hσh⟩ := hTop hh
    refine ⟨σh * a₀ * σh⁻¹, (inferInstance : (alternatingGroup (Fin d)).Normal).conj_mem a₀ ha₀ σh, ?_⟩
    change partActHom a b d (σh * a₀ * σh⁻¹) = h * g * h⁻¹
    rw [map_mul, map_mul, map_inv, ha₀eq, hσh]⟩
  have hN0_le_A : N₀.map H'.subtype ≤ A_eq := by
    let inter : Subgroup H' := N₀ ⊓ (A_eq.subgroupOf H')
    have hinter_norm : inter.Normal := by
      haveI := hN₀_min.1; haveI := hA_norm; infer_instance
    rcases hN₀_min.2.2 inter hinter_norm inf_le_left with hbot | heq
    · exfalso
      let sgnH : H' →* ℤˣ :=
        Equiv.Perm.sign.comp (ePH.symm.toMonoidHom.comp (Subgroup.inclusion hTop))
      have hsgn_ker : (sgnH.comp N₀.subtype).ker = ⊥ := by
        rw [eq_bot_iff]
        intro ⟨x, hxN⟩ h1
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype] at h1
        have hxA : x ∈ A_eq.subgroupOf H' := by
          rw [Subgroup.mem_subgroupOf]
          refine ⟨ePH.symm ⟨x.1, hTop x.2⟩, Equiv.Perm.mem_alternatingGroup.2 h1, ?_⟩
          exact congrArg Subtype.val (ePH.apply_symm_apply ⟨x.1, hTop x.2⟩)
        have hx_inter : x ∈ inter := ⟨hxN, hxA⟩
        rw [hbot, Subgroup.mem_bot] at hx_inter
        exact Subgroup.mem_bot.2 (Subtype.ext hx_inter)
      have hinj_sgn : Function.Injective (sgnH.comp N₀.subtype) :=
        (MonoidHom.ker_eq_bot_iff _).1 hsgn_ker
      have hcard_N0 : Nat.card N₀ ≤ 2 := by
        have := Nat.card_le_card_of_injective _ hinj_sgn
        simpa using this
      have hcard_E_le : Nat.card (Equipartition a b d) ≤ Nat.card N₀ := by
        refine Nat.card_le_card_of_surjective (fun g : N₀ => (g.1 : Perm (Equipartition a b d)) P₀) fun y => ?_
        obtain ⟨⟨g, hg⟩, hgy⟩ := hN₀_trans.exists_smul_eq P₀ y
        obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.1 hg
        exact ⟨⟨z, hz⟩, hgy⟩
      have hcardE_ge : 8 ≤ Nat.card (Equipartition a b d) := by
        rw [Nat.card_eq_fintype_card]; dsimp [d] at hcardE ⊢
        have := card_le_equipartition ha hb (rfl : a * b = a * b)
        nlinarith
      omega
    · intro g hg
      obtain ⟨x, hxN, rfl⟩ := Subgroup.mem_map.1 hg
      have hx_inter : x ∈ inter := heq ▸ hxN
      exact hx_inter.2
  have hA_eq : A_eq = N₀.map H'.subtype := by
    let φA : alternatingGroup (Fin d) ≃* A_eq :=
      { toFun := fun g => ⟨partActHom a b d g.1, Subgroup.mem_map.2 ⟨g.1, g.2, rfl⟩⟩
        invFun := fun y => ⟨ePH.symm ⟨y.1, Subgroup.map_le_range _ _ y.2⟩, by
          obtain ⟨a₀, ha₀, ha₀eq⟩ := Subgroup.mem_map.1 y.2
          have hsub : (⟨y.1, Subgroup.map_le_range _ _ y.2⟩ : (partActHom a b d).range) = ePH a₀ :=
            Subtype.ext ha₀eq.symm
          rw [hsub, ePH.symm_apply_apply]; exact ha₀⟩
        left_inv := fun g => Subtype.ext <| by
          have hsub : (⟨partActHom a b d g.1, Subgroup.map_le_range _ _ (Subgroup.mem_map.2 ⟨g.1, g.2, rfl⟩)⟩ :
              (partActHom a b d).range) = ePH g.1 := rfl
          dsimp only; rw [hsub, ePH.symm_apply_apply]
        right_inv := fun y => Subtype.ext <| by
          change (ePH (ePH.symm ⟨y.1, Subgroup.map_le_range _ _ y.2⟩)).1 = y.1
          rw [ePH.apply_symm_apply]
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul _ _ _) }
    have hcard_d : 5 ≤ Nat.card (Fin d) := by rw [Nat.card_fin]; dsimp [d]; omega
    haveI : IsSimpleGroup (alternatingGroup (Fin d)) := alternatingGroup.isSimpleGroup hcard_d
    haveI : IsSimpleGroup A_eq := φA.symm.isSimpleGroup
    let N_sub : Subgroup A_eq := (N₀.map H'.subtype).subgroupOf A_eq
    haveI hN_norm : N_sub.Normal := ⟨fun ⟨n, hn⟩ hmem ⟨g, hg⟩ => by
      rw [Subgroup.mem_subgroupOf] at hmem ⊢
      obtain ⟨xn, hxnN, rfl⟩ := Subgroup.mem_map.1 hmem
      have hgH' : g ∈ H' := hAlt hg
      have hconj := hN₀_min.1.conj_mem xn hxnN ⟨g, hgH'⟩
      exact Subgroup.mem_map.2 ⟨_, hconj, rfl⟩⟩
    have hN_ne : N_sub ≠ ⊥ := by
      intro hbot
      apply hN₀_min.2.1
      rw [eq_bot_iff]
      intro x hxN
      have hxA : x.1 ∈ A_eq := hN0_le_A (Subgroup.mem_map.2 ⟨x, hxN, rfl⟩)
      have hmem : (⟨x.1, hxA⟩ : A_eq) ∈ N_sub := Subgroup.mem_map.2 ⟨x, hxN, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.2 (Subtype.ext (congrArg (fun z : A_eq => z.1) hmem))
    have htop := (IsSimpleGroup.eq_bot_or_eq_top_of_normal N_sub).resolve_left hN_ne
    refine le_antisymm (fun g hg => ?_) hN0_le_A
    have hmem : (⟨g, hg⟩ : A_eq) ∈ N_sub := htop.symm ▸ Subgroup.mem_top _
    exact hmem
  have hA_base : A_eq.map (permCongrHom eW).toMonoidHom ≤ baseGroup (⊤ : Subgroup (Perm Δ)) s := by
    rw [hA_eq]
    intro g hg
    obtain ⟨_, ⟨x, hxN, rfl⟩, rfl⟩ := hg
    exact hN₀''_base ⟨φ x, Subgroup.mem_map.2 ⟨x, hxN, rfl⟩, rfl⟩
  let i₀ : Fin s := ⟨0, by omega⟩
  let i₁ : Fin s := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h => by have := congrArg Fin.val h; simp [i₀, i₁] at this
  let z₀ : Fin s → Δ := eW P₀
  let K : Subgroup (Perm (Fin d)) :=
    { carrier := {σ ∈ alternatingGroup (Fin d) | eW (partAct σ P₀) i₀ = z₀ i₀}
      mul_mem' := fun {σ₁ σ₂} h1 h2 => ⟨(alternatingGroup (Fin d)).mul_mem h1.1 h2.1, by
        have hg₁ : permCongrHom eW (partActHom a b d σ₁) ∈ baseGroup (⊤ : Subgroup (Perm Δ)) s :=
          hA_base ⟨partActHom a b d σ₁, Subgroup.mem_map.2 ⟨σ₁, h1.1, rfl⟩, rfl⟩
        obtain ⟨α, -, hα⟩ := mem_baseGroup.1 hg₁
        have hact : eW (partAct (σ₁ * σ₂) P₀) =
            (permCongrHom eW (partActHom a b d σ₁)) (eW (partAct σ₂ P₀)) := by
          change eW ((partActHom a b d (σ₁ * σ₂)) P₀) = _
          rw [map_mul]
          simp [permCongrHom, partActHom]
        rw [hact, ← hα, baseHom_apply, h2.2]
        have hact1 : eW (partAct σ₁ P₀) = (permCongrHom eW (partActHom a b d σ₁)) z₀ := by
          simp [z₀, permCongrHom, partActHom]
        have heq1 : (permCongrHom eW (partActHom a b d σ₁)) z₀ i₀ = α i₀ (z₀ i₀) := by
          rw [← hα, baseHom_apply]
        rw [← heq1, ← hact1, h1.2]⟩
      one_mem' := ⟨Subgroup.one_mem _, by
        change eW ((partActHom a b d 1) P₀) i₀ = z₀ i₀
        simp [z₀]⟩
      inv_mem' := fun {σ} hσ => ⟨(alternatingGroup (Fin d)).inv_mem hσ.1, by
        have hg : permCongrHom eW (partActHom a b d σ) ∈ baseGroup (⊤ : Subgroup (Perm Δ)) s :=
          hA_base ⟨partActHom a b d σ, Subgroup.mem_map.2 ⟨σ, hσ.1, rfl⟩, rfl⟩
        obtain ⟨α, -, hα⟩ := mem_baseGroup.1 hg
        have hact : eW (partAct σ P₀) = (permCongrHom eW (partActHom a b d σ)) z₀ := by
          simp [z₀, permCongrHom, partActHom]
        have heq : α i₀ (z₀ i₀) = z₀ i₀ := by
          have := congrFun hact i₀
          rw [← hα, baseHom_apply] at this
          exact this.symm.trans hσ.2
        have hinv : permCongrHom eW (partActHom a b d σ⁻¹) = baseHom Δ s (fun j => (α j)⁻¹) := by
          rw [map_inv, map_inv, ← hα, ← map_inv (baseHom Δ s)]
          rfl
        have hact_inv : eW (partAct σ⁻¹ P₀) = (permCongrHom eW (partActHom a b d σ⁻¹)) z₀ := by
          simp [z₀, permCongrHom, partActHom]
        rw [hact_inv, hinv, baseHom_apply]
        exact Equiv.Perm.inv_eq_iff_eq.2 heq.symm⟩ }
  have htr_A : IsPretransitive A_eq (Equipartition a b d) := by
    rw [← hA_eq] at hN₀_trans
    exact hN₀_trans
  have hKA : K ≤ alternatingGroup (Fin d) := fun _ h => h.1
  have hstab : ∀ σ ∈ alternatingGroup (Fin d), partAct σ P₀ = P₀ → σ ∈ K :=
    fun σ hσ heq => ⟨hσ, by simp [z₀, heq]⟩
  have hex_split : ∃ σ₀ ∈ K, partAct σ₀ P₀ ≠ P₀ := by
    have ⟨δ₀, δ₁, hδ⟩ := Fintype.one_lt_card_iff_nontrivial.1 (by omega : 1 < Fintype.card Δ)
    let δ : Δ := if z₀ i₁ = δ₀ then δ₁ else δ₀
    have hδne : δ ≠ z₀ i₁ := by
      dsimp [δ]; split_ifs with h
      · exact h ▸ hδ.symm
      · exact fun he => h he.symm
    let z₂ : Fin s → Δ := Function.update z₀ i₁ δ
    have hz2_0 : z₂ i₀ = z₀ i₀ := Function.update_of_ne hi01 δ z₀
    have hz2_ne : z₂ ≠ z₀ := fun h => hδne (by simpa [z₂] using congrFun h i₁)
    obtain ⟨⟨g, hg⟩, hgp⟩ := htr_A.exists_smul_eq P₀ (eW.symm z₂)
    obtain ⟨σ₀, hσ0, rfl⟩ := Subgroup.mem_map.1 hg
    refine ⟨σ₀, ⟨hσ0, by
      change eW ((partActHom a b d σ₀) P₀) i₀ = z₀ i₀
      have h := congrFun (congrArg eW hgp) i₀
      simpa [hz2_0] using h⟩, ?_⟩
    intro heq
    apply hz2_ne
    have h1 : z₂ = eW ((partActHom a b d σ₀) P₀) := by rw [← eW.apply_symm_apply z₂, ← hgp]; rfl
    change z₂ = eW (partAct σ₀ P₀) at h1
    rw [heq] at h1; exact h1
  have hKtop := isCoAtom_partStab_alt ha hb K hKA hstab hex_split
  have hnot_top : K ≠ alternatingGroup (Fin d) := by
    have ⟨δ₀, δ₁, hδ⟩ := Fintype.one_lt_card_iff_nontrivial.1 (by omega : 1 < Fintype.card Δ)
    let δ : Δ := if z₀ i₀ = δ₀ then δ₁ else δ₀
    have hδne : δ ≠ z₀ i₀ := by
      dsimp [δ]; split_ifs with h
      · exact h ▸ hδ.symm
      · exact fun he => h he.symm
    let z₁ : Fin s → Δ := fun _ => δ
    obtain ⟨⟨g, hg⟩, hgp⟩ := htr_A.exists_smul_eq P₀ (eW.symm z₁)
    obtain ⟨σ₁, hσ1, rfl⟩ := Subgroup.mem_map.1 hg
    intro heq
    have hσ1K : σ₁ ∈ K := heq.symm ▸ hσ1
    have heq0 := hσ1K.2
    have h1 : eW (partAct σ₁ P₀) i₀ = δ := by
      change eW ((partActHom a b d σ₁) P₀) i₀ = δ
      have h := congrFun (congrArg eW hgp) i₀; simpa [z₁] using h
    exact hδne (h1.symm.trans heq0)
  exact hnot_top hKtop

end F1Primality

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

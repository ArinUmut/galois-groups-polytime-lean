import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductSetup
import GaloisGroups.E2E.Primitive.PolyTools

/-!
# Shared Product-Action Core for Bounded-Component PA/Affine Regimes (`PAProductCore`)

Provides the shared mathematical and algorithmic core used across `POmega2fBranch`,
`PAAffineFull`, and `PALargeOrderBranch`:
1. `not_isPreprimitive_hypercube_aut`: hypercube automorphisms (`2^k`, `k ≥ 2`) preserve parity.
2. `iso_piBox_of_prime_general`: two-sided version of `aut_piBox_of_prime_general` for
   `φ : piBox F₁ ≃g piBox F₂`.
3. `symOrbGraph_factors_iso_and_card_ge_three`: Cartesian prime factors of a nontrivial
   symmetrized orbital graph of a primitive group are pairwise isomorphic and (when `s ≥ 2`) have
   size `≥ 3`.
4. `pa_cand_m_ge_three`, `pa_two_pow_l_le_deg`, `pa_coordCompGroup_card_eq`,
   `findCartCandsP_complete_of_product_card`, `pa_case2LiftHyp_of_smallComp`.
5. `paProductSmallCompCandP` and `paProductSmallCompP` (`#assert_computable`) with proved
   soundness, completeness (down to coordinate-component order `≤ m^{mCapExp}`), and uniform
   `PolyB` cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators SimpleGraph
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: Hypercube Non-Primitivity and Cartesian Factor Isomorphisms -/
section GraphPrimitivity

open scoped Classical

private lemma fin2_perm_add_parity (π : Perm (Fin 2)) (x : Fin 2) :
    ((π x).val : ZMod 2) = (x.val : ZMod 2) + ((π 0).val : ZMod 2) := by
  fin_cases x
  · simp
  · have hne : (π 1).val ≠ (π 0).val := fun h => π.injective.ne (by decide) (Fin.ext h)
    have h0 := (π 0).isLt
    have h1 := (π 1).isLt
    have hp0 : (π 0).val = 0 ∨ (π 0).val = 1 := by omega
    rcases hp0 with h0v | h0v
    · have hp1 : (π 1).val = 1 := by omega
      change ((π 1).val : ZMod 2) = ((1 : Fin 2).val : ZMod 2) + ((π 0).val : ZMod 2)
      rw [hp1, h0v]; decide
    · have hp1 : (π 1).val = 0 := by omega
      change ((π 1).val : ZMod 2) = ((1 : Fin 2).val : ZMod 2) + ((π 0).val : ZMod 2)
      rw [hp1, h0v]; decide

/-- No subgroup of `Aut(Q_k) = S_2 ≀ S_k` (`k ≥ 2`) acts primitively on `(Fin k → Fin 2)`:
the parity `∑ i, (z i).val (mod 2)` is either preserved or flipped, giving a nontrivial block. -/
theorem not_isPreprimitive_hypercube_aut {k : ℕ} (hk : 2 ≤ k)
    {G : Subgroup (Perm (Fin k → Fin 2))} (hle : G ≤ wreathProd (Fin 2) k) :
    ¬ IsPreprimitive G (Fin k → Fin 2) := by
  intro hprim
  let par : (Fin k → Fin 2) → ZMod 2 := fun z => ∑ i : Fin k, ((z i).val : ZMod 2)
  let B : Set (Fin k → Fin 2) := {z | par z = 0}
  have hshift : ∀ g ∈ G, ∃ c : ZMod 2, ∀ z, par (g z) = par z + c := fun g hg => by
    obtain ⟨τ, σ, hform⟩ := mem_wreathProd.1 (hle hg)
    refine ⟨∑ i : Fin k, ((σ i 0).val : ZMod 2), fun z => ?_⟩
    calc par (g z)
        = ∑ j : Fin k, ((g z j).val : ZMod 2) := rfl
      _ = ∑ i : Fin k, ((g z (τ i)).val : ZMod 2) := (Equiv.sum_comp τ _).symm
      _ = ∑ i : Fin k, ((σ i (z i)).val : ZMod 2) :=
          Finset.sum_congr rfl fun i _ => by rw [hform z i]
      _ = ∑ i : Fin k, (((z i).val : ZMod 2) + ((σ i 0).val : ZMod 2)) :=
          Finset.sum_congr rfl fun i _ => fin2_perm_add_parity (σ i) (z i)
      _ = par z + ∑ i : Fin k, ((σ i 0).val : ZMod 2) := Finset.sum_add_distrib
  have hB : IsBlock G B := fun g₁ g₂ hne => by
    by_contra hnd
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨y, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ := hnd
    have hx₁0 : par x₁ = 0 := hx₁
    have hx₂0 : par x₂ = 0 := hx₂
    obtain ⟨c₁, hc₁⟩ := hshift g₁.1 g₁.2
    obtain ⟨c₂, hc₂⟩ := hshift g₂.1 g₂.2
    have hpy₁ : par y = c₁ := by
      have hy' : g₁.1 x₁ = y := hy₁
      rw [← hy', hc₁ x₁, hx₁0, zero_add]
    have hpy₂ : par y = c₂ := by
      have hy' : g₂.1 x₂ = y := hy₂
      rw [← hy', hc₂ x₂, hx₂0, zero_add]
    have hc12 : c₁ = c₂ := hpy₁.symm.trans hpy₂
    apply hne
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw0 : par w = 0 := hw
      refine ⟨g₂.1⁻¹ (g₁.1 w), ?_, by simp [Subgroup.smul_def]⟩
      change par (g₂.1⁻¹ (g₁.1 w)) = 0
      have h0 : par (g₂.1 (g₂.1⁻¹ (g₁.1 w))) = par (g₂.1⁻¹ (g₁.1 w)) + c₂ := hc₂ _
      have hid : g₂.1 (g₂.1⁻¹ (g₁.1 w)) = g₁.1 w := by
        change (g₂.1 * g₂.1⁻¹) (g₁.1 w) = g₁.1 w; rw [mul_inv_cancel]; rfl
      rw [hid, hc₁ w, hw0, zero_add, hc12] at h0
      exact add_right_cancel (b := c₂) (h0.symm.trans (zero_add c₂).symm)
    · rintro ⟨w, hw, rfl⟩
      have hw0 : par w = 0 := hw
      refine ⟨g₁.1⁻¹ (g₂.1 w), ?_, by simp [Subgroup.smul_def]⟩
      change par (g₁.1⁻¹ (g₂.1 w)) = 0
      have h0 : par (g₁.1 (g₁.1⁻¹ (g₂.1 w))) = par (g₁.1⁻¹ (g₂.1 w)) + c₁ := hc₁ _
      have hid : g₁.1 (g₁.1⁻¹ (g₂.1 w)) = g₂.1 w := by
        change (g₁.1 * g₁.1⁻¹) (g₂.1 w) = g₂.1 w; rw [mul_inv_cancel]; rfl
      rw [hid, hc₂ w, hw0, zero_add, ← hc12] at h0
      exact add_right_cancel (b := c₁) (h0.symm.trans (zero_add c₁).symm)
  let z0 : Fin k → Fin 2 := fun _ => 0
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have := congrArg Fin.val h; norm_num [i0, i1] at this
  let z1 : Fin k → Fin 2 := Function.update z0 i0 1
  let z2 : Fin k → Fin 2 := Function.update z1 i1 1
  have hz0B : z0 ∈ B := by simp [B, par, z0]
  have hz2B : z2 ∈ B := by
    change ∑ i : Fin k, ((z2 i).val : ZMod 2) = 0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1),
      ← Finset.add_sum_erase (Finset.univ.erase i1) _ (Finset.mem_erase.2 ⟨hi01, Finset.mem_univ i0⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i1).erase i0, ((z2 i).val : ZMod 2) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hne0 : i ≠ i0 := (Finset.mem_erase.1 hi).1
        have hne1 : i ≠ i1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        simp [z2, z1, z0, hne0, hne1]
    rw [hrest, add_zero]
    have hv1 : z2 i1 = 1 := Function.update_self i1 1 z1
    have hv0 : z2 i0 = 1 := by simp [z2, z1, hi01]
    rw [hv1, hv0]
    decide
  have hz02 : z0 ≠ z2 := fun h => by
    have := congrFun h i1
    simp [z0, z2] at this
  have hz1B : z1 ∉ B := by
    change par z1 ≠ 0
    have hpar : par z1 = 1 := by
      change ∑ i : Fin k, ((z1 i).val : ZMod 2) = 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hrest : ∑ i ∈ Finset.univ.erase i0, ((z1 i).val : ZMod 2) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hne0 : i ≠ i0 := (Finset.mem_erase.1 hi).1
          simp [z1, z0, hne0]
      rw [hrest, add_zero]
      change ((Function.update z0 i0 1 i0).val : ZMod 2) = 1
      rw [Function.update_self]
      decide
    rw [hpar]; decide
  rcases hprim.isTrivialBlock_of_isBlock hB with hsub | huniv
  · exact hz02 (hsub hz0B hz2B)
  · exact hz1B (huniv.symm ▸ Set.mem_univ z1)

/-- Two-sided Cartesian prime graph isomorphism theorem: any graph isomorphism
`φ : piBox F₁ ≃g piBox F₂` between finite Cartesian products of prime graphs factors as a
coordinate bijection `τ : Fin s ≃ Fin t` and factor isomorphisms `ψ c : F₁ c ≃g F₂ (τ c)` with
`φ z (τ c) = ψ c (z c)`. -/
theorem iso_piBox_of_prime_general (s t : ℕ) (V : Fin s → Type) (W : Fin t → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ j, Fintype (W j)] [∀ j, DecidableEq (W j)]
    (F₁ : ∀ i, SimpleGraph (V i)) (F₂ : ∀ j, SimpleGraph (W j))
    (hp₁ : ∀ i, IsPrimeGraph (F₁ i)) (hp₂ : ∀ j, IsPrimeGraph (F₂ j))
    (φ : piBox F₁ ≃g piBox F₂) :
    ∃ (τ : Fin s ≃ Fin t) (ψ : ∀ c : Fin s, F₁ c ≃g F₂ (τ c)),
      ∀ z c, φ z (τ c) = ψ c (z c) := by
  classical
  have hcard_eq : Fintype.card (∀ i, V i) = Fintype.card (∀ j, W j) :=
    Fintype.card_congr φ.toEquiv
  by_cases hs : s = 0
  · subst hs
    have ht0 : t = 0 := by
      by_contra ht
      have htpos : 0 < t := Nat.pos_of_ne_zero ht
      have hnt := (hp₂ ⟨0, htpos⟩).2.1
      have h2 := Fintype.one_lt_card_iff_nontrivial.2 hnt
      have hpi2 : 2 ≤ Fintype.card (∀ j, W j) := by
        rw [Fintype.card_pi]
        refine le_trans h2 (Finset.single_le_prod (f := fun j => Fintype.card (W j)) (fun j _ => by
          have := Fintype.one_lt_card_iff_nontrivial.2 (hp₂ j).2.1; omega)
          (Finset.mem_univ (⟨0, htpos⟩ : Fin t)))
      have hcard0 : Fintype.card (∀ i : Fin 0, V i) = 1 := by simp
      omega
    subst ht0
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) (Fin 0), fun c => Fin.elim0 c, fun z c => Fin.elim0 c⟩
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have htpos : 0 < t := by
      by_contra ht
      have ht0 : t = 0 := by omega
      subst ht0
      have hnt := (hp₁ ⟨0, hspos⟩).2.1
      have h2 := Fintype.one_lt_card_iff_nontrivial.2 hnt
      have hpi1 : 2 ≤ Fintype.card (∀ i, V i) := by
        rw [Fintype.card_pi]
        refine le_trans h2 (Finset.single_le_prod (f := fun i => Fintype.card (V i)) (fun i _ => by
          have := Fintype.one_lt_card_iff_nontrivial.2 (hp₁ i).2.1; omega)
          (Finset.mem_univ (⟨0, hspos⟩ : Fin s)))
      have hcard0 : Fintype.card (∀ j : Fin 0, W j) = 1 := by simp
      omega
    have hconn₁ : ∀ i, (F₁ i).Connected := fun i => (hp₁ i).1
    have hconn₂ : ∀ j, (F₂ j).Connected := fun j => (hp₂ j).1
    have hpi_conn₁ : (piBox F₁).Connected := piBox_connected F₁ hconn₁
    have hpi_conn₂ : (piBox F₂).Connected := piBox_connected F₂ hconn₂
    have hex_nbr₁ : ∀ (c : Fin s) (u : V c), ∃ v : V c, (F₁ c).Adj u v := fun c u => by
      have : Nontrivial (V c) := (hp₁ c).2.1
      obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨p⟩ := (hconn₁ c).preconnected u w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    have hex_nbr₂ : ∀ (d : Fin t) (u : W d), ∃ v : W d, (F₂ d).Adj u v := fun d u => by
      have : Nontrivial (W d) := (hp₂ d).2.1
      obtain ⟨w, hw⟩ := exists_ne u
      obtain ⟨p⟩ := (hconn₂ d).preconnected u w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    obtain ⟨x₀⟩ := hpi_conn₁.nonempty
    let adjAt₁ : (∀ i, V i) → Fin s → ∀ i, V i := fun x c =>
      Function.update x c (hex_nbr₁ c (x c)).choose
    have hadjAt₁ : ∀ x c, (piBox F₁).Adj x (adjAt₁ x c) := fun x c => by
      simpa [adjAt₁] using piBox_update_adj F₁ x c (hex_nbr₁ c (x c)).choose_spec
    have hadjAt₁_coord : ∀ x c, edgeCoord F₁ (hadjAt₁ x c) = c := fun x c =>
      edgeCoord_eq_of F₁ (hadjAt₁ x c) (by simpa [adjAt₁] using (hex_nbr₁ c (x c)).choose_spec)
    let adjAt₂ : (∀ j, W j) → Fin t → ∀ j, W j := fun y d =>
      Function.update y d (hex_nbr₂ d (y d)).choose
    have hadjAt₂ : ∀ y d, (piBox F₂).Adj y (adjAt₂ y d) := fun y d => by
      simpa [adjAt₂] using piBox_update_adj F₂ y d (hex_nbr₂ d (y d)).choose_spec
    have hadjAt₂_coord : ∀ y d, edgeCoord F₂ (hadjAt₂ y d) = d := fun y d =>
      edgeCoord_eq_of F₂ (hadjAt₂ y d) (by simpa [adjAt₂] using (hex_nbr₂ d (y d)).choose_spec)
    have hphi_adj : ∀ {x y}, (piBox F₁).Adj x y → (piBox F₂).Adj (φ x) (φ y) :=
      fun h => (φ.map_adj_iff).2 h
    have hphiInv_adj : ∀ {x y}, (piBox F₂).Adj x y → (piBox F₁).Adj (φ.symm x) (φ.symm y) :=
      fun h => (φ.symm.map_adj_iff).2 h
    let τAt : (∀ i, V i) → Fin s → Fin t := fun x c =>
      edgeCoord F₂ (hphi_adj (hadjAt₁ x c))
    have htau_edge : ∀ x y (hxy : (piBox F₁).Adj x y),
        edgeCoord F₂ (hphi_adj hxy) = τAt x (edgeCoord F₁ hxy) := fun x y hxy => by
      set c := edgeCoord F₁ hxy
      have hrel : ProdRel (piBox F₁) (x, y) (x, adjAt₁ x c) :=
        (prodRel_piBox_iff F₁ hp₁ hxy (hadjAt₁ x c)).2 (hadjAt₁_coord x c).symm
      exact prodRel_piBox_coord_eq F₂ hp₂ (iso_prodRel_map φ hrel) (hphi_adj hxy)
        (hphi_adj (hadjAt₁ x c))
    have htau_adj : ∀ {x y : ∀ i, V i}, (piBox F₁).Adj x y → ∀ c, τAt x c = τAt y c :=
      fun {x y} hxy c => by
      set d := edgeCoord F₁ hxy
      by_cases hcd : c = d
      · have hrel1 : ProdRel (piBox F₁) (x, adjAt₁ x c) (x, y) :=
          (prodRel_piBox_iff F₁ hp₁ (hadjAt₁ x c) hxy).2 ((hadjAt₁_coord x c).trans hcd)
        have hrel2 : ProdRel (piBox F₁) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F₁) (y, x) (y, adjAt₁ y c) :=
          (prodRel_piBox_iff F₁ hp₁ hxy.symm (hadjAt₁ y c)).2
            ((edgeCoord_symm F₁ hxy).trans (hcd.symm.trans (hadjAt₁_coord y c).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F₂ hp₂ (iso_prodRel_map φ hrel)
          (hphi_adj (hadjAt₁ x c)) (hphi_adj (hadjAt₁ y c))
      · have hrel1 : ProdRel (piBox F₁) (x, adjAt₁ x c) (y, adjAt₁ y c) :=
          (prodRel_piBox_iff F₁ hp₁ (hadjAt₁ x c) (hadjAt₁ y c)).2
            ((hadjAt₁_coord x c).trans (hadjAt₁_coord y c).symm)
        exact prodRel_piBox_coord_eq F₂ hp₂ (iso_prodRel_map φ hrel1)
          (hphi_adj (hadjAt₁ x c)) (hphi_adj (hadjAt₁ y c))
    have htau_const : ∀ x c, τAt x c = τAt x₀ c := fun x c => by
      obtain ⟨w⟩ := hpi_conn₁.preconnected x x₀
      induction w with
      | nil => rfl
      | @cons a b _ hab _ ih => exact (htau_adj hab c).trans ih
    let τFun : Fin s → Fin t := fun c => τAt x₀ c
    have hphi_coord : ∀ {x y} (hxy : (piBox F₁).Adj x y),
        edgeCoord F₂ (hphi_adj hxy) = τFun (edgeCoord F₁ hxy) := fun {x y} hxy => by
      rw [htau_edge x y hxy, htau_const]
    let τAtInv : (∀ j, W j) → Fin t → Fin s := fun y d =>
      edgeCoord F₁ (hphiInv_adj (hadjAt₂ y d))
    have htauInv_edge : ∀ x y (hxy : (piBox F₂).Adj x y),
        edgeCoord F₁ (hphiInv_adj hxy) = τAtInv x (edgeCoord F₂ hxy) := fun x y hxy => by
      set d := edgeCoord F₂ hxy
      have hrel : ProdRel (piBox F₂) (x, y) (x, adjAt₂ x d) :=
        (prodRel_piBox_iff F₂ hp₂ hxy (hadjAt₂ x d)).2 (hadjAt₂_coord x d).symm
      exact prodRel_piBox_coord_eq F₁ hp₁ (iso_prodRel_map φ.symm hrel)
        (hphiInv_adj hxy) (hphiInv_adj (hadjAt₂ x d))
    have htauInv_adj : ∀ {x y : ∀ j, W j}, (piBox F₂).Adj x y → ∀ d, τAtInv x d = τAtInv y d :=
      fun {x y} hxy d => by
      set e := edgeCoord F₂ hxy
      by_cases hde : d = e
      · have hrel1 : ProdRel (piBox F₂) (x, adjAt₂ x d) (x, y) :=
          (prodRel_piBox_iff F₂ hp₂ (hadjAt₂ x d) hxy).2 ((hadjAt₂_coord x d).trans hde)
        have hrel2 : ProdRel (piBox F₂) (x, y) (y, x) :=
          Relation.EqvGen.rel _ _ (Or.inl ⟨hxy, rfl⟩)
        have hrel3 : ProdRel (piBox F₂) (y, x) (y, adjAt₂ y d) :=
          (prodRel_piBox_iff F₂ hp₂ hxy.symm (hadjAt₂ y d)).2
            ((edgeCoord_symm F₂ hxy).trans (hde.symm.trans (hadjAt₂_coord y d).symm))
        have hrel := Relation.EqvGen.trans _ _ _ hrel1 (Relation.EqvGen.trans _ _ _ hrel2 hrel3)
        exact prodRel_piBox_coord_eq F₁ hp₁ (iso_prodRel_map φ.symm hrel)
          (hphiInv_adj (hadjAt₂ x d)) (hphiInv_adj (hadjAt₂ y d))
      · have hrel1 : ProdRel (piBox F₂) (x, adjAt₂ x d) (y, adjAt₂ y d) :=
          (prodRel_piBox_iff F₂ hp₂ (hadjAt₂ x d) (hadjAt₂ y d)).2
            ((hadjAt₂_coord x d).trans (hadjAt₂_coord y d).symm)
        exact prodRel_piBox_coord_eq F₁ hp₁ (iso_prodRel_map φ.symm hrel1)
          (hphiInv_adj (hadjAt₂ x d)) (hphiInv_adj (hadjAt₂ y d))
    have htauInv_const : ∀ x d, τAtInv x d = τAtInv (φ x₀) d := by
      have key : ∀ {x y : ∀ j, W j}, (piBox F₂).Reachable x y → ∀ d, τAtInv x d = τAtInv y d := by
        intro x y ⟨w⟩ d
        induction w with
        | nil => rfl
        | @cons a b _ hab _ ih => exact (htauInv_adj hab d).trans ih
      intro x d
      exact key (hpi_conn₂.preconnected x (φ x₀)) d
    let τInvFun : Fin t → Fin s := fun d => τAtInv (φ x₀) d
    have hphiInv_coord : ∀ {x y} (hxy : (piBox F₂).Adj x y),
        edgeCoord F₁ (hphiInv_adj hxy) = τInvFun (edgeCoord F₂ hxy) := fun {x y} hxy => by
      rw [htauInv_edge x y hxy, htauInv_const]
    have hleft_inv : ∀ c, τInvFun (τFun c) = c := fun c => by
      have h1 := htauInv_edge (φ x₀) (φ (adjAt₁ x₀ c)) (hphi_adj (hadjAt₁ x₀ c))
      have h2 := hphi_coord (hadjAt₁ x₀ c)
      rw [hadjAt₁_coord x₀ c] at h2
      rw [h2] at h1
      have h3 : edgeCoord F₁ (hphiInv_adj (hphi_adj (hadjAt₁ x₀ c))) = c := by
        apply edgeCoord_eq_of F₁
        have h4 := edgeCoord_adj F₁ (hadjAt₁ x₀ c)
        rw [hadjAt₁_coord x₀ c] at h4
        simpa using h4
      rw [h3] at h1
      exact h1.symm
    have hright_inv : ∀ d, τFun (τInvFun d) = d := fun d => by
      have hadj_sym : (piBox F₁).Adj (φ.symm (φ x₀)) (φ.symm (adjAt₂ (φ x₀) d)) :=
        hphiInv_adj (hadjAt₂ (φ x₀) d)
      have h1 := hphi_coord hadj_sym
      have h2 := htauInv_edge (φ x₀) (adjAt₂ (φ x₀) d) (hadjAt₂ (φ x₀) d)
      rw [hadjAt₂_coord (φ x₀) d] at h2
      rw [h2] at h1
      have h3 : edgeCoord F₂ (hphi_adj hadj_sym) = d := by
        apply edgeCoord_eq_of F₂
        have h4 := edgeCoord_adj F₂ (hadjAt₂ (φ x₀) d)
        rw [hadjAt₂_coord (φ x₀) d] at h4
        simpa using h4
      rw [h3] at h1
      exact h1.symm
    let τ : Fin s ≃ Fin t := ⟨τFun, τInvFun, hleft_inv, hright_inv⟩
    have hcoord_dep : ∀ (x y : ∀ i, V i) (c : Fin s), x c = y c → φ x (τ c) = φ y (τ c) := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin s), c ∉ S →
          φ x (τ c) = φ (fun k => if k ∈ S then y k else x k) (τ c) by
        have hfin := key (Finset.univ \ {c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : c ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, V k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn₁ d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : V d}, (F₁ d).Walk u v →
            φ (Function.update xS d u) (τ c) = φ (Function.update xS d v) (τ c) := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F₁).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F₁ xS d huw
            have hco : edgeCoord F₁ hstep = d := edgeCoord_eq_of F₁ hstep (by simpa using huw)
            have hco_phi : edgeCoord F₂ (hphi_adj hstep) = τ d := by
              rw [hphi_coord hstep, hco]; rfl
            have htau_ne : τ c ≠ τ d := τ.injective.ne hcd.symm
            exact (edgeCoord_eq F₂ (hphi_adj hstep) (by rw [hco_phi]; exact htau_ne)).trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    have hcoord_dep_inv : ∀ (x y : ∀ j, W j) (c : Fin s),
        x (τ c) = y (τ c) → φ.symm x c = φ.symm y c := by
      intro x y c hxyc
      suffices key : ∀ S : Finset (Fin t), (τ c) ∉ S →
          φ.symm x c = φ.symm (fun k => if k ∈ S then y k else x k) c by
        have hfin := key (Finset.univ \ {τ c}) (by simp)
        convert hfin using 2
        funext k
        by_cases hkc : k = τ c
        · subst hkc; simp [hxyc]
        · simp [hkc]
      intro S hcS
      induction S using Finset.induction_on with
      | empty => rfl
      | insert d S hdS ih =>
        have hcd : d ≠ τ c := fun e => hcS (e ▸ Finset.mem_insert_self d S)
        have hcS' : (τ c) ∉ S := fun h => hcS (Finset.mem_insert_of_mem h)
        rw [ih hcS']
        let xS : ∀ k, W k := fun k => if k ∈ S then y k else x k
        obtain ⟨p⟩ := (hconn₂ d).preconnected (xS d) (y d)
        have hwalk : ∀ {u v : W d}, (F₂ d).Walk u v →
            φ.symm (Function.update xS d u) c = φ.symm (Function.update xS d v) c := by
          intro u v q
          induction q with
          | nil => rfl
          | @cons u w v huw _ ihq =>
            have hstep : (piBox F₂).Adj (Function.update xS d u) (Function.update xS d w) :=
              piBox_update_adj F₂ xS d huw
            have hco : edgeCoord F₂ hstep = d := edgeCoord_eq_of F₂ hstep (by simpa using huw)
            have hco_phi : edgeCoord F₁ (hphiInv_adj hstep) = τ.symm d := by
              rw [hphiInv_coord hstep, hco]; rfl
            have htau_ne : c ≠ τ.symm d := fun e => hcd (by rw [e, τ.apply_symm_apply])
            exact (edgeCoord_eq F₁ (hphiInv_adj hstep) (by rw [hco_phi]; exact htau_ne)).trans ihq
        have h_u : Function.update xS d (xS d) = xS := Function.update_eq_self d xS
        have h_v : Function.update xS d (y d) = fun k => if k ∈ insert d S then y k else x k := by
          funext k
          by_cases hkd : k = d
          · subst hkd; simp
          · simp [hkd, xS]
        have hw := hwalk p
        rw [h_u, h_v] at hw
        exact hw
    let ψ : ∀ c : Fin s, F₁ c ≃g F₂ (τ c) := fun c =>
      { toFun := fun u => φ (Function.update x₀ c u) (τ c)
        invFun := fun v => φ.symm (Function.update (φ x₀) (τ c) v) c
        left_inv := fun u => by
          dsimp only
          have h := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
            (φ (Function.update x₀ c u)) c (by simp)
          rw [h, φ.symm_apply_apply, Function.update_self]
        right_inv := fun v => by
          dsimp only
          have h := hcoord_dep (Function.update x₀ c (φ.symm (Function.update (φ x₀) (τ c) v) c))
            (φ.symm (Function.update (φ x₀) (τ c) v)) c (by simp)
          rw [h, φ.apply_symm_apply, Function.update_self]
        map_rel_iff' := fun {u v} => by
          constructor
          · intro hadj
            have hstep : (piBox F₂).Adj
                (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
                (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c))) :=
              piBox_update_adj F₂ (φ x₀) (τ c) hadj
            have hco : edgeCoord F₂ hstep = τ c := edgeCoord_eq_of F₂ hstep (by simpa using hadj)
            have hco_inv : edgeCoord F₁ (hphiInv_adj hstep) = c := by
              rw [hphiInv_coord hstep, hco]; exact τ.left_inv c
            have hadj_c := edgeCoord_adj F₁ (hphiInv_adj hstep)
            rw [hco_inv] at hadj_c
            have hu1 := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c u) (τ c)))
              (φ (Function.update x₀ c u)) c (by simp)
            have hv1 := hcoord_dep_inv (Function.update (φ x₀) (τ c) (φ (Function.update x₀ c v) (τ c)))
              (φ (Function.update x₀ c v)) c (by simp)
            rw [hu1, hv1, φ.symm_apply_apply, φ.symm_apply_apply,
              Function.update_self, Function.update_self] at hadj_c
            exact hadj_c
          · intro hadj
            have hstep : (piBox F₁).Adj (Function.update x₀ c u) (Function.update x₀ c v) :=
              piBox_update_adj F₁ x₀ c hadj
            have hco : edgeCoord F₁ hstep = c := edgeCoord_eq_of F₁ hstep (by simpa using hadj)
            have hco_phi : edgeCoord F₂ (hphi_adj hstep) = τ c := by
              rw [hphi_coord hstep, hco]; rfl
            have hadj_tc := edgeCoord_adj F₂ (hphi_adj hstep)
            rw [hco_phi] at hadj_tc
            exact hadj_tc }
    refine ⟨τ, ψ, fun z c => ?_⟩
    exact hcoord_dep z (Function.update x₀ c (z c)) c (by simp)

/-- For any prime Cartesian factorization `e : symOrbGraph H x₀ y₀ hne ≃g piBox F` of a nontrivial
symmetrized orbital graph of a primitive group `H ≤ Perm Δ`, when `2 ≤ s`:
1. all prime factors `F i` are pairwise isomorphic; and
2. every factor has cardinality `3 ≤ Fintype.card (W i)`. -/
theorem symOrbGraph_factors_iso_and_card_ge_three {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    {H : Subgroup (Perm Δ)} (hH : IsPreprimitive H Δ) {x₀ y₀ : Δ} (hne : x₀ ≠ y₀)
    {s : ℕ} (hs : 2 ≤ s) {W : Fin s → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (F : ∀ i, SimpleGraph (W i)) (hF : ∀ i, IsPrimeGraph (F i))
    (e : PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne ≃g piBox F) :
    (∀ i j : Fin s, Nonempty (F i ≃g F j)) ∧ ∀ i : Fin s, 3 ≤ Fintype.card (W i) := by
  classical
  let H' : Subgroup (Perm (∀ i, W i)) := H.map (Equiv.permCongrHom e.toEquiv).toMonoidHom
  have hH'_prim : IsPreprimitive H' (∀ i, W i) := PhaseA_TW_HC_CD.isPreprimitive_map_permCongr e.toEquiv hH
  have haut : ∀ h ∈ H, ∀ u v : Δ,
      (PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne).Adj (h u) (h v) ↔
        (PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne).Adj u v :=
    fun h hh u v => PhaseA_TW_HC_CD.symOrbGraph_aut hne hh u v
  have hiso : ∀ i j : Fin s, Nonempty (F i ≃g F j) := fun i j => by
    by_contra hnot
    let S : Set (Fin s) := {k | Nonempty (F i ≃g F k)}
    have hiS : i ∈ S := ⟨SimpleGraph.Iso.refl⟩
    have hjS : j ∉ S := hnot
    let R : (∀ k, W k) → (∀ k, W k) → Prop := fun z₁ z₂ => ∀ k ∈ S, z₁ k = z₂ k
    have hR_eq : Equivalence R :=
      ⟨fun _ _ _ => rfl, fun h k hk => (h k hk).symm, fun h1 h2 k hk => (h1 k hk).trans (h2 k hk)⟩
    have hR_inv : ∀ g ∈ H', ∀ u v, R u v ↔ R (g u) (g v) := by
      rintro _ ⟨h, hhH, rfl⟩ u v
      let φh : PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne ≃g PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne :=
        ⟨h, fun {a b} => haut h hhH a b⟩
      let φ : piBox F ≃g piBox F := e.symm.trans (φh.trans e)
      obtain ⟨τ, ψ, hψ⟩ := aut_piBox_of_prime_general s W F hF φ
      have hφ_eq : ∀ z k, ((Equiv.permCongrHom e.toEquiv).toMonoidHom h) z (τ k) = ψ k (z k) :=
        fun z k => hψ z k
      have hmemS : ∀ k, k ∈ S ↔ τ k ∈ S := fun k => by
        constructor
        · rintro ⟨ek⟩; exact ⟨ek.trans (ψ k)⟩
        · rintro ⟨ek⟩; exact ⟨ek.trans (ψ k).symm⟩
      constructor
      · intro huv k hk
        obtain ⟨k₀, rfl⟩ := τ.surjective k
        have hk₀ : k₀ ∈ S := (hmemS k₀).2 hk
        rw [hφ_eq u k₀, hφ_eq v k₀, huv k₀ hk₀]
      · intro huv k hk
        have htk : τ k ∈ S := (hmemS k).1 hk
        have h1 := huv (τ k) htk
        rw [hφ_eq u k, hφ_eq v k] at h1
        exact (ψ k).injective h1
    let z₀ : ∀ k, W k := fun k => (hF k).1.nonempty.some
    have hB : IsBlock H' {z | R z₀ z} := fun g₁ g₂ hne_blk => by
      by_contra hnd
      rw [Set.not_disjoint_iff] at hnd
      obtain ⟨y, ⟨x₁, hx₁, hy₁⟩, ⟨x₂, hx₂, hy₂⟩⟩ := hnd
      have hx₁' : R z₀ x₁ := hx₁
      have hx₂' : R z₀ x₂ := hx₂
      have hy₁' : g₁.1 x₁ = y := hy₁
      have hy₂' : g₂.1 x₂ = y := hy₂
      have hsame : R (g₁.1 x₁) (g₂.1 x₂) := hy₁' ▸ hy₂' ▸ hR_eq.refl y
      apply hne_blk
      ext w
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨g₂.1⁻¹ (g₁.1 u), ?_, by simp [Subgroup.smul_def]⟩
        change R z₀ (g₂.1⁻¹ (g₁.1 u))
        have hg1u : R (g₁.1 x₁) (g₁.1 u) := (hR_inv g₁.1 g₁.2 x₁ u).1 (hR_eq.trans (hR_eq.symm hx₁') hu)
        have hg2w : R (g₂.1 x₂) (g₁.1 u) := hR_eq.trans (hR_eq.symm hsame) hg1u
        have hid : g₂.1 (g₂.1⁻¹ (g₁.1 u)) = g₁.1 u := by
          change (g₂.1 * g₂.1⁻¹) (g₁.1 u) = g₁.1 u; rw [mul_inv_cancel]; rfl
        exact hR_eq.trans hx₂' ((hR_inv g₂.1 g₂.2 x₂ (g₂.1⁻¹ (g₁.1 u))).2 (hid.symm ▸ hg2w))
      · rintro ⟨u, hu, rfl⟩
        refine ⟨g₁.1⁻¹ (g₂.1 u), ?_, by simp [Subgroup.smul_def]⟩
        change R z₀ (g₁.1⁻¹ (g₂.1 u))
        have hg2u : R (g₂.1 x₂) (g₂.1 u) := (hR_inv g₂.1 g₂.2 x₂ u).1 (hR_eq.trans (hR_eq.symm hx₂') hu)
        have hg1w : R (g₁.1 x₁) (g₂.1 u) := hR_eq.trans hsame hg2u
        have hid : g₁.1 (g₁.1⁻¹ (g₂.1 u)) = g₂.1 u := by
          change (g₁.1 * g₁.1⁻¹) (g₂.1 u) = g₂.1 u; rw [mul_inv_cancel]; rfl
        exact hR_eq.trans hx₁' ((hR_inv g₁.1 g₁.2 x₁ (g₁.1⁻¹ (g₂.1 u))).2 (hid.symm ▸ hg1w))
    rcases hH'_prim.isTrivialBlock_of_isBlock hB with hsub | huniv
    · obtain ⟨w, hw⟩ := @exists_ne (W j) (hF j).2.1 (z₀ j)
      let z₁ : ∀ k, W k := fun k => if h : k = j then h ▸ w else z₀ k
      have hz₁B : z₁ ∈ {z | R z₀ z} := fun k hk => by
        simp only [z₁]; split_ifs with h
        · exact absurd (h ▸ hk) hjS
        · rfl
      have hz01 := congrFun (hsub hz₁B (fun _ _ => rfl)) j
      simp only [z₁, ↓reduceDIte] at hz01
      exact hw hz01
    · obtain ⟨w, hw⟩ := @exists_ne (W i) (hF i).2.1 (z₀ i)
      let z₁ : ∀ k, W k := fun k => if h : k = i then h ▸ w else z₀ k
      have hz1 : z₁ ∈ {z | R z₀ z} := huniv.symm ▸ Set.mem_univ z₁
      have hz01 := hz1 i hiS
      simp only [z₁, ↓reduceDIte] at hz01
      exact hw hz01.symm
  refine ⟨hiso, fun i => ?_⟩
  by_contra hlt
  have hnt : ∀ k, Nontrivial (W k) := fun k => (hF k).2.1
  have h2i : 2 ≤ Fintype.card (W i) := Fintype.one_lt_card_iff_nontrivial.2 (hnt i)
  have hci : Fintype.card (W i) = 2 := by omega
  have hck : ∀ k, Fintype.card (W k) = 2 := fun k => by
    obtain ⟨ek⟩ := hiso i k
    rw [← Fintype.card_congr ek.toEquiv, hci]
  let eFin2 : ∀ k : Fin s, W k ≃ Fin 2 := fun k => Fintype.equivFinOfCardEq (hck k)
  let ι2 : (∀ k, W k) ≃ (Fin s → Fin 2) := Equiv.piCongrRight eFin2
  let H2 : Subgroup (Perm (Fin s → Fin 2)) := H'.map (Equiv.permCongrHom ι2).toMonoidHom
  have hH2_prim : IsPreprimitive H2 (Fin s → Fin 2) := PhaseA_TW_HC_CD.isPreprimitive_map_permCongr ι2 hH'_prim
  have hH2_wr : H2 ≤ wreathProd (Fin 2) s := by
    rintro _ ⟨_, ⟨h, hhH, rfl⟩, rfl⟩
    let φh : PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne ≃g PhaseA_TW_HC_CD.symOrbGraph H x₀ y₀ hne :=
      ⟨h, fun {a b} => haut h hhH a b⟩
    let φ : piBox F ≃g piBox F := e.symm.trans (φh.trans e)
    obtain ⟨τ, ψ, hψ⟩ := aut_piBox_of_prime_general s W F hF φ
    refine mem_wreathProd.2 ⟨τ, fun k => (eFin2 k).symm.trans ((ψ k).toEquiv.trans (eFin2 (τ k))),
      fun z k => ?_⟩
    change eFin2 (τ k) (((Equiv.permCongrHom e.toEquiv).toMonoidHom h) (ι2.symm z) (τ k)) = _
    change eFin2 (τ k) (φ (ι2.symm z) (τ k)) = _
    rw [hψ (ι2.symm z) k]
    simp [ι2]
  exact not_isPreprimitive_hypercube_aut hs hH2_wr hH2_prim

end GraphPrimitivity

/-! ## Section 2: `CartProdCand` Component Bounds & Product-Action Alignment -/
section CandidateAlignment

open scoped Classical

/-- For any primitive `GalLab f ℓ ≤ cand.wrToPerm.range`, the factor degree satisfies `3 ≤ cand.m`. -/
theorem pa_cand_m_ge_three {f : ℤ[X]} {ℓ : Labelling f} (hprim : IsPrimitiveGal f)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) :
    3 ≤ cand.m := by
  by_contra hlt
  have hm2 : cand.m = 2 := by have := cand.hm; omega
  let e2 : Fin cand.m ≃ Fin 2 := finCongr hm2
  let ι : Fin f.natDegree ≃ (Fin cand.l → Fin 2) :=
    cand.coordVecEquiv.trans (Equiv.piCongrRight fun _ => e2)
  let G2 : Subgroup (Perm (Fin cand.l → Fin 2)) :=
    (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom
  have hG2_prim : IsPreprimitive G2 (Fin cand.l → Fin 2) :=
    PhaseA_TW_HC_CD.isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim)
  have hG2_wr : G2 ≤ wreathProd (Fin 2) cand.l := by
    rintro _ ⟨g, hgG, rfl⟩
    obtain ⟨w, rfl⟩ := hle hgG
    refine mem_wreathProd.2 ⟨w.right, fun i => e2.symm.trans ((w.left (w.right i)).trans e2),
      fun z i => ?_⟩
    change e2 (cand.coord (cand.wrToPerm w (cand.coordVecEquiv.symm (fun j => e2.symm (z j)))) (w.right i)) = _
    rw [cand.coord_wrToPerm, show w.right⁻¹ (w.right i) = i from Equiv.symm_apply_apply w.right i]
    have hc : cand.coord (cand.coordVecEquiv.symm (fun j => e2.symm (z j))) = fun j => e2.symm (z j) :=
      cand.coord_coordInv _
    rw [hc]; rfl
  exact not_isPreprimitive_hypercube_aut cand.hl hG2_wr hG2_prim

/-- Every Cartesian candidate `cand : CartProdCand n` satisfies `2 ^ cand.l ≤ n`. -/
theorem pa_two_pow_l_le_deg {n : ℕ} (cand : CartProdCand n) : 2 ^ cand.l ≤ n := by
  calc 2 ^ cand.l ≤ cand.m ^ cand.l := Nat.pow_le_pow_left cand.hm cand.l
    _ = n := cand.hpow.symm

/-- Conjugation by top-transitivity equates component group cardinalities across all coordinates
in a primitive `prodCompGroup` decomposition. -/
theorem pa_prodCompGroup_card_eq {Δ : Type*} [Fintype Δ] [Nontrivial Δ] {l : ℕ}
    {G' : Subgroup (Perm (Fin l → Δ))} (hprim : IsPreprimitive G' (Fin l → Δ))
    (hle : G' ≤ wreathProd Δ l) (c₀ c : Fin l) :
    Nat.card (PhaseA_TW_HC_CD.prodCompGroup G' c) =
      Nat.card (PhaseA_TW_HC_CD.prodCompGroup G' c₀) := by
  classical
  have hprod : ∀ g ∈ G', ∃ τ : Perm (Fin l), ∃ σ : Fin l → Perm Δ, ∀ z k, g z (τ k) = σ k (z k) :=
    fun g hg => mem_wreathProd.1 (hle hg)
  obtain ⟨g, hgG, τ, σ, hf, hτ⟩ := top_transitive_of_isPreprimitive (G := G') hprod c₀ c
  have hmap : (PhaseA_TW_HC_CD.prodCompGroup G' c₀).map (Equiv.permCongrHom (σ c₀)).toMonoidHom =
      PhaseA_TW_HC_CD.prodCompGroup G' c := by
    ext h
    simp only [Subgroup.mem_map, Equiv.permCongrHom]
    change (∃ x ∈ PhaseA_TW_HC_CD.prodCompGroup G' c₀, Equiv.permCongr (σ c₀) x = h) ↔
      h ∈ PhaseA_TW_HC_CD.prodCompGroup G' c
    constructor
    · rintro ⟨h₀, ⟨k, hkG, τk, σk, hfk, hτk, rfl⟩, rfl⟩
      have hinv : τ⁻¹ c = c₀ := by rw [Perm.inv_eq_iff_eq]; exact hτ.symm
      have hcτ : (τ * τk * τ⁻¹) c = c := by simp [Perm.mul_apply, hinv, hτk, hτ]
      refine ⟨g * k * g⁻¹, G'.mul_mem (G'.mul_mem hgG hkG) (G'.inv_mem hgG),
        τ * τk * τ⁻¹, _, productForm_mul (productForm_mul hf hfk) (productForm_inv hf), hcτ, ?_⟩
      simp only [hinv, hτk]
      ext x; simp [Perm.mul_apply]
    · rintro ⟨k, hkG, τk, σk, hfk, hτk, rfl⟩
      have hinv : τ⁻¹ c = c₀ := by rw [Perm.inv_eq_iff_eq]; exact hτ.symm
      have hcτ : (τ⁻¹ * τk * τ) c₀ = c₀ := by simp [Perm.mul_apply, hτ, hτk, hinv]
      refine ⟨(σ c₀)⁻¹ * σk c * σ c₀,
        ⟨g⁻¹ * k * g, G'.mul_mem (G'.mul_mem (G'.inv_mem hgG) hkG) hgG,
          τ⁻¹ * τk * τ, _, productForm_mul (productForm_mul (productForm_inv hf) hfk) hf,
          hcτ, by simp [hτ, hτk, hinv, mul_assoc]⟩, ?_⟩
      ext x; simp [Perm.mul_apply]
  rw [← hmap]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (PhaseA_TW_HC_CD.prodCompGroup G' c₀)
      (Equiv.permCongrHom (σ c₀)).toMonoidHom (Equiv.permCongrHom (σ c₀)).injective).symm.toEquiv

/-- In any primitive `GalLab f ℓ ≤ cand.wrToPerm.range`, all `CartProdCore.coordCompGroup`s have the same
cardinality. -/
theorem pa_coordCompGroup_card_eq {f : ℤ[X]} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (c₀ c : Fin cand.l) :
    Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) =
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) := by
  have hnt : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩,
    ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩
  change Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c) =
    Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀)
  rw [PhaseA_TW_HC_CD.coordCompGroup_eq_prodCompGroup cand hle c,
    PhaseA_TW_HC_CD.coordCompGroup_eq_prodCompGroup cand hle c₀]
  refine pa_prodCompGroup_card_eq (PhaseA_TW_HC_CD.isPreprimitive_map_permCongr cand.coordVecEquiv ((isPrimitiveGal_iff ℓ).1 hprim)) ?_ c₀ c
  rintro _ ⟨g, hgG, rfl⟩
  obtain ⟨w, rfl⟩ := hle hgG
  exact mem_wreathProd.2 ⟨w.right, fun i => w.left (w.right i), fun z i => by
    simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct]⟩

/-- Construct `PACase2LiftHyp` with empty `baseGens` (`⊥` base subgroup) whenever a slice
component has order `≤ cand.m ^ mCapExp`. -/
theorem pa_case2LiftHyp_of_smallComp {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {td : CoordTowerData f.natDegree cand}
    (htd : CoordTowerSpec ℓ td) (c₀ : Fin cand.l) {mCapExp : ℕ}
    (hsmall : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ mCapExp)
    {topGens : List (Perm (Fin cand.l))}
    (htop : (paTopGalP ops stage nf f a cand td).run O = some topGens) :
    PACase2LiftHyp a ℓ td (fun _ => 1) topGens [] (cand.m ^ mCapExp) := by
  have h1 : (fun _ : Fin cand.l => (1 : Perm (Fin cand.m))) = (1 : Fin cand.l → Perm (Fin cand.m)) := rfl
  have hbot : genGroup ([] : List (Perm (Fin cand.m))) = ⊥ := by simp [genGroup]
  have hbase_bot : paWrBase (l := cand.l) (genGroup ([] : List (Perm (Fin cand.m)))) = ⊥ := by
    rw [hbot]; unfold paWrBase
    apply eq_bot_iff.2
    intro w hw
    change vecHom cand.m cand.l w ∈ baseGroup (⊥ : Subgroup (Perm (Fin cand.m))) cand.l at hw
    obtain ⟨σ, hσ, hseq⟩ := mem_baseGroup.1 hw
    have hσ1 : σ = 1 := funext fun i => Subgroup.mem_bot.1 (hσ i)
    rw [hσ1, map_one] at hseq
    exact Subgroup.mem_bot.2 (vecHom_injective (by have := cand.hm; omega) (hseq.symm.trans (map_one _).symm))
  have htop_eq := (paTopGalP_sound hops htd hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle htop).2
  refine ⟨hg, hprim, hle, htd, ?_, ?_, fun c => ?_⟩
  · simpa [h1, paAlignedWrHom_one_eq_wrToPerm] using htop_eq
  · rw [hbase_bot]; exact bot_le
  · have halign : paAlignedCompGroup cand (GalLab f ℓ) (fun _ => 1) c =
        CartProdCore.coordCompGroup cand (GalLab f ℓ) c := by
      unfold paAlignedCompGroup
      ext π
      simp [Equiv.permCongrHom]
    refine ⟨hbot ▸ bot_le, ?_, ?_⟩
    · simp [hbot]
    · rw [halign, hbot, Subgroup.card_bot, mul_one, pa_coordCompGroup_card_eq hprim hle c₀ c]
      exact hsmall

private lemma coordCompGroup_card_eq_of_product_iso {n l : ℕ}
    {cand : CartProdCand n} {G : Subgroup (Perm (Fin n))} (hle : G ≤ cand.wrToPerm.range)
    {Δ : Type} [Fintype Δ] (ι : Fin n ≃ (Fin l → Δ))
    {G' : Subgroup (Perm (Fin l → Δ))} (hG' : G' = G.map (Equiv.permCongrHom ι).toMonoidHom)
    (hG'_wr : G' ≤ wreathProd Δ l)
    (τ : Fin cand.l ≃ Fin l) (ψ : Fin cand.l → Fin cand.m ≃ Δ)
    (hcompat : ∀ u c, ι u (τ c) = ψ c (cand.coordVecEquiv u c))
    (c : Fin cand.l) :
    Nat.card (CartProdCore.coordCompGroup cand G c) =
      Nat.card (PhaseA_TW_HC_CD.prodCompGroup G' (τ c)) := by
  classical
  have hnt : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩,
    ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩
  have hG_wr : G.map (Equiv.permCongrHom cand.coordVecEquiv).toMonoidHom ≤ wreathProd (Fin cand.m) cand.l := by
    rintro _ ⟨g₀, hg₀, rfl⟩
    obtain ⟨w₀, rfl⟩ := hle hg₀
    exact mem_wreathProd.2 ⟨w₀.right, fun i => w₀.left (w₀.right i), fun z i => by
      simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct]⟩
  have hperm_align : ∀ {g : Perm (Fin n)} (_hg : g ∈ G)
      {ρ : Perm (Fin l)} {σ : Fin l → Perm Δ}
      (hf : ∀ z k, (Equiv.permCongrHom ι g) z (ρ k) = σ k (z k))
      {ρ' : Perm (Fin cand.l)} {σ' : Fin cand.l → Perm (Fin cand.m)}
      (hf' : ∀ z i, (Equiv.permCongrHom cand.coordVecEquiv g) z (ρ' i) = σ' i (z i)),
      τ (ρ' c) = ρ (τ c) ∧ (ρ' c = c → σ (τ c) = Equiv.permCongr (ψ c) (σ' c)) :=
    fun {g} _ {ρ σ} hf {ρ' σ'} hf' => by
    have htop_eq : τ (ρ' c) = ρ (τ c) := by
      by_contra hne
      have hm2 : 2 ≤ cand.m := cand.hm
      let z0 : Fin cand.l → Fin cand.m := fun _ => ⟨0, by omega⟩
      let z1 : Fin cand.l → Fin cand.m := Function.update z0 c ⟨1, by omega⟩
      let u0 := cand.coordVecEquiv.symm z0
      let u1 := cand.coordVecEquiv.symm z1
      have hcu0 : cand.coordVecEquiv u0 = z0 := cand.coordVecEquiv.apply_symm_apply z0
      have hcu1 : cand.coordVecEquiv u1 = z1 := cand.coordVecEquiv.apply_symm_apply z1
      let j₀ : Fin cand.l := τ.symm (ρ (τ c))
      have hjne : j₀ ≠ ρ' c := fun h => hne (by simpa [j₀] using congrArg τ h.symm)
      have hjinv : ρ'⁻¹ j₀ ≠ c := fun h => hjne (by simp [← h])
      have hgu0 : cand.coordVecEquiv (g u0) j₀ = σ' (ρ'⁻¹ j₀) (cand.coordVecEquiv u0 (ρ'⁻¹ j₀)) := by
        simpa [Equiv.permCongr_apply, Equiv.permCongrHom] using hf' (cand.coordVecEquiv u0) (ρ'⁻¹ j₀)
      have hgu1 : cand.coordVecEquiv (g u1) j₀ = σ' (ρ'⁻¹ j₀) (cand.coordVecEquiv u1 (ρ'⁻¹ j₀)) := by
        simpa [Equiv.permCongr_apply, Equiv.permCongrHom] using hf' (cand.coordVecEquiv u1) (ρ'⁻¹ j₀)
      have hzu : z0 (ρ'⁻¹ j₀) = z1 (ρ'⁻¹ j₀) := (Function.update_of_ne hjinv _ z0).symm
      have hg_cand : cand.coordVecEquiv (g u0) j₀ = cand.coordVecEquiv (g u1) j₀ := by
        rw [hgu0, hgu1, hcu0, hcu1, hzu]
      have hg_ι : ι (g u0) (ρ (τ c)) = ι (g u1) (ρ (τ c)) := by
        have hτj : τ j₀ = ρ (τ c) := τ.apply_symm_apply _
        rw [← hτj, hcompat (g u0) j₀, hcompat (g u1) j₀, hg_cand]
      have hgi0 : ι (g u0) (ρ (τ c)) = σ (τ c) (ι u0 (τ c)) := by
        simpa [Equiv.permCongr_apply] using hf (ι u0) (τ c)
      have hgi1 : ι (g u1) (ρ (τ c)) = σ (τ c) (ι u1 (τ c)) := by
        simpa [Equiv.permCongr_apply] using hf (ι u1) (τ c)
      rw [hgi0, hgi1] at hg_ι
      have hu_eq := (ψ c).injective ((hcompat u0 c).symm.trans (((σ (τ c)).injective hg_ι).trans (hcompat u1 c)))
      rw [hcu0, hcu1] at hu_eq
      have h01 := congrArg Fin.val hu_eq
      simp [z0, z1] at h01
    refine ⟨htop_eq, fun hfix => Equiv.ext fun d => ?_⟩
    let u := cand.coordVecEquiv.symm (fun _ => (ψ c).symm d)
    have hcu : cand.coordVecEquiv u = fun _ => (ψ c).symm d := cand.coordVecEquiv.apply_symm_apply _
    have h1 : ι (g u) (ρ (τ c)) = σ (τ c) (ι u (τ c)) := by
      simpa [Equiv.permCongr_apply] using hf (ι u) (τ c)
    have h2 : cand.coordVecEquiv (g u) (ρ' c) = σ' c (cand.coordVecEquiv u c) := by
      simpa [Equiv.permCongr_apply] using hf' (cand.coordVecEquiv u) c
    have hcu_c : cand.coordVecEquiv u c = (ψ c).symm d := congrFun hcu c
    have hιu_c : ι u (τ c) = d := by rw [hcompat u c, hcu_c, Equiv.apply_symm_apply]
    have h1' : ι (g u) (τ c) = σ (τ c) (ι u (τ c)) := by
      simpa [← htop_eq, hfix] using h1
    have hl := hcompat (g u) c
    rw [h1', hιu_c] at hl
    rw [hfix] at h2
    rw [h2, hcu_c] at hl
    exact hl
  have hmap : (CartProdCore.coordCompGroup cand G c).map (Equiv.permCongrHom (ψ c)).toMonoidHom =
      PhaseA_TW_HC_CD.prodCompGroup G' (τ c) := by
    have hcoord_eq : CartProdCore.coordCompGroup cand G c = PhaseA_TW_HC_CD.coordCompGroup cand G c := rfl
    rw [hcoord_eq, PhaseA_TW_HC_CD.coordCompGroup_eq_prodCompGroup cand hle c]
    ext h
    simp only [Subgroup.mem_map]
    change (∃ x ∈ PhaseA_TW_HC_CD.prodCompGroup (G.map (Equiv.permCongrHom cand.coordVecEquiv).toMonoidHom) c,
      Equiv.permCongr (ψ c) x = h) ↔ h ∈ PhaseA_TW_HC_CD.prodCompGroup G' (τ c)
    constructor
    · rintro ⟨h₀, ⟨_, ⟨g, hgG, rfl⟩, ρ', σ', hf', hρ'c, rfl⟩, rfl⟩
      have hg' : Equiv.permCongrHom ι g ∈ G' := by rw [hG']; exact ⟨g, hgG, rfl⟩
      obtain ⟨ρ, σ, hf⟩ := mem_wreathProd.1 (hG'_wr hg')
      obtain ⟨htop, hσ⟩ := hperm_align hgG hf hf'
      refine ⟨Equiv.permCongrHom ι g, hg', ρ, σ, hf, ?_, ?_⟩
      · rw [← htop, hρ'c]
      · exact hσ hρ'c
    · rintro ⟨g', hg'G', ρ, σ, hf, hρtc, rfl⟩
      have hg'm : g' ∈ G.map (Equiv.permCongrHom ι).toMonoidHom := hG' ▸ hg'G'
      obtain ⟨g, hgG, rfl⟩ := hg'm
      obtain ⟨ρ', σ', hf'⟩ := mem_wreathProd.1 (hG_wr ⟨g, hgG, rfl⟩)
      obtain ⟨htop, hσ⟩ := hperm_align hgG hf hf'
      have hρ'c : ρ' c = c := τ.injective (htop.trans hρtc)
      exact ⟨σ' c, ⟨Equiv.permCongrHom cand.coordVecEquiv g, ⟨g, hgG, rfl⟩, ρ', σ', hf', hρ'c, rfl⟩, (hσ hρ'c).symm⟩
  rw [← hmap]
  exact Nat.card_congr
    (Subgroup.equivMapOfInjective (CartProdCore.coordCompGroup cand G c)
      (Equiv.permCongrHom (ψ c)).toMonoidHom (Equiv.permCongrHom (ψ c)).injective).toEquiv

private theorem isPrimeGraph_of_iso' {V W : Type} {F : SimpleGraph V} {G : SimpleGraph W}
    (e : F ≃g G) (hF : IsPrimeGraph F) : IsPrimeGraph G :=
  ⟨e.connected_iff.1 hF.1, e.toEquiv.nontrivial_congr.1 hF.2.1,
    fun A B G₁ G₂ hA hB => ⟨fun φ => (hF.2.2 A B G₁ G₂ hA hB).false (e.trans φ)⟩⟩

/-- Product-action completeness for `findCartCandsP f a 3` with exact component-group
cardinality matching: any primitive product decomposition `ι : Fin n ≃ (Fin l → Δ)`
(`2 ≤ l`, `3 ≤ |Δ|`) with prime component orbital graphs yields a candidate `cand` with
`cand.l = l`, `cand.m = Fintype.card Δ`, and `|coordCompGroup cand G c| = |prodCompGroup G' c₀|`. -/
theorem findCartCandsP_complete_of_product_card {O : GOracle} (hO : Level0Spec O)
    (hSab : SabidussiUnique) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {l : ℕ} (hl : 2 ≤ l) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (hm : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
    {K H : Subgroup (Perm Δ)} (hKtr : IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph (PhaseA_TW_HC_CD.prodCompGroup ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne)) :
    ∃ cand ∈ (findCartCandsP f a 3).run O, cand.l = l ∧ cand.m = Fintype.card Δ ∧
      ∀ (c : Fin cand.l) (c₀ : Fin l),
        Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) =
          Nat.card (PhaseA_TW_HC_CD.prodCompGroup ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) := by
  classical
  let G := GalLab f ℓ
  let G' := G.map (Equiv.permCongrHom ι).toMonoidHom
  have htop_wr : G' ≤ wreathProd Δ l := hTop.trans (productGroup_mono le_top l)
  have hG'_prim : IsPreprimitive G' (Fin l → Δ) :=
    PhaseA_TW_HC_CD.isPreprimitive_map_permCongr ι ((isPrimitiveGal_iff ℓ).1 hprim)
  have hntΔ : Nontrivial Δ := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have htop_tr := top_transitive_of_isPreprimitive (G := G')
    (fun g hg' => mem_wreathProd.1 (htop_wr hg'))
  obtain ⟨u₀, v₀, hne⟩ := hntΔ.exists_pair_ne
  let c₁ : Fin l := ⟨0, by omega⟩
  let z₀ : Fin l → Δ := fun _ => u₀
  let z₁ : Fin l → Δ := Function.update z₀ c₁ v₀
  have hz01 : z₀ ≠ z₁ := fun h => hne (by simpa [z₀, z₁] using congrFun h c₁)
  let x₀ : Fin 2 ↪ Fin f.natDegree :=
    ⟨fun i => if i = 0 then ι.symm z₀ else ι.symm z₁, fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij hz01
      · exact absurd hij.symm hz01⟩
  choose gC hgC τC σC hfC hτC using fun c : Fin l => htop_tr c₁ c
  let eΔ : Δ ≃ Fin (Fintype.card Δ) := Fintype.equivFin Δ
  let F₀ := PhaseA_TW_HC_CD.symOrbGraph (PhaseA_TW_HC_CD.prodCompGroup G' c₁) u₀ v₀ hne
  let F : Fin l → SimpleGraph (Fin (Fintype.card Δ)) := fun c =>
    SimpleGraph.comap (eΔ.symm.trans (σC c c₁).symm) F₀
  have hFprime : ∀ c, IsPrimeGraph (F c) := fun c => by
    let eF : F₀ ≃g F c := ⟨(σC c c₁ : Δ ≃ Δ).trans eΔ, fun {x y} => by simp [F]⟩
    exact isPrimeGraph_of_iso' eF (hprime c₁ u₀ v₀ hne)
  let eι : Fin f.natDegree ≃ (Fin l → Fin (Fintype.card Δ)) :=
    ι.trans (Equiv.piCongrRight fun _ => eΔ)
  have heOrb_map : ∀ {a₁ b₁ : Fin f.natDegree},
      (piBox F).Adj (eι a₁) (eι b₁) ↔ (orbGraph G x₀).Adj a₁ b₁ := fun {a₁ b₁} => by
    have hadj_iff : ∀ u v : Fin l → Δ,
        (∃ g ∈ G', g z₀ = u ∧ g z₁ = v) ↔
        ∃ c : Fin l, (∀ j, j ≠ c → u j = v j) ∧
          ∃ h ∈ PhaseA_TW_HC_CD.prodCompGroup G' c₁,
            h u₀ = (σC c c₁)⁻¹ (u c) ∧ h v₀ = (σC c c₁)⁻¹ (v c) := fun u v => by
      constructor
      · rintro ⟨g, hgG, rfl, rfl⟩
        obtain ⟨τ, σ, hf⟩ := mem_wreathProd.1 (htop_wr hgG)
        refine ⟨τ c₁, fun j hj => ?_, (σC (τ c₁) c₁)⁻¹ * σ c₁, ?_,
          by simp [Perm.mul_apply, hf z₀ c₁, z₀], by simp [Perm.mul_apply, hf z₁ c₁, z₁]⟩
        · obtain ⟨k, rfl⟩ := τ.surjective j
          rw [hf z₀ k, hf z₁ k]
          have hkc : k ≠ c₁ := fun h => hj (by rw [h])
          simp [z₀, z₁, Function.update_of_ne hkc]
        · refine ⟨(gC (τ c₁))⁻¹ * g, G'.mul_mem (G'.inv_mem (hgC _)) hgG, (τC (τ c₁))⁻¹ * τ,
            fun k => (σC (τ c₁) ((τC (τ c₁)).symm (τ k)))⁻¹ * σ k, fun z k => ?_,
            by change (τC (τ c₁)).symm (τ c₁) = c₁; rw [Equiv.symm_apply_eq]; exact (hτC (τ c₁)).symm,
            by simp [congrArg (σC (τ c₁))
              (show (τC (τ c₁)).symm (τ c₁) = c₁ from by rw [Equiv.symm_apply_eq]; exact (hτC (τ c₁)).symm)]⟩
          have hτk : ((τC (τ c₁))⁻¹ * τ) k = (τC (τ c₁)).symm (τ k) := rfl
          have h2 := hfC (τ c₁) (((gC (τ c₁))⁻¹ * g) z) ((τC (τ c₁)).symm (τ k))
          rw [Equiv.apply_symm_apply] at h2
          have h3 := congrArg (fun a => (σC (τ c₁) ((τC (τ c₁)).symm (τ k)))⁻¹ a)
            (by simpa [Perm.mul_apply] using h2)
          change _ = (σC (τ c₁) ((τC (τ c₁)).symm (τ k))).symm
            ((σC (τ c₁) ((τC (τ c₁)).symm (τ k))) _) at h3
          rw [Equiv.symm_apply_apply] at h3
          simpa [Perm.mul_apply, hf z k, hτk] using h3.symm
      · rintro ⟨c, hdiff, h, ⟨gh, hghG, τh, σh, hfh, hτh, rfl⟩, hu, hv⟩
        let g₁ := gC c * gh
        have hg₁ : g₁ ∈ G' := G'.mul_mem (hgC c) hghG
        have hc_eq : g₁ z₀ c = u c ∧ g₁ z₁ c = v c := by
          have hg0 := hfC c (gh z₀) c₁
          rw [hτC, show gh z₀ c₁ = σh c₁ u₀ by simpa [hτh, z₀] using hfh z₀ c₁] at hg0
          have hg1 := hfC c (gh z₁) c₁
          rw [hτC, show gh z₁ c₁ = σh c₁ v₀ by simpa [hτh, z₁] using hfh z₁ c₁] at hg1
          exact ⟨by rw [show g₁ z₀ c = gC c (gh z₀) c from rfl, hg0, hu]; exact Equiv.apply_symm_apply (σC c c₁) (u c),
            by rw [show g₁ z₁ c = gC c (gh z₁) c from rfl, hg1, hv]; exact Equiv.apply_symm_apply (σC c c₁) (v c)⟩
        have hj_eq : ∀ j, j ≠ c → g₁ z₀ j = g₁ z₁ j := fun j hj => by
          obtain ⟨k, rfl⟩ := (τC c).surjective j
          have hkc : k ≠ c₁ := fun h => hj (h ▸ hτC c)
          obtain ⟨m, hm⟩ := τh.surjective k
          have hmc : m ≠ c₁ := fun h => hkc (by rw [← hτh, ← h, hm])
          have hz : z₀ m = z₁ m := by simp [z₀, z₁, Function.update_of_ne hmc]
          have h0 := hfh z₀ m; have h1 := hfh z₁ m; rw [hm] at h0 h1
          simp [g₁, Perm.mul_apply, hfC c (gh z₀) k, hfC c (gh z₁) k, h0, h1, hz]
        choose sK hsK_eq using fun j : Fin l => hKtr.exists_smul_eq (g₁ z₀ j) (u j)
        let b : Perm (Fin l → Δ) := baseHom Δ l (Function.update (fun j => (sK j : Perm Δ)) c 1)
        have hbG : b ∈ G' := hbase (mem_baseGroup.2 ⟨_, fun j => by
          by_cases hj : j = c
          · subst hj; rw [Function.update_self]; exact K.one_mem
          · rw [Function.update_of_ne hj]; exact (sK j).2, rfl⟩)
        refine ⟨b * g₁, G'.mul_mem hbG hg₁, funext fun j => ?_, funext fun j => ?_⟩
        · by_cases hj : j = c
          · subst hj; simp [b, Perm.mul_apply, baseHom_apply, hc_eq.1]
          · simp [b, Perm.mul_apply, baseHom_apply, Function.update_of_ne hj]; exact hsK_eq j
        · by_cases hj : j = c
          · subst hj; simp [b, Perm.mul_apply, baseHom_apply, hc_eq.2]
          · simp [b, Perm.mul_apply, baseHom_apply, Function.update_of_ne hj, ← hj_eq j hj, ← hdiff j hj]
            exact hsK_eq j
    have hx0 : x₀ 0 = ι.symm z₀ := rfl
    have hx1 : x₀ 1 = ι.symm z₁ := rfl
    constructor
    · rintro ⟨c, (⟨h, hh, hu, hv⟩ | ⟨h, hh, hv, hu⟩), hc⟩
      · obtain ⟨g, ⟨π, hπ, rfl⟩, h0, h1⟩ := (hadj_iff (ι a₁) (ι b₁)).2
          ⟨c, fun j hj => eΔ.injective (by simpa [eι] using hc j hj), h, hh,
            by simpa [eι] using hu, by simpa [eι] using hv⟩
        exact Or.inl ⟨π, hπ, ι.injective (by simpa [hx0, Equiv.permCongrHom] using h0),
          ι.injective (by simpa [hx1, Equiv.permCongrHom] using h1)⟩
      · obtain ⟨g, ⟨π, hπ, rfl⟩, h0, h1⟩ := (hadj_iff (ι b₁) (ι a₁)).2
          ⟨c, fun j hj => eΔ.injective (by simpa [eι] using (hc j hj).symm), h, hh,
            by simpa [eι] using hv, by simpa [eι] using hu⟩
        exact Or.inr ⟨π, hπ, ι.injective (by simpa [hx0, Equiv.permCongrHom] using h0),
          ι.injective (by simpa [hx1, Equiv.permCongrHom] using h1)⟩
    · rintro (⟨π, hπ, h0, h1⟩ | ⟨π, hπ, h0, h1⟩)
      · obtain ⟨c, hc, h, hh, hu, hv⟩ := (hadj_iff (ι a₁) (ι b₁)).1
          ⟨Equiv.permCongrHom ι π, ⟨π, hπ, rfl⟩,
            by simpa [hx0, Equiv.permCongrHom] using congrArg ι h0,
            by simpa [hx1, Equiv.permCongrHom] using congrArg ι h1⟩
        exact ⟨c, Or.inl ⟨h, hh, by simp [eι, hu], by simp [eι, hv]⟩, fun j hj => congrArg eΔ (hc j hj)⟩
      · obtain ⟨c, hc, h, hh, hv, hu⟩ := (hadj_iff (ι b₁) (ι a₁)).1
          ⟨Equiv.permCongrHom ι π, ⟨π, hπ, rfl⟩,
            by simpa [hx0, Equiv.permCongrHom] using congrArg ι h0,
            by simpa [hx1, Equiv.permCongrHom] using congrArg ι h1⟩
        exact ⟨c, Or.inr ⟨h, hh, by simp [eι, hv], by simp [eι, hu]⟩, fun j hj => (congrArg eΔ (hc j hj)).symm⟩
  let heOrb : orbGraph G x₀ ≃g piBox F := ⟨eι, heOrb_map⟩
  obtain ⟨Γ, hΓmem, hN, -, -, hadjΓ⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
  let eΓ0 : Γ.toGraph ≃g orbGraph G x₀ :=
    ⟨finCongr hN, fun {u v} => by
      have h1 := hadjΓ (finCongr hN u) (finCongr hN v)
      have hu : finCongr hN.symm (finCongr hN u) = u := Fin.ext rfl
      have hv : finCongr hN.symm (finCongr hN v) = v := Fin.ext rfl
      rw [hu, hv] at h1
      exact h1.symm⟩
  let eΓ : Γ.toGraph ≃g piBox F := eΓ0.trans heOrb
  have hpi_conn : (piBox F).Connected := piBox_connected F fun i => (hFprime i).1
  have hconn : Γ.toGraph.Connected := by
    obtain ⟨v₀⟩ := hpi_conn.nonempty
    have : Nonempty (Fin Γ.N) := ⟨eΓ.symm v₀⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨w⟩ := hpi_conn.preconnected (eΓ u) (eΓ v)
    have w' := w.map ⟨eΓ.symm, fun {a b} hab => (eΓ.symm.map_adj_iff).2 hab⟩
    simpa using w'.reachable
  set out := ansFHS O Γ
  obtain ⟨hFHS_prime, eFHS, heFHS⟩ := hO.fhs Γ hconn
  let eProd : piBox out.factorGraph ≃g piBox F := eFHS.symm.trans eΓ
  obtain ⟨πs, hπs⟩ := hSab out.s l (fun i => Fin (out.sizes i)) (fun _ => Fin (Fintype.card Δ))
    out.factorGraph F hFHS_prime hFprime ⟨eProd⟩
  have hs_eq : out.s = l := by simpa using Fintype.card_congr πs
  have hsizes : ∀ i : Fin out.s, out.sizes i = Fintype.card Δ := fun i => by
    obtain ⟨eFactor⟩ := hπs i
    simpa using Fintype.card_congr eFactor.toEquiv
  have hcoord : CoordOK Γ out := coordOK_of_valid heFHS
  have hpow : f.natDegree = out.sizes ⟨0, by omega⟩ ^ out.s := by
    have hc := Fintype.card_congr eΓ.toEquiv
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ] at hc
    rw [hN, ← hs_eq, ← hsizes ⟨0, by omega⟩] at hc
    exact hc
  have hm0 : max 3 2 ≤ out.sizes ⟨0, by omega⟩ := by
    rw [hsizes ⟨0, by omega⟩]; omega
  have hs2 : 2 ≤ out.s := by omega
  have hsizes' : ∀ i : Fin out.s, out.sizes i = out.sizes ⟨0, by omega⟩ := fun i =>
    (hsizes i).trans (hsizes ⟨0, by omega⟩).symm
  set cand : CartProdCand f.natDegree :=
    ⟨out.s, out.sizes ⟨0, by omega⟩, hs2, by omega, hpow, Γ, hN, out, rfl, hsizes', hcoord⟩
  have hcand_some : candOfFHS f.natDegree 3 Γ out = some cand := by
    unfold candOfFHS; dsimp only; split_ifs; rfl
  have hmem_conn : Γ ∈ (filterConnectedGraphsP ((symOrbitalGraphsP f a).run O)).run O :=
    (mem_filterConnectedGraphsP_iff O _ Γ).2 ⟨hΓmem, hconn⟩
  have hmem_cand : cand ∈ (findCartCandsP f a 3).run O := by
    simp only [findCartCandsP, Prog.run_bind, Prog.run_pure', List.mem_filterMap, id_eq,
      Prog.run_mapM, List.mem_map]
    refine ⟨some cand, ⟨Γ, hmem_conn, ?_⟩, rfl⟩
    simp only [run_cartesianFactorP]
    exact hcand_some
  have hsound := findCartCandsP_sound hO hO.fhs hg 3 hmem_cand
  have hle_cand : G ≤ cand.wrToPerm.range := hsound.2.2.2.2
  obtain ⟨τ₀, ψ₀, hψ₀⟩ := iso_piBox_of_prime_general out.s l (fun i => Fin (out.sizes i))
    (fun _ => Fin (Fintype.card Δ)) out.factorGraph F hFHS_prime hFprime eProd
  let τ : Fin cand.l ≃ Fin l := τ₀
  let ψ : ∀ c : Fin cand.l, Fin cand.m ≃ Δ := fun c =>
    (finCongr (cand.hsizes c)).symm.trans ((ψ₀ c).toEquiv.trans eΔ.symm)
  have hcompat : ∀ u (c : Fin cand.l), ι u (τ c) = ψ c (cand.coordVecEquiv u c) := fun u c => by
    have hcoord_eq : cand.coordVecEquiv u c =
        finCongr (cand.hsizes c) (eFHS (finCongr hN.symm u) c) := by
      change finCongr (cand.hsizes (finCongr cand.hs.symm c))
        (out.coord (finCongr hN.symm u) (finCongr cand.hs.symm c)) = _
      have hhe := congrFun heFHS (finCongr hN.symm u)
      change finCongr (cand.hsizes c) (out.coord (finCongr hN.symm u) c) = _
      rw [← hhe]
    rw [hcoord_eq]
    have h1 := hψ₀ (eFHS (finCongr hN.symm u)) c
    change eProd (eFHS (finCongr hN.symm u)) (τ₀ c) = ψ₀ c (eFHS (finCongr hN.symm u) c) at h1
    have h2 : eProd (eFHS (finCongr hN.symm u)) = eΓ (finCongr hN.symm u) := by
      simp [eProd]
    rw [h2] at h1
    have h3 : eΓ (finCongr hN.symm u) = eι u := by
      change heOrb (eΓ0 (finCongr hN.symm u)) = eι u
      exact congrArg eι (Fin.ext rfl : eΓ0 (finCongr hN.symm u) = u)
    rw [h3] at h1
    calc ι u (τ c)
        = eΔ.symm (eι u (τ₀ c)) := by simp [eι, τ, Equiv.symm_apply_apply]
      _ = eΔ.symm (ψ₀ c (eFHS (finCongr hN.symm u) c)) := congrArg eΔ.symm h1
      _ = ψ c (finCongr (cand.hsizes c) (eFHS (finCongr hN.symm u) c)) := by
          simp [ψ]
  refine ⟨cand, hmem_cand, hs_eq, hsizes ⟨0, by omega⟩, fun c c₀ => ?_⟩
  rw [coordCompGroup_card_eq_of_product_iso hle_cand ι rfl htop_wr τ ψ hcompat c]
  exact pa_prodCompGroup_card_eq hG'_prim htop_wr c₀ (τ c)

end CandidateAlignment

/-! ## Section 3: Computable Shared Small-Component Product Solver -/
section ComputableDefs

/-- Evaluates one `CartProdCand` under the `cand.m ^ mCapExp` component-order cutoff: builds the
coordinate slice tower, checks component order `≤ cand.m ^ mCapExp` via `sliceLandauCompP`,
solves the single-exponential top quotient via `paTopGalP`, and lifts via `paQuotientLiftP` with
`baseGens = []`. -/
def paProductSmallCompCandP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (mCapExp : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  match ← PhaseA_TW_HC_CD.buildSliceTowerP f a cand with
  | none => pure none
  | some st =>
    match ← PhaseA_TW_HC_CD.sliceLandauCompP f a cand st c₀ (cand.m ^ mCapExp) with
    | none => pure none
    | some _ =>
      match ← paTopGalP ops stage nf f a cand st.tower with
      | none => pure none
      | some topGens =>
        paQuotientLiftP ops stage nf f a cand st.tower (fun _ => 1) topGens [] (cand.m ^ mCapExp) mCapExp

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paProductSmallCompCandP

/-- Shared computable product-action branch for bounded-component (`|H_c| ≤ m_c ^ mCapExp`)
regimes: scans `findCartCandsP f a 3` with `paProductSmallCompCandP`. -/
def paProductSmallCompP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (mCapExp : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let cands ← findCartCandsP f a 3
  firstSomeM (paProductSmallCompCandP ops stage nf mCapExp f a) cands

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paProductSmallCompP

end ComputableDefs

/-! ## Section 4: Soundness, Completeness, and Uniform `PolyB` Cost -/
section SolverProofs

open scoped Classical

theorem paBuildSliceTowerP_slp_eq {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {cand : CartProdCand f.natDegree} {st : PhaseA_TW_HC_CD.SliceTowerData f.natDegree cand}
    (hrun : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O = some st) :
    st.baseSLPs = (fun c => coordTopSLP cand st.tower.c₀ st.tower.c₁ c) ∧
      st.fiberSLPs = (fun c x => coordFiberSLP cand st.tower.c₀ c x) := by
  unfold PhaseA_TW_HC_CD.buildSliceTowerP at hrun
  rw [Prog.run_bind] at hrun
  cases hbase : (buildCoordTowerBaseP f a cand).run O with
  | none => rw [hbase] at hrun; simp at hrun
  | some td =>
    rw [hbase] at hrun
    simp only [Prog.run_bind] at hrun
    split_ifs at hrun <;> simp only [Prog.run_pure'] at hrun
    · obtain rfl := Option.some.inj hrun
      exact ⟨rfl, rfl⟩
    · cases hrun

/-- Soundness of `paProductSmallCompCandP` on a valid candidate `cand` (`GalLab ≤ wrToPerm.range`). -/
theorem paProductSmallCompCandP_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (mCapExp : ℕ)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paProductSmallCompCandP ops stage nf mCapExp f a cand).run O = some outGens) :
    genGroup outGens = GalLab f ℓ := by
  unfold paProductSmallCompCandP at hrun
  dsimp only at hrun
  rw [Prog.run_bind] at hrun
  cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
  | none => rw [hst] at hrun; simp at hrun
  | some st =>
    rw [hst] at hrun
    rw [Prog.run_bind] at hrun
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    have hst_spec : PhaseA_TW_HC_CD.SliceTowerSpec ℓ st :=
      PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
    have hb_pos : 1 ≤ cand.m ^ mCapExp := Nat.one_le_pow mCapExp cand.m (by have := cand.hm; omega)
    cases hslice : (PhaseA_TW_HC_CD.sliceLandauCompP f a cand st c₀ (cand.m ^ mCapExp)).run O with
    | none => rw [hslice] at hrun; simp at hrun
    | some _ =>
      rw [hslice] at hrun
      rw [Prog.run_bind] at hrun
      have hsmall : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀) ≤ cand.m ^ mCapExp :=
        ((PhaseA_TW_HC_CD.sliceLandauCompP_sound hO hst_spec c₀ hb_pos).1 _ hslice).1
      cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
      | none => rw [htop] at hrun; simp at hrun
      | some topGens =>
        rw [htop] at hrun
        have hhyp := pa_case2LiftHyp_of_smallComp hops hg hprim hle hst_spec.tower_spec c₀ hsmall htop
        exact (paQuotientLiftP_sound hops (fun _ => 1) topGens [] (cand.m ^ mCapExp) mCapExp hhyp hrun).2.2

/-- Soundness of `paProductSmallCompP`: every returned generating list generates `GalLab f ℓ`. -/
theorem paProductSmallCompP_sound {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (mCapExp : ℕ)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {outGens : List (Perm (Fin f.natDegree))}
    (hrun : (paProductSmallCompP ops stage nf mCapExp f a).run O = some outGens) :
    genGroup outGens = GalLab f ℓ := by
  unfold paProductSmallCompP at hrun
  rw [Prog.run_bind] at hrun
  obtain ⟨cand, hcand, hcand_run⟩ := firstSomeM_eq_some hrun
  have hle : GalLab f ℓ ≤ cand.wrToPerm.range := (findCartCandsP_sound hO hO.fhs hg 3 hcand).2.2.2.2
  exact paProductSmallCompCandP_sound hO hops mCapExp hg hprim hle hcand_run

/-- Completeness of `paProductSmallCompCandP` when `3 ≤ mCapExp`, `coordCompGroup` has order
`≤ cand.m ^ mCapExp`, and `ops.singleExpGalP` outputs generator lists of length `≤ r ^ 2 + 2 ^ (2 * r)`. -/
theorem paProductSmallCompCandP_complete {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {mCapExp : ℕ} (hmCap : 3 ≤ mCapExp)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (hsmall : Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
      cand.m ^ mCapExp) :
    ∃ outGens, (paProductSmallCompCandP ops stage nf mCapExp f a cand).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ := by
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  obtain ⟨st, hst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_complete_of_prim hO hg hprim cand hle
  have hst_spec : PhaseA_TW_HC_CD.SliceTowerSpec ℓ st :=
    PhaseA_TW_HC_CD.buildSliceTowerP_sound hO hg hle hst
  have hb_pos : 1 ≤ cand.m ^ mCapExp := Nat.one_le_pow mCapExp cand.m (by have := cand.hm; omega)
  obtain ⟨sliceGens, hslice, _⟩ :=
    (PhaseA_TW_HC_CD.sliceLandauCompP_complete hO hst_spec c₀ hb_pos).1 hsmall
  have h2l_le : 2 ^ cand.l ≤ f.natDegree := pa_two_pow_l_le_deg cand
  obtain ⟨topGens, htop, _⟩ :=
    paTopGalP_complete hops hg hprim hle hst_spec.tower_spec h2l_le
  have hhyp := pa_case2LiftHyp_of_smallComp hops hg hprim hle hst_spec.tower_spec c₀ hsmall htop
  have htop_len : topGens.length ≤ f.natDegree ^ mCapExp := by
    have hhtop := htop
    unfold paTopGalP at hhtop
    simp only [h2l_le, ↓reduceIte, hst_spec.tower_spec.topPoly_deg, ↓reduceDIte, Prog.run_bind] at hhtop
    cases hsub : (ops.singleExpGalP stage nf st.tower.topPoly st.tower.topApprox cand.l).run O with
    | none => rw [hsub] at hhtop; cases hhtop
    | some gens =>
      rw [hsub] at hhtop
      simp only [Prog.run_pure', Option.some.injEq] at hhtop
      have hgU : GoodInput st.tower.topPoly st.tower.topApprox
          (labelOfProd hst_spec.tower_spec.eta_inj hst_spec.tower_spec.topPoly_prod) :=
        ⟨hst_spec.tower_spec.topPoly_monic,
          irreducible_topPoly_of_prim hg.1 ((isPrimitiveGal_iff ℓ).1 hprim) hle hst_spec.tower_spec,
          hst_spec.tower_spec.topLabelled⟩
      have hlen_raw := htopLen hgU hst_spec.tower_spec.topPoly_deg cand.hl hsub
      have hlen_eq : topGens.length = gens.length := by rw [← hhtop, List.length_map]
      rw [hlen_eq]
      have hn4 : 4 ≤ f.natDegree := calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ cand.l := Nat.pow_le_pow_right (by omega) cand.hl
        _ ≤ f.natDegree := h2l_le
      have hl_le_pow : cand.l ≤ 2 ^ cand.l := Nat.lt_two_pow_self.le
      have hpow2 : 2 ^ (2 * cand.l) ≤ f.natDegree ^ 2 := by
        rw [mul_comm 2 cand.l, pow_mul]
        exact Nat.pow_le_pow_left h2l_le 2
      have hsq : cand.l ^ 2 ≤ f.natDegree ^ 2 :=
        Nat.pow_le_pow_left (hl_le_pow.trans h2l_le) 2
      calc gens.length ≤ cand.l ^ 2 + 2 ^ (2 * cand.l) := hlen_raw
        _ ≤ f.natDegree ^ 2 + f.natDegree ^ 2 := Nat.add_le_add hsq hpow2
        _ ≤ 4 * f.natDegree ^ 2 := by omega
        _ ≤ f.natDegree * f.natDegree ^ 2 := Nat.mul_le_mul_right _ hn4
        _ = f.natDegree ^ 3 := by ring
        _ ≤ f.natDegree ^ mCapExp := Nat.pow_le_pow_right (by omega) hmCap
  have hm_le : cand.m ≤ f.natDegree := (cartProdCand_mul_le cand).2.2
  have hguard : 2 ^ cand.l ≤ f.natDegree ∧ cand.m ^ mCapExp ≤ f.natDegree ^ mCapExp ∧
      topGens.length ≤ f.natDegree ^ mCapExp ∧ ([] : List (Perm (Fin cand.m))).length ≤ f.natDegree ^ mCapExp :=
    ⟨h2l_le, Nat.pow_le_pow_left hm_le mCapExp, htop_len, Nat.zero_le _⟩
  obtain ⟨outGens, hlift, hgen⟩ :=
    paQuotientLiftP_complete hops (fun _ => 1) topGens [] (cand.m ^ mCapExp) mCapExp hhyp hguard
  refine ⟨outGens, ?_, hgen⟩
  unfold paProductSmallCompCandP
  dsimp only
  rw [Prog.run_bind, hst, Prog.run_bind, hslice, Prog.run_bind, htop]
  exact hlift

/-- Completeness of `paProductSmallCompP` given any valid candidate in `(findCartCandsP f a 3).run O`
with coordinate-component order `≤ cand.m ^ mCapExp`. -/
theorem paProductSmallCompP_complete {O : GOracle} (hO : Level0Spec O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {mCapExp : ℕ} (hmCap : 3 ≤ mCapExp)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    (hex : ∃ cand ∈ (findCartCandsP f a 3).run O,
      Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ≤
        cand.m ^ mCapExp) :
    ∃ outGens, (paProductSmallCompP ops stage nf mCapExp f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ := by
  obtain ⟨cand, hcand, hsmall⟩ := hex
  have hle : GalLab f ℓ ≤ cand.wrToPerm.range := (findCartCandsP_sound hO hO.fhs hg 3 hcand).2.2.2.2
  obtain ⟨outGens, hcand_run, hgen⟩ :=
    paProductSmallCompCandP_complete hO hops htopLen hmCap hg hprim hle hsmall
  obtain ⟨gens, hrun⟩ := firstSomeM_isSome (O := O)
    (g := paProductSmallCompCandP ops stage nf mCapExp f a) hcand hcand_run
  have hrun' : (paProductSmallCompP ops stage nf mCapExp f a).run O = some gens := by
    unfold paProductSmallCompP
    rw [Prog.run_bind]
    exact hrun
  exact ⟨gens, hrun', paProductSmallCompP_sound hO hops mCapExp hg hprim hrun'⟩

/-- Completeness of `paProductSmallCompP` from any abstract primitive product decomposition
`ι : Fin n ≃ (Fin l → Δ)` (`2 ≤ l`, `3 ≤ |Δ|`) with prime component orbital graphs and component
order `≤ |Δ| ^ mCapExp`. -/
theorem paProductSmallCompP_complete_of_product {O : GOracle} (hO : Level0Spec O)
    (hSab : SabidussiUnique) {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops)
    (htopLen : ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ}
      {gens : List (Perm (Fin g.natDegree))},
      GoodInput g a_g ℓ_g → g.natDegree = r → 2 ≤ r →
      (ops.singleExpGalP stage nf g a_g r).run O = some gens →
      gens.length ≤ r ^ 2 + 2 ^ (2 * r))
    {mCapExp : ℕ} (hmCap : 3 ≤ mCapExp)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f)
    {l : ℕ} (hl : 2 ≤ l) {Δ : Type} [Fintype Δ] [DecidableEq Δ]
    (hm : 3 ≤ Fintype.card Δ) (ι : Fin f.natDegree ≃ (Fin l → Δ))
    {K H : Subgroup (Perm Δ)} (hKtr : IsPretransitive K Δ)
    (hbase : baseGroup K l ≤ (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom)
    (hTop : (GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom ≤ productGroup H l)
    (hprime : ∀ (c₀ : Fin l) (x₀ y₀ : Δ) (hne : x₀ ≠ y₀),
      IsPrimeGraph (PhaseA_TW_HC_CD.symOrbGraph (PhaseA_TW_HC_CD.prodCompGroup ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) x₀ y₀ hne))
    (c₀ : Fin l)
    (hsmall : Nat.card (PhaseA_TW_HC_CD.prodCompGroup ((GalLab f ℓ).map (Equiv.permCongrHom ι).toMonoidHom) c₀) ≤
      Fintype.card Δ ^ mCapExp) :
    ∃ outGens, (paProductSmallCompP ops stage nf mCapExp f a).run O = some outGens ∧
      genGroup outGens = GalLab f ℓ := by
  obtain ⟨cand, hcand, _, hm_eq, hcard_eq⟩ :=
    findCartCandsP_complete_of_product_card hO hSab hg hprim hl hm ι hKtr hbase hTop hprime
  refine paProductSmallCompP_complete hO hops htopLen hmCap hg hprim ⟨cand, hcand, ?_⟩
  rw [hcard_eq ⟨0, by have := cand.hl; omega⟩ c₀, hm_eq]
  exact hsmall

/-- Uniform polynomial cost bound for `paProductSmallCompCandP`. -/
theorem paProductSmallCompCandP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (mCapExp : ℕ) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree),
      (paProductSmallCompCandP ops stage nf mCapExp f a cand).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kst, hKst⟩ := PhaseA_TW_HC_CD.buildSliceTowerP_cost hO hA
  let B_st : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst
  have hB_st : PolyB B_st := by dsimp only [B_st]; polyB_auto
  let B_bnd : ℕ → ℕ := fun X => X ^ mCapExp
  have hB_bnd : PolyB B_bnd := by dsimp only [B_bnd]; polyB_auto
  let B_td : ℕ → ℕ := fun X => X * B_st X + X * X * B_st X + X * B_st X
  have hB_td : PolyB B_td := by dsimp only [B_td, B_st]; polyB_auto
  obtain ⟨Ks, hKs⟩ := PhaseA_TW_HC_CD.sliceLandauCompP_cost hO hA hB_st hB_bnd
  obtain ⟨Kt, hKt⟩ := paTopGalP_cost hops hB_st
  obtain ⟨Kq, hKq⟩ := paQuotientLiftP_cost hops hB_td mCapExp
  let G : ℕ → ℕ := fun X =>
    Kst * (X + 2) ^ Kst + Ks * (X + 2) ^ Ks + Kt * (X + 2) ^ Kt + Kq * (X + 2) ^ Kq + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a cand => le_trans ?_ (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl_le : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  unfold paProductSmallCompCandP
  dsimp only
  rw [Prog.cost_bind]
  have hc0 : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).cost O ≤ Kst * (X + 2) ^ Kst :=
    (hKst f a cand).1
  cases hst : (PhaseA_TW_HC_CD.buildSliceTowerP f a cand).run O with
  | none =>
    simp only [Prog.cost_pure', add_zero]
    exact hc0.trans (by dsimp only [G]; omega)
  | some st =>
    simp only [Prog.cost_bind]
    obtain ⟨-, -, htop_sz, hsl_sz, hmtop, hmfib⟩ := (hKst f a cand).2 st hst
    obtain ⟨hslp1, hslp2⟩ := paBuildSliceTowerP_slp_eq hst
    have htop_sz' : inSize st.tower.topPoly st.tower.topApprox ≤ B_st X := htop_sz
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    have hsl_sz0 : (st.tower.baseNF c₀).size + (st.tower.slicePoly c₀).size +
        approxListSize (st.tower.sliceApprox c₀) ≤ B_st X := hsl_sz c₀
    have hc1 : (PhaseA_TW_HC_CD.sliceLandauCompP f a cand st ⟨0, by have := cand.hl; omega⟩ (cand.m ^ mCapExp)).cost O ≤
        Ks * (X + 2) ^ Ks :=
      hKs f a cand st c₀ (cand.m ^ mCapExp) hsl_sz0 (Nat.pow_le_pow_left hm_le mCapExp)
    cases hslice : (PhaseA_TW_HC_CD.sliceLandauCompP f a cand st ⟨0, by have := cand.hl; omega⟩ (cand.m ^ mCapExp)).run O with
    | none =>
      simp only [Prog.cost_pure', add_zero]
      exact (Nat.add_le_add hc0 hc1).trans (by dsimp only [G]; omega)
    | some _ =>
      simp only [Prog.cost_bind]
      have hc2 : (paTopGalP ops stage nf f a cand st.tower).cost O ≤ Kt * (X + 2) ^ Kt :=
        hKt f a cand st.tower htop_sz'
      cases htop : (paTopGalP ops stage nf f a cand st.tower).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact (Nat.add_le_add hc0 (Nat.add_le_add hc1 hc2)).trans (by dsimp only [G]; omega)
      | some topGens =>
        have hsum_top : (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) ≤
            X * B_st X := by
          have h1 : (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) ≤
              cand.l * B_st X := by
            calc ∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size
                ≤ ∑ _c : Fin cand.l, B_st X := Finset.sum_le_sum fun c _ => by
                    have hle_m : (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size ≤
                        slpMeasure (st.baseSLPs c) := by
                      rw [hslp1]; exact Nat.le_add_right _ _
                    exact hle_m.trans (hmtop c)
              _ = cand.l * B_st X := by simp [Finset.card_univ]
          exact h1.trans (Nat.mul_le_mul_right _ hl_le)
        have hsum_fib : (∑ c : Fin cand.l, ∑ j : Fin cand.m,
            (coordFiberSLP cand st.tower.c₀ c (((fun _ => (1 : Perm (Fin cand.m))) c).symm j)).size) ≤
            X * X * B_st X := by
          have h1 : (∑ c : Fin cand.l, ∑ j : Fin cand.m,
              (coordFiberSLP cand st.tower.c₀ c (((fun _ => (1 : Perm (Fin cand.m))) c).symm j)).size) ≤
              cand.l * (cand.m * B_st X) := by
            calc ∑ c : Fin cand.l, ∑ j : Fin cand.m,
                  (coordFiberSLP cand st.tower.c₀ c (((fun _ => (1 : Perm (Fin cand.m))) c).symm j)).size
                ≤ ∑ c : Fin cand.l, (cand.m * B_st X) := Finset.sum_le_sum fun c _ => by
                    calc ∑ j : Fin cand.m, (coordFiberSLP cand st.tower.c₀ c j).size
                        ≤ ∑ _j : Fin cand.m, B_st X := Finset.sum_le_sum fun j _ => by
                            have hle_m : (coordFiberSLP cand st.tower.c₀ c j).size ≤
                                slpMeasure (st.fiberSLPs c j) := by
                              rw [hslp2]; exact Nat.le_add_right _ _
                            exact hle_m.trans (hmfib c j)
                      _ = cand.m * B_st X := by simp [Finset.card_univ]
              _ = cand.l * (cand.m * B_st X) := by simp [Finset.card_univ]
          exact h1.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hl_le hm_le))
        have hsum_nf : (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤ X * B_st X := by
          have h1 : (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤ cand.l * B_st X := by
            calc ∑ c : Fin cand.l, (st.tower.baseNF c).size
                ≤ ∑ _c : Fin cand.l, B_st X := Finset.sum_le_sum fun c _ => by
                    have h := hsl_sz c; exact le_trans (by omega) h
              _ = cand.l * B_st X := by simp [Finset.card_univ]
          exact h1.trans (Nat.mul_le_mul_right _ hl_le)
        have htd_sz : (∑ c : Fin cand.l, (coordTopSLP cand st.tower.c₀ st.tower.c₁ c).size) +
            (∑ c : Fin cand.l, ∑ j : Fin cand.m,
              (coordFiberSLP cand st.tower.c₀ c (((fun _ => (1 : Perm (Fin cand.m))) c).symm j)).size) +
            (∑ c : Fin cand.l, (st.tower.baseNF c).size) ≤ B_td X := by
          dsimp only [B_td]; exact Nat.add_le_add (Nat.add_le_add hsum_top hsum_fib) hsum_nf
        have hc3 : (paQuotientLiftP ops stage nf f a cand st.tower (fun _ => 1) topGens []
            (cand.m ^ mCapExp) mCapExp).cost O ≤ Kq * (X + 2) ^ Kq :=
          hKq f a cand st.tower (fun _ => 1) topGens [] (cand.m ^ mCapExp) htd_sz
        refine (Nat.add_le_add hc0 (Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3))).trans ?_
        dsimp only [G]; omega

/-- Uniform polynomial cost bound for `paProductSmallCompP`. -/
theorem paProductSmallCompP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftSpec O stage nf ops) (mCapExp : ℕ) :
    ∃ K : ℕ, ∀ f a, (paProductSmallCompP ops stage nf mCapExp f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kc, hKc⟩ := PhaseA_TW_HC_CD.coarsenCartCandsP_cost hO hA
  obtain ⟨Kp, hKp⟩ := paProductSmallCompCandP_cost hO hA hops mCapExp
  let G : ℕ → ℕ := fun X => Kc * (X + 2) ^ Kc + (Kc * (X + 2) ^ Kc) * (Kp * (X + 2) ^ Kp)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a => ?_⟩
  unfold paProductSmallCompP
  rw [Prog.cost_bind]
  obtain ⟨hc_cost, hc_len⟩ := hKc f a 3
  have hc1 : (findCartCandsP f a 3).cost O ≤ Kc * (inSize f a + 2) ^ Kc := hc_cost
  have hl1 : ((findCartCandsP f a 3).run O).length ≤ Kc * (inSize f a + 2) ^ Kc := hc_len
  have hc2 := (cost_firstSomeM_le O (paProductSmallCompCandP ops stage nf mCapExp f a)
    ((findCartCandsP f a 3).run O) fun cand _ => hKp f a cand).trans
    (Nat.mul_le_mul_right _ hl1)
  exact (Nat.add_le_add hc1 hc2).trans (hK (inSize f a))

/-- Sequential fallback combinator for two `BranchProg`s (local to `PhaseB_PA_Classical`,
independent of `Main`). -/
def paBranchOrElse (p₁ p₂ : BranchProg) : BranchProg := fun f a => do
  match ← p₁ f a with
  | some gens => pure (some gens)
  | none => p₂ f a

theorem paBranchOrElse_sound {O : GOracle} {p₁ p₂ : BranchProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hs₁ : ∀ gens, (p₁ f a).run O = some gens → genGroup gens = GalLab f ℓ)
    (hs₂ : ∀ gens, (p₂ f a).run O = some gens → genGroup gens = GalLab f ℓ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paBranchOrElse p₁ p₂ f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  unfold paBranchOrElse at hrun
  rw [Prog.run_bind] at hrun
  cases h1 : (p₁ f a).run O with
  | some g₁ =>
    rw [h1] at hrun
    simp only [Prog.run_pure', Option.some.injEq] at hrun
    subst hrun
    exact hs₁ g₁ h1
  | none =>
    rw [h1] at hrun
    exact hs₂ gens hrun

theorem paBranchOrElse_complete_left {O : GOracle} {p₁ p₂ : BranchProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (hc₁ : ∃ gens, (p₁ f a).run O = some gens) :
    ∃ gens, (paBranchOrElse p₁ p₂ f a).run O = some gens := by
  obtain ⟨gens, h1⟩ := hc₁
  refine ⟨gens, ?_⟩
  unfold paBranchOrElse
  rw [Prog.run_bind, h1, Prog.run_pure']

theorem paBranchOrElse_complete_right {O : GOracle} {p₁ p₂ : BranchProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (hc₂ : ∃ gens, (p₂ f a).run O = some gens) :
    ∃ gens, (paBranchOrElse p₁ p₂ f a).run O = some gens := by
  unfold paBranchOrElse
  rw [Prog.run_bind]
  cases h1 : (p₁ f a).run O with
  | some g₁ => exact ⟨g₁, by simp [Prog.run_pure']⟩
  | none => exact hc₂

theorem paBranchOrElse_cost {O : GOracle} {p₁ p₂ : BranchProg}
    {K₁ K₂ : ℕ}
    (hK₁ : ∀ f a, (p₁ f a).cost O ≤ K₁ * (inSize f a + 2) ^ K₁)
    (hK₂ : ∀ f a, (p₂ f a).cost O ≤ K₂ * (inSize f a + 2) ^ K₂) :
    ∃ K : ℕ, ∀ f a, (paBranchOrElse p₁ p₂ f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  let G : ℕ → ℕ := fun X => K₁ * (X + 2) ^ K₁ + K₂ * (X + 2) ^ K₂ + 1
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
  unfold paBranchOrElse
  rw [Prog.cost_bind]
  cases h1 : (p₁ f a).run O with
  | some _ =>
    simp only [Prog.cost_pure']
    have hc := hK₁ f a
    dsimp only [G]
    omega
  | none =>
    have hc := Nat.add_le_add (hK₁ f a) (hK₂ f a)
    dsimp only [G]
    omega

end SolverProofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
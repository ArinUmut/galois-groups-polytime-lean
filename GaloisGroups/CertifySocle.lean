import Mathlib
import GaloisGroups.LinkingTest

/-!
# Normal subgroups between `A_m` and `S_m` (steps of Lemma 3.5)

Let `α` be a finite set with at least five points and `A = Alt(α)`.

* `alternating_le_of_normal`: if `A ≤ H` and `K ≠ ⊥` is a subgroup of `Sym(α)` normalized by `H`,
  then `A ≤ K`. In Lemma 3.5 this gives `π_c(N) ⊇ A_m` from `1 ≠ π_c(N) ⊴ π_c(G_c) ⊇ A_m`.
* `commutator_alternating`: `[A, A] = A`.
* `alternating_le_map_commutator`: if a homomorphism `f` maps a subgroup `N` onto a group containing
  `A`, then `f([N, N])` contains `A`. In Lemma 3.5 this shows that `M = [N, N]` projects onto `A_m`
  in every coordinate.

The proofs use the simplicity of `A` (`alternatingGroup.isSimpleGroup`) and the triviality of the
centralizer of `A` in `Sym(α)` (`centralizer_alternating_trivial`).
-/

namespace GaloisGroups

open Equiv

open scoped commutatorElement

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Normal subgroups containing `Alt(α)`.** Let `|α| ≥ 5` and `Alt(α) ≤ H`. If `K ≠ ⊥` is a subgroup
of `Sym(α)` normalized by `H`, then `Alt(α) ≤ K`. -/
theorem alternating_le_of_normal (h5 : 5 ≤ Fintype.card α) {H K : Subgroup (Perm α)}
    (hAH : alternatingGroup α ≤ H) (hK : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) (hK1 : K ≠ ⊥) :
    alternatingGroup α ≤ K := by
  have : IsSimpleGroup (alternatingGroup α) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card]; exact h5)
  have hnorm : (alternatingGroup α).Normal := inferInstance
  let N : Subgroup (alternatingGroup α) := K.subgroupOf (alternatingGroup α)
  have hN : N.Normal := by
    refine ⟨fun n hn a => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hK a (hAH a.2) n hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · exfalso
    apply hK1
    rw [eq_bot_iff]
    intro k hk
    rw [Subgroup.mem_bot]
    apply centralizer_alternating_trivial (by omega)
    intro a ha
    -- the commutator `k a k⁻¹ a⁻¹` lies in `K ∩ Alt(α)`
    have hc1 : k * a * k⁻¹ * a⁻¹ ∈ K := by
      have h1 := hK a (hAH ha) k⁻¹ (K.inv_mem hk)
      have e : k * a * k⁻¹ * a⁻¹ = k * (a * k⁻¹ * a⁻¹) := by group
      rw [e]
      exact K.mul_mem hk h1
    have hc2 : k * a * k⁻¹ * a⁻¹ ∈ alternatingGroup α :=
      (alternatingGroup α).mul_mem (hnorm.conj_mem a ha k) ((alternatingGroup α).inv_mem ha)
    have hc : (⟨_, hc2⟩ : alternatingGroup α) ∈ N := by
      rw [Subgroup.mem_subgroupOf]
      exact hc1
    rw [hbot, Subgroup.mem_bot] at hc
    have hc' : k * a * k⁻¹ * a⁻¹ = 1 := congrArg Subtype.val hc
    calc k * a = (k * a * k⁻¹ * a⁻¹) * a * k := by group
      _ = a * k := by rw [hc', one_mul]
  · intro a ha
    have h1 : (⟨a, ha⟩ : alternatingGroup α) ∈ N := by
      rw [htop]
      exact Subgroup.mem_top _
    rwa [Subgroup.mem_subgroupOf] at h1

/-- `Alt(α)` is perfect for `|α| ≥ 5`. -/
theorem commutator_alternating (h5 : 5 ≤ Fintype.card α) :
    ⁅alternatingGroup α, alternatingGroup α⁆ = alternatingGroup α := by
  apply le_antisymm (Subgroup.commutator_le_left _ _)
  -- the commutator subgroup is normal in `Sym(α)` and nontrivial
  have hnorm : (⁅alternatingGroup α, alternatingGroup α⁆).Normal := inferInstance
  refine alternating_le_of_normal h5 (H := ⊤) le_top (fun h _ k hk => hnorm.conj_mem k hk h) ?_
  intro hbot
  -- then `Alt(α)` would be abelian, hence trivial, but it contains a 3-cycle
  obtain ⟨x, -, y, -, z, -, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.1 (by rw [Finset.card_univ]; omega : 2 < (Finset.univ : Finset α).card)
  have hc : swap x y * swap x z ∈ alternatingGroup α := by
    rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hxy, Perm.sign_swap hxz]
    decide
  have hcomm : ∀ t ∈ alternatingGroup α, (swap x y * swap x z) * t = t * (swap x y * swap x z) := by
    intro t ht
    have h1 : ⁅swap x y * swap x z, t⁆ ∈ ⁅alternatingGroup α, alternatingGroup α⁆ :=
      Subgroup.commutator_mem_commutator hc ht
    rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h1
    exact h1
  have h1 := centralizer_alternating_trivial (by omega) hcomm
  have h2 : (swap x y * swap x z) x = z := by
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hxz) (Ne.symm hyz)]
  rw [h1, Perm.one_apply] at h2
  exact hxz h2

/-- If `f` maps `N` onto a group containing `Alt(α)`, then `f([N, N])` contains `Alt(α)`. -/
theorem alternating_le_map_commutator (h5 : 5 ≤ Fintype.card α) {G : Type*} [Group G]
    (f : G →* Perm α) {N : Subgroup G} (hN : alternatingGroup α ≤ N.map f) :
    alternatingGroup α ≤ (⁅N, N⁆).map f := by
  rw [Subgroup.map_commutator, ← commutator_alternating h5]
  exact Subgroup.commutator_mono hN hN

end GaloisGroups

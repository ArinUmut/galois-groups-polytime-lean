import GaloisGroups.E2E.Towers.H1Layers

/-!
# Theorem 6.2 (b): `[F_S : ℚ] ≤ |W_k| = 2 ^ (2 ^ k - 1)`

Let `W = W_n` act on the leaves `Fin n → ZMod 2`. The kernel `K = ker(W_n → W_k)` of the restriction
to the top `k` levels is `truncKer n k`: the elements whose coordinate data vanish at the levels
`< k`.

* `nodeMap_eq_id`: an element whose coordinate data vanish below level `i` fixes every node of
  level `i`.
* `inv_mul_mem_truncKer_iff`: `g⁻¹ g' ∈ K` iff `g` and `g'` have the same coordinate data at the
  levels `< k`; hence `index_truncKer_le`: `[W : K] ≤ 2 ^ (2 ^ k - 1)` for `k ≤ n`.
* `truncKer_le_stabW`: if `S ⊆ {0, …, k - 1}`, then `K` fixes `b_S`, so `K ≤ H_S` and
  `index_stabW_le`: `[W : H_S] ≤ 2 ^ (2 ^ k - 1)`.
* `finrank_fieldS_le`: if `Gal(L/F) ≅ W_n` compatibly with the action on the leaves, then
  `[F_S : F] ≤ 2 ^ (2 ^ k - 1)`.
-/

namespace GaloisGroups

open Module

variable {n : ℕ}

/-- An element whose coordinate data vanish below level `i` fixes the nodes of level `i`. -/
theorem nodeMap_eq_id {m : Equiv.Perm (Fin n → ZMod 2)} (hm : IsTreeAut m) (i : Fin n)
    (h : ∀ l : Fin n, l < i → coordData m l = 0) : nodeMap m i = id := by
  funext y l
  simp only [nodeMap, below, id]
  rw [hm.apply_eq, h l.1 l.2, Pi.zero_apply, add_zero]
  simp [extBelow, l.2]

/-- `K = ker(W_n → W_k)`: the elements of `W_n` with vanishing coordinate data at the levels
`< k`. -/
def truncKer (n k : ℕ) : Subgroup (wreathW n) where
  carrier := {g | ∀ i : Fin n, (i : ℕ) < k → coordData g.1 i = 0}
  one_mem' := fun i _ => by
    funext y
    simp [coordData]
  mul_mem' := fun {g h} hg hh i hi => by
    funext y
    have e := (isTreeAut_of_mem_wreathW g.2).apply_eq (h.1 (extBelow i y)) i
    have e2 : coordData (g * h).1 i y = g.1 (h.1 (extBelow i y)) i - extBelow i y i := rfl
    rw [e2, e, hg i hi, Pi.zero_apply, add_zero]
    exact congrFun (hh i hi) y
  inv_mem' := fun {g} hg i hi => by
    funext y
    have hgt := isTreeAut_of_mem_wreathW g.2
    have hid : nodeMap g.1 i = id := nodeMap_eq_id hgt i fun l hl => hg l (by
      have : (l : ℕ) < i := hl
      omega)
    have hinv := isTreeAut_of_mem_wreathW ((wreathW n).inv_mem g.2)
    have e := hinv.apply_eq (g.1 (extBelow i y)) i
    have e1 : (g.1)⁻¹ (g.1 (extBelow i y)) = extBelow i y := Equiv.symm_apply_apply _ _
    rw [e1] at e
    have hgz : g.1 (extBelow i y) i = extBelow i y i := by
      rw [hgt.apply_eq, below_extBelow, hg i hi, Pi.zero_apply, add_zero]
    rw [hgz] at e
    have hy : below i (g.1 (extBelow i y)) = y := by
      have := congrFun hid y
      simpa [nodeMap] using this
    rw [hy] at e
    show coordData (g.1)⁻¹ i y = 0
    linear_combination -e

theorem coordData_mul_inv_mul (g g' : wreathW n) (i : Fin n) (y : {l : Fin n // l < i} → ZMod 2) :
    coordData g'.1 i y =
      coordData g.1 i (nodeMap (g⁻¹ * g').1 i y) + coordData (g⁻¹ * g').1 i y := by
  have e := (isTreeAut_of_mem_wreathW g.2).apply_eq ((g⁻¹ * g').1 (extBelow i y)) i
  have e1 : g.1 ((g⁻¹ * g').1 (extBelow i y)) = g'.1 (extBelow i y) := by
    show (g.1 * (g.1⁻¹ * g'.1)) (extBelow i y) = _
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  rw [e1] at e
  simp only [coordData, nodeMap]
  rw [e]
  simp only [coordData]
  ring

/-- `g⁻¹ g' ∈ K` iff `g` and `g'` have the same coordinate data at the levels `< k`. -/
theorem inv_mul_mem_truncKer_iff {k : ℕ} (g g' : wreathW n) :
    g⁻¹ * g' ∈ truncKer n k ↔ ∀ i : Fin n, (i : ℕ) < k → coordData g.1 i = coordData g'.1 i := by
  have hm := isTreeAut_of_mem_wreathW (g⁻¹ * g').2
  constructor
  · intro h i hi
    have hid : nodeMap (g⁻¹ * g').1 i = id := nodeMap_eq_id hm i fun l hl => h l (by
      have : (l : ℕ) < i := hl
      omega)
    funext y
    rw [coordData_mul_inv_mul g g' i y, hid, h i hi]
    simp
  · intro h
    have key : ∀ i : ℕ, ∀ hi : i < n, i < k → coordData (g⁻¹ * g').1 ⟨i, hi⟩ = 0 := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi hik
        have hid : nodeMap (g⁻¹ * g').1 ⟨i, hi⟩ = id := nodeMap_eq_id hm _ fun l hl =>
          ih l.1 hl l.2 (by
            have : (l : ℕ) < i := hl
            omega)
        funext y
        have := coordData_mul_inv_mul g g' ⟨i, hi⟩ y
        rw [hid, ← h ⟨i, hi⟩ hik, id_eq] at this
        simp only [Pi.zero_apply]
        linear_combination -this
    exact fun i hi => key i.1 i.2 hi

theorem sum_two_pow_subtype_lt {k : ℕ} (hk : k ≤ n) :
    ∑ i : {i : Fin n // (i : ℕ) < k}, 2 ^ ((i.1 : Fin n) : ℕ) = 2 ^ k - 1 := by
  classical
  have h1 : ∑ i : {i : Fin n // (i : ℕ) < k}, 2 ^ ((i.1 : Fin n) : ℕ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), 2 ^ (i : ℕ) :=
    (Finset.sum_subtype _ (fun i => by simp) (fun i : Fin n => 2 ^ (i : ℕ))).symm
  have h2 : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map Fin.valEmbedding =
      Finset.range k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hm
      exact ⟨⟨m, by omega⟩, hm, rfl⟩
  have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), 2 ^ (i : ℕ) =
      ∑ m ∈ Finset.range k, 2 ^ m := by
    rw [← h2, Finset.sum_map]
    rfl
  have h4 := sum_range_two_pow_add_one k
  omega

/-- **`[W_n : K] ≤ |W_k| = 2 ^ (2 ^ k - 1)`.** -/
theorem index_truncKer_le {k : ℕ} (hk : k ≤ n) : (truncKer n k).index ≤ 2 ^ (2 ^ k - 1) := by
  classical
  let T : wreathW n → ∀ i : {i : Fin n // (i : ℕ) < k},
      ({l : Fin n // l < i.1} → ZMod 2) → ZMod 2 := fun g i => coordData g.1 i.1
  have hwd : ∀ a b : wreathW n, a⁻¹ * b ∈ truncKer n k → T a = T b := fun a b hab => by
    funext i
    exact (inv_mul_mem_truncKer_iff a b).mp hab i.1 i.2
  let Φ : wreathW n ⧸ truncKer n k → ∀ i : {i : Fin n // (i : ℕ) < k},
      ({l : Fin n // l < i.1} → ZMod 2) → ZMod 2 :=
    Quotient.lift T fun a b hab => hwd a b (QuotientGroup.leftRel_apply.mp hab)
  have hinj : Function.Injective Φ := by
    intro q₁ q₂
    induction q₁ using QuotientGroup.induction_on with
    | H a =>
      induction q₂ using QuotientGroup.induction_on with
      | H b =>
        intro hab
        apply QuotientGroup.eq.mpr
        exact (inv_mul_mem_truncKer_iff a b).mpr fun i hi => congrFun hab ⟨i, hi⟩
  rw [Subgroup.index]
  refine (Nat.card_le_card_of_injective Φ hinj).trans (le_of_eq ?_)
  rw [Nat.card_pi]
  simp_rw [Nat.card_fun, Nat.card_zmod, card_subtype_lt_fin]
  rw [Finset.prod_pow_eq_pow_sum, sum_two_pow_subtype_lt hk]

/-- The stabilizer `H_S` of `b_S` in `W_n`. -/
def stabW (S : Finset (Fin n)) : Subgroup (wreathW n) where
  carrier := {g | ∀ x, bmono S (g.1 x) = bmono S x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh x => by
    show bmono S (g.1 (h.1 x)) = bmono S x
    rw [hg, hh]
  inv_mem' := fun {g} hg x => by
    have := hg ((g⁻¹ : wreathW n).1 x)
    have e : g.1 ((g⁻¹ : wreathW n).1 x) = x := by
      show (g.1 * g.1⁻¹) x = x
      rw [mul_inv_cancel, Equiv.Perm.one_apply]
    rw [e] at this
    exact this.symm

/-- **`K ≤ H_S`** when `S ⊆ {0, …, k - 1}`. -/
theorem truncKer_le_stabW {k : ℕ} {S : Finset (Fin n)} (hS : ∀ l ∈ S, (l : ℕ) < k) :
    truncKer n k ≤ stabW S := by
  intro g hg x
  simp only [bmono]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [(isTreeAut_of_mem_wreathW g.2).apply_eq, hg l (hS l hl), Pi.zero_apply, add_zero]

/-- **`[W_n : H_S] ≤ 2 ^ (2 ^ k - 1)`** when `S ⊆ {0, …, k - 1}` and `k ≤ n`. -/
theorem index_stabW_le {k : ℕ} (hk : k ≤ n) {S : Finset (Fin n)} (hS : ∀ l ∈ S, (l : ℕ) < k) :
    (stabW S).index ≤ 2 ^ (2 ^ k - 1) :=
  (Subgroup.index_antitone (truncKer_le_stabW hS)).trans (index_truncKer_le hk)

section Field

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [MulAction (L ≃ₐ[F] L) (Fin n → ZMod 2)]

/-- `[F_S : F] = [Gal(L/F) : H_S]`. -/
theorem finrank_fieldS_eq_index (S : Finset (Fin n)) :
    finrank F (fieldS (F := F) (L := L) S) = (stabS (F := F) (L := L) S).index := by
  have h1 := Module.finrank_mul_finrank F (fieldS (F := F) (L := L) S) L
  rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank F L,
    ← (stabS (F := F) (L := L) S).card_mul_index] at h1
  have hpos : 0 < Nat.card (stabS (F := F) (L := L) S) := Nat.card_pos
  rw [mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

/-- **Theorem 6.2 (b), degree bound.** If `e : Gal(L/F) ≃* W_n` is compatible with the action on
the leaves, `S ⊆ {0, …, k - 1}` and `k ≤ n`, then `[F_S : F] ≤ |W_k| = 2 ^ (2 ^ k - 1)`. -/
theorem finrank_fieldS_le (e : (L ≃ₐ[F] L) ≃* wreathW n)
    (he : ∀ (g : L ≃ₐ[F] L) x, (e g).1 x = g • x) {k : ℕ} (hk : k ≤ n) {S : Finset (Fin n)}
    (hS : ∀ l ∈ S, (l : ℕ) < k) : finrank F (fieldS (F := F) (L := L) S) ≤ 2 ^ (2 ^ k - 1) := by
  have hcomap : stabS (F := F) (L := L) S = (stabW S).comap e.toMonoidHom := by
    ext g
    simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    show (∀ x, bmono S (g • x) = bmono S x) ↔ ∀ x, bmono S ((e g).1 x) = bmono S x
    simp only [he]
  rw [finrank_fieldS_eq_index, hcomap, Subgroup.index_comap_of_surjective _ e.surjective]
  exact index_stabW_le hk hS

end Field

end GaloisGroups

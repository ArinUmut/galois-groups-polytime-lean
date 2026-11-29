import Mathlib
import GaloisGroups.E2E.Interface.Literature

/-!
# Tools for the three-transitive branch (WP-3)

* `tripleEmb`, `three_trans_apply`, `isThreeTrans_of_forall`: `3`-transitivity of a subgroup of
  `Perm Ω` (Mathlib's `IsMultiplyPretransitive G Ω 3`) in elementwise form, and back.
* `two_trans_apply`: `2`-transitivity of a `3`-transitive group.
* `descFactorial_le_card`: a `3`-transitive group of degree `n ≥ 3` has order at least
  `n (n - 1) (n - 2)`.
* `sign_of_sq_eq_one`: an involution with `2k` moved points has sign `(-1)^k`.
-/

namespace GaloisGroups.E2E

open Equiv MulAction Finset

section Transitivity

variable {Ω : Type*}

/-- The injective triple `(x, y, z)`. -/
def tripleEmb (x y z : Ω) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : Fin 3 ↪ Ω :=
  ⟨![x, y, z], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

@[simp] theorem tripleEmb_zero (x y z : Ω) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    tripleEmb x y z hxy hyz hxz 0 = x := rfl

@[simp] theorem tripleEmb_one (x y z : Ω) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    tripleEmb x y z hxy hyz hxz 1 = y := rfl

@[simp] theorem tripleEmb_two (x y z : Ω) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    tripleEmb x y z hxy hyz hxz 2 = z := rfl

theorem subgroup_smul_emb_apply {G : Subgroup (Perm Ω)} (g : G) {k : ℕ} (x : Fin k ↪ Ω)
    (i : Fin k) : (g • x) i = (g : Perm Ω) (x i) := rfl

/-- Elementwise form of `3`-transitivity. -/
theorem three_trans_apply {G : Subgroup (Perm Ω)} (h : IsMultiplyPretransitive G Ω 3)
    {x y z x' y' z' : Ω} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hxy' : x' ≠ y')
    (hyz' : y' ≠ z') (hxz' : x' ≠ z') :
    ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z' := by
  obtain ⟨g, hg⟩ := h.exists_smul_eq (tripleEmb x y z hxy hyz hxz) (tripleEmb x' y' z' hxy' hyz' hxz')
  refine ⟨g, g.2, ?_, ?_, ?_⟩
  · have := congrArg (fun e : Fin 3 ↪ Ω => e 0) hg
    simpa [subgroup_smul_emb_apply, Subgroup.smul_def, Perm.smul_def] using this
  · have := congrArg (fun e : Fin 3 ↪ Ω => e 1) hg
    simpa [subgroup_smul_emb_apply, Subgroup.smul_def, Perm.smul_def] using this
  · have := congrArg (fun e : Fin 3 ↪ Ω => e 2) hg
    simpa [subgroup_smul_emb_apply, Subgroup.smul_def, Perm.smul_def] using this

/-- The elementwise form implies `3`-transitivity. -/
theorem isThreeTrans_of_forall {G : Subgroup (Perm Ω)}
    (h : ∀ x y z x' y' z' : Ω, x ≠ y → y ≠ z → x ≠ z → x' ≠ y' → y' ≠ z' → x' ≠ z' →
      ∃ g ∈ G, g x = x' ∧ g y = y' ∧ g z = z') :
    IsMultiplyPretransitive G Ω 3 := by
  refine ⟨fun e e' => ?_⟩
  have d : ∀ e : Fin 3 ↪ Ω, ∀ i j : Fin 3, i ≠ j → e i ≠ e j := fun e i j hij h =>
    hij (e.injective h)
  obtain ⟨g, hg, h0, h1, h2⟩ := h (e 0) (e 1) (e 2) (e' 0) (e' 1) (e' 2)
    (d e 0 1 (by decide)) (d e 1 2 (by decide)) (d e 0 2 (by decide))
    (d e' 0 1 (by decide)) (d e' 1 2 (by decide)) (d e' 0 2 (by decide))
  refine ⟨⟨g, hg⟩, ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A `3`-transitive group on at least three points is `2`-transitive. -/
theorem two_of_three [Finite Ω] {G : Subgroup (Perm Ω)} (h : IsMultiplyPretransitive G Ω 3)
    (hn : 3 ≤ Nat.card Ω) : IsMultiplyPretransitive G Ω 2 :=
  @isMultiplyPretransitive_of_le G Ω _ _ 2 3 h (by norm_num) hn _

/-- The injective pair `(x, y)`. -/
def pairEmb (x y : Ω) (hxy : x ≠ y) : Fin 2 ↪ Ω :=
  ⟨![x, y], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

@[simp] theorem pairEmb_zero (x y : Ω) (hxy : x ≠ y) : pairEmb x y hxy 0 = x := rfl

@[simp] theorem pairEmb_one (x y : Ω) (hxy : x ≠ y) : pairEmb x y hxy 1 = y := rfl

/-- Elementwise form of `2`-transitivity. -/
theorem two_trans_apply {G : Subgroup (Perm Ω)} (h : IsMultiplyPretransitive G Ω 2)
    {x y x' y' : Ω} (hxy : x ≠ y) (hxy' : x' ≠ y') : ∃ g ∈ G, g x = x' ∧ g y = y' := by
  obtain ⟨g, hg⟩ := h.exists_smul_eq (pairEmb x y hxy) (pairEmb x' y' hxy')
  refine ⟨g, g.2, ?_, ?_⟩
  · have := congrArg (fun e : Fin 2 ↪ Ω => e 0) hg
    simpa [subgroup_smul_emb_apply, Subgroup.smul_def, Perm.smul_def] using this
  · have := congrArg (fun e : Fin 2 ↪ Ω => e 1) hg
    simpa [subgroup_smul_emb_apply, Subgroup.smul_def, Perm.smul_def] using this

/-- A `3`-transitive group of degree `n ≥ 3` has order at least `n (n - 1) (n - 2)`: it maps onto
the injective triples. -/
theorem descFactorial_le_card [Fintype Ω] {G : Subgroup (Perm Ω)}
    (h : IsMultiplyPretransitive G Ω 3) (hn : 3 ≤ Fintype.card Ω) :
    (Fintype.card Ω).descFactorial 3 ≤ Nat.card G := by
  classical
  have hne : Nonempty (Fin 3 ↪ Ω) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hn)
  obtain ⟨x₀⟩ := hne
  have hsurj : Function.Surjective fun g : G => g • x₀ := fun y => h.exists_smul_eq x₀ y
  have := Nat.card_le_card_of_surjective _ hsurj
  rwa [Nat.card_eq_fintype_card (α := Fin 3 ↪ Ω), Fintype.card_embedding_eq, Fintype.card_fin]
    at this

end Transitivity

section Sign

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Sign of an involution**: if `σ² = 1` moves `2k` points, `sign σ = (-1)^k`. -/
theorem sign_of_sq_eq_one {σ : Perm α} (h : σ ^ 2 = 1) :
    Perm.sign σ = (-1) ^ (#σ.support / 2) := by
  obtain ⟨c, hc⟩ : ∃ c, σ.cycleType = Multiset.replicate c 2 :=
    ⟨_, Perm.cycleType_of_pow_prime_eq_one (p := 2) h⟩
  rw [Perm.sign_of_cycleType, ← Perm.sum_cycleType, hc, Multiset.sum_replicate,
    Multiset.card_replicate, smul_eq_mul, show c * 2 / 2 = c by omega, pow_add, pow_mul,
    Int.units_sq, one_mul]

theorem support_eq_filter (σ : Perm α) : σ.support = univ.filter fun x => σ x ≠ x := by
  ext x
  simp

end Sign

end GaloisGroups.E2E

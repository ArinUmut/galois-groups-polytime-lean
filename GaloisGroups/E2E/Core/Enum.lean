import Mathlib
import GaloisGroups.E2E.Core.TupleExpr

/-!
# Computable enumerations

* `injLists t n`: the duplicate-free lists of length `t` over `Fin n`, built by recursion
  (`mem_injLists`, `nodup_injLists`).
* `tupleList t n`: all injective tuples `Fin t ↪ Fin n`, without duplicates (`nodup_tupleList`,
  `mem_tupleList`, `length_tupleList`, `coe_tupleList`, `prod_map_tupleList`).
* `above i`: the labels `j > i` in increasing order (`length_above_le`, `prod_above`).

These replace `Finset.toList`, which has no code.
-/

namespace GaloisGroups.E2E.Core

/-- The duplicate-free lists of length `t` over `Fin n`. -/
def injLists : ℕ → (n : ℕ) → List (List (Fin n))
  | 0, _ => [[]]
  | t + 1, n => (injLists t n).flatMap fun l =>
      ((List.finRange n).filter fun j => decide (j ∉ l)).map fun j => j :: l

theorem mem_injLists {n : ℕ} : ∀ {t : ℕ} {l : List (Fin n)},
    l ∈ injLists t n ↔ l.length = t ∧ l.Nodup
  | 0, l => by
    simp only [injLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, List.nodup_nil⟩
    · exact fun h => h.1
  | t + 1, l => by
    simp only [injLists, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨l', hl', j, hj, rfl⟩
      obtain ⟨h1, h2⟩ := mem_injLists.1 hl'
      exact ⟨by simp [h1], List.nodup_cons.2 ⟨hj, h2⟩⟩
    · rintro ⟨hlen, hnd⟩
      match l, hlen, hnd with
      | j :: l', hlen, hnd =>
        obtain ⟨hj, hnd'⟩ := List.nodup_cons.1 hnd
        exact ⟨l', mem_injLists.2 ⟨by simpa using hlen, hnd'⟩, j, hj, rfl⟩

theorem nodup_injLists {n : ℕ} : ∀ t : ℕ, (injLists t n).Nodup
  | 0 => List.nodup_singleton _
  | t + 1 => by
    rw [injLists, List.nodup_flatMap]
    refine ⟨fun l _ => ?_, ?_⟩
    · exact ((List.nodup_finRange n).filter _).map fun a b h => (List.cons_eq_cons.1 h).1
    · refine (nodup_injLists t).imp fun {l₁ l₂} hne => ?_
      change List.Disjoint _ _
      rw [List.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx1
      obtain ⟨k, -, hk⟩ := List.mem_map.1 hx2
      exact hne (List.cons_eq_cons.1 hk).2.symm

/-- The injective tuple with value list `l`. -/
def listEmb {t n : ℕ} (l : List (Fin n)) (h : l.length = t ∧ l.Nodup) : Fin t ↪ Fin n :=
  ⟨fun i => l.get (i.cast h.1.symm), fun i j hij => by
    have := (List.Nodup.get_inj_iff h.2).1 hij
    ext
    simpa using congrArg Fin.val this⟩

/-- **All injective tuples**, computably. -/
def tupleList (t n : ℕ) : List (Fin t ↪ Fin n) :=
  (injLists t n).pmap listEmb fun _ hl => mem_injLists.1 hl

theorem mem_tupleList {t n : ℕ} (x : Fin t ↪ Fin n) : x ∈ tupleList t n := by
  rw [tupleList, List.mem_pmap]
  have hl : (List.ofFn x).length = t ∧ (List.ofFn x).Nodup :=
    ⟨List.length_ofFn, List.nodup_ofFn.2 x.injective⟩
  refine ⟨List.ofFn x, mem_injLists.2 hl, ?_⟩
  ext i
  simp [listEmb]

theorem nodup_tupleList (t n : ℕ) : (tupleList t n).Nodup := by
  refine (nodup_injLists t).pmap fun l₁ h₁' l₂ h₂' he => ?_
  refine List.ext_get (by rw [h₁'.1, h₂'.1]) fun i hi1 hi2 => ?_
  have := DFunLike.congr_fun he ⟨i, by rw [← h₁'.1]; exact hi1⟩
  simpa [listEmb] using this

theorem coe_tupleList (t n : ℕ) :
    ((tupleList t n : List (Fin t ↪ Fin n)) : Multiset (Fin t ↪ Fin n)) = Finset.univ.val := by
  have h := Finset.eq_univ_of_forall
    (s := ⟨(↑(tupleList t n) : Multiset (Fin t ↪ Fin n)), Multiset.coe_nodup.2 (nodup_tupleList t n)⟩)
    fun x => mem_tupleList x
  exact congrArg Finset.val h

theorem length_tupleList (t n : ℕ) :
    (tupleList t n).length = Fintype.card (Fin t ↪ Fin n) := by
  rw [← Multiset.coe_card, coe_tupleList]
  rfl

theorem prod_map_tupleList {M : Type*} [CommMonoid M] (t n : ℕ) (g : (Fin t ↪ Fin n) → M) :
    ((tupleList t n).map g).prod = ∏ x, g x := by
  rw [Finset.prod_eq_multiset_prod, ← coe_tupleList, Multiset.map_coe, Multiset.prod_coe]

/-- The labels `j > i`. -/
def above {n : ℕ} (i : Fin n) : List (Fin n) := (List.finRange n).filter fun j => decide (i < j)

theorem length_above_le {n : ℕ} (i : Fin n) : (above i).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem prod_above {M : Type*} [CommMonoid M] {n : ℕ} (i : Fin n) (g : Fin n → M) :
    ((above i).map g).prod = ∏ j ∈ Finset.Ioi i, g j := by
  have hnd : (above i).Nodup := (List.nodup_finRange n).filter _
  rw [← List.prod_toFinset g hnd]
  congr 1
  ext j
  simp [above]

end GaloisGroups.E2E.Core

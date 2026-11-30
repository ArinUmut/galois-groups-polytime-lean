import GaloisGroups.E2E.Geometry.Coordinates

/-!
# Computable joins, meets and spans (computable layer, step 2)

For a Boolean line relation `Lb : Fin n → Fin n → Fin n → Bool` and `L := fun x y z => Lb x y z = true`:

* `OnJb Lb a b z`: the computable `OnJ L a b z` (`OnJb_iff`);
* `uchooseC P dflt`: the unique `z` with `P z`, else `dflt` (a filter over `Fin n`), equal to
  `uchoose` (`uchooseC_eq`);
* `meetC Lb a b c d e`: the unique common point of two joins, equal to `meet` (`meetC_eq`);
* `spanC Lb S`: `n` rounds of closure under joins, equal to `spanL` (`spanC_eq`).

Uncharged local work: `uchooseC`, `meetC`: one pass over `Fin n`; `spanStep`: `n³` join tests;
`spanC`: `n` rounds of `spanStep`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups

variable {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool)

/-- The relation `L` of a Boolean line relation. -/
abbrev LR : Fin n → Fin n → Fin n → Prop := fun x y z => Lb x y z = true

/-- The computable join test. -/
def OnJb (a b z : Fin n) : Bool :=
  decide (z = a ∨ z = b ∨ (a ≠ b ∧ Lb a b z = true))

theorem OnJb_iff (a b z : Fin n) : OnJb Lb a b z = true ↔ OnJ (LR Lb) a b z := by
  simp [OnJb, OnJ, LR]

/-- The computable `uchoose`. -/
def uchooseC (P : Fin n → Bool) (dflt : Fin n) : Fin n :=
  match (List.finRange n).filter P with
  | [z] => z
  | _ => dflt

theorem uchooseC_eq {P : Fin n → Prop} (Pb : Fin n → Bool)
    (hP : ∀ z, Pb z = true ↔ P z) (dflt : Fin n) : uchooseC Pb dflt = uchoose P dflt := by
  classical
  have hmem : ∀ z, z ∈ (List.finRange n).filter Pb ↔ P z := fun z => by
    simp [List.mem_filter, hP]
  by_cases hu : ∃! z, P z
  · obtain ⟨z, hz, huniq⟩ := hu
    have hl : (List.finRange n).filter Pb = [z] :=
      by
        rcases hl' : (List.finRange n).filter Pb with _ | ⟨a, t⟩
        · exfalso; have := (hmem z).2 hz; rw [hl'] at this; simp at this
        · have hnd : ((List.finRange n).filter Pb).Nodup := (List.nodup_finRange n).filter _
          rw [hl'] at hnd
          have ha : a = z := huniq a ((hmem a).1 (by rw [hl']; simp))
          have ht : t = [] := by
            rcases t with _ | ⟨b, t'⟩
            · rfl
            · exfalso
              have hb : b = z := huniq b ((hmem b).1 (by rw [hl']; simp))
              rw [List.nodup_cons] at hnd
              exact hnd.1 (by rw [ha, ← hb]; simp)
          rw [ht, ha]
    rw [uchoose_eq hz huniq, uchooseC, hl]
  · rw [uchoose, dif_neg hu, uchooseC]
    rcases h : (List.finRange n).filter Pb with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · exfalso; apply hu
      have ha : P a := (hmem a).1 (by rw [h]; simp)
      refine ⟨a, ha, fun w hw => ?_⟩
      have := (hmem w).2 hw
      rw [h] at this
      simpa using this
    · rfl

/-- The computable meet. -/
def meetC (a b c d e : Fin n) : Fin n :=
  uchooseC (fun z => OnJb Lb a b z && OnJb Lb c d z) e

theorem meetC_eq (a b c d e : Fin n) : meetC Lb a b c d e = meet (LR Lb) a b c d e := by
  classical
  unfold meetC meet
  have := uchooseC_eq (P := fun z => OnJ (LR Lb) a b z ∧ OnJ (LR Lb) c d z)
    (fun z => OnJb Lb a b z && OnJb Lb c d z)
    (fun z => by simp only [Bool.and_eq_true, OnJb_iff]) e
  rw [this]
  unfold uchoose
  rfl

/-- One round of closure under joins. -/
def spanStep (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun z => ∃ a ∈ S, ∃ b ∈ S, OnJb Lb a b z = true

/-- The computable span: `n` rounds of closure. -/
def spanC (S : Finset (Fin n)) : Finset (Fin n) := (spanStep Lb)^[n] S

theorem subset_spanStep (S : Finset (Fin n)) : S ⊆ spanStep Lb S := Finset.subset_union_left

theorem iter_subset_spanL (S : Finset (Fin n)) (k : ℕ) :
    ((spanStep Lb)^[k] S : Set (Fin n)) ⊆ spanL (LR Lb) (S : Set (Fin n)) := by
  induction k with
  | zero => exact subset_spanL _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro z hz
    simp only [spanStep, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_union, Finset.mem_coe] at hz
    rcases hz with hz | ⟨a, ha, b, hb, hz⟩
    · exact ih hz
    · exact spanL_closed _ a (ih ha) b (ih hb) z ((OnJb_iff Lb a b z).1 hz)

theorem iter_mono (S : Finset (Fin n)) : Monotone fun k => (spanStep Lb)^[k] S := by
  apply monotone_nat_of_le_succ
  intro k
  show (spanStep Lb)^[k] S ⊆ (spanStep Lb)^[k + 1] S
  rw [Function.iterate_succ_apply']
  exact subset_spanStep Lb _

theorem spanC_stable (S : Finset (Fin n)) : spanStep Lb (spanC Lb S) = spanC Lb S := by
  unfold spanC
  set f := spanStep Lb with hf
  have hex : ∃ j ≤ n, f^[j + 1] S = f^[j] S := by
    by_contra h
    push Not at h
    have hlt : ∀ k ≤ n + 1, k ≤ (f^[k] S).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have hstrict : f^[k] S ⊂ f^[k + 1] S :=
          lt_of_le_of_ne (iter_mono Lb S (Nat.le_succ k)) (fun heq => h k (by omega) heq.symm)
        have := Finset.card_lt_card hstrict
        omega
    have h1 := hlt (n + 1) le_rfl
    have h2 := Finset.card_le_univ (f^[n + 1] S)
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨j, hj, hfix⟩ := hex
  have hall : ∀ m, f^[j + m] S = f^[j] S := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [← add_assoc, Function.iterate_succ_apply', ihm]
      rw [← Function.iterate_succ_apply' f j S]; exact hfix
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have e1 : f^[n] S = f^[j] S := by
    have := hall m
    rwa [← hm] at this
  have e2 : f^[n + 1] S = f^[j] S := by
    have := hall (m + 1)
    rwa [show j + (m + 1) = n + 1 by omega] at this
  rw [← Function.iterate_succ_apply' f n S, e2, e1]

theorem spanC_eq (S : Finset (Fin n)) :
    spanL (LR Lb) (S : Set (Fin n)) = (spanC Lb S : Set (Fin n)) := by
  apply Set.Subset.antisymm
  · apply spanL_min
    · exact (iter_mono Lb S (Nat.zero_le n) : S ⊆ _)
    · intro a ha b hb z hz
      have hz' : z ∈ spanStep Lb (spanC Lb S) :=
        Finset.mem_union_right _ (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨a, ha, b, hb, (OnJb_iff Lb a b z).2 hz⟩)
      rw [Finset.mem_coe, ← spanC_stable Lb S]
      exact hz'
  · exact iter_subset_spanL Lb S n

end GaloisGroups.E2E.Geometry

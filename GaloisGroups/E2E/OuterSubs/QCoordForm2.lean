import GaloisGroups.E2E.OuterSubs.QCoordBil
import GaloisGroups.E2E.OuterSubs.QCoordMain

/-!
# Family (Q): the bilinear form from the completion relation

The completion test gives the pairing of the difference space without any 3-set orbit data:
`Rv x + Rv z + Rv o ∈ Ω^ε` exactly when `B (Rv x + Rv o) (Rv z + Rv o) = 0`, because
`Q₀ (Rv x + Rv z + Rv o) = c + B (Rv x + Rv o) (Rv z + Rv o)`.

* `bf`: the pairing `B (Rv x + Rv o) (Rv z + Rv o)`, one completion search per entry.
* `bf_spec_all`: it is that pairing, for all labels.
* `pqBf_spec`: the pairing of two differences, four additions.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QF2

open QBil

variable {n d : ℕ}

/-- `Q₀ (a + b + o) + Q₀ a + Q₀ b + Q₀ o = B (a + o) (b + o)`. -/
theorem q0_polar_three (a b o : V2 d) :
    Q0 d (a + b + o) + Q0 d a + Q0 d b + Q0 d o = stdSympF2 d (a + o) (b + o) := by
  simp only [Q0, stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize a.1 i = A1
  generalize a.2 i = A2
  generalize b.1 i = B1
  generalize b.2 i = B2
  generalize o.1 i = O1
  generalize o.2 i = O2
  revert A1 A2 B1 B2 O1 O2
  decide

/-- The pairing `B (Rv x + Rv o) (Rv z + Rv o)`, read off the completion relation. -/
def bf (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o x z : Fin n) : ZMod 2 :=
  if x = o ∨ z = o ∨ x = z then 0
  else if (List.finRange n).any (fun s => cp x z o s) then 0 else 1

/-- **The completion relation gives the pairing of the difference space.** -/
theorem bf_spec_all {R : Fin n → V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (o x z : Fin n) :
    bf cp o x z = stdSympF2 d (R x + R o) (R z + R o) := by
  classical
  have hRx : Q0 d (R x) = c := (himg (R x)).1 ⟨x, rfl⟩
  have hRz : Q0 d (R z) = c := (himg (R z)).1 ⟨z, rfl⟩
  have hRo : Q0 d (R o) = c := (himg (R o)).1 ⟨o, rfl⟩
  have hQ : Q0 d (R x + R z + R o) = c + stdSympF2 d (R x + R o) (R z + R o) := by
    have h := q0_polar_three (R x) (R z) (R o)
    rw [hRx, hRz, hRo] at h
    generalize c = c0 at h ⊢
    generalize stdSympF2 d (R x + R o) (R z + R o) = q at h ⊢
    generalize Q0 d (R x + R z + R o) = w at h ⊢
    revert c0 q w
    decide
  unfold bf
  by_cases hx : x = o
  · rw [if_pos (Or.inl hx), hx, add_self_V2, B_zero_left]
  by_cases hz : z = o
  · rw [if_pos (Or.inr (Or.inl hz)), hz, add_self_V2, B_zero_right]
  by_cases hxz : x = z
  · rw [if_pos (Or.inr (Or.inr hxz)), hxz, B_self]
  · rw [if_neg (by tauto)]
    have hkey : ((List.finRange n).any (fun s => cp x z o s)) = true ↔
        stdSympF2 d (R x + R o) (R z + R o) = 0 := by
      rw [List.any_eq_true]
      constructor
      · rintro ⟨s, -, hs⟩
        obtain ⟨-, -, hxs, -, hzs, hos, h1⟩ := (hcp x z o s).1 hs
        have h2 : Q0 d (R s) = c := (himg (R s)).1 ⟨s, rfl⟩
        rw [h1, hQ] at h2
        have h3 : c + stdSympF2 d (R x + R o) (R z + R o) = c + 0 := by
          rw [add_zero]; exact h2
        exact add_left_cancel h3
      · intro hB
        have h2 : Q0 d (R x + R z + R o) = c := by
          rw [hQ, hB, add_zero]
        obtain ⟨s, hs⟩ := (himg _).2 h2
        have hneq : x ≠ s ∧ z ≠ s ∧ o ≠ s := by
          have hR' : R s = R x + R z + R o := hs
          refine ⟨?_, ?_, ?_⟩
          · intro h
            apply hz
            have h1 : R x + 0 = R x + (R z + R o) := by
              rw [add_zero]
              calc R x = R s := by rw [h]
                _ = R x + R z + R o := hR'
                _ = R x + (R z + R o) := by abel
            have h2 : (0 : V2 d) = R z + R o := add_left_cancel h1
            exact hR (eq_of_add_eq_zero_V2 h2.symm)
          · intro h
            apply hx
            have h1 : R z + 0 = R z + (R x + R o) := by
              rw [add_zero]
              calc R z = R s := by rw [h]
                _ = R x + R z + R o := hR'
                _ = R z + (R x + R o) := by abel
            have h2 : (0 : V2 d) = R x + R o := add_left_cancel h1
            exact hR (eq_of_add_eq_zero_V2 h2.symm)
          · intro h
            apply hxz
            have h1 : R o + 0 = R o + (R x + R z) := by
              rw [add_zero]
              calc R o = R s := by rw [h]
                _ = R x + R z + R o := hR'
                _ = R o + (R x + R z) := by abel
            have h2 : (0 : V2 d) = R x + R z := add_left_cancel h1
            exact hR (eq_of_add_eq_zero_V2 h2.symm)
        exact ⟨s, List.mem_finRange s, (hcp x z o s).2
          ⟨hxz, hx, hneq.1, hz, hneq.2.1, hneq.2.2, hs⟩⟩
    by_cases hB : stdSympF2 d (R x + R o) (R z + R o) = 0
    · rw [if_pos (hkey.2 hB), hB]
    · rw [if_neg (fun hc => hB (hkey.1 hc))]
      rcases zmod2_cases (stdSympF2 d (R x + R o) (R z + R o)) with h0 | h1
      · exact absurd h0 hB
      · exact h1.symm

/-- The pairing of two differences, from `bf`. -/
theorem pqBf_spec {R : Fin n → V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (o : Fin n) (p q : Fin n × Fin n) :
    pqB (bf cp o) p q = stdSympF2 d (R p.1 + R p.2) (R q.1 + R q.2) := by
  have h := fun x z => bf_spec_all (R := R) hR hcp himg o x z
  unfold pqB
  rw [h p.1 q.1, h p.1 q.2, h p.2 q.1, h p.2 q.2]
  exact pqB_key (R p.1) (R p.2) (R q.1) (R q.2) (R o)

end QF2

end GaloisGroups.E2E.OuterSubs

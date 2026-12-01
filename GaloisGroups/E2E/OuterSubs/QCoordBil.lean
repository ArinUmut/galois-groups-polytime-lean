import GaloisGroups.E2E.OuterSubs.QCoordForm
import GaloisGroups.E2E.Geometry.CompLine

/-!
# Family (Q): the bilinear form read off the 3-set orbits, and difference realization

The 3-set orbit `T₀` of the triples with `β = 0` gives the orthogonality relation of the difference
space:

* `bformOf O3 T₀ o x z = B (Rv x + Rv o) (Rv z + Rv o)` (`bformOf_spec`), using the base-point
  independence of `β`;
* `pqB` extends it to all pairs: `pqB p q = B (Rv p.1 + Rv p.2) (Rv q.1 + Rv q.2)`
  (`pqB_spec`), by bilinearity;
* `diff_realize`: every nonzero vector of `V` is the difference of two distinct points of the
  quadric `{Q₀ = c}`, using the counting lemma `exists_one`.

Uncharged local work: `bformOf` is one `inOrb` test per entry, `pqB` four additions.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QBil

variable {n d : ℕ}

/-- The pairing `B (Rv x + Rv o) (Rv z + Rv o)` of the difference space, read off the 3-set orbit
`T₀` of the triples with `β = 0`. -/
def bformOf (O3 : List (List (Finset (Fin n)))) (T0 : Finset (Fin n)) (o : Fin n)
    (x z : Fin n) : ZMod 2 :=
  if x = o ∨ z = o ∨ x = z then 0
  else if inOrb O3 T0 {o, x, z} = true then 0 else 1

/-- **The 3-set orbit gives the pairing of the difference space.**  If `T₀` is the orbit of the
triples with `β = 0`, then `bformOf` is `B (Rv x + Rv o) (Rv z + Rv o)`. -/
theorem bformOf_spec {R : Fin n → V2 d} {O3 : List (List (Finset (Fin n)))}
    {T0 : Finset (Fin n)} {o : Fin n}
    (hT0 : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      (inOrb O3 T0 {a, b, c} = true ↔ stdSympF2 d (R a + R b) (R c + R b) = 0))
    (x z : Fin n) :
    bformOf O3 T0 o x z = stdSympF2 d (R x + R o) (R z + R o) := by
  classical
  unfold bformOf
  by_cases hx : x = o
  · rw [if_pos (Or.inl hx), hx]
    rw [show R o + R o = (0 : V2 d) from add_self_V2 (R o), B_zero_left]
  by_cases hz : z = o
  · rw [if_pos (Or.inr (Or.inl hz)), hz]
    rw [show R o + R o = (0 : V2 d) from add_self_V2 (R o), B_zero_right]
  by_cases hxz : x = z
  · rw [if_pos (Or.inr (Or.inr hxz)), hxz]
    exact (B_self _).symm
  · rw [if_neg (by tauto)]
    have hox : o ≠ x := fun e => hx e.symm
    have hoz : o ≠ z := fun e => hz e.symm
    have hzx : z ≠ x := fun e => hxz e.symm
    have h1 : stdSympF2 d (R o + R x) (R z + R x) = stdSympF2 d (R x + R o) (R z + R o) := by
      have e1 : R o + R x = R x + R o := add_comm _ _
      have e2 : R z + R x = R z + R o + (R x + R o) := by
        rw [show R z + R o + (R x + R o) = R z + R x + (R o + R o) from by abel,
          show R o + R o = (0 : V2 d) from add_self_V2 _, add_zero]
      rw [e1, e2, B_add_right, show stdSympF2 d (R x + R o) (R x + R o) = 0 from B_self _,
        add_zero]
    have hkey := hT0 o x z hox hxz hoz
    rw [← h1]
    by_cases hβ : stdSympF2 d (R o + R x) (R z + R x) = 0
    · rw [if_pos (hkey.2 hβ), hβ]
    · rw [if_neg (fun hc => hβ (hkey.1 hc))]
      rcases zmod2_cases (stdSympF2 d (R o + R x) (R z + R x)) with h0 | h1'
      · exact absurd h0 hβ
      · exact h1'.symm

/-- The pairing of two differences, from the label-level pairing. -/
def pqB {n : ℕ} (bf : Fin n → Fin n → ZMod 2) (p q : Fin n × Fin n) : ZMod 2 :=
  bf p.1 q.1 + bf p.1 q.2 + bf p.2 q.1 + bf p.2 q.2

/-- Bilinearity in the shape used by `pqB`. -/
theorem pqB_key {d : ℕ} (a b c e o0 : V2 d) :
    stdSympF2 d (a + o0) (c + o0) + stdSympF2 d (a + o0) (e + o0) +
        stdSympF2 d (b + o0) (c + o0) + stdSympF2 d (b + o0) (e + o0) =
      stdSympF2 d (a + b) (c + e) := by
  simp only [stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize a.1 i = A1
  generalize a.2 i = A2
  generalize b.1 i = B1
  generalize b.2 i = B2
  generalize c.1 i = C1
  generalize c.2 i = C2
  generalize e.1 i = E1
  generalize e.2 i = E2
  generalize o0.1 i = O1
  generalize o0.2 i = O2
  revert A1 A2 B1 B2 C1 C2 E1 E2 O1 O2
  decide

/-- **`pqB` is the pairing of the differences.** -/
theorem pqB_spec {R : Fin n → V2 d} {O3 : List (List (Finset (Fin n)))}
    {T0 : Finset (Fin n)} {o : Fin n}
    (hT0 : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c →
      (inOrb O3 T0 {a, b, c} = true ↔ stdSympF2 d (R a + R b) (R c + R b) = 0))
    (p q : Fin n × Fin n) :
    pqB (bformOf O3 T0 o) p q = stdSympF2 d (R p.1 + R p.2) (R q.1 + R q.2) := by
  have h := fun x z => bformOf_spec (R := R) (o := o) hT0 x z
  unfold pqB
  rw [h p.1 q.1, h p.1 q.2, h p.2 q.1, h p.2 q.2]
  have e1 : R p.1 + R p.2 = (R p.1 + R o) + (R p.2 + R o) := by
    rw [show (R p.1 + R o) + (R p.2 + R o) = R p.1 + R p.2 + (R o + R o) from by abel,
      show R o + R o = (0 : V2 d) from add_self_V2 _, add_zero]
  have e2 : R q.1 + R q.2 = (R q.1 + R o) + (R q.2 + R o) := by
    rw [show (R q.1 + R o) + (R q.2 + R o) = R q.1 + R q.2 + (R o + R o) from by abel,
      show R o + R o = (0 : V2 d) from add_self_V2 _, add_zero]
  exact pqB_key (R p.1) (R p.2) (R q.1) (R q.2) (R o)

/-- **Every nonzero vector is a difference of two distinct points of the quadric.** -/
theorem diff_realize (hd : 2 ≤ d) {R : Fin n → V2 d} {c : ZMod 2}
    (himg : ∀ v : V2 d, (∃ x, R x = v) ↔ Q0 d v = c)
    {v : V2 d} (hv : v ≠ 0) :
    ∃ x y : Fin n, x ≠ y ∧ R x + R y = v := by
  obtain ⟨a, ha, hB⟩ := exists_one (d := d) hd hv c (Q0 d v)
  have hB' : stdSympF2 d a v = Q0 d v := by rw [B_comm]; exact hB
  have hy : Q0 d (a + v) = c := by
    rw [Q0_polar, ha, hB']
    generalize Q0 d v = k
    generalize c = c0
    revert k c0
    decide
  obtain ⟨x, hx⟩ := (himg a).2 ha
  obtain ⟨y, hy'⟩ := (himg (a + v)).2 hy
  refine ⟨x, y, ?_, ?_⟩
  · intro h
    apply hv
    have hR : R x = R y := by rw [h]
    rw [hx, hy'] at hR
    have h3 : a + 0 = a + v := by rw [add_zero]; exact hR
    exact (add_left_cancel h3).symm
  · rw [hx, hy']
    rw [show a + (a + v) = (a + a) + v from by abel, add_self_V2 a, zero_add]

end QBil

end GaloisGroups.E2E.OuterSubs

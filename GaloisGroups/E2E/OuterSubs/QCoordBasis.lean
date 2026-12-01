import GaloisGroups.E2E.OuterSubs.QCoordForm2
import GaloisGroups.E2E.OuterSubs.QCoordCoord

/-!
# Family (Q): the symplectic basis of differences (the search)

The coordinate map `QCC.cc_spec` needs a symplectic family of `2d` differences `Vp R (b i)` with a
partner involution `τ` (`pqB (bf cp o) (b i) (b j) = if j = τ i then 1 else 0`). This module
computes it: `gsBasis cp o d` searches, in `d` rounds, for a nonzero difference orthogonal to the
current family (a pigeonhole over the labels, `exists_orth_pair`), then for a partner with pairing
`1` (`exists_pairing_one` and the projection `projG`), and returns the `2 * d` label pairs
(`gsBasis_spec`).

Uncharged local work, with `n` labels and `d` rounds: each round searches `n²` pairs, each pair
tested by `O(r)` pairings of `O(d)` field operations, so `O(n² d²)` per round and `O(n² d³)` in
total; polynomial in `n` and `d`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QCoordBasis

open QCoordMap QBil QF2

variable {n d : ℕ}

/-! ### The pairing as a bilinear form -/

theorem BLin_comm (x y : V2 d) : BLin d x y = BLin d y x := by
  rw [BLin_apply, BLin_apply, B_comm]

theorem BLin_self (x : V2 d) : BLin d x x = 0 := by
  rw [BLin_apply, B_self]

theorem BLin_smul_left (a : ZMod 2) (x y : V2 d) : BLin d (a • x) y = a * BLin d x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem BLin_smul_right (a : ZMod 2) (x y : V2 d) : BLin d x (a • y) = a * BLin d x y := by
  rw [map_smul, smul_eq_mul]

theorem bsum_map_eq_zero {α : Type*} (l : List α) (f : α → ZMod 2) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-! ### The nondegeneracy of the pairing -/

theorem exists_pairing_one {u : V2 d} (hu : u ≠ 0) : ∃ v : V2 d, BLin d u v = 1 := by
  by_contra hcon
  push Not at hcon
  have hzero : ∀ v, BLin d u v = 0 := fun v => by
    rcases zmod2_cases (BLin d u v) with h | h
    · exact h
    · exact absurd h (hcon v)
  refine hu (B_nondeg (fun x => ?_))
  have h1 : stdSympF2 d u x = BLin d u x := (BLin_apply u x).symm
  have h2 : stdSympF2 d (0 : V2 d) x = BLin d (0 : V2 d) x := (BLin_apply 0 x).symm
  rw [h1, h2, hzero x]
  exact (map_zero (BLin d) : BLin d 0 = 0) ▸ rfl

/-! ### The projection onto the orthogonal complement of a symplectic family -/

theorem finset_sum_apply' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → V2 d →ₗ[ZMod 2] ZMod 2) (a : V2 d) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, LinearMap.add_apply, ih]

/-- A `Fin`-indexed family of hyperbolic pairs: distinct pairs are orthogonal. -/
def SympG {k : ℕ} (F : Fin k → V2 d × V2 d) : Prop :=
  (∀ i, BLin d (F i).1 (F i).2 = 1) ∧
    ∀ i j, i ≠ j → BLin d (F i).1 (F j).1 = 0 ∧ BLin d (F i).1 (F j).2 = 0 ∧
      BLin d (F i).2 (F j).1 = 0 ∧ BLin d (F i).2 (F j).2 = 0

/-- The projection of `v` onto the orthogonal complement of a `Fin`-indexed symplectic family. -/
def projG {k : ℕ} (F : Fin k → V2 d × V2 d) (v : V2 d) : V2 d :=
  v + ∑ i : Fin k, (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1)

theorem projG_orth {k : ℕ} {F : Fin k → V2 d × V2 d} (hF : SympG F) (v : V2 d) (b : Fin k) :
    BLin d (projG F v) (F b).1 = 0 ∧ BLin d (projG F v) (F b).2 = 0 := by
  rcases hF with ⟨hnorm, horth⟩
  have hq21 : BLin d (F b).2 (F b).1 = 1 := by rw [BLin_comm, hnorm b]
  have hterm1 : BLin d (BLin d v (F b).1 • (F b).2 + BLin d v (F b).2 • (F b).1) (F b).1
      = BLin d v (F b).1 := by
    rw [map_add, LinearMap.add_apply, BLin_smul_left, BLin_smul_left, hq21, BLin_self]
    rw [mul_one, mul_zero, add_zero]
  have hterm2 : BLin d (BLin d v (F b).1 • (F b).2 + BLin d v (F b).2 • (F b).1) (F b).2
      = BLin d v (F b).2 := by
    rw [map_add, LinearMap.add_apply, BLin_smul_left, BLin_smul_left, BLin_self, hnorm b]
    rw [mul_zero, mul_one, zero_add]
  have hzero1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ≠ b →
      BLin d (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1) (F b).1 = 0 := by
    intro i _ hib
    obtain ⟨a1, a2, a3, a4⟩ := horth i b hib
    rw [map_add, LinearMap.add_apply, BLin_smul_left, BLin_smul_left, a3, a1, mul_zero, mul_zero,
      add_zero]
  have hzero2 : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ≠ b →
      BLin d (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1) (F b).2 = 0 := by
    intro i _ hib
    obtain ⟨a1, a2, a3, a4⟩ := horth i b hib
    rw [map_add, LinearMap.add_apply, BLin_smul_left, BLin_smul_left, a4, a2, mul_zero, mul_zero,
      add_zero]
  have hsplit1 : BLin d (∑ i : Fin k,
        (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1)) (F b).1
      = ∑ i : Fin k, BLin d (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1) (F b).1 := by
    rw [map_sum]
    exact finset_sum_apply' _ _ _
  have hsplit2 : BLin d (∑ i : Fin k,
        (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1)) (F b).2
      = ∑ i : Fin k, BLin d (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1) (F b).2 := by
    rw [map_sum]
    exact finset_sum_apply' _ _ _
  constructor
  · unfold projG
    rw [map_add, LinearMap.add_apply, hsplit1, Finset.sum_eq_single b]
    · rw [hterm1]; exact QCoord.z2_self _
    · exact hzero1
    · intro h; exact absurd (Finset.mem_univ b) h
  · unfold projG
    rw [map_add, LinearMap.add_apply, hsplit2, Finset.sum_eq_single b]
    · rw [hterm2]; exact QCoord.z2_self _
    · exact hzero2
    · intro h; exact absurd (Finset.mem_univ b) h

theorem projG_pairing {k : ℕ} {F : Fin k → V2 d × V2 d} {u v : V2 d}
    (hu : ∀ b : Fin k, BLin d u (F b).1 = 0 ∧ BLin d u (F b).2 = 0) :
    BLin d u (projG F v) = BLin d u v := by
  have h1 : BLin d u (∑ i : Fin k,
        (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1))
      = ∑ i : Fin k, BLin d u (BLin d v (F i).1 • (F i).2 + BLin d v (F i).2 • (F i).1) :=
    map_sum _ _ _
  unfold projG
  rw [map_add, h1, Finset.sum_eq_zero]
  · rw [add_zero]
  · intro i _
    rw [map_add, BLin_smul_right, BLin_smul_right, (hu i).1, (hu i).2, mul_zero, mul_zero,
      add_zero]

/-! ### The pigeonhole over the labels, in the pair-indexed form -/

theorem exists_orth_pair {r : ℕ} {F : Fin r → V2 d × V2 d} {R : Fin n → V2 d}
    (hR : Function.Injective R) (hk : 2 ^ (2 * r) < n) :
    ∃ x y : Fin n, x ≠ y ∧ R x + R y ≠ 0 ∧
      ∀ i : Fin r, BLin d (F i).1 (R x + R y) = 0 ∧ BLin d (F i).2 (R x + R y) = 0 := by
  classical
  have hnot : ¬ Function.Injective
      (fun x : Fin n => fun i : Fin r => (BLin d (F i).1 (R x), BLin d (F i).2 (R x))) := by
    intro hinj
    have h1 : Fintype.card (Fin n) ≤ Fintype.card (Fin r → ZMod 2 × ZMod 2) :=
      Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, ZMod.card] at h1
    have h2 : (2 * 2 : ℕ) ^ r = 2 ^ (2 * r) := by
      rw [show (2 * 2 : ℕ) = 2 ^ 2 by norm_num, pow_mul]
    omega
  obtain ⟨x, y, hg, hxy⟩ := Function.not_injective_iff.1 hnot
  refine ⟨x, y, hxy, ?_, ?_⟩
  · intro h
    exact hxy (hR (eq_of_add_eq_zero_V2 h))
  · intro i
    have hi := congrFun hg i
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    simp only at h1 h2
    constructor
    · rw [map_add, h1]
      exact QCoord.z2_self _
    · rw [map_add, h2]
      exact QCoord.z2_self _

/-! ### The search -/

/-- All pairs of labels. -/
def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).map fun y => (x, y)

theorem mem_allPairs {n : ℕ} {x y : Fin n} : (x, y) ∈ allPairs n := by
  unfold allPairs
  rw [List.mem_flatMap]
  exact ⟨x, List.mem_finRange x, List.mem_map_of_mem (List.mem_finRange y)⟩

/-- The first nonzero difference orthogonal to the current family. -/
def findU (bf : Fin n → Fin n → ZMod 2) (l : List ((Fin n × Fin n) × (Fin n × Fin n))) :
    Option (Fin n × Fin n) :=
  (allPairs n).find? fun p =>
    decide (p.1 ≠ p.2) && l.all (fun q => decide (pqB bf p q.1 = 0) && decide (pqB bf p q.2 = 0))

/-- The first partner of `u`: pairing `1` and orthogonal to the current family. -/
def findV (bf : Fin n → Fin n → ZMod 2) (l : List ((Fin n × Fin n) × (Fin n × Fin n)))
    (u : Fin n × Fin n) : Option (Fin n × Fin n) :=
  (allPairs n).find? fun q =>
    decide (pqB bf u q = 1) &&
      l.all (fun w => decide (pqB bf q w.1 = 0) && decide (pqB bf q w.2 = 0))

/-- The state of the search: the first and the second members of the pairs found so far. -/
abbrev St (n d : ℕ) : Type := (Fin d → Fin n × Fin n) × (Fin d → Fin n × Fin n)

/-- The initial state. -/
def initSt (o : Fin n) : St n d := (fun _ => (o, o), fun _ => (o, o))

/-- The list of the first `r` pairs of the state. -/
def pref (bb : St n d) (r : ℕ) (hr : r ≤ d) : List ((Fin n × Fin n) × (Fin n × Fin n)) :=
  (List.finRange r).map
    (fun i => (bb.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, bb.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩))

theorem mem_pref {bb : St n d} {r : ℕ} {hr : r ≤ d} {i : Fin d} (hi : i.1 < r) :
    (bb.1 i, bb.2 i) ∈ pref bb r hr := by
  refine List.mem_map.2 ⟨⟨i.1, hi⟩, List.mem_finRange _, ?_⟩
  exact Prod.ext (congrArg bb.1 (Fin.ext rfl)) (congrArg bb.2 (Fin.ext rfl))

/-- The invariant: the first `r` pairs form a symplectic family. -/
def QFam (R : Fin n → V2 d) (bb : St n d) (r : ℕ) : Prop :=
  ∀ a b : Fin d, a.1 < r → b.1 < r →
    BLin d (Vp R (bb.1 a)) (Vp R (bb.1 b)) = 0 ∧
    (BLin d (Vp R (bb.1 a)) (Vp R (bb.2 b)) = (if a = b then 1 else 0)) ∧
    (BLin d (Vp R (bb.2 a)) (Vp R (bb.1 b)) = (if a = b then 1 else 0)) ∧
    BLin d (Vp R (bb.2 a)) (Vp R (bb.2 b)) = 0

theorem qfam_zero (R : Fin n → V2 d) (o : Fin n) : QFam R (initSt o) 0 := by
  intro a b ha hb
  exact absurd ha (by omega)

/-- One round: fill the position `r`. -/
def gsStep (bf : Fin n → Fin n → ZMod 2) (r : ℕ) (hr : r < d) (bb : St n d) :
    Option (St n d) :=
  match findU bf (pref bb r (Nat.le_of_lt hr)) with
  | some u =>
    match findV bf (pref bb r (Nat.le_of_lt hr)) u with
    | some v => some (fun i => if i = ⟨r, hr⟩ then u else bb.1 i,
                      fun i => if i = ⟨r, hr⟩ then v else bb.2 i)
    | none => none
  | none => none

/-- `k` rounds of the search. -/
def gsAux (bf : Fin n → Fin n → ZMod 2) (o : Fin n) : ℕ → Option (St n d)
  | 0 => some (initSt o)
  | k + 1 => if h : k < d then (gsAux bf o k).bind (gsStep bf k h) else gsAux bf o k

/-- The index equivalence `Fin (2d) ≃ Fin d × Fin 2`. -/
def finPairEquiv (d : ℕ) : Fin (2 * d) ≃ Fin d × Fin 2 :=
  (finCongr (Nat.mul_comm 2 d)).trans finProdFinEquiv.symm

/-- The partner involution on the indices: it swaps the two members of each pair. -/
def pairSwap (d : ℕ) (i : Fin (2 * d)) : Fin (2 * d) :=
  (finPairEquiv d).symm ((finPairEquiv d i).1, (finPairEquiv d i).2 + 1)

theorem fin2_eq_zero_or_one (s : Fin 2) : s = 0 ∨ s = 1 := by revert s; decide

theorem fin2_add_one_ne (s : Fin 2) : s + 1 ≠ s := by revert s; decide

theorem fin2_add_one_add_one (s : Fin 2) : s + 1 + 1 = s := by revert s; decide

theorem pairSwap_invol (d : ℕ) (i : Fin (2 * d)) : pairSwap d (pairSwap d i) = i := by
  unfold pairSwap
  simp only [Equiv.apply_symm_apply]
  rw [fin2_add_one_add_one, Equiv.symm_apply_apply]

theorem pairSwap_ne (d : ℕ) (i : Fin (2 * d)) : pairSwap d i ≠ i := by
  intro h
  have h2 := congrArg (fun j => (finPairEquiv d j).2) h
  rw [pairSwap, Equiv.apply_symm_apply] at h2
  exact fin2_add_one_ne _ h2

theorem pairSwap_iff (d : ℕ) (i j : Fin (2 * d)) :
    (j = pairSwap d i) ↔
      ((finPairEquiv d j).1 = (finPairEquiv d i).1 ∧
        (finPairEquiv d j).2 = (finPairEquiv d i).2 + 1) := by
  have h1 : (j = pairSwap d i) ↔
      ((finPairEquiv d j) = ((finPairEquiv d i).1, (finPairEquiv d i).2 + 1)) := by
    constructor
    · intro h; rw [h, pairSwap, Equiv.apply_symm_apply]
    · intro h; rw [pairSwap, ← h, Equiv.symm_apply_apply]
  rw [h1]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => Prod.ext h.1 h.2⟩
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h

/-- **The symplectic basis of differences.** -/
def gsBasis (cp : Fin n → Fin n → Fin n → Fin n → Bool) (o : Fin n) (d : ℕ) :
    Option (Fin (2 * d) → Fin n × Fin n) :=
  (gsAux (bf cp o) o d).map (fun bb i =>
    if (finPairEquiv d i).2 = 0 then bb.1 (finPairEquiv d i).1 else bb.2 (finPairEquiv d i).1)

/-! ### Unpacking the searches -/

theorem findU_isSome {bf : Fin n → Fin n → ZMod 2}
    {l : List ((Fin n × Fin n) × (Fin n × Fin n))} {u : Fin n × Fin n}
    (hmem : u ∈ allPairs n) (h1 : u.1 ≠ u.2)
    (h2 : ∀ q ∈ l, pqB bf u q.1 = 0 ∧ pqB bf u q.2 = 0) :
    ∃ u', findU bf l = some u' := by
  have hok : (decide (u.1 ≠ u.2) &&
      l.all (fun q => decide (pqB bf u q.1 = 0) && decide (pqB bf u q.2 = 0))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨h1, fun q hq => by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact h2 q hq⟩
  unfold findU
  rcases hf : (allPairs n).find? _ with _ | u'
  · exfalso
    exact List.find?_eq_none.1 hf u hmem hok
  · exact ⟨u', rfl⟩

theorem findU_spec {bf : Fin n → Fin n → ZMod 2}
    {l : List ((Fin n × Fin n) × (Fin n × Fin n))} {u : Fin n × Fin n}
    (h : findU bf l = some u) :
    u ∈ allPairs n ∧ u.1 ≠ u.2 ∧ ∀ q ∈ l, pqB bf u q.1 = 0 ∧ pqB bf u q.2 = 0 := by
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpred
  exact ⟨List.mem_of_find?_eq_some h, hpred.1, fun q hq => hpred.2 q hq⟩

theorem findV_isSome {bf : Fin n → Fin n → ZMod 2}
    {l : List ((Fin n × Fin n) × (Fin n × Fin n))} {u v : Fin n × Fin n}
    (hmem : v ∈ allPairs n) (h1 : pqB bf u v = 1)
    (h2 : ∀ w ∈ l, pqB bf v w.1 = 0 ∧ pqB bf v w.2 = 0) :
    ∃ v', findV bf l u = some v' := by
  have hok : (decide (pqB bf u v = 1) &&
      l.all (fun w => decide (pqB bf v w.1 = 0) && decide (pqB bf v w.2 = 0))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨h1, fun w hw => by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact h2 w hw⟩
  unfold findV
  rcases hf : (allPairs n).find? _ with _ | v'
  · exfalso
    exact List.find?_eq_none.1 hf v hmem hok
  · exact ⟨v', rfl⟩

theorem findV_spec {bf : Fin n → Fin n → ZMod 2}
    {l : List ((Fin n × Fin n) × (Fin n × Fin n))} {u v : Fin n × Fin n}
    (h : findV bf l u = some v) :
    v ∈ allPairs n ∧ pqB bf u v = 1 ∧ ∀ w ∈ l, pqB bf v w.1 = 0 ∧ pqB bf v w.2 = 0 := by
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpred
  exact ⟨List.mem_of_find?_eq_some h, hpred.1, fun w hw => hpred.2 w hw⟩

/-! ### The size of the level set -/

theorem card_level {R : Fin n → V2 d} {c : ZMod 2}
    (hR : Function.Injective R)
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (hd : 2 ≤ d) : 2 ^ (2 * (d - 1)) < n := by
  classical
  have hbij : Function.Bijective
      (fun y : Fin n => (⟨R y, (himg (R y)).1 ⟨y, rfl⟩⟩ : {v : V2 d // Q0 d v = c})) := by
    refine ⟨fun a b h => hR (congrArg Subtype.val h), ?_⟩
    rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := (himg v).2 hv
    exact ⟨y, Subtype.ext hy⟩
  have hcard : n = Fintype.card {v : V2 d // Q0 d v = c} := by
    have h := Fintype.card_congr (Equiv.ofBijective _ hbij)
    simpa using h
  have hd1 : 1 ≤ d := by omega
  have hpow : (2 : ℤ) ^ (2 * (d - 1)) = 2 ^ (2 * d - 2) := by
    rw [show 2 * (d - 1) = 2 * d - 2 by omega]
  have hpow2 : (2 : ℤ) ^ (2 * d - 1) = 2 * 2 ^ (2 * d - 2) := by
    rw [show 2 * d - 1 = 2 * d - 2 + 1 by omega, pow_succ]; ring
  rcases zmod2_cases c with hc | hc
  · rw [hc] at hcard
    have h0 := card_Q0_zero (d := d) hd1
    have hlt : (2 : ℤ) ^ (2 * (d - 1)) < (n : ℤ) := by
      rw [hcard, h0, hpow, hpow2]
      have hp : (0 : ℤ) < 2 ^ (2 * d - 2) := pow_pos (by norm_num) _
      have hp2 : (0 : ℤ) < 2 ^ (d - 1) := pow_pos (by norm_num) _
      nlinarith
    exact_mod_cast hlt
  · rw [hc] at hcard
    have h0 := card_Q0_one (d := d) hd1
    have hlt2 : (2 : ℤ) ^ (d - 1) < 2 ^ (2 * d - 2) := by
      have h := Nat.pow_lt_pow_right (a := 2) (by norm_num) (by omega : d - 1 < 2 * d - 2)
      exact_mod_cast h
    have hlt : (2 : ℤ) ^ (2 * (d - 1)) < (n : ℤ) := by
      rw [hcard, h0, hpow, hpow2]
      linarith
    exact_mod_cast hlt

/-! ### The invariant is maintained -/

theorem QFam_step {R : Fin n → V2 d} {bb : St n d} {r : ℕ} (hr : r < d)
    (h : QFam R bb r) {u v : Fin n × Fin n}
    (hu : ∀ b : Fin d, b.1 < r →
      BLin d (Vp R u) (Vp R (bb.1 b)) = 0 ∧ BLin d (Vp R u) (Vp R (bb.2 b)) = 0)
    (hv : ∀ b : Fin d, b.1 < r →
      BLin d (Vp R v) (Vp R (bb.1 b)) = 0 ∧ BLin d (Vp R v) (Vp R (bb.2 b)) = 0)
    (hnorm : BLin d (Vp R u) (Vp R v) = 1) :
    QFam R (fun i => if i = ⟨r, hr⟩ then u else bb.1 i,
            fun i => if i = ⟨r, hr⟩ then v else bb.2 i) (r + 1) := by
  have hvu : BLin d (Vp R v) (Vp R u) = 1 := by rw [BLin_comm, hnorm]
  intro a b ha hb
  by_cases har : a = ⟨r, hr⟩
  · by_cases hbr : b = ⟨r, hr⟩
    · rw [har, hbr]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [if_true]
      · exact BLin_self _
      · exact hnorm
      · exact hvu
      · exact BLin_self _
    · have hb' : b.1 < r := by
        have h1 : b.1 ≠ r := fun e => hbr (Fin.ext e)
        omega
      rw [har]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [if_true, if_neg hbr, if_neg (Ne.symm hbr)]
      · exact (hu b hb').1
      · exact (hu b hb').2
      · exact (hv b hb').1
      · exact (hv b hb').2
  · by_cases hbr : b = ⟨r, hr⟩
    · have ha' : a.1 < r := by
        have h1 : a.1 ≠ r := fun e => har (Fin.ext e)
        omega
      rw [hbr]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [if_true, if_neg har, if_neg (Ne.symm har)]
      · rw [BLin_comm]; exact (hu a ha').1
      · rw [BLin_comm]; exact (hv a ha').1
      · rw [BLin_comm]; exact (hu a ha').2
      · rw [BLin_comm]; exact (hv a ha').2
    · have ha' : a.1 < r := by
        have h1 : a.1 ≠ r := fun e => har (Fin.ext e)
        omega
      have hb' : b.1 < r := by
        have h1 : b.1 ≠ r := fun e => hbr (Fin.ext e)
        omega
      simp only [if_neg har, if_neg hbr]
      exact h a b ha' hb'

/-! ### The iteration -/

set_option maxHeartbeats 2000000 in
theorem gsAux_spec {R : Fin n → V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (hd : 2 ≤ d) :
    ∀ k, k ≤ d → ∃ bb, gsAux (bf cp o) o k = some bb ∧ QFam R bb k := by
  have hcount := card_level (d := d) hR himg hd
  intro k
  induction k with
  | zero => intro _; exact ⟨_, rfl, qfam_zero R o⟩
  | succ k ih =>
    intro hk
    have hkr : k < d := by omega
    obtain ⟨bb, hgs, hfam⟩ := ih (by omega)
    -- the current family, indexed by `Fin k`
    set F : Fin k → V2 d × V2 d := fun i =>
      (Vp R (bb.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩),
       Vp R (bb.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩)) with hF
    have hFsymp : SympG F := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · have h1 := hfam ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩
          ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩ i.2 i.2
        exact h1.2.1.trans (if_pos rfl)
      · have h1 := hfam ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩
          ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_of_lt hkr)⟩ i.2 j.2
        refine ⟨h1.1, ?_, ?_, h1.2.2.2⟩
        · rw [h1.2.1, if_neg]
          intro h
          have h2 : i.1 = j.1 := congrArg (fun x : Fin d => x.1) h
          exact hij (Fin.ext h2)
        · rw [h1.2.2.1, if_neg]
          intro h
          have h2 : i.1 = j.1 := congrArg (fun x : Fin d => x.1) h
          exact hij (Fin.ext h2)
    -- the pigeonhole
    have hk' : 2 ^ (2 * k) < n := by
      have h1 : 2 * k ≤ 2 * (d - 1) := by omega
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) h1) hcount
    obtain ⟨x, y, hxy, hne, horth⟩ := exists_orth_pair (d := d) (F := F) (R := R) hR hk'
    -- (a) `findU` succeeds
    have hu_orth : ∀ q ∈ pref bb k (Nat.le_of_lt hkr),
        pqB (bf cp o) (x, y) q.1 = 0 ∧ pqB (bf cp o) (x, y) q.2 = 0 := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      have h1 := (horth i).1
      have h2 := (horth i).2
      constructor
      · rw [pqBf_spec hR hcp himg, B_comm]
        exact h1
      · rw [pqBf_spec hR hcp himg, B_comm]
        exact h2
    obtain ⟨u', hu'⟩ := findU_isSome (mem_allPairs (x := x) (y := y)) hxy hu_orth
    obtain ⟨-, hu'_ne, hu'_orth⟩ := findU_spec hu'
    have hu'F : ∀ b : Fin d, b.1 < k →
        BLin d (Vp R u') (Vp R (bb.1 b)) = 0 ∧ BLin d (Vp R u') (Vp R (bb.2 b)) = 0 := by
      intro b hb
      obtain ⟨h1, h2⟩ := hu'_orth _ (mem_pref hb)
      rw [pqBf_spec hR hcp himg] at h1 h2
      exact ⟨h1, h2⟩
    -- (b) the partner
    have hu'_vne : Vp R u' ≠ 0 := by
      intro h
      have h1 : R u'.1 = R u'.2 := eq_of_add_eq_zero_V2 h
      exact hu'_ne (hR h1)
    obtain ⟨v, hv⟩ := exists_pairing_one (d := d) hu'_vne
    have hu'k : ∀ b : Fin k, BLin d (Vp R u')
        (Vp R (bb.1 ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_of_lt hkr)⟩)) = 0 ∧
        BLin d (Vp R u') (Vp R (bb.2 ⟨b.1, Nat.lt_of_lt_of_le b.2 (Nat.le_of_lt hkr)⟩)) = 0 :=
      fun b => hu'F _ b.2
    set v' : V2 d := projG F v with hv'
    have hv'_pair : BLin d (Vp R u') v' = 1 := by
      rw [hv', projG_pairing hu'k, hv]
    have hv'_ne : v' ≠ 0 := by
      intro h
      rw [h] at hv'_pair
      exact one_ne_zero (hv'_pair.symm.trans (map_zero (BLin d (Vp R u'))))
    obtain ⟨z, w, hzw, hvw⟩ := diff_realize hd himg hv'_ne
    -- `findV` succeeds
    have hv_orth : ∀ q ∈ pref bb k (Nat.le_of_lt hkr),
        pqB (bf cp o) (z, w) q.1 = 0 ∧ pqB (bf cp o) (z, w) q.2 = 0 := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      have h1 := (projG_orth hFsymp v i).1
      have h2 := (projG_orth hFsymp v i).2
      constructor
      · rw [pqBf_spec hR hcp himg]
        change BLin d (Vp R (z, w))
          (Vp R (bb.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩)) = 0
        rw [show Vp R (z, w) = v' from hvw, hv']
        exact (projG_orth hFsymp v i).1
      · rw [pqBf_spec hR hcp himg]
        change BLin d (Vp R (z, w))
          (Vp R (bb.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_lt hkr)⟩)) = 0
        rw [show Vp R (z, w) = v' from hvw, hv']
        exact (projG_orth hFsymp v i).2
    have hv_norm : pqB (bf cp o) u' (z, w) = 1 := by
      rw [pqBf_spec hR hcp himg]
      change BLin d (Vp R u') (Vp R (z, w)) = 1
      rw [show Vp R (z, w) = v' from hvw, hv', hv'_pair]
    obtain ⟨v'', hv''⟩ := findV_isSome (mem_allPairs (x := z) (y := w)) hv_norm hv_orth
    obtain ⟨-, hv''_pair, hv''_orth⟩ := findV_spec hv''
    have hv''F : ∀ b : Fin d, b.1 < k →
        BLin d (Vp R v'') (Vp R (bb.1 b)) = 0 ∧ BLin d (Vp R v'') (Vp R (bb.2 b)) = 0 := by
      intro b hb
      obtain ⟨h1, h2⟩ := hv''_orth _ (mem_pref hb)
      rw [pqBf_spec hR hcp himg] at h1 h2
      exact ⟨h1, h2⟩
    have hv''_norm : BLin d (Vp R u') (Vp R v'') = 1 := by
      rw [pqBf_spec hR hcp himg] at hv''_pair
      exact hv''_pair
    refine ⟨(fun i => if i = ⟨k, hkr⟩ then u' else bb.1 i,
        fun i => if i = ⟨k, hkr⟩ then v'' else bb.2 i), ?_, ?_⟩
    · -- the run of the program
      show (if h : k < d then (gsAux (bf cp o) o k).bind (gsStep (bf cp o) k h)
        else gsAux (bf cp o) o k) = some _
      rw [dif_pos hkr, hgs]
      show gsStep (bf cp o) k hkr bb = some _
      unfold gsStep
      rw [hu']
      dsimp only
      rw [hv'']
    · exact QFam_step hkr hfam hu'F hv''F hv''_norm

/-! ### The specification -/

theorem gsBasis_spec {R : Fin n → V2 d} {c : ZMod 2}
    {cp : Fin n → Fin n → Fin n → Fin n → Bool} (o : Fin n)
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = c)
    (hd : 2 ≤ d) :
    ∃ b : Fin (2 * d) → Fin n × Fin n,
      gsBasis cp o d = some b ∧
        ∃ τ : Fin (2 * d) → Fin (2 * d), (∀ i, τ (τ i) = i) ∧ (∀ i, τ i ≠ i) ∧
          ∀ i j, pqB (bf cp o) (b i) (b j) = if j = τ i then 1 else 0 := by
  classical
  obtain ⟨bb, hgs, hfam⟩ := gsAux_spec (d := d) (R := R) (c := c) (cp := cp) (o := o)
    hR hcp himg hd d le_rfl
  refine ⟨(fun i => if (finPairEquiv d i).2 = 0 then bb.1 (finPairEquiv d i).1
      else bb.2 (finPairEquiv d i).1), ?_, pairSwap d, pairSwap_invol d, pairSwap_ne d, ?_⟩
  · rw [gsBasis, hgs]; rfl
  · intro i j
    have hri : (finPairEquiv d i).1.1 < d := (finPairEquiv d i).1.2
    have hrj : (finPairEquiv d j).1.1 < d := (finPairEquiv d j).1.2
    have hfamij := hfam (finPairEquiv d i).1 (finPairEquiv d j).1 hri hrj
    simp only [Vp, BLin_apply] at hfamij
    have hvec : ∀ x : Fin (2 * d),
        Vp R (if (finPairEquiv d x).2 = 0 then bb.1 (finPairEquiv d x).1
          else bb.2 (finPairEquiv d x).1) =
        (if (finPairEquiv d x).2 = 0 then Vp R (bb.1 (finPairEquiv d x).1)
          else Vp R (bb.2 (finPairEquiv d x).1)) := by
      intro x; split_ifs <;> rfl
    rw [pqBf_spec hR hcp himg]
    dsimp only
    simp only [Vp] at hvec ⊢
    rw [hvec i, hvec j]
    have hsw := pairSwap_iff d i j
    rcases fin2_eq_zero_or_one (finPairEquiv d i).2 with hi0 | hi1 <;>
      rcases fin2_eq_zero_or_one (finPairEquiv d j).2 with hj0 | hj1
    · -- (0, 0)
      rw [if_pos hi0, if_pos hj0, hfamij.1]
      rw [if_neg (fun h => by
        have h2 := (hsw.1 h).2
        rw [hj0, hi0] at h2
        exact absurd h2 (by decide))]
    · -- (0, 1)
      have h1j : ¬ (finPairEquiv d j).2 = 0 := by rw [hj1]; decide
      rw [if_pos hi0, if_neg h1j, hfamij.2.1]
      by_cases hrr : (finPairEquiv d i).1 = (finPairEquiv d j).1
      · rw [if_pos hrr, if_pos (hsw.2 ⟨hrr.symm, by rw [hj1, hi0]; decide⟩)]
      · rw [if_neg hrr, if_neg (fun h => hrr (hsw.1 h).1.symm)]
    · -- (1, 0)
      have h1i : ¬ (finPairEquiv d i).2 = 0 := by rw [hi1]; decide
      rw [if_neg h1i, if_pos hj0, hfamij.2.2.1]
      by_cases hrr : (finPairEquiv d i).1 = (finPairEquiv d j).1
      · rw [if_pos hrr, if_pos (hsw.2 ⟨hrr.symm, by rw [hj0, hi1]; decide⟩)]
      · rw [if_neg hrr, if_neg (fun h => hrr (hsw.1 h).1.symm)]
    · -- (1, 1)
      have h1i : ¬ (finPairEquiv d i).2 = 0 := by rw [hi1]; decide
      have h1j : ¬ (finPairEquiv d j).2 = 0 := by rw [hj1]; decide
      rw [if_neg h1i, if_neg h1j, hfamij.2.2.2]
      rw [if_neg (fun h => by
        have h2 := (hsw.1 h).2
        rw [hj1, hi1] at h2
        exact absurd h2 (by decide))]

end QCoordBasis

end GaloisGroups.E2E.OuterSubs

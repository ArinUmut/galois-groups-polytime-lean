import Mathlib
import GaloisGroups.E2E.Main.GroupOrderBasic

/-!
# Group order by Schreier–Sims: orbit with a transversal

The orbit of a base point `b` under `⟨S⟩` is computed by `n` rounds of a breadth-first search on a
list of entries `(x, t)` with `t ∈ ⟨S⟩` and `t b = x` (`OValid`); a round adds `(s x, s t)` for every
entry `(x, t)` and generator `s` with `s x` not yet listed. A round that adds nothing certifies that
the list is closed under `S` (`OClosed`); since the points listed are distinct, `n` rounds suffice
(`orbit_closed`). A closed list is closed under `⟨S⟩` (`mem_orbKeys_of_mem`), so its points form the
orbit of `b` (`mem_orbKeys_iff`).
-/

namespace GaloisGroups.E2E

open Equiv _root_.GaloisGroups.E2E.Core

variable {n : ℕ}

/-- Entries `(x, t)` of the orbit search. -/
abbrev OrbList (n : ℕ) : Type := List (Fin n × Perm (Fin n))

/-- The points of an orbit list. -/
def orbKeys (L : OrbList n) : List (Fin n) := L.map Prod.fst

/-- One extension step: append `(s x, s t)` for `p = ((x, t), s)` unless `s x` is listed. -/
def orbExt (L : OrbList n) (p : (Fin n × Perm (Fin n)) × Perm (Fin n)) : OrbList n :=
  if L.any (fun e => decide (e.1 = p.2 p.1.1)) then L
  else L ++ [(p.2 p.1.1, normPerm (p.2 * p.1.2))]

/-- The pairs (entry, generator) handled by one round. -/
def orbPairs (S : List (Perm (Fin n))) (L : OrbList n) :
    List ((Fin n × Perm (Fin n)) × Perm (Fin n)) :=
  L.flatMap fun e => S.map fun s => (e, s)

/-- One round of the orbit search. -/
def orbRound (S : List (Perm (Fin n))) (L : OrbList n) : OrbList n :=
  (orbPairs S L).foldl orbExt L

/-- `k` rounds of the orbit search. -/
def orbIter (S : List (Perm (Fin n))) : ℕ → OrbList n → OrbList n
  | 0, L => L
  | k + 1, L => orbIter S k (orbRound S L)

/-- The orbit of `b` under `⟨S⟩`, with a transversal. -/
def orbit (S : List (Perm (Fin n))) (b : Fin n) : OrbList n := orbIter S n [(b, 1)]

/-- One round as a program: one primitive step per pair (entry, generator).

Uncharged local steps:
* forming the list of pairs: constant per pair;
* `orbExt`: a search of the current list for `s x`, `O(n)` comparisons of points, and on success
  `normPerm (s * t)` and the append, `O(n)`; once per pair. -/
def orbRoundP (S : List (Perm (Fin n))) (L : OrbList n) : GProg (OrbList n) :=
  (orbPairs S L).foldlM (fun L p => do stepP; pure (orbExt L p)) L

/-- `k` rounds as a program.

Uncharged local steps: those of `orbRoundP`. -/
def orbIterP (S : List (Perm (Fin n))) : ℕ → OrbList n → GProg (OrbList n)
  | 0, L => pure L
  | k + 1, L => do
    let L' ← orbRoundP S L
    orbIterP S k L'

/-- The orbit of `b` under `⟨S⟩`, with a transversal, as a program.

Uncharged local steps: those of `orbRoundP`. -/
def orbitP (S : List (Perm (Fin n))) (b : Fin n) : GProg (OrbList n) := orbIterP S n [(b, 1)]

/-! ### Run and cost -/

theorem run_orbRoundP (O : GOracle) (S : List (Perm (Fin n))) (L : OrbList n) :
    (orbRoundP S L).run O = orbRound S L := by
  simp only [orbRoundP, orbRound, run_foldlM, Prog.run_bind, Prog.run_pure']

theorem run_orbIterP (O : GOracle) (S : List (Perm (Fin n))) (k : ℕ) (L : OrbList n) :
    (orbIterP S k L).run O = orbIter S k L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => simp only [orbIterP, orbIter, Prog.run_bind, run_orbRoundP, ih]

theorem run_orbitP (O : GOracle) (S : List (Perm (Fin n))) (b : Fin n) :
    (orbitP S b).run O = orbit S b := run_orbIterP O S n _

theorem length_orbPairs (S : List (Perm (Fin n))) (L : OrbList n) :
    (orbPairs S L).length = L.length * S.length := by
  induction L with
  | nil => simp [orbPairs]
  | cons e L ih =>
    simp only [orbPairs, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]
    ring

theorem mem_orbPairs {S : List (Perm (Fin n))} {L : OrbList n}
    {p : (Fin n × Perm (Fin n)) × Perm (Fin n)} : p ∈ orbPairs S L ↔ p.1 ∈ L ∧ p.2 ∈ S := by
  rcases p with ⟨e, s⟩
  simp [orbPairs]

theorem cost_orbRoundP_le (O : GOracle) (S : List (Perm (Fin n))) (L : OrbList n) :
    (orbRoundP S L).cost O ≤ L.length * S.length * O.cost (.prim .step) := by
  rw [← length_orbPairs S L]
  unfold orbRoundP
  refine Prog.cost_foldlM_le O _ _ _ fun s p _ => ?_
  simp only [Prog.cost_bind, cost_stepP, Prog.cost_pure', Nat.add_zero, le_refl]

/-! ### One extension step -/

theorem orbKeys_append (L L' : OrbList n) : orbKeys (L ++ L') = orbKeys L ++ orbKeys L' :=
  List.map_append

theorem length_orbKeys (L : OrbList n) : (orbKeys L).length = L.length := List.length_map _

theorem mem_orbKeys {L : OrbList n} {x : Fin n} : x ∈ orbKeys L ↔ ∃ e ∈ L, e.1 = x := by
  simp [orbKeys]

theorem any_eq_true_iff_mem_orbKeys (L : OrbList n) (y : Fin n) :
    L.any (fun e => decide (e.1 = y)) = true ↔ y ∈ orbKeys L := by
  simp [mem_orbKeys]

theorem prefix_orbExt (L : OrbList n) (p) : L <+: orbExt L p := by
  unfold orbExt
  split
  · exact List.prefix_refl L
  · exact List.prefix_append L _

theorem mem_orbKeys_orbExt (L : OrbList n) (p : (Fin n × Perm (Fin n)) × Perm (Fin n)) :
    p.2 p.1.1 ∈ orbKeys (orbExt L p) := by
  unfold orbExt
  split
  · rename_i h
    exact (any_eq_true_iff_mem_orbKeys L _).1 h
  · simp [orbKeys_append, orbKeys]

theorem orbExt_eq_self {L : OrbList n} {p : (Fin n × Perm (Fin n)) × Perm (Fin n)}
    (h : p.2 p.1.1 ∈ orbKeys L) : orbExt L p = L := by
  unfold orbExt
  rw [if_pos ((any_eq_true_iff_mem_orbKeys L _).2 h)]

theorem nodup_orbExt {L : OrbList n} (hL : (orbKeys L).Nodup) (p) :
    (orbKeys (orbExt L p)).Nodup := by
  unfold orbExt
  split
  · exact hL
  · rename_i h
    rw [orbKeys_append]
    refine List.nodup_append.2 ⟨hL, by simp [orbKeys], ?_⟩
    intro a ha b hb
    simp only [orbKeys, List.map_cons, List.map_nil, List.mem_singleton] at hb
    rintro rfl
    exact h ((any_eq_true_iff_mem_orbKeys L _).2 (hb ▸ ha))

/-- The orbit-list invariant: every entry `(x, t)` has `t ∈ ⟨S⟩` and `t b = x`. -/
def OValid (S : List (Perm (Fin n))) (b : Fin n) (L : OrbList n) : Prop :=
  ∀ e ∈ L, e.2 ∈ genGroup S ∧ e.2 b = e.1

theorem oValid_orbExt {S : List (Perm (Fin n))} {b : Fin n} {L : OrbList n} (hL : OValid S b L)
    {p : (Fin n × Perm (Fin n)) × Perm (Fin n)} (hp1 : p.1 ∈ L) (hp2 : p.2 ∈ S) :
    OValid S b (orbExt L p) := by
  unfold orbExt
  split
  · exact hL
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hL e he
    · rw [List.mem_singleton] at he
      subst he
      obtain ⟨h1, h2⟩ := hL p.1 hp1
      refine ⟨?_, ?_⟩
      · rw [normPerm_eq]
        exact Subgroup.mul_mem _ (mem_genGroup_of_mem hp2) h1
      · simp only [normPerm_apply, Perm.mul_apply, h2]

/-! ### One round -/

theorem prefix_foldl_orbExt (P : List ((Fin n × Perm (Fin n)) × Perm (Fin n))) (L : OrbList n) :
    L <+: P.foldl orbExt L := by
  induction P generalizing L with
  | nil => exact List.prefix_refl L
  | cons p P ih => exact (prefix_orbExt L p).trans (ih _)

theorem nodup_foldl_orbExt (P : List ((Fin n × Perm (Fin n)) × Perm (Fin n))) {L : OrbList n}
    (hL : (orbKeys L).Nodup) : (orbKeys (P.foldl orbExt L)).Nodup :=
  foldl_inv (fun L => (orbKeys L).Nodup) orbExt P L hL fun L hL p _ => nodup_orbExt hL p

theorem oValid_foldl_orbExt {S : List (Perm (Fin n))} {b : Fin n} {L₀ : OrbList n}
    (P : List ((Fin n × Perm (Fin n)) × Perm (Fin n))) (hP : ∀ p ∈ P, p.1 ∈ L₀ ∧ p.2 ∈ S)
    (hL : OValid S b L₀) : OValid S b (P.foldl orbExt L₀) := by
  refine (foldl_inv (fun L => L₀ <+: L ∧ OValid S b L) orbExt P L₀ ⟨List.prefix_refl L₀, hL⟩
    (fun L hL p hp => ⟨hL.1.trans (prefix_orbExt L p), ?_⟩)).2
  exact oValid_orbExt hL.2 (hL.1.subset (hP p hp).1) (hP p hp).2

theorem mem_orbKeys_foldl_orbExt (P : List ((Fin n × Perm (Fin n)) × Perm (Fin n)))
    (L : OrbList n) : ∀ p ∈ P, p.2 p.1.1 ∈ orbKeys (P.foldl orbExt L) := by
  induction P generalizing L with
  | nil => simp
  | cons q P ih =>
    intro p hp
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hp with hpq | hp
    · subst hpq
      have h := mem_orbKeys_orbExt L p
      obtain ⟨e, he, hex⟩ := mem_orbKeys.1 h
      exact mem_orbKeys.2 ⟨e, (prefix_foldl_orbExt P _).subset he, hex⟩
    · exact ih _ p hp

theorem foldl_orbExt_eq_self (P : List ((Fin n × Perm (Fin n)) × Perm (Fin n))) {L : OrbList n}
    (h : ∀ p ∈ P, p.2 p.1.1 ∈ orbKeys L) : P.foldl orbExt L = L := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    rw [List.foldl_cons, orbExt_eq_self (h q List.mem_cons_self)]
    exact ih fun p hp => h p (List.mem_cons_of_mem q hp)

/-- `L` is closed under the generators. -/
def OClosed (S : List (Perm (Fin n))) (L : OrbList n) : Prop :=
  ∀ e ∈ L, ∀ s ∈ S, s e.1 ∈ orbKeys L

theorem prefix_orbRound (S : List (Perm (Fin n))) (L : OrbList n) : L <+: orbRound S L :=
  prefix_foldl_orbExt _ L

theorem nodup_orbRound (S : List (Perm (Fin n))) {L : OrbList n} (hL : (orbKeys L).Nodup) :
    (orbKeys (orbRound S L)).Nodup :=
  nodup_foldl_orbExt _ hL

theorem oValid_orbRound {S : List (Perm (Fin n))} {b : Fin n} {L : OrbList n}
    (hL : OValid S b L) : OValid S b (orbRound S L) :=
  oValid_foldl_orbExt _ (fun _ hp => mem_orbPairs.1 hp) hL

theorem orbRound_eq_self {S : List (Perm (Fin n))} {L : OrbList n} (h : OClosed S L) :
    orbRound S L = L :=
  foldl_orbExt_eq_self _ fun p hp => h p.1 (mem_orbPairs.1 hp).1 p.2 (mem_orbPairs.1 hp).2

/-- A round that adds no entry certifies closure. -/
theorem oClosed_of_length {S : List (Perm (Fin n))} {L : OrbList n}
    (h : (orbRound S L).length = L.length) : OClosed S L := by
  have heq : L = orbRound S L := (prefix_orbRound S L).eq_of_length h.symm
  intro e he s hs
  rw [heq]
  exact mem_orbKeys_foldl_orbExt _ L (e, s) (mem_orbPairs.2 ⟨he, hs⟩)

/-! ### `n` rounds -/

theorem orbIter_eq_self {S : List (Perm (Fin n))} {L : OrbList n} (h : OClosed S L) (k : ℕ) :
    orbIter S k L = L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbIter, orbRound_eq_self h, ih]

theorem prefix_orbIter (S : List (Perm (Fin n))) (k : ℕ) (L : OrbList n) : L <+: orbIter S k L := by
  induction k generalizing L with
  | zero => exact List.prefix_refl L
  | succ k ih => exact (prefix_orbRound S L).trans (ih _)

theorem nodup_orbIter (S : List (Perm (Fin n))) (k : ℕ) {L : OrbList n}
    (hL : (orbKeys L).Nodup) : (orbKeys (orbIter S k L)).Nodup := by
  induction k generalizing L with
  | zero => exact hL
  | succ k ih => exact ih (nodup_orbRound S hL)

theorem oValid_orbIter {S : List (Perm (Fin n))} {b : Fin n} (k : ℕ) {L : OrbList n}
    (hL : OValid S b L) : OValid S b (orbIter S k L) := by
  induction k generalizing L with
  | zero => exact hL
  | succ k ih => exact ih (oValid_orbRound hL)

/-- Each round either finds the list closed or adds an entry. -/
theorem orbIter_progress (S : List (Perm (Fin n))) (k : ℕ) (L : OrbList n) :
    OClosed S (orbIter S k L) ∨ L.length + k ≤ (orbIter S k L).length := by
  induction k generalizing L with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    by_cases hc : OClosed S L
    · left
      rw [orbIter_eq_self hc]
      exact hc
    · have hlen : L.length < (orbRound S L).length :=
        lt_of_le_of_ne (prefix_orbRound S L).length_le fun h => hc (oClosed_of_length h.symm)
      rcases ih (orbRound S L) with h | h
      · exact Or.inl h
      · right
        change L.length + (k + 1) ≤ (orbIter S k (orbRound S L)).length
        omega

theorem length_le_of_nodup {L : OrbList n} (hL : (orbKeys L).Nodup) : L.length ≤ n := by
  have := hL.length_le_card
  rwa [length_orbKeys, Fintype.card_fin] at this

theorem nodup_orbit (S : List (Perm (Fin n))) (b : Fin n) : (orbKeys (orbit S b)).Nodup :=
  nodup_orbIter S n (by simp [orbKeys])

theorem oValid_orbit (S : List (Perm (Fin n))) (b : Fin n) : OValid S b (orbit S b) := by
  refine oValid_orbIter n fun e he => ?_
  rw [List.mem_singleton] at he
  subst he
  exact ⟨Subgroup.one_mem _, rfl⟩

theorem prefix_orbit (S : List (Perm (Fin n))) (b : Fin n) : [(b, 1)] <+: orbit S b :=
  prefix_orbIter S n _

theorem orbit_closed (S : List (Perm (Fin n))) (b : Fin n) : OClosed S (orbit S b) := by
  rcases orbIter_progress S n [(b, 1)] with h | h
  · exact h
  · have := length_le_of_nodup (nodup_orbit S b)
    simp only [List.length_singleton] at h
    change 1 + n ≤ (orbit S b).length at h
    omega

theorem length_orbit_le (S : List (Perm (Fin n))) (b : Fin n) : (orbit S b).length ≤ n :=
  length_le_of_nodup (nodup_orbit S b)

theorem cost_orbIterP_le (O : GOracle) (S : List (Perm (Fin n))) (k : ℕ) {L : OrbList n}
    (hL : (orbKeys L).Nodup) :
    (orbIterP S k L).cost O ≤ k * (n * S.length * O.cost (.prim .step)) := by
  induction k generalizing L with
  | zero => simp [orbIterP]
  | succ k ih =>
    simp only [orbIterP, Prog.cost_bind, run_orbRoundP]
    have h1 := (cost_orbRoundP_le O S L).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (length_le_of_nodup hL)))
    have h2 := ih (nodup_orbRound S hL)
    rw [add_one_mul]
    omega

theorem cost_orbitP_le (O : GOracle) (S : List (Perm (Fin n))) (b : Fin n) :
    (orbitP S b).cost O ≤ n * (n * S.length * O.cost (.prim .step)) :=
  cost_orbIterP_le O S n (by simp [orbKeys])

/-! ### The orbit -/

/-- A permutation mapping a finite set into itself maps it onto itself. -/
theorem perm_inv_mem_of_mapsTo {s : Finset (Fin n)} {h : Perm (Fin n)} (hs : ∀ x ∈ s, h x ∈ s) :
    ∀ x ∈ s, h⁻¹ x ∈ s := by
  have himg : s.image h = s := Finset.eq_of_subset_of_card_le
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hs x hx)
    (by rw [Finset.card_image_of_injective _ h.injective])
  intro x hx
  rw [← himg] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  simpa using hy

/-- A closed list is closed under the generated group. -/
theorem mem_orbKeys_of_mem {S : List (Perm (Fin n))} {L : OrbList n} (hc : OClosed S L)
    {h : Perm (Fin n)} (hh : h ∈ genGroup S) : ∀ x ∈ orbKeys L, h x ∈ orbKeys L := by
  unfold genGroup at hh
  induction hh using Subgroup.closure_induction with
  | mem s hs =>
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_orbKeys.1 hx
    exact hc e he s hs
  | one => intro x hx; exact hx
  | mul g h _ _ hg hh =>
    intro x hx
    rw [Perm.mul_apply]
    exact hg _ (hh x hx)
  | inv g _ hg =>
    intro x hx
    have := perm_inv_mem_of_mapsTo (s := (orbKeys L).toFinset) (h := g)
      (fun y hy => List.mem_toFinset.2 (hg y (List.mem_toFinset.1 hy))) x
      (List.mem_toFinset.2 hx)
    exact List.mem_toFinset.1 this

theorem mem_orbKeys_iff {S : List (Perm (Fin n))} {b : Fin n} {L : OrbList n}
    (hv : OValid S b L) (hc : OClosed S L) (hb : [(b, 1)] <+: L) (x : Fin n) :
    x ∈ orbKeys L ↔ ∃ h ∈ genGroup S, h b = x := by
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := mem_orbKeys.1 hx
    exact ⟨e.2, (hv e he).1, (hv e he).2⟩
  · rintro ⟨h, hh, rfl⟩
    exact mem_orbKeys_of_mem hc hh b (mem_orbKeys.2 ⟨(b, 1), hb.subset (by simp), rfl⟩)

/-! ### The transversal -/

/-- The transversal element of `x`: the group element listed with `x`, and `1` if `x` is not
listed. -/
def transv (L : OrbList n) (x : Fin n) : Perm (Fin n) :=
  ((L.find? fun e => decide (e.1 = x)).map Prod.snd).getD 1

theorem transv_base {b : Fin n} {L : OrbList n} (hb : [(b, 1)] <+: L) : transv L b = 1 := by
  obtain ⟨t, rfl⟩ := hb
  simp [transv]

theorem transv_spec {S : List (Perm (Fin n))} {b : Fin n} {L : OrbList n} (hv : OValid S b L)
    {x : Fin n} (hx : x ∈ orbKeys L) : transv L x ∈ genGroup S ∧ transv L x b = x := by
  unfold transv
  cases hf : L.find? fun e => decide (e.1 = x) with
  | none =>
    obtain ⟨e, he, rfl⟩ := mem_orbKeys.1 hx
    have := List.find?_eq_none.1 hf e he
    simp at this
  | some e =>
    have he := List.mem_of_find?_eq_some hf
    have hex : e.1 = x := by simpa using List.find?_some hf
    simp only [Option.map_some, Option.getD_some]
    exact ⟨(hv e he).1, (hv e he).2.trans hex⟩

end GaloisGroups.E2E

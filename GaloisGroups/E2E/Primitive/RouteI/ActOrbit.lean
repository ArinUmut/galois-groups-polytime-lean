import GaloisGroups.E2E.Main.GroupOrderOrbit
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers

/-!
# Route I: orbit of an antiflag key with a transversal

`orbitActP` is the orbit-with-transversal search of `Main/GroupOrderOrbit.lean` with the points
`Fin n` replaced by an arbitrary key type `X` on which permutations of `Fin n` act through a
function `act`. The entries of the state are pairs `(x, α)` with `α ∈ ⟨gens⟩` and `act α x₀ = x`;
one round appends `(act s x, s * α)` for every unlisted key `act s x`, and a round that adds nothing
certifies closure under the generators.

Contents:
* `AFKey`, `actKey`, `canonKey`, `CanonKey`: antiflag keys `(P, H)`, the induced action, and the
  canonical-list form of the second component;
* `OrbListAct`, `orbKeysAct`, `orbExtAct`, `orbPairsAct`, `orbRoundAct`, `orbIterAct`, `orbitAct`:
  the search as a pure function;
* `orbRoundActP`, `orbIterActP`, `orbitActP`: the search as a program;
* `OValidAct`, `OClosedAct`: the entry invariant and generator-closure;
* `orbitActP_sound`: every entry is `(act α x₀, α)` with `α ∈ ⟨gens⟩`;
* `orbitActP_complete`: every key `act a x₀` with `a ∈ ⟨gens⟩` is listed once the fuel is at least
  the cardinality of the orbit;
* `orbitActP_cost`: the cost is bounded by fuel, orbit size and generator count.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.RouteI

open Equiv GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Antiflag keys -/

/-- An antiflag key: an optional point `P` (absent for the unitary case) and a point list `H`
(the canonical point set of the hyperplane `H₀`, or of `S ∩ P₀^⊥`). -/
abbrev AFKey (N : ℕ) : Type := Option (Fin N) × List (Fin N)

/-- The action of a permutation of `Fin N` on an antiflag key: move the point and the point set. -/
def actKey {N : ℕ} (τ : Perm (Fin N)) (x : AFKey N) : AFKey N :=
  (x.1.map τ, canonFinList (x.2.map τ))

/-- A key whose second component is already in canonical form. -/
def CanonKey {N : ℕ} (x : AFKey N) : Prop := canonFinList x.2 = x.2

/-- The canonical form of a key. -/
def canonKey {N : ℕ} (x : AFKey N) : AFKey N := (x.1, canonFinList x.2)

theorem canonFinList_canon {N : ℕ} (L : List (Fin N)) :
    canonFinList (canonFinList L) = canonFinList L := by
  simp only [canonFinList]
  congr 1
  funext x
  simp

theorem canonFinList_map {N : ℕ} (L : List (Fin N)) (τ : Perm (Fin N)) :
    canonFinList (L.map τ) = canonFinList ((canonFinList L).map τ) := by
  simp only [canonFinList]
  congr 1
  funext x
  simp

/-- The key action is multiplicative. -/
theorem actKey_mul {N : ℕ} (τ ρ : Perm (Fin N)) (x : AFKey N) :
    actKey (τ * ρ) x = actKey τ (actKey ρ x) := by
  obtain ⟨P, H⟩ := x
  have hP : Option.map (τ * ρ) P = Option.map τ (Option.map ρ P) := by
    cases P with
    | none => rfl
    | some a => rfl
  have hmap : H.map (τ * ρ) = (H.map ρ).map τ := by
    induction H with
    | nil => rfl
    | cons a t ih => simp [ih]
  have hH : canonFinList (H.map (τ * ρ)) = canonFinList ((canonFinList (H.map ρ)).map τ) := by
    rw [hmap, canonFinList_map]
  simp only [actKey, hP, hH]

/-- On a canonical key the identity acts trivially. -/
theorem actKey_one_of_canon {N : ℕ} {x : AFKey N} (hx : CanonKey x) :
    actKey (1 : Perm (Fin N)) x = x := by
  obtain ⟨P, H⟩ := x
  simp only [CanonKey] at hx
  simp [actKey, Equiv.Perm.one_def, hx]

/-- Every key produced by the action is canonical. -/
theorem canonKey_actKey {N : ℕ} (τ : Perm (Fin N)) (x : AFKey N) :
    CanonKey (actKey τ x) := by
  simp only [CanonKey, actKey, canonFinList_canon]

/-! ## 2. The orbit list -/

section Orbit

variable {n : ℕ} {X : Type} [DecidableEq X]

/-- Entries `(x, α)` of the orbit search. -/
abbrev OrbListAct (n : ℕ) (X : Type) : Type := List (X × Perm (Fin n))

/-- The keys of an orbit list. -/
def orbKeysAct (L : OrbListAct n X) : List X := L.map Prod.fst

/-- One extension step: append `(act s x, s * α)` for `p = ((x, α), s)` unless `act s x` is
already listed. -/
def orbExtAct (act : Perm (Fin n) → X → X) (L : OrbListAct n X)
    (p : (X × Perm (Fin n)) × Perm (Fin n)) : OrbListAct n X :=
  if L.any (fun e => decide (e.1 = act p.2 p.1.1)) then L
  else L ++ [(act p.2 p.1.1, normPerm (p.2 * p.1.2))]

/-- The pairs (entry, generator) handled by one round. -/
def orbPairsAct (S : List (Perm (Fin n))) (L : OrbListAct n X) :
    List ((X × Perm (Fin n)) × Perm (Fin n)) :=
  L.flatMap fun e => S.map fun s => (e, s)

/-- One round of the orbit search. -/
def orbRoundAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    (L : OrbListAct n X) : OrbListAct n X :=
  (orbPairsAct S L).foldl (orbExtAct act) L

/-- `k` rounds of the orbit search. -/
def orbIterAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) :
    ℕ → OrbListAct n X → OrbListAct n X
  | 0, L => L
  | k + 1, L => orbIterAct act S k (orbRoundAct act S L)

/-- The orbit of `b` under `⟨S⟩` with a transversal, after `fuel` rounds. -/
def orbitAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (b : X)
    (fuel : ℕ) : OrbListAct n X :=
  orbIterAct act S fuel [(b, 1)]

/-! ## 3. The orbit program -/

/-- One round as a program: one primitive step per pair (entry, generator). -/
def orbRoundActP (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    (L : OrbListAct n X) : GProg (OrbListAct n X) :=
  (orbPairsAct S L).foldlM (fun L p => do stepP; pure (orbExtAct act L p)) L

/-- `k` rounds as a program. -/
def orbIterActP (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) :
    ℕ → OrbListAct n X → GProg (OrbListAct n X)
  | 0, L => pure L
  | k + 1, L => do
    let L' ← orbRoundActP act S L
    orbIterActP act S k L'

/-- The orbit of `b` under `⟨S⟩` with a transversal, as a program. -/
def orbitActP (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (b : X)
    (fuel : ℕ) : GProg (OrbListAct n X) :=
  orbIterActP act S fuel [(b, 1)]

/-! ### Run and cost -/

theorem run_orbRoundActP (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (L : OrbListAct n X) :
    (orbRoundActP act S L).run O = orbRoundAct act S L := by
  simp only [orbRoundActP, orbRoundAct, run_foldlM, Prog.run_bind, Prog.run_pure']

theorem run_orbIterActP (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (k : ℕ) (L : OrbListAct n X) :
    (orbIterActP act S k L).run O = orbIterAct act S k L := by
  induction k generalizing L with
  | zero => rfl
  | succ k ih => simp only [orbIterActP, orbIterAct, Prog.run_bind, run_orbRoundActP, ih]

theorem run_orbitActP (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (b : X) (fuel : ℕ) :
    (orbitActP act S b fuel).run O = orbitAct act S b fuel :=
  run_orbIterActP O act S fuel _

theorem length_orbPairsAct (S : List (Perm (Fin n))) (L : OrbListAct n X) :
    (orbPairsAct S L).length = L.length * S.length := by
  induction L with
  | nil => simp [orbPairsAct]
  | cons e L ih =>
    simp only [orbPairsAct, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]
    ring

theorem mem_orbPairsAct {S : List (Perm (Fin n))} {L : OrbListAct n X}
    {p : (X × Perm (Fin n)) × Perm (Fin n)} :
    p ∈ orbPairsAct S L ↔ p.1 ∈ L ∧ p.2 ∈ S := by
  rcases p with ⟨e, s⟩
  simp [orbPairsAct]

theorem cost_orbRoundActP_le (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (L : OrbListAct n X) :
    (orbRoundActP act S L).cost O ≤ L.length * S.length * O.cost (.prim .step) := by
  rw [← length_orbPairsAct S L]
  unfold orbRoundActP
  refine Prog.cost_foldlM_le O _ _ _ fun s p _ => ?_
  simp only [Prog.cost_bind, cost_stepP, Prog.cost_pure', Nat.add_zero, le_refl]

/-! ## 4. One extension step -/

theorem orbKeysAct_append (L L' : OrbListAct n X) :
    orbKeysAct (L ++ L') = orbKeysAct L ++ orbKeysAct L' :=
  List.map_append

theorem length_orbKeysAct (L : OrbListAct n X) : (orbKeysAct L).length = L.length :=
  List.length_map _

theorem mem_orbKeysAct {L : OrbListAct n X} {x : X} :
    x ∈ orbKeysAct L ↔ ∃ e ∈ L, e.1 = x := by
  simp [orbKeysAct]

theorem any_eq_true_iff_mem_orbKeysAct (L : OrbListAct n X) (y : X) :
    L.any (fun e => decide (e.1 = y)) = true ↔ y ∈ orbKeysAct L := by
  simp [mem_orbKeysAct]

theorem prefix_orbExtAct (act : Perm (Fin n) → X → X) (L : OrbListAct n X) (p) :
    L <+: orbExtAct act L p := by
  unfold orbExtAct
  split
  · exact List.prefix_refl L
  · exact List.prefix_append L _

theorem mem_orbKeysAct_orbExtAct (act : Perm (Fin n) → X → X) (L : OrbListAct n X)
    (p : (X × Perm (Fin n)) × Perm (Fin n)) :
    act p.2 p.1.1 ∈ orbKeysAct (orbExtAct act L p) := by
  unfold orbExtAct
  split
  · rename_i h
    exact (any_eq_true_iff_mem_orbKeysAct L _).1 h
  · simp [orbKeysAct_append, orbKeysAct]

theorem orbExtAct_eq_self {act : Perm (Fin n) → X → X} {L : OrbListAct n X}
    {p : (X × Perm (Fin n)) × Perm (Fin n)}
    (h : act p.2 p.1.1 ∈ orbKeysAct L) : orbExtAct act L p = L := by
  unfold orbExtAct
  rw [if_pos ((any_eq_true_iff_mem_orbKeysAct L _).2 h)]

theorem nodup_orbExtAct (act : Perm (Fin n) → X → X) {L : OrbListAct n X}
    (hL : (orbKeysAct L).Nodup) (p) :
    (orbKeysAct (orbExtAct act L p)).Nodup := by
  unfold orbExtAct
  split
  · exact hL
  · rename_i h
    rw [orbKeysAct_append]
    refine List.nodup_append.2 ⟨hL, by simp [orbKeysAct], ?_⟩
    intro a ha b hb
    simp only [orbKeysAct, List.map_cons, List.map_nil, List.mem_singleton] at hb
    rintro rfl
    exact h ((any_eq_true_iff_mem_orbKeysAct L _).2 (hb ▸ ha))

/-- The orbit-list invariant: every entry `(x, α)` has `α ∈ ⟨S⟩` and `act α b = x`. -/
def OValidAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (b : X)
    (L : OrbListAct n X) : Prop :=
  ∀ e ∈ L, e.2 ∈ genGroup S ∧ act e.2 b = e.1

theorem oValidAct_orbExtAct {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L : OrbListAct n X} (hL : OValidAct act S b L)
    {p : (X × Perm (Fin n)) × Perm (Fin n)} (hp1 : p.1 ∈ L) (hp2 : p.2 ∈ S)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y)) :
    OValidAct act S b (orbExtAct act L p) := by
  unfold orbExtAct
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
      · simp only [normPerm_eq, Perm.mul_apply, h2, hactm]

/-! ## 5. One round -/

theorem prefix_foldl_orbExtAct (act : Perm (Fin n) → X → X)
    (P : List ((X × Perm (Fin n)) × Perm (Fin n))) (L : OrbListAct n X) :
    L <+: P.foldl (orbExtAct act) L := by
  induction P generalizing L with
  | nil => exact List.prefix_refl L
  | cons p P ih => exact (prefix_orbExtAct act L p).trans (ih _)

theorem nodup_foldl_orbExtAct (act : Perm (Fin n) → X → X)
    (P : List ((X × Perm (Fin n)) × Perm (Fin n))) {L : OrbListAct n X}
    (hL : (orbKeysAct L).Nodup) : (orbKeysAct (P.foldl (orbExtAct act) L)).Nodup :=
  foldl_inv (fun L => (orbKeysAct L).Nodup) (orbExtAct act) P L hL
    fun L hL p _ => nodup_orbExtAct act hL p

theorem oValidAct_foldl_orbExtAct {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L₀ : OrbListAct n X}
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (P : List ((X × Perm (Fin n)) × Perm (Fin n))) (hP : ∀ p ∈ P, p.1 ∈ L₀ ∧ p.2 ∈ S)
    (hL : OValidAct act S b L₀) : OValidAct act S b (P.foldl (orbExtAct act) L₀) := by
  refine (foldl_inv (fun L => L₀ <+: L ∧ OValidAct act S b L) (orbExtAct act) P L₀
    ⟨List.prefix_refl L₀, hL⟩ (fun L hL p hp => ⟨hL.1.trans (prefix_orbExtAct act L p), ?_⟩)).2
  exact oValidAct_orbExtAct hL.2 (hL.1.subset (hP p hp).1) (hP p hp).2 hactm

theorem mem_orbKeysAct_foldl_orbExtAct (act : Perm (Fin n) → X → X)
    (P : List ((X × Perm (Fin n)) × Perm (Fin n)))
    (L : OrbListAct n X) : ∀ p ∈ P, act p.2 p.1.1 ∈ orbKeysAct (P.foldl (orbExtAct act) L) := by
  induction P generalizing L with
  | nil => simp
  | cons q P ih =>
    intro p hp
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hp with hpq | hp
    · subst hpq
      have h := mem_orbKeysAct_orbExtAct act L p
      obtain ⟨e, he, hex⟩ := mem_orbKeysAct.1 h
      exact mem_orbKeysAct.2 ⟨e, (prefix_foldl_orbExtAct act P _).subset he, hex⟩
    · exact ih _ p hp

theorem foldl_orbExtAct_eq_self (act : Perm (Fin n) → X → X)
    (P : List ((X × Perm (Fin n)) × Perm (Fin n))) {L : OrbListAct n X}
    (h : ∀ p ∈ P, act p.2 p.1.1 ∈ orbKeysAct L) : P.foldl (orbExtAct act) L = L := by
  induction P with
  | nil => rfl
  | cons q P ih =>
    rw [List.foldl_cons, orbExtAct_eq_self (h q List.mem_cons_self)]
    exact ih fun p hp => h p (List.mem_cons_of_mem q hp)

/-- `L` is closed under the generators. -/
def OClosedAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    (L : OrbListAct n X) : Prop :=
  ∀ e ∈ L, ∀ s ∈ S, act s e.1 ∈ orbKeysAct L

theorem prefix_orbRoundAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    (L : OrbListAct n X) : L <+: orbRoundAct act S L :=
  prefix_foldl_orbExtAct _ _ L

theorem nodup_orbRoundAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    {L : OrbListAct n X} (hL : (orbKeysAct L).Nodup) :
    (orbKeysAct (orbRoundAct act S L)).Nodup :=
  nodup_foldl_orbExtAct _ _ hL

theorem oValidAct_orbRoundAct {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L : OrbListAct n X}
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (hL : OValidAct act S b L) : OValidAct act S b (orbRoundAct act S L) :=
  oValidAct_foldl_orbExtAct hactm _ (fun _ hp => mem_orbPairsAct.1 hp) hL

theorem orbRoundAct_eq_self {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {L : OrbListAct n X} (h : OClosedAct act S L) : orbRoundAct act S L = L :=
  foldl_orbExtAct_eq_self act _ fun p hp =>
    h p.1 (mem_orbPairsAct.1 hp).1 p.2 (mem_orbPairsAct.1 hp).2

/-- A round that adds no entry certifies closure. -/
theorem oClosedAct_of_length {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {L : OrbListAct n X} (h : (orbRoundAct act S L).length = L.length) : OClosedAct act S L := by
  have heq : L = orbRoundAct act S L := (prefix_orbRoundAct act S L).eq_of_length h.symm
  intro e he s hs
  rw [heq]
  exact mem_orbKeysAct_foldl_orbExtAct act _ L (e, s) (mem_orbPairsAct.2 ⟨he, hs⟩)

/-! ## 6. `fuel` rounds -/

theorem orbIterAct_eq_self {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {L : OrbListAct n X} (h : OClosedAct act S L) (k : ℕ) : orbIterAct act S k L = L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbIterAct, orbRoundAct_eq_self h, ih]

theorem prefix_orbIterAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (k : ℕ)
    (L : OrbListAct n X) : L <+: orbIterAct act S k L := by
  induction k generalizing L with
  | zero => exact List.prefix_refl L
  | succ k ih => exact (prefix_orbRoundAct act S L).trans (ih _)

theorem nodup_orbIterAct (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (k : ℕ)
    {L : OrbListAct n X} (hL : (orbKeysAct L).Nodup) :
    (orbKeysAct (orbIterAct act S k L)).Nodup := by
  induction k generalizing L with
  | zero => exact hL
  | succ k ih => exact ih (nodup_orbRoundAct act S hL)

theorem oValidAct_orbIterAct {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (k : ℕ) {L : OrbListAct n X} (hL : OValidAct act S b L) :
    OValidAct act S b (orbIterAct act S k L) := by
  induction k generalizing L with
  | zero => exact hL
  | succ k ih => exact ih (oValidAct_orbRoundAct hactm hL)

/-- Each round either finds the list closed or adds an entry. -/
theorem orbIterAct_progress (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n))) (k : ℕ)
    (L : OrbListAct n X) :
    OClosedAct act S (orbIterAct act S k L) ∨ L.length + k ≤ (orbIterAct act S k L).length := by
  induction k generalizing L with
  | zero => exact Or.inr le_rfl
  | succ k ih =>
    by_cases hc : OClosedAct act S L
    · left
      rw [orbIterAct_eq_self hc]
      exact hc
    · have hlen : L.length < (orbRoundAct act S L).length :=
        lt_of_le_of_ne (prefix_orbRoundAct act S L).length_le fun h =>
          hc (oClosedAct_of_length h.symm)
      rcases ih (orbRoundAct act S L) with h | h
      · exact Or.inl h
      · right
        change L.length + (k + 1) ≤ (orbIterAct act S k (orbRoundAct act S L)).length
        omega

/-! ## 7. The orbit set -/

/-- The set of keys in the orbit of `b` under `⟨S⟩`. -/
noncomputable def orbitActSet (act : Perm (Fin n) → X → X) (S : List (Perm (Fin n)))
    (b : X) : Finset X :=
  letI : Fintype (genGroup S) := Fintype.ofFinite _
  Finset.univ.image fun a : genGroup S => act a.1 b

theorem mem_orbitActSet {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))} {b x : X} :
    x ∈ orbitActSet act S b ↔ ∃ a ∈ genGroup S, act a b = x := by
  simp only [orbitActSet, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists,
    exists_prop]

/-- A valid entry list has no more entries than the orbit. -/
theorem length_le_card_orbitActSet {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L : OrbListAct n X} (hv : OValidAct act S b L)
    (hnd : (orbKeysAct L).Nodup) : L.length ≤ (orbitActSet act S b).card := by
  have hlen : ((orbKeysAct L).toFinset).card = L.length := by
    rw [List.toFinset_card_of_nodup hnd, length_orbKeysAct]
  rw [← hlen]
  refine Finset.card_le_card ?_
  intro x hx
  rw [List.mem_toFinset] at hx
  obtain ⟨e, he, rfl⟩ := mem_orbKeysAct.1 hx
  obtain ⟨hgen, hb⟩ := hv e he
  exact mem_orbitActSet.2 ⟨e.2, hgen, hb⟩

/-! ## 8. Soundness, completeness, cost -/

/-- A closed list is closed under the generated group. -/
theorem mem_orbKeysAct_of_mem {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L : OrbListAct n X} (hv : OValidAct act S b L) (hc : OClosedAct act S L)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    {h : Perm (Fin n)} (hh : h ∈ genGroup S) :
    ∀ x ∈ orbKeysAct L, act h x ∈ orbKeysAct L := by
  have hone : ∀ t : Perm (Fin n), act 1 (act t b) = act t b := fun t => by
    rw [← hactm 1 t b, one_mul]
  induction hh using Subgroup.closure_induction with
  | mem s hs =>
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_orbKeysAct.1 hx
    exact hc e he s hs
  | one =>
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_orbKeysAct.1 hx
    obtain ⟨-, hb⟩ := hv e he
    rw [← hb, hone e.2]
    exact mem_orbKeysAct.2 ⟨e, he, hb.symm⟩
  | mul g h _ _ hg hh' =>
    intro x hx
    rw [hactm g h x]
    exact hg _ (hh' x hx)
  | inv g _ hg =>
    intro x hx
    set T := (orbKeysAct L).toFinset with hT
    have hmaps : ∀ y ∈ T, act g y ∈ T := fun y hy =>
      List.mem_toFinset.2 (hg y (List.mem_toFinset.1 hy))
    have hinj : Set.InjOn (act g) (↑T : Set X) := by
      intro x₁ hx₁ x₂ hx₂ hxy
      obtain ⟨e₁, he₁, rfl⟩ := mem_orbKeysAct.1 (List.mem_toFinset.1 hx₁)
      obtain ⟨e₂, he₂, rfl⟩ := mem_orbKeysAct.1 (List.mem_toFinset.1 hx₂)
      obtain ⟨-, hb₁⟩ := hv e₁ he₁
      obtain ⟨-, hb₂⟩ := hv e₂ he₂
      rw [← hb₁, ← hb₂] at hxy
      have h₁ : act g⁻¹ (act g (act e₁.2 b)) = act e₁.2 b := by
        rw [← hactm g⁻¹ g (act e₁.2 b), inv_mul_cancel, hone e₁.2]
      have h₂ : act g⁻¹ (act g (act e₂.2 b)) = act e₂.2 b := by
        rw [← hactm g⁻¹ g (act e₂.2 b), inv_mul_cancel, hone e₂.2]
      rw [hxy] at h₁
      have h12 : act e₁.2 b = act e₂.2 b := h₁.symm.trans h₂
      rw [hb₁, hb₂] at h12
      exact h12
    have hsub : T.image (act g) ⊆ T := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
      exact hmaps z hz
    have himg : T.image (act g) = T :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
    have hxT : x ∈ T := List.mem_toFinset.2 hx
    rw [← himg] at hxT
    obtain ⟨y, hyT, hgy⟩ := Finset.mem_image.1 hxT
    obtain ⟨e, he, hb⟩ := mem_orbKeysAct.1 hx
    obtain ⟨-, hbe⟩ := hv e he
    obtain ⟨e', he', hb'⟩ := mem_orbKeysAct.1 (List.mem_toFinset.1 hyT)
    obtain ⟨-, hbe'⟩ := hv e' he'
    have hgy' : act g (act e'.2 b) = act e.2 b := by
      rw [← hb', ← hbe', ← hb, ← hbe] at hgy
      exact hgy
    have hgoal : act g⁻¹ x = y := by
      rw [← hb, ← hbe, ← hb', ← hbe']
      calc act g⁻¹ (act e.2 b)
          = act g⁻¹ (act g (act e'.2 b)) := by rw [hgy']
        _ = act (g⁻¹ * g) (act e'.2 b) := (hactm g⁻¹ g (act e'.2 b)).symm
        _ = act 1 (act e'.2 b) := by rw [inv_mul_cancel]
        _ = act e'.2 b := hone e'.2
    rw [hgoal]
    exact List.mem_toFinset.1 hyT

/-- A closed valid list meets the orbit exactly. -/
theorem mem_orbKeysAct_iff {act : Perm (Fin n) → X → X} {S : List (Perm (Fin n))}
    {b : X} {L : OrbListAct n X} (hv : OValidAct act S b L) (hc : OClosedAct act S L)
    (hb : [(b, 1)] <+: L)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y)) (x : X) :
    x ∈ orbKeysAct L ↔ ∃ h ∈ genGroup S, act h b = x := by
  constructor
  · intro hx
    obtain ⟨e, he, rfl⟩ := mem_orbKeysAct.1 hx
    exact ⟨e.2, (hv e he).1, (hv e he).2⟩
  · rintro ⟨h, hh, rfl⟩
    exact mem_orbKeysAct_of_mem hv hc hactm hh b
      (mem_orbKeysAct.2 ⟨(b, 1), hb.subset (by simp), rfl⟩)

/-- Every entry `(x, α)` produced by the search satisfies `α ∈ ⟨S⟩` and `act α b = x`. -/
theorem orbitActP_sound (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (b : X) (fuel : ℕ) (hact1 : act 1 b = b)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y)) :
    OValidAct act S b ((orbitActP act S b fuel).run O) := by
  rw [run_orbitActP]
  refine oValidAct_orbIterAct hactm fuel ?_
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact ⟨Subgroup.one_mem _, hact1⟩

/-- Every key of the form `act a b` with `a ∈ ⟨S⟩` is listed once the fuel is at least the
cardinality of the orbit. -/
theorem orbitActP_complete (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (b : X) (fuel : ℕ) (hact1 : act 1 b = b)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (hfuel : (orbitActSet act S b).card ≤ fuel) {a : Perm (Fin n)} (ha : a ∈ genGroup S) :
    act a b ∈ orbKeysAct ((orbitActP act S b fuel).run O) := by
  rw [run_orbitActP]
  have hbase : OValidAct act S b [(b, 1)] := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨Subgroup.one_mem _, hact1⟩
  have hv : OValidAct act S b (orbIterAct act S fuel [(b, 1)]) :=
    oValidAct_orbIterAct hactm fuel hbase
  have hnd : (orbKeysAct (orbIterAct act S fuel [(b, 1)])).Nodup :=
    nodup_orbIterAct act S fuel (by simp [orbKeysAct])
  have hpre : [(b, 1)] <+: orbIterAct act S fuel [(b, 1)] :=
    prefix_orbIterAct act S fuel _
  rcases orbIterAct_progress act S fuel [(b, 1)] with hclosed | hlen
  · exact (mem_orbKeysAct_iff hv hclosed hpre hactm (act a b)).2 ⟨a, ha, rfl⟩
  · exfalso
    have hle := length_le_card_orbitActSet hv hnd
    simp only [List.length_cons, List.length_nil] at hlen
    omega

/-- The search is closed once the fuel is at least the cardinality of the orbit. -/
theorem orbitActP_closed (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (b : X) (fuel : ℕ) (hact1 : act 1 b = b)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (hfuel : (orbitActSet act S b).card ≤ fuel) :
    OClosedAct act S ((orbitActP act S b fuel).run O) := by
  rw [run_orbitActP]
  have hbase : OValidAct act S b [(b, 1)] := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨Subgroup.one_mem _, hact1⟩
  have hnd : (orbKeysAct (orbIterAct act S fuel [(b, 1)])).Nodup :=
    nodup_orbIterAct act S fuel (by simp [orbKeysAct])
  rcases orbIterAct_progress act S fuel [(b, 1)] with hclosed | hlen
  · exact hclosed
  · exfalso
    have hv : OValidAct act S b (orbIterAct act S fuel [(b, 1)]) :=
      oValidAct_orbIterAct hactm fuel hbase
    have hle := length_le_card_orbitActSet hv hnd
    simp only [List.length_cons, List.length_nil] at hlen
    omega

/-- The cost of `fuel` rounds is at most `fuel` times the per-round bound given by the orbit
size and the generator count. -/
theorem cost_orbIterActP_le (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (k : ℕ) {b : X} {L : OrbListAct n X} {m : ℕ}
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y))
    (hL : OValidAct act S b L) (hnd : (orbKeysAct L).Nodup)
    (hm : ∀ L : OrbListAct n X, OValidAct act S b L → (orbKeysAct L).Nodup → L.length ≤ m) :
    (orbIterActP act S k L).cost O ≤ k * (m * S.length * O.cost (.prim .step)) := by
  induction k generalizing L with
  | zero => simp [orbIterActP]
  | succ k ih =>
    simp only [orbIterActP, Prog.cost_bind, run_orbRoundActP]
    have hstep : (orbRoundActP act S L).cost O ≤ m * S.length * O.cost (.prim .step) :=
      (cost_orbRoundActP_le O act S L).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hm L hL hnd)))
    have hrec := ih (oValidAct_orbRoundAct hactm hL) (nodup_orbRoundAct act S hnd)
    rw [add_one_mul]
    omega

/-- Cost of the orbit program in terms of fuel, orbit size and generator count. -/
theorem orbitActP_cost (O : GOracle) (act : Perm (Fin n) → X → X)
    (S : List (Perm (Fin n))) (b : X) (fuel : ℕ) (hact1 : act 1 b = b)
    (hactm : ∀ (π ρ : Perm (Fin n)) (y : X), act (π * ρ) y = act π (act ρ y)) :
    (orbitActP act S b fuel).cost O ≤
      fuel * ((orbitActSet act S b).card * S.length * O.cost (.prim .step)) := by
  unfold orbitActP
  have hbase : OValidAct act S b [(b, 1)] := by
    intro e he
    rw [List.mem_singleton] at he
    subst he
    exact ⟨Subgroup.one_mem _, hact1⟩
  refine cost_orbIterActP_le O act S fuel (L := [(b, 1)]) hactm hbase ?_ ?_
  · simp [orbKeysAct]
  · intro L hv hnd
    exact length_le_card_orbitActSet hv hnd

end Orbit

end GaloisGroups.E2E.Primitive.RouteI

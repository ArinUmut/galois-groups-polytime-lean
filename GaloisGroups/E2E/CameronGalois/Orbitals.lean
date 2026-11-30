import Mathlib
import GaloisGroups.E2E.CameronGalois.StructComplete
import GaloisGroups.E2E.CameronGalois.Bridge

/-!
# Orbital graphs from the orbit lists (Algorithm 3.7, steps 1–2)

* `pairEmb`, `orbitGraphData orb x₀` (the graph on the roots whose edges are the pairs in the orbit of
  `x₀`, symmetrized, as `GraphData` for the factorization query), `orbitGraph_adj`.
* `orbitGraph_invariant`: for an orbit list satisfying the specification of
  `ResolventTupleOrbitsSpec` (`t = 2`), `G` acts by automorphisms of each orbital graph.
* `boxPi_const_connected`: a Cartesian power of a connected graph is connected; `gammaJ_connected`.
-/

namespace GaloisGroups

open Equiv E2E

open scoped Classical

/-- The pair `(i, j)` as an injective `2`-tuple. -/
def pairEmb {n : ℕ} (i j : Fin n) (h : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] theorem pairEmb_zero {n : ℕ} (i j : Fin n) (h : i ≠ j) : pairEmb i j h 0 = i := rfl

@[simp] theorem pairEmb_one {n : ℕ} (i j : Fin n) (h : i ≠ j) : pairEmb i j h 1 = j := rfl

/-- The orbital graph of the pair `x₀`: `i ~ j` iff `(i, j)` lies in the orbit of `x₀` (read
symmetrically by `GraphData.toGraph`). -/
noncomputable def orbitGraphData {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n) :
    GraphData :=
  ⟨n, fun i j => if h : i ≠ j then decide (SameBlock orb x₀ (pairEmb i j h)) else false⟩

theorem orbitGraph_adj {n : ℕ} (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n)
    (i j : Fin n) : (orbitGraphData orb x₀).toGraph.Adj i j ↔
      ∃ h : i ≠ j, SameBlock orb x₀ (pairEmb i j h) ∨ SameBlock orb x₀ (pairEmb j i (Ne.symm h)) := by
  change (i ≠ j ∧ (_ = true ∨ _ = true)) ↔ _
  constructor
  · rintro ⟨h, h1 | h1⟩
    · simp only [orbitGraphData, dif_pos h, decide_eq_true_eq] at h1
      exact ⟨h, Or.inl h1⟩
    · simp only [orbitGraphData, dif_pos (Ne.symm h), decide_eq_true_eq] at h1
      exact ⟨h, Or.inr h1⟩
  · rintro ⟨h, h1 | h1⟩
    · exact ⟨h, Or.inl (by simp only [orbitGraphData, dif_pos h, decide_eq_true_eq]; exact h1)⟩
    · exact ⟨h, Or.inr (by
        simp only [orbitGraphData, dif_pos (Ne.symm h), decide_eq_true_eq]; exact h1)⟩

theorem pairEmb_trans {n : ℕ} (i j : Fin n) (h : i ≠ j) (π : Perm (Fin n)) :
    (pairEmb i j h).trans π.toEmbedding = pairEmb (π i) (π j) (π.injective.ne h) := by
  refine Function.Embedding.ext fun a => ?_
  fin_cases a <;> rfl

/-- **`G` acts by automorphisms of the orbital graphs.** -/
theorem orbitGraph_invariant {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {orb : List (List (Fin 2 ↪ Fin n))}
    (horb : ∀ x y : Fin 2 ↪ Fin n, SameBlock orb x y ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₀ : Fin 2 ↪ Fin n) (g : Perm (Fin n)) (hg : g ∈ G) (i j : Fin n) :
    (orbitGraphData orb x₀).toGraph.Adj (g i) (g j) ↔ (orbitGraphData orb x₀).toGraph.Adj i j := by
  have key : ∀ (g : Perm (Fin n)), g ∈ G → ∀ i j (h : i ≠ j),
      SameBlock orb x₀ (pairEmb i j h) →
        SameBlock orb x₀ (pairEmb (g i) (g j) (g.injective.ne h)) := by
    intro g hg i j h hs
    obtain ⟨π, hπ, hπe⟩ := (horb _ _).1 hs
    refine (horb _ _).2 ⟨g * π, G.mul_mem hg hπ, ?_⟩
    refine Function.Embedding.ext fun a => ?_
    have hπa : π (x₀ a) = pairEmb i j h a := congrArg (fun e : Fin 2 ↪ Fin n => e a) hπe
    change g (π (x₀ a)) = pairEmb (g i) (g j) _ a
    rw [hπa]
    fin_cases a <;> rfl
  have key' : ∀ (g : Perm (Fin n)), g ∈ G → ∀ i j,
      (orbitGraphData orb x₀).toGraph.Adj i j → (orbitGraphData orb x₀).toGraph.Adj (g i) (g j) := by
    intro g hg i j hij
    obtain ⟨h, h1 | h1⟩ := (orbitGraph_adj orb x₀ i j).1 hij
    · exact (orbitGraph_adj orb x₀ _ _).2 ⟨g.injective.ne h, Or.inl (key g hg i j h h1)⟩
    · exact (orbitGraph_adj orb x₀ _ _).2 ⟨g.injective.ne h, Or.inr (key g hg j i _ h1)⟩
  refine ⟨fun hij => ?_, key' g hg i j⟩
  have := key' g⁻¹ (G.inv_mem hg) (g i) (g j) hij
  simpa using this

/-! ### Connectivity of Cartesian powers -/

theorem boxPi_update_adj {V : Type*} [DecidableEq V] {r : ℕ} {F : SimpleGraph V}
    (x : Fin r → V) (c : Fin r) {u w : V} (h : F.Adj u w) :
    (boxPi fun _ : Fin r => F).Adj (Function.update x c u) (Function.update x c w) :=
  ⟨c, by simpa using h, fun d hd => by simp [Function.update_of_ne hd]⟩

theorem boxPi_walk_reachable {V : Type*} [DecidableEq V] {r : ℕ} {F : SimpleGraph V}
    (x : Fin r → V) (c : Fin r) {u w : V} (p : F.Walk u w) :
    (boxPi fun _ : Fin r => F).Reachable (Function.update x c u) (Function.update x c w) := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (boxPi_update_adj x c h).reachable.trans ih

theorem boxPi_update_reachable {V : Type*} [DecidableEq V] {r : ℕ} {F : SimpleGraph V}
    (hF : F.Connected) (x : Fin r → V) (c : Fin r) (w : V) :
    (boxPi fun _ : Fin r => F).Reachable x (Function.update x c w) := by
  obtain ⟨p⟩ := hF.preconnected (x c) w
  have := boxPi_walk_reachable x c p
  rwa [Function.update_eq_self] at this

/-- **A Cartesian power of a connected graph is connected.** -/
theorem boxPi_const_connected {V : Type*} [DecidableEq V] {r : ℕ} {F : SimpleGraph V}
    (hF : F.Connected) : (boxPi fun _ : Fin r => F).Connected := by
  haveI : Nonempty V := hF.nonempty
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y => ?_, inferInstance⟩
  have hz : ∀ s : Finset (Fin r),
      (boxPi fun _ : Fin r => F).Reachable x (fun c => if c ∈ s then y c else x c) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using SimpleGraph.Reachable.refl x
    · intro c s hc ih
      have heq : (fun d => if d ∈ insert c s then y d else x d) =
          Function.update (fun d => if d ∈ s then y d else x d) c (y c) := by
        funext d
        by_cases hd : d = c
        · subst hd
          simp
        · simp [Function.update_of_ne hd, hd]
      rw [heq]
      exact ih.trans (boxPi_update_reachable hF _ c (y c))
  simpa using hz Finset.univ

theorem johnsonPow_connected {m k r : ℕ} (hk : k ≤ m) : (johnsonPow (Fin m) k r).Connected :=
  boxPi_const_connected (johnson_connected (by rw [Fintype.card_fin]; exact hk))

theorem gammaJ_connected {Ω : Type} {m k r : ℕ}
    (ι₀ : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})) (hk : k ≤ m) :
    (gammaJ ι₀).Connected :=
  (SimpleGraph.Iso.connected_iff (gammaJIso ι₀)).2 (johnsonPow_connected hk)

end GaloisGroups
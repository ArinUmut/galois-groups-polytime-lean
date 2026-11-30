import Mathlib
import GaloisGroups.E2E.Main.GroupOrderSift
import GaloisGroups.E2E.Main.GroupOrderSchreier

/-!
# The order of a permutation group (Schreier–Sims)

`groupOrderP n gens` computes `|⟨gens⟩|` for `gens` a list of permutations of `Fin n`
(`run_groupOrderP`), at cost polynomial in `n + |gens|` (`cost_groupOrderP`).

Algorithm (the stabilizer chain along the base `0, 1, …, n - 1`). The input is first reduced by
Sims' filter to at most `n²` generators of the same group. At level `b`, with generators `S` of
`H_b`, the pointwise stabilizer of `0, …, b - 1` in `G`:

1. the orbit `L` of `b` under `H_b`, with a transversal, by `n` rounds of breadth-first search;
2. the `|S| · |L|` Schreier generators of `H_b ∩ Stab(b) = H_{b+1}` (Schreier's lemma), reduced by
   Sims' filter to at most `n²` generators;
3. `|H_b| = |L| · |H_{b+1}|` (orbit–stabilizer).

Since `H_n = 1`, `|G|` is the product of the orbit lengths. Every level costs `O(n⁷)` primitive
steps and the initial filter `O(|gens| · n³)`.
-/

namespace GaloisGroups.E2E

open Equiv _root_.GaloisGroups.E2E.Core

variable {n : ℕ}

@[simp] theorem tableGens_nil : tableGens ([] : Table n) = [] := rfl

/-- One level of the stabilizer chain on the state `(S, acc)`: generators of the stabilizer of the
base point, and `acc` times the orbit length. -/
def level (st : List (Perm (Fin n)) × ℕ) (b : Fin n) : List (Perm (Fin n)) × ℕ :=
  (tableGens (sims [] (schreierGens st.1 (orbit st.1 b))), st.2 * (orbit st.1 b).length)

/-- One level of the stabilizer chain as a program.

Uncharged local steps:
* those of `orbitP` and `simsP`;
* forming the Schreier generators `schreierGens`: per generator, two searches of the orbit list for
  the transversal elements (`O(n)` comparisons of points) and two compositions and an inversion of
  permutations of `Fin n` (`O(n)`); each generator is then sifted, at a charge of at least one
  primitive step;
* `acc * |L|`: a product of numbers below `n!` and `n + 1`, once per level. -/
def levelP (st : List (Perm (Fin n)) × ℕ) (b : Fin n) : GProg (List (Perm (Fin n)) × ℕ) := do
  let L ← orbitP st.1 b
  let T ← simsP [] (schreierGens st.1 L)
  pure (tableGens T, st.2 * L.length)

theorem run_levelP (O : GOracle) (st : List (Perm (Fin n)) × ℕ) (b : Fin n) :
    (levelP st b).run O = level st b := by
  simp only [levelP, level, Prog.run_bind, run_orbitP, run_simsP, Prog.run_pure']

/-- One level: the new generators generate `H ∩ Stab(b)`, and `acc · |H|` is unchanged. -/
theorem level_spec (st : List (Perm (Fin n)) × ℕ) (b : Fin n) :
    genGroup (level st b).1 = genGroup st.1 ⊓ MulAction.stabilizer (Perm (Fin n)) b ∧
      (level st b).2 * Nat.card (genGroup (level st b).1) = st.2 * Nat.card (genGroup st.1) := by
  have hv := oValid_orbit st.1 b
  have hc := orbit_closed st.1 b
  have hb := prefix_orbit st.1 b
  have hnd := nodup_orbit st.1 b
  have hg : genGroup (level st b).1 = genGroup st.1 ⊓ MulAction.stabilizer (Perm (Fin n)) b := by
    change genGroup (tableGens (sims [] (schreierGens st.1 (orbit st.1 b)))) = _
    rw [(sims_spec tInv_nil _).2, tableGens_nil, List.append_nil,
      genGroup_schreierGens hv hc hb]
  refine ⟨hg, ?_⟩
  rw [hg, card_genGroup hv hc hb hnd]
  change st.2 * (orbit st.1 b).length * _ = _
  ring

/-- The levels along a list of base points. -/
theorem foldl_level_spec (l : List (Fin n)) (st : List (Perm (Fin n)) × ℕ) :
    (l.foldl level st).2 * Nat.card (genGroup (l.foldl level st).1) =
        st.2 * Nat.card (genGroup st.1) ∧
      genGroup (l.foldl level st).1 ≤ genGroup st.1 ∧
      ∀ g ∈ genGroup (l.foldl level st).1, ∀ b ∈ l, g b = b := by
  induction l generalizing st with
  | nil => exact ⟨rfl, le_rfl, fun _ _ _ hb => absurd hb List.not_mem_nil⟩
  | cons b l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (level st b)
    obtain ⟨g1, g2⟩ := level_spec st b
    rw [List.foldl_cons]
    refine ⟨h1.trans g2, h2.trans (g1.le.trans inf_le_left), fun g hg c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · have := g1.le (h2 hg)
      have := (Subgroup.mem_inf.1 this).2
      rwa [MulAction.mem_stabilizer_iff, Perm.smul_def] at this
    · exact h3 g hg c hc

/-- The order computed by Schreier–Sims, as a function. -/
def groupOrder (n : ℕ) (gens : List (Perm (Fin n))) : ℕ :=
  ((List.finRange n).foldl level (tableGens (sims [] gens), 1)).2

theorem groupOrder_eq (n : ℕ) (gens : List (Perm (Fin n))) :
    groupOrder n gens = Nat.card (genGroup gens) := by
  obtain ⟨h1, -, h3⟩ := foldl_level_spec (List.finRange n) (tableGens (sims [] gens), 1)
  have hbot : genGroup ((List.finRange n).foldl level (tableGens (sims [] gens), 1)).1 = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    exact Equiv.Perm.ext fun x => h3 g hg x (List.mem_finRange x)
  simp only [hbot, Subgroup.card_bot, Nat.mul_one, Nat.one_mul] at h1
  rw [groupOrder, h1, (sims_spec tInv_nil gens).2, tableGens_nil, List.append_nil]

/-- **The order of a permutation group** from a list of generators, by the Schreier–Sims
algorithm along the base `0, 1, …, n - 1`; one primitive step per iteration of every loop.

Uncharged local steps:
* `firstMoved g`: a scan of `Fin n`, `O(n)` applications of `g`, once per round of a sift;
* key comparisons in the table search of a sift: constant per charged step;
* `normPerm` of a product: inversion and composition of permutations of `Fin n`, `O(n)`, once per
  round of a sift and once per point added to an orbit;
* the orbit search: a search of the orbit list (`O(n)` comparisons of points) and an append
  (`O(n)`), once per charged pair;
* forming the Schreier generators: two searches of the orbit list and two compositions and an
  inversion of permutations, `O(n)` each, once per generator, which is then sifted at a charge of at
  least one step;
* `acc * |L|`: a product of numbers below `n!` and `n + 1`, once per level. -/
def groupOrderP (n : ℕ) (gens : List (Perm (Fin n))) : GProg ℕ := do
  let T ← simsP [] gens
  let st ← (List.finRange n).foldlM levelP (tableGens T, 1)
  pure st.2

theorem run_groupOrderP_eq (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    (groupOrderP n gens).run O = groupOrder n gens := by
  simp only [groupOrderP, groupOrder, Prog.run_bind, run_simsP, run_foldlM, run_levelP,
    Prog.run_pure']

/-- **Correctness**: `groupOrderP n gens` returns `|⟨gens⟩|`. -/
theorem run_groupOrderP (O : GOracle) (n : ℕ) (gens : List (Equiv.Perm (Fin n))) :
    (groupOrderP n gens).run O = Nat.card (genGroup gens) := by
  rw [run_groupOrderP_eq, groupOrder_eq]

/-! ### Cost -/

theorem cost_levelP_le (O : GOracle) (st : List (Perm (Fin n)) × ℕ) (b : Fin n)
    (hS : st.1.length ≤ n * n) :
    (levelP st b).cost O ≤ n * (n * (n * n) * O.cost (.prim .step)) +
      n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) := by
  simp only [levelP, Prog.cost_bind, run_orbitP, Prog.cost_pure', Nat.add_zero]
  have h1 := cost_orbitP_le O st.1 b
  have h2 := cost_simsP_le O tInv_nil (schreierGens st.1 (orbit st.1 b))
  rw [length_schreierGens] at h2
  have hL := length_orbit_le st.1 b
  refine (Nat.add_le_add h1 h2).trans ?_
  gcongr

theorem cost_groupOrderP_le (O : GOracle) (n : ℕ) (gens : List (Perm (Fin n))) :
    (groupOrderP n gens).cost O ≤
      gens.length * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))) +
        n * (n * (n * (n * n) * O.cost (.prim .step)) +
          n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step)))) := by
  simp only [groupOrderP, Prog.cost_bind, run_simsP, Prog.cost_pure', Nat.add_zero]
  refine Nat.add_le_add (cost_simsP_le O tInv_nil gens) ?_
  have h0 : (tableGens (sims [] gens)).length ≤ n * n := by
    rw [length_tableGens]
    exact length_le_of_tInv (sims_spec tInv_nil gens).1
  have hInv : ∀ st : List (Perm (Fin n)) × ℕ, st.1.length ≤ n * n → ∀ b ∈ List.finRange n,
      ((levelP st b).run O).1.length ≤ n * n := by
    intro st _ b _
    rw [run_levelP]
    change (tableGens (sims [] _)).length ≤ n * n
    rw [length_tableGens]
    exact length_le_of_tInv (sims_spec tInv_nil _).1
  have key := cost_foldlM_le_inv O
    (c := n * (n * (n * n) * O.cost (.prim .step)) +
      n * n * n * ((n + 1) * (n * n * O.cost (.prim .step) + O.cost (.prim .step))))
    (fun st : List (Perm (Fin n)) × ℕ => st.1.length ≤ n * n) levelP
    (List.finRange n) (tableGens (sims [] gens), 1) h0 hInv
    (fun st hst b _ => cost_levelP_le O st b hst)
  rwa [List.length_finRange] at key

/-- **Cost**: polynomial in `n + |gens|`. -/
theorem cost_groupOrderP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ n gens, (groupOrderP n gens).cost O ≤ K * (n + gens.length + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hc : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := hK₀ (.prim .step)
  refine ⟨3 * (K₀ * 3 ^ K₀) + 7, fun n gens => ?_⟩
  refine (cost_groupOrderP_le O n gens).trans ?_
  set N := n + gens.length + 2 with hN
  set c := O.cost (.prim .step)
  have hn : n ≤ N := by omega
  have hm : gens.length ≤ N := by omega
  have hn1 : n + 1 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hA : n * n * c + c ≤ N * N * c := by
    have : n * n + 1 ≤ N * N := by nlinarith
    calc n * n * c + c = (n * n + 1) * c := by ring
      _ ≤ N * N * c := Nat.mul_le_mul_right _ this
  calc _ ≤ N * (N * (N * N * c)) +
        N * (N * (N * (N * N) * c) + N * N * N * (N * (N * N * c))) := by
        gcongr
    _ = (N ^ 4 + N ^ 5 + N ^ 7) * c := by ring
    _ ≤ (N ^ 7 + N ^ 7 + N ^ 7) * c := by
        have h4 : N ^ 4 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by norm_num)
        have h5 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by norm_num)
        exact Nat.mul_le_mul_right _ (by omega)
    _ = 3 * c * N ^ 7 := by ring
    _ ≤ (3 * (K₀ * 3 ^ K₀) + 7) * N ^ (3 * (K₀ * 3 ^ K₀) + 7) := by
        apply Nat.mul_le_mul
        · omega
        · exact Nat.pow_le_pow_right hN1 (by omega)

end GaloisGroups.E2E

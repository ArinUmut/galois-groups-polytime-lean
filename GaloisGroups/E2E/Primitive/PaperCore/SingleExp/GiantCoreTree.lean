import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreTree

/-!
# Giant-Core Tree: bounded index, the diagonal normalizer and exact extension recovery

`GaloisGroups.E2E.Primitive.PaperCore.SingleExp.GiantCoreTree`

This module formalizes the group-theoretic core of `Thm 1.2` (`Thm B.13` of the paper),
`Lem B.26` and `Thm B.27`:

* `diag T k` is the diagonal subgroup `{f : Fin k → T | ∃ t, ∀ i, f i = t}` of the direct
  power `T ^ k`, and `normalizer_diag_eq` (`Lem B.26`) proves `N_{T^k}(diag T) = diag T`
  when `k ≥ 1` and the centre of `T` is trivial (`Subsingleton (Subgroup.center T)`).
* `eq_of_map_eq_of_inf_ker_eq` (`Thm B.27`, exact extension recovery): for a morphism
  `π : G →* Q` and subgroups `P ≤ M` of `G`, if `P.map π = M.map π` and
  `P ⊓ π.ker = M ⊓ π.ker`, then `P = M`.
* `index_le_pow_of_relIndex_le` (`Thm B.13` / `Thm 1.2`, index induction): with `N ≤ H`,
  the relative index multiplicativity `[G:N] = [H:N] * [G:H]` gives `[G:N] ≤ 8 ^ ρ` from
  `[G:H] ≤ 8 ^ (ρ-1)` and `[H:N] ≤ 8`.  This is the potential induction that bounds the
  index of the solvable residual by the number of chief factors of order at most `8`.
* `blockTree_potential_le_pow_size`: for the refinement tree `BlockTree` of the Giant-Core
  procedure, the potential is bounded by `8 ^ size T`, matching the `P^*` potential used
  in `Thm B.13`.

## Main results

* `diag`, `normalizer_diag_eq`.
* `eq_of_map_eq_of_inf_ker_eq`.
* `index_le_pow_of_relIndex_le`.
* `blockTree_potential_le_pow_size`.

## References

* `research/paper_m8/`, `Thm 1.2`, `Thm B.13`, `Lem B.26`, `Thm B.27`;
  `LEAN_FORMALIZATION_GOAL_PLAN.md` Pillar 5.
-/

namespace GaloisGroups.E2E.Primitive.PaperCore.SingleExp

noncomputable section

section Diagonal

variable (T : Type*) [Group T]

/-- The diagonal subgroup `diag T = {f : Fin k → T | ∃ t, ∀ i, f i = t}` of the direct
power `T ^ k`. -/
def diag (k : ℕ) : Subgroup (Fin k → T) where
  carrier := {f | ∃ t : T, ∀ i, f i = t}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, fun i => by rw [Pi.mul_apply, ha i, hb i]⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    exact ⟨a⁻¹, fun i => by rw [Pi.inv_apply, ha i]⟩

@[simp]
theorem mem_diag_iff {k : ℕ} {f : Fin k → T} :
    f ∈ diag T k ↔ ∃ t : T, ∀ i, f i = t := Iff.rfl

/-- **`Lem B.26`**: if the centre of `T` is trivial, the normalizer in `T ^ k` (`k ≥ 1`) of
the diagonal subgroup is the diagonal subgroup itself. -/
theorem normalizer_diag_eq (k : ℕ) (hk : 1 ≤ k) [Subsingleton (Subgroup.center T)] :
    Subgroup.normalizer (diag T k) = diag T k := by
  refine le_antisymm ?_ Subgroup.le_normalizer
  intro n hn
  have hconj : ∀ t : T, ∃ u : T, ∀ i, n i * t * (n i)⁻¹ = u := by
    intro t
    have hd : (fun _ : Fin k => t) ∈ diag T k := ⟨t, fun _ => rfl⟩
    have hmem : n * (fun _ : Fin k => t) * n⁻¹ ∈ diag T k :=
      (Subgroup.mem_normalizer_iff.mp hn (fun _ => t)).mp hd
    obtain ⟨u, hu⟩ := hmem
    exact ⟨u, fun i => by simpa using hu i⟩
  have hcentral : ∀ i j : Fin k, (n j)⁻¹ * n i ∈ Subgroup.center T := by
    intro i j
    rw [Subgroup.mem_center_iff]
    intro t
    obtain ⟨u, hu⟩ := hconj t
    have hij : n i * t * (n i)⁻¹ = n j * t * (n j)⁻¹ := by rw [hu i, hu j]
    have hct : ((n j)⁻¹ * n i) * t = t * ((n j)⁻¹ * n i) := by
      calc ((n j)⁻¹ * n i) * t
          = (n j)⁻¹ * (n i * t * (n i)⁻¹) * n i := by group
        _ = (n j)⁻¹ * (n j * t * (n j)⁻¹) * n i := by rw [hij]
        _ = t * ((n j)⁻¹ * n i) := by group
    exact hct.symm
  have hconst : ∀ i j : Fin k, n i = n j := by
    intro i j
    have h1 : (n j)⁻¹ * n i = 1 :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨(n j)⁻¹ * n i, hcentral i j⟩ : Subgroup.center T) 1)
    calc n i = n j * ((n j)⁻¹ * n i) := by group
      _ = n j * 1 := by rw [h1]
      _ = n j := mul_one _
  let i₀ : Fin k := ⟨0, hk⟩
  exact ⟨n i₀, fun i => hconst i i₀⟩

end Diagonal

section ExtensionRecovery

variable {G Q : Type*} [Group G] [Group Q]

/-- **`Thm B.27`** (exact extension recovery): a subgroup `P` contained in `M` is equal to
`M` as soon as `P` and `M` have the same image under `π` and the same intersection with
`ker π`. -/
theorem eq_of_map_eq_of_inf_ker_eq (π : G →* Q) (P M : Subgroup G) (hPM : P ≤ M)
    (hmap : P.map π = M.map π) (hker : P ⊓ π.ker = M ⊓ π.ker) : P = M := by
  refine le_antisymm hPM ?_
  intro m hm
  have hπm : π m ∈ M.map π := ⟨m, hm, rfl⟩
  rw [← hmap] at hπm
  obtain ⟨p, hp, hpm⟩ := hπm
  have hker_mem : p⁻¹ * m ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hpm, inv_mul_cancel]
  have hM_mem : p⁻¹ * m ∈ M := M.mul_mem (M.inv_mem (hPM hp)) hm
  have hPK : p⁻¹ * m ∈ P ⊓ π.ker := by
    rw [hker]
    exact ⟨hM_mem, hker_mem⟩
  have hm : m = p * (p⁻¹ * m) := by group
  rw [hm]
  exact P.mul_mem hp hPK.1

end ExtensionRecovery

section IndexBound

variable {G : Type*} [Group G]

/-- The index bound of the Giant-Core potential induction: if `N ≤ H`, `[G:H] ≤ 8 ^ (ρ-1)`
and the relative index `[H:N]` is at most `8`, then `[G:N] ≤ 8 ^ ρ`. -/
theorem index_le_pow_of_relIndex_le {N H : Subgroup G} (hNH : N ≤ H) {ρ : ℕ}
    (hρ : 1 ≤ ρ) (hH : H.index ≤ 8 ^ (ρ - 1)) (hrel : N.relIndex H ≤ 8) :
    N.index ≤ 8 ^ ρ := by
  have hmul : N.relIndex H * H.index = N.index := Subgroup.relIndex_mul_index hNH
  rw [← hmul]
  calc N.relIndex H * H.index ≤ 8 * 8 ^ (ρ - 1) := Nat.mul_le_mul hrel hH
    _ = 8 ^ ((ρ - 1) + 1) := by rw [pow_succ]; ring
    _ = 8 ^ ρ := by rw [Nat.sub_add_cancel hρ]

end IndexBound

section GiantTree

/-- In `ℕ`, `8 ^ a + 8 ^ b ≤ 8 ^ (a + b)` for positive exponents. -/
private lemma pow_eight_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    8 ^ a + 8 ^ b ≤ 8 ^ (a + b) := by
  have hx : 2 ≤ 8 ^ a := by
    calc 2 ≤ 8 := by norm_num
      _ = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hy : 2 ≤ 8 ^ b := by
    calc 2 ≤ 8 := by norm_num
      _ = 8 ^ 1 := by norm_num
      _ ≤ 8 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hxy : 8 ^ a + 8 ^ b ≤ 8 ^ a * 8 ^ b := add_le_mul hx hy
  rwa [← pow_add] at hxy

/-- A subtree of a list is bounded by the sum of the sizes of the list. -/
private lemma size_le_sum_size {cs : List BlockTree} {X : BlockTree} (hX : X ∈ cs) :
    X.size ≤ (cs.map BlockTree.size).sum := by
  induction cs with
  | nil => simp at hX
  | cons Y tl ih =>
    rw [List.mem_cons] at hX
    simp only [List.map_cons, List.sum_cons]
    rcases hX with hXY | hXtl
    · rw [hXY]
      have := blockTree_size_pos Y
      omega
    · have := ih hXtl
      have := blockTree_size_pos Y
      omega

/-- List form of the potential bound: if every subtree `X` of `cs` satisfies
`X.potential ≤ 8 ^ X.size`, then the sum of the potentials is at most
`8 ^ (sum of the sizes)`. -/
private lemma sum_potential_le_of_forall (cs : List BlockTree)
    (h : ∀ X ∈ cs, X.potential ≤ 8 ^ X.size) :
    (cs.map BlockTree.potential).sum ≤ 8 ^ ((cs.map BlockTree.size).sum) := by
  induction cs with
  | nil => simp
  | cons X tl ih =>
    have hX := h X (by simp)
    have htl : ∀ Y ∈ tl, Y.potential ≤ 8 ^ Y.size :=
      fun Y hY => h Y (by simp [hY])
    have ih' := ih htl
    have hX1 : 1 ≤ X.size := blockTree_size_pos X
    cases tl with
    | nil =>
      simpa using hX
    | cons Y tl' =>
      simp only [List.map_cons, List.sum_cons]
      have hb : 1 ≤ ((Y :: tl').map BlockTree.size).sum := by
        have := blockTree_size_pos Y
        simp only [List.map_cons, List.sum_cons]
        omega
      calc X.potential + ((Y :: tl').map BlockTree.potential).sum
          ≤ 8 ^ X.size + 8 ^ ((Y :: tl').map BlockTree.size).sum :=
            Nat.add_le_add hX ih'
        _ ≤ 8 ^ (X.size + ((Y :: tl').map BlockTree.size).sum) :=
            pow_eight_add_le hX1 hb

/-- **Potential bound of the Giant-Core tree**: `Φ(T) ≤ 8 ^ size T`. -/
theorem blockTree_potential_le_pow_size (T : BlockTree) :
    T.potential ≤ 8 ^ T.size := by
  suffices H : ∀ n : ℕ, ∀ T : BlockTree, T.size ≤ n → T.potential ≤ 8 ^ T.size by
    exact H T.size T le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT
    have := blockTree_size_pos T
    omega
  | succ n ih =>
    intro T hT
    cases T with
    | leaf idx => simp [BlockTree.potential, BlockTree.size]
    | node g cs =>
      have hchild : ∀ X ∈ cs, X.potential ≤ 8 ^ X.size := by
        intro X hX
        refine ih X ?_
        have hmem := size_le_sum_size hX
        have hsum_le : (cs.map BlockTree.size).sum ≤ n := by
          have hsize : (BlockTree.node g cs).size = 1 + (cs.map BlockTree.size).sum := by
            rw [BlockTree.size]
          omega
        omega
      have hsum := sum_potential_le_of_forall cs hchild
      have h1 : 1 ≤ 8 ^ ((cs.map BlockTree.size).sum) :=
        Nat.one_le_pow _ _ (by norm_num)
      have hmax : max 1 (cs.map BlockTree.potential).sum
          ≤ 8 ^ ((cs.map BlockTree.size).sum) := max_le h1 hsum
      cases g with
      | true =>
        simp only [BlockTree.potential]
        calc max 1 (cs.map BlockTree.potential).sum
            ≤ 8 ^ ((cs.map BlockTree.size).sum) := hmax
          _ ≤ 8 ^ (1 + (cs.map BlockTree.size).sum) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 8 ^ (BlockTree.node true cs).size := by
              rw [BlockTree.size]
      | false =>
        simp only [BlockTree.potential]
        calc 8 * max 1 (cs.map BlockTree.potential).sum
            ≤ 8 * 8 ^ ((cs.map BlockTree.size).sum) := Nat.mul_le_mul_left 8 hmax
          _ = 8 ^ (1 + (cs.map BlockTree.size).sum) := by rw [pow_add, pow_one]
          _ = 8 ^ (BlockTree.node false cs).size := by
              rw [BlockTree.size]

end GiantTree

end

end GaloisGroups.E2E.Primitive.PaperCore.SingleExp

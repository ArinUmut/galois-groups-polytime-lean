import GaloisGroups.KummerLattice
import GaloisGroups.MultiQuadratic

/-!
# Theorem B (a): the relation module over a giant top, and the order of `Gal(f)`

Let `P = Gal(L_P/F)` act on the roots `β_1, …, β_m` of `g` (`m ≥ 3`) with `A_m ≤ P`, and let
`δ_1, …, δ_m ∈ L_P` be the conjugates of `δ = δ(β)`. Let `s_i` be square roots of the `δ_i` in an
extension `E` of `L_P`.

* `invariant_lattice'`: the criterion of `KummerLattice.lean` with `2`-transitivity replaced by
  transitivity on unordered pairs; it covers `A_3 = C_3`, which is not `2`-transitive.
* `alternating3_lattice`: the `A_3`-invariant subspaces of `𝔽₂^3` are the four of the list
  ("for `A_3 = C_3` the same holds directly").
* `relationModule_lattice`: if every element of `A_m` is induced by `P`, the relation module `R` of
  the `δ_i` is one of `0`, `⟨𝟙⟩`, `E`, `𝔽₂^m` (`symmetric_lattice`/`alternating_lattice` for
  `m ≥ 4`, `alternating3_lattice` for `m = 3`).
* `finrank_adjoin_sqrt`: `[L_P(s_1, …, s_m) : F] = [L_P : F] · 2 ^ (m - dim R)` (tower law and
  `finrank_adjoin_range`).
* `theoremB_a`: both statements; with `[L_P : F] = |P|` and `L_P(s_1, …, s_m)` the splitting field
  of `f`, the second is `|Gal(f)| = |P| 2 ^ (m - dim R)`.
-/

namespace GaloisGroups

open IntermediateField Module

variable {n : ℕ}

/-- **Lattice criterion, unordered-pair version.** If `G ≤ Sym(n)` maps every weight-two vector to
every other one (transitivity on unordered pairs) and every non-constant vector `v` gives a
weight-two vector `v + v ∘ σ`, the `G`-invariant subspaces are `0`, `⟨𝟙⟩`, `E` and `𝔽₂^n`. -/
theorem invariant_lattice' (G : Subgroup (Equiv.Perm (Fin n)))
    (H1 : ∀ a b c d : Fin n, a ≠ b → c ≠ d →
      ∃ σ ∈ G, (fun k => (ev c + ev d) (σ k)) = ev a + ev b)
    (H2 : ∀ v : Fin n → ZMod 2, (∃ i j, v i ≠ v j) →
      ∃ σ ∈ G, ∃ c d : Fin n, c ≠ d ∧ (fun k => v k + v (σ k)) = ev c + ev d)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ σ ∈ G, ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV n} ∨ W = evenSub n ∨ W = ⊤ := by
  classical
  by_cases hconst : ∀ v ∈ W, ∀ i j : Fin n, v i = v j
  · by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right; left
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
      by_contra h
      apply hv0
      funext i
      by_contra hi
      exact h ⟨i, hi⟩
    have hvones : v = onesV n := by
      funext i
      rw [hconst v hvW i i0]
      exact zmod2_eq_one_of_ne_zero' _ hi0
    apply le_antisymm
    · intro w hw
      rw [Submodule.mem_span_singleton]
      refine ⟨w i0, ?_⟩
      funext k
      simp [onesV, hconst w hw k i0]
    · rw [Submodule.span_le, Set.singleton_subset_iff, ← hvones]
      exact hvW
  · push Not at hconst
    obtain ⟨v, hvW, i, j, hij⟩ := hconst
    obtain ⟨σ, hσG, c, d, hcd, hw⟩ := H2 v ⟨i, j, hij⟩
    have hcdW : ev c + ev d ∈ W := by
      rw [← hw]
      exact W.add_mem hvW (hW σ hσG v hvW)
    have hall : ∀ a b : Fin n, a ≠ b → ev a + ev b ∈ W := by
      intro a b hab
      obtain ⟨τ, hτG, hτ⟩ := H1 a b c d hab hcd
      rw [← hτ]
      exact hW τ hτG _ hcdW
    have hle : evenSub n ≤ W := by
      intro u hu
      obtain ⟨a0⟩ : Nonempty (Fin n) := ⟨i⟩
      have hsum : ∑ k, u k = 0 := hu
      have hdecomp : u = ∑ k ∈ Finset.univ.erase a0, u k • (ev k + ev a0) := by
        funext m
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.add_apply, ev, Pi.single_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
        by_cases hm : m = a0
        · subst hm
          have hk : ∀ k ∈ Finset.univ.erase m, (if m = k then u k else 0) = 0 := by
            intro k hk
            have : k ≠ m := Finset.ne_of_mem_erase hk
            simp [Ne.symm this]
          rw [Finset.sum_congr rfl hk, Finset.sum_const_zero, zero_add]
          simp only [ite_true]
          have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ m)
          rw [hsum] at h2
          have : ∑ x ∈ Finset.univ.erase m, u x = u m := by
            have h3 : u m + ∑ x ∈ Finset.univ.erase m, u x + u m = u m := by rw [h2, zero_add]
            calc ∑ x ∈ Finset.univ.erase m, u x
                = u m + ∑ x ∈ Finset.univ.erase m, u x + u m := by
                  rw [add_comm (u m), add_assoc, zmod2_add_self, add_zero]
              _ = u m := h3
          exact this.symm
        · have hk : ∀ k ∈ Finset.univ.erase a0, (if m = a0 then u k else 0) = 0 := by
            intro k _; simp [hm]
          rw [Finset.sum_congr rfl hk, Finset.sum_const_zero, add_zero,
            Finset.sum_ite_eq (Finset.univ.erase a0) m]
          simp [hm]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun k hk => W.smul_mem _ (hall k a0 (Finset.ne_of_mem_erase hk))
    by_cases heq : W = evenSub n
    · exact Or.inr (Or.inr (Or.inl heq))
    right; right; right
    have hnot : ¬ W ≤ evenSub n := fun h => heq (le_antisymm h hle)
    rw [IsConcreteLE.not_le_iff_exists] at hnot
    obtain ⟨u, huW, hu⟩ := hnot
    have hs : ∑ k, u k = 1 := zmod2_eq_one_of_ne_zero' _ hu
    rw [eq_top_iff]
    intro x _
    have hx : x = (x + (∑ k, x k) • u) + (∑ k, x k) • u := by
      rw [add_assoc, ← add_smul, zmod2_add_self, zero_smul, add_zero]
    rw [hx]
    refine W.add_mem (hle ?_) (W.smul_mem _ huW)
    show ∑ k, (x + (∑ k, x k) • u) k = 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hs, mul_one, zmod2_add_self]

/-- `A_3` is transitive on unordered pairs of `Fin 3`, in the form needed. -/
theorem alternating3_pairs : ∀ a b c d : Fin 3, a ≠ b → c ≠ d →
    ∃ j : Fin 3, (fun k => (ev c + ev d) ((finRotate 3 ^ (j : ℕ)) k)) = ev a + ev b := by
  decide

theorem finRotate3_pow_mem (j : ℕ) : finRotate 3 ^ j ∈ alternatingGroup (Fin 3) := by
  refine Subgroup.pow_mem _ ?_ j
  rw [Equiv.Perm.mem_alternatingGroup]
  decide

/-- **`A_3` lattice** ("for `A_3 = C_3` the same holds directly"). -/
theorem alternating3_lattice (W : Submodule (ZMod 2) (Fin 3 → ZMod 2))
    (hW : ∀ σ ∈ alternatingGroup (Fin 3), ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV 3} ∨ W = evenSub 3 ∨ W = ⊤ :=
  invariant_lattice' (alternatingGroup (Fin 3))
    (fun a b c d hab hcd => by
      obtain ⟨j, hj⟩ := alternating3_pairs a b c d hab hcd
      exact ⟨_, finRotate3_pow_mem j, hj⟩)
    (fun v ⟨i, j, hij⟩ => three_cycle_weight_two le_rfl v i j hij) W hW

/-- `R` is one of the four modules of Theorem B (a). -/
def IsGiantLattice (W : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV n} ∨ W = evenSub n ∨ W = ⊤

/-- The invariant subspaces under any group containing `A_m`, `m ≥ 3`. -/
theorem giant_lattice (hn : 3 ≤ n) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ σ ∈ alternatingGroup (Fin n), ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    IsGiantLattice W := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact alternating3_lattice W hW
  · exact alternating_lattice h W hW

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
  {P : Type*} [Group P] [MulSemiringAction P K] [MulAction P (Fin n)]

/-- **Theorem B (a), lattice.** If the action of `P` on the roots induces every element of `A_m`
(`m ≥ 3`) and `δ` is equivariant, the relation module of the `δ_i` over `K = L_P` is one of `0`,
`⟨𝟙⟩`, `E`, `𝔽₂^m`. -/
theorem relationModule_lattice (hn : 3 ≤ n) (δ : Fin n → K) (hδ : ∀ i, δ i ≠ 0)
    (hequiv : ∀ (g : P) i, g • δ i = δ (g • i))
    (hA : ∀ σ ∈ alternatingGroup (Fin n), ∃ g : P, ∀ i, g • i = σ i) :
    IsGiantLattice (relationModule δ hδ) := by
  refine giant_lattice hn _ fun σ hσ v hv => ?_
  obtain ⟨g, hg⟩ := hA σ⁻¹ (Subgroup.inv_mem _ hσ)
  have h : permAct g v = fun k => v (σ k) := by
    funext k
    simp only [permAct]
    congr 1
    rw [inv_smul_eq_iff, hg]
    simp
  rw [← h]
  exact permAct_mem_relationModule δ hδ hequiv g hv

variable {E : Type*} [Field E] [Algebra K E] [Algebra F E] [IsScalarTower F K E]

/-- **Theorem B (a), order formula.** `[L_P(s_1, …, s_m) : F] = [L_P : F] · 2 ^ (m - dim R)`. -/
theorem finrank_adjoin_sqrt (δ : Fin n → K) (hδ : ∀ i, δ i ≠ 0) (s : Fin n → E)
    (hs : ∀ i, s i ^ 2 = algebraMap K E (δ i)) (h2 : (2 : E) ≠ 0) :
    finrank F (adjoin K (Set.range s)) =
      finrank F K * 2 ^ (n - finrank (ZMod 2) (relationModule δ hδ)) := by
  rw [← Module.finrank_mul_finrank F K (adjoin K (Set.range s)), finrank_adjoin_range δ s hs hδ h2,
    Fintype.card_fin]

/-- **Theorem B (a)** (plan item G.27, `theoremB_a`): the relation module is one of the four
modules, and `[L_P(√δ_1, …, √δ_m) : F] = [L_P : F] · 2 ^ (m - dim R)`. With `F = ℚ`,
`[L_P : ℚ] = |P|` and `L_P(√δ_1, …, √δ_m)` the splitting field of `f`, this is
`|Gal(f)| = |P| 2 ^ (m - dim R)`. -/
theorem theoremB_a (hn : 3 ≤ n) (δ : Fin n → K) (hδ : ∀ i, δ i ≠ 0)
    (hequiv : ∀ (g : P) i, g • δ i = δ (g • i))
    (hA : ∀ σ ∈ alternatingGroup (Fin n), ∃ g : P, ∀ i, g • i = σ i) (s : Fin n → E)
    (hs : ∀ i, s i ^ 2 = algebraMap K E (δ i)) (h2 : (2 : E) ≠ 0) :
    IsGiantLattice (relationModule δ hδ) ∧
      finrank F (adjoin K (Set.range s)) =
        finrank F K * 2 ^ (n - finrank (ZMod 2) (relationModule δ hδ)) :=
  ⟨relationModule_lattice hn δ hδ hequiv hA, finrank_adjoin_sqrt δ hδ s hs h2⟩

end Field

end GaloisGroups

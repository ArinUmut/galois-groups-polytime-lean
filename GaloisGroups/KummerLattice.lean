import Mathlib

/-!
# The lattice of Kummer relation modules over a giant top (Theorem B)

For `V = Fin n → ZMod 2` with a subgroup `G ≤ Perm (Fin n)` acting by precomposition, the only
`G`-invariant subspaces are `⊥`, `span {1}`, the even-weight space and `⊤`, provided `G` is
2-transitive (`H1`) and every non-constant vector `v` yields a weight-two vector `v + v ∘ σ`
(`H2`). Both hypotheses are verified for the full symmetric group (every `n`) and for the
alternating group (`n ≥ 4`); this gives the four possible relation modules in Theorem B of the
paper.
-/

namespace GaloisGroups

open Finset

variable {n : ℕ}

/-- The all-ones vector. -/
def onesV (n : ℕ) : Fin n → ZMod 2 := fun _ => 1

/-- The even-weight subspace. -/
def evenSub (n : ℕ) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∑ i, v i = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : ∑ i, a i = 0 := ha
    have hb' : ∑ i, b i = 0 := hb
    show ∑ i, (a + b) i = 0
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by
    show ∑ i, (0 : Fin n → ZMod 2) i = 0
    simp
  smul_mem' := by
    intro c v hv
    have hv' : ∑ i, v i = 0 := hv
    show ∑ i, (c • v) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv', mul_zero]

/-- The unit vector `e i`. -/
def ev (i : Fin n) : Fin n → ZMod 2 := Pi.single i 1

theorem zmod2_add_eq_one : ∀ {a b : ZMod 2}, a ≠ b → a + b = 1 := by decide

theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide

theorem zmod2_eq_one_of_ne_zero' : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide

theorem ev_comp (i : Fin n) (σ : Equiv.Perm (Fin n)) : (fun k => ev i (σ k)) = ev (σ.symm i) := by
  funext k
  simp only [ev, Pi.single_apply]
  by_cases h : σ k = i
  · have : k = σ.symm i := by rw [← h, Equiv.symm_apply_apply]
    simp [h, this]
  · have : k ≠ σ.symm i := by
      intro hk; apply h; rw [hk, Equiv.apply_symm_apply]
    simp [h, this]

/-- **General lattice theorem.** -/
theorem invariant_lattice (G : Subgroup (Equiv.Perm (Fin n)))
    (H1 : ∀ i j a b : Fin n, i ≠ j → a ≠ b → ∃ σ ∈ G, σ a = i ∧ σ b = j)
    (H2 : ∀ v : Fin n → ZMod 2, (∃ i j, v i ≠ v j) →
      ∃ σ ∈ G, ∃ c d : Fin n, c ≠ d ∧ (fun k => v k + v (σ k)) = ev c + ev d)
    (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ σ ∈ G, ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV n} ∨ W = evenSub n ∨ W = ⊤ := by
  classical
  by_cases hconst : ∀ v ∈ W, ∀ i j : Fin n, v i = v j
  · -- every vector of `W` is constant
    by_cases hbot : W = ⊥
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
      by_cases hn : Nonempty (Fin n)
      · obtain ⟨j0⟩ := hn
        refine ⟨w j0, ?_⟩
        funext k
        simp [onesV, hconst w hw k j0]
      · refine ⟨0, ?_⟩
        funext k
        exact absurd ⟨k⟩ hn
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [← hvones]; exact hvW
  · -- some vector of `W` is non-constant
    push Not at hconst
    obtain ⟨v, hvW, i, j, hij⟩ := hconst
    obtain ⟨σ, hσG, c, d, hcd, hw⟩ := H2 v ⟨i, j, hij⟩
    have hcdW : ev c + ev d ∈ W := by
      rw [← hw]
      exact W.add_mem hvW (hW σ hσG v hvW)
    -- all weight-two vectors lie in `W`
    have hall : ∀ a b : Fin n, a ≠ b → ev a + ev b ∈ W := by
      intro a b hab
      obtain ⟨τ, hτG, hτa, hτb⟩ := H1 c d a b hcd hab
      have := hW τ hτG _ hcdW
      have hcomp : (fun k => (ev c + ev d) (τ k)) = ev a + ev b := by
        have h1 := ev_comp c τ
        have h2 := ev_comp d τ
        have ha : τ.symm c = a := by rw [← hτa, Equiv.symm_apply_apply]
        have hb : τ.symm d = b := by rw [← hτb, Equiv.symm_apply_apply]
        funext k
        have e1 := congrFun h1 k
        have e2 := congrFun h2 k
        simp only [Pi.add_apply] at *
        rw [e1, e2, ha, hb]
      rwa [hcomp] at this
    -- the even-weight space lies in `W`
    have hle : evenSub n ≤ W := by
      intro u hu
      have hn : Nonempty (Fin n) := ⟨i⟩
      obtain ⟨a0⟩ := hn
      have hsum : ∑ k, u k = 0 := hu
      have hdecomp : u = ∑ k ∈ univ.erase a0, u k • (ev k + ev a0) := by
        funext m
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.add_apply, ev, Pi.single_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib, mul_ite, mul_one, mul_zero]
        by_cases hm : m = a0
        · subst hm
          have hk : ∀ k ∈ univ.erase m, (if m = k then u k else 0) = 0 := by
            intro k hk
            have : k ≠ m := Finset.ne_of_mem_erase hk
            simp [Ne.symm this]
          rw [Finset.sum_congr rfl hk, Finset.sum_const_zero, zero_add]
          simp only [ite_true]
          have h2 := Finset.add_sum_erase univ u (Finset.mem_univ m)
          rw [hsum] at h2
          have : ∑ x ∈ univ.erase m, u x = u m := by
            have h3 : u m + ∑ x ∈ univ.erase m, u x + u m = u m := by rw [h2, zero_add]
            calc ∑ x ∈ univ.erase m, u x
                = u m + ∑ x ∈ univ.erase m, u x + u m := by
                  rw [add_comm (u m), add_assoc, zmod2_add_self, add_zero]
              _ = u m := h3
          exact this.symm
        · have hk : ∀ k ∈ univ.erase a0, (if m = a0 then u k else 0) = 0 := by
            intro k _; simp [hm]
          rw [Finset.sum_congr rfl hk, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_ite_eq (univ.erase a0) m]
          simp [hm]
      rw [hdecomp]
      apply Submodule.sum_mem
      intro k hk
      exact W.smul_mem _ (hall k a0 (Finset.ne_of_mem_erase hk))
    -- either `W` is the even-weight space or everything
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

/-- Two-transitivity of the symmetric group, in the form needed. -/
theorem exists_perm_two (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin n), σ a = i ∧ σ b = j := by
  classical
  -- `ρ` with `ρ i = a`, `ρ j = b`, then `σ = ρ⁻¹`
  let b' := Equiv.swap i a j
  have hab' : a ≠ b' := by
    by_cases hja : j = a
    · have hb' : b' = i := by simp only [b', hja, Equiv.swap_apply_right]
      rw [hb']
      intro h
      exact hij (h.symm.trans hja.symm)
    · have hb' : b' = j := Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) hja
      rw [hb']
      exact Ne.symm hja
  let ρ : Equiv.Perm (Fin n) := Equiv.swap b' b * Equiv.swap i a
  have hρi : ρ i = a := by
    simp only [ρ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hab' hab
  have hρj : ρ j = b := by
    simp only [ρ, Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_left b' b
  exact ⟨ρ⁻¹, Equiv.Perm.inv_eq_iff_eq.mpr hρi.symm, Equiv.Perm.inv_eq_iff_eq.mpr hρj.symm⟩

/-- **Lattice for the full symmetric group** (`S_m`, any `m`). -/
theorem symmetric_lattice (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ σ : Equiv.Perm (Fin n), ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV n} ∨ W = evenSub n ∨ W = ⊤ := by
  classical
  apply invariant_lattice ⊤
  · intro i j a b hij hab
    obtain ⟨σ, h1, h2⟩ := exists_perm_two i j a b hij hab
    exact ⟨σ, Subgroup.mem_top σ, h1, h2⟩
  · intro v ⟨i, j, hij⟩
    refine ⟨Equiv.swap i j, Subgroup.mem_top _, i, j, ?_, ?_⟩
    · intro h; exact hij (by rw [h])
    · funext k
      simp only [ev, Pi.add_apply, Pi.single_apply]
      by_cases hki : k = i
      · subst hki
        have hne : k ≠ j := fun h => hij (by rw [h])
        simp [Equiv.swap_apply_left, hne, zmod2_add_eq_one hij]
      by_cases hkj : k = j
      · subst hkj
        simp [Equiv.swap_apply_right, hki, zmod2_add_eq_one (Ne.symm hij)]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj, zmod2_add_self]
  · intro σ _ v hv; exact hW σ v hv

/-- Two-transitivity of the alternating group (`n ≥ 4`), in the form needed. -/
theorem exists_even_perm_two (hn : 4 ≤ n) (i j a b : Fin n) (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ ∈ alternatingGroup (Fin n), σ a = i ∧ σ b = j := by
  classical
  obtain ⟨σ, h1, h2⟩ := exists_perm_two i j a b hij hab
  by_cases hs : Equiv.Perm.sign σ = 1
  · exact ⟨σ, Equiv.Perm.mem_alternatingGroup.mpr hs, h1, h2⟩
  · let s : Finset (Fin n) := (univ.erase a).erase b
    have hcard : 1 < s.card := by
      have hb : b ∈ univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp hcard
    have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hsig : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hs
    refine ⟨σ * Equiv.swap c d, ?_, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hcd, hsig]
      decide
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hca) (Ne.symm hda), h1]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hcb) (Ne.symm hdb), h2]

/-- A 3-cycle turns a non-constant vector into a weight-two vector (`n ≥ 3`). -/
theorem three_cycle_weight_two (hn : 3 ≤ n) (v : Fin n → ZMod 2) (i j : Fin n) (hij : v i ≠ v j) :
    ∃ σ ∈ alternatingGroup (Fin n), ∃ c d : Fin n, c ≠ d ∧
      (fun m => v m + v (σ m)) = ev c + ev d := by
  classical
  have hij' : i ≠ j := fun h => hij (by rw [h])
  let s : Finset (Fin n) := (univ.erase i).erase j
  have hcard : 0 < s.card := by
    have hj : j ∈ univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij', Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  let σ : Equiv.Perm (Fin n) := Equiv.swap i k * Equiv.swap i j
  have hσi : σ i = j := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hij') (Ne.symm hkj)
  have hσj : σ j = k := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hσk : σ k = i := by
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj,
      Equiv.swap_apply_right]
  have hσm : ∀ m, m ≠ i → m ≠ j → m ≠ k → σ m = m := by
    intro m hmi hmj hmk
    simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj,
      Equiv.swap_apply_of_ne_of_ne hmi hmk]
  have hσalt : σ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hki),
      Equiv.Perm.sign_swap hij']
    decide
  have hval : ∀ a : ZMod 2, a = v i ∨ a = v j := by
    intro a
    have key : ∀ x y z : ZMod 2, x ≠ y → (z = x ∨ z = y) := by decide
    exact key _ _ a hij
  refine ⟨σ, hσalt, ?_⟩
  rcases hval (v k) with hk_i | hk_j
  · -- `v k = v i`: the result is `e i + e j`
    refine ⟨i, j, hij', ?_⟩
    funext m
    simp only [ev, Pi.add_apply, Pi.single_apply]
    by_cases hmi : m = i
    · subst hmi
      rw [hσi]; simp [hij', zmod2_add_eq_one hij]
    by_cases hmj : m = j
    · subst hmj
      rw [hσj, hk_i]; simp [hmi, zmod2_add_eq_one (Ne.symm hij)]
    by_cases hmk : m = k
    · subst hmk
      rw [hσk, hk_i]; simp [hmi, hmj, zmod2_add_self]
    · rw [hσm m hmi hmj hmk]; simp [hmi, hmj, zmod2_add_self]
  · -- `v k = v j`: the result is `e i + e k`
    refine ⟨i, k, Ne.symm hki, ?_⟩
    funext m
    simp only [ev, Pi.add_apply, Pi.single_apply]
    by_cases hmi : m = i
    · subst hmi
      rw [hσi]; simp [Ne.symm hki, zmod2_add_eq_one hij]
    by_cases hmj : m = j
    · subst hmj
      rw [hσj, hk_j]; simp [hmi, Ne.symm hkj, zmod2_add_self]
    by_cases hmk : m = k
    · subst hmk
      rw [hσk, hk_j]; simp [hmi, zmod2_add_eq_one (Ne.symm hij)]
    · rw [hσm m hmi hmj hmk]; simp [hmi, hmk, zmod2_add_self]

/-- **Lattice for the alternating group** (`A_m`, `m ≥ 4`). -/
theorem alternating_lattice (hn : 4 ≤ n) (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hW : ∀ σ ∈ alternatingGroup (Fin n), ∀ v ∈ W, (fun k => v (σ k)) ∈ W) :
    W = ⊥ ∨ W = Submodule.span (ZMod 2) {onesV n} ∨ W = evenSub n ∨ W = ⊤ :=
  invariant_lattice (alternatingGroup (Fin n))
    (fun i j a b hij hab => exists_even_perm_two hn i j a b hij hab)
    (fun v ⟨i, j, hij⟩ => three_cycle_weight_two (by omega) v i j hij) W hW

end GaloisGroups

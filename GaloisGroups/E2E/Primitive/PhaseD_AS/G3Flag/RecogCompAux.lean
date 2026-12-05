import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassStep
/-!
# Family `G3` `FlagK_Reduce` & `Algorithm G` Completeness (`PhaseD_AS.G3Flag.RecogComp`)

Proves completeness of `FlagK_Reduce` for all `d ≥ 9`, `1 ≤ k < d / 2`, flags & antiflags:
1. `isConnectedBipartiteB_complete`: BFS bipartition succeeds on any connected bipartite graph.
2. `qBinom_step_identity` and `qBinom_lt_of_two_mul_lt`: exact Pascal–Gaussian identity
   `(q^r - 1) * [d choose r]_q = (q^(d - r + 1) - 1) * [d choose (r - 1)]_q` and strict
   monotonicity `[d choose (r - 1)]_q < [d choose r]_q` for `2 * r < d`.
3. `grassStep_Jq_complete`, `grassDescent_Jq_complete`, `verifyGrassB_Jq_complete`: exact
   strict two-size descent on Grassmann graphs `J_q(d, r)` (`2 ≤ r < d / 2`).
4. `flagKExtractPure_complete`: on the canonical `E₁` orbital graph of `FlagGeom K d k isAnti`,
   `flagKExtractPure` succeeds and recovers `PG ⊔ PG^*`, `incPG ↔ dotInc`, and `linePG ↔ OnLine`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (LR IsLineIso VYHolds vyB vyB_iff)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section RecogComp

/-! ## 1. Arithmetic Helpers for `qBinom` and `isConnectedBipartiteB_complete` -/

theorem qBinom_pos_of_le {q : ℕ} (hq : 2 ≤ q) : ∀ {d k : ℕ}, k ≤ d → 0 < qBinom q d k
  | _, 0, _ => by simp [qBinom]
  | 0, _ + 1, h => by omega
  | d + 1, k + 1, h => by
    simp only [qBinom]
    have h1 := qBinom_pos_of_le hq (d := d) (k := k) (by omega)
    have h2 : 0 < q ^ (d - k) := pow_pos (by omega) _
    nlinarith

/-- Exact Gaussian binomial ratio identity on `ℕ`:
`(q^r - 1) * [d choose r]_q = (q^(d - r + 1) - 1) * [d choose (r - 1)]_q` for `1 ≤ r ≤ d`. -/
theorem qBinom_step_identity (q : ℕ) (hq : 2 ≤ q) :
    ∀ (d r : ℕ), 1 ≤ r → r ≤ d →
      (q ^ r - 1) * qBinom q d r = (q ^ (d - r + 1) - 1) * qBinom q d (r - 1) := by
  intro d; induction d with
  | zero => intro r hr hle; omega
  | succ d ih =>
    intro r hr hle
    rcases r with _ | k
    · omega
    · simp only [Nat.add_sub_cancel]
      have hq1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hq2 : 1 ≤ q ^ (d + 1 - (k + 1) + 1) := Nat.one_le_pow _ _ (by omega)
      have hq3 : 1 ≤ q ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
      -- Cast to `ℤ` so subtraction is ring arithmetic!
      zify [hq1, hq2]
      have hdk : d + 1 - (k + 1) + 1 = d - k + 1 := by omega
      rw [hdk]
      simp only [qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      have h1 : ((q : ℤ) ^ (k + 1) - 1) * (qBinom q d (k + 1) : ℤ) =
          ((q : ℤ) ^ (d - k) - 1) * (qBinom q d k : ℤ) := by
        by_cases hkd : k + 1 ≤ d
        · have := ih (k + 1) (by omega) hkd
          have hsub : d - (k + 1) + 1 = d - k := by omega
          rw [hsub, Nat.add_sub_cancel] at this
          have hp1 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
          have hp2 : 1 ≤ q ^ (d - k) := Nat.one_le_pow _ _ (by omega)
          zify [hp1, hp2] at this; exact this
        · have heq : d = k := by omega
          subst heq
          have h0 : ∀ m r, m < r → qBinom q m r = 0 := by
            intro m; induction m with
            | zero => intro r hr; cases r with | zero => omega | succ r' => rfl
            | succ m' ihm =>
              intro r hr; cases r with
              | zero => omega
              | succ r' => simp [qBinom, ihm (r' + 1) (by omega), ihm r' (by omega)]
          simp [h0 d (d + 1) (by omega)]
      have h2 : ∀ (m : ℕ), 1 ≤ m → m ≤ d →
          ((q : ℤ) ^ m - 1) * (qBinom q d m : ℤ) = ((q : ℤ) ^ (d - m + 1) - 1) * (qBinom q d (m - 1) : ℤ) := by
        intro m hm1 hmd
        have := ih m hm1 hmd
        have hp1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ (by omega)
        have hp2 : 1 ≤ q ^ (d - m + 1) := Nat.one_le_pow _ _ (by omega)
        zify [hp1, hp2] at this; exact this
      cases k with
      | zero =>
        simp only [qBinom, Nat.sub_zero, Nat.cast_one, mul_one, zero_add] at h1 ⊢
        have hpow : (q : ℤ) ^ (d + 1) = (q : ℤ) * (q : ℤ) ^ d := by rw [pow_succ']
        calc ((q : ℤ) ^ 1 - 1) * ((qBinom q d 1 : ℤ) + (q : ℤ) ^ d)
            = ((q : ℤ) ^ 1 - 1) * (qBinom q d 1 : ℤ) + ((q : ℤ) ^ 1 - 1) * (q : ℤ) ^ d := by ring
          _ = ((q : ℤ) ^ d - 1) + ((q : ℤ) ^ 1 - 1) * (q : ℤ) ^ d := by rw [h1]
          _ = (q : ℤ) ^ (d + 1) - 1 := by rw [hpow]; ring
      | succ k' =>
        have hk'd : k' + 1 ≤ d := by omega
        have hihk := h2 (k' + 1) (by omega) hk'd
        rw [Nat.add_sub_cancel] at hihk
        have hdk1 : d - k' = d - (k' + 1) + 1 := by omega
        have hpow1 : (q : ℤ) ^ (k' + 2) * (q : ℤ) ^ (d - (k' + 1)) = (q : ℤ) ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (q : ℤ) ^ (d - (k' + 1) + 1) * (q : ℤ) ^ (k' + 1) = (q : ℤ) ^ (d + 1) := by
          rw [← pow_add]; congr 1; omega
        simp only [qBinom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
        calc ((q : ℤ) ^ (k' + 2) - 1) * ((qBinom q d (k' + 2) : ℤ) + (q : ℤ) ^ (d - (k' + 1)) * (qBinom q d (k' + 1) : ℤ))
            = ((q : ℤ) ^ (k' + 2) - 1) * (qBinom q d (k' + 2) : ℤ) +
                ((q : ℤ) ^ (k' + 2) - 1) * (q : ℤ) ^ (d - (k' + 1)) * (qBinom q d (k' + 1) : ℤ) := by ring
          _ = ((q : ℤ) ^ (d - (k' + 1)) - 1) * (qBinom q d (k' + 1) : ℤ) +
                ((q : ℤ) ^ (k' + 2) - 1) * (q : ℤ) ^ (d - (k' + 1)) * (qBinom q d (k' + 1) : ℤ) := by rw [h1]
          _ = ((q : ℤ) ^ (d + 1) - 1) * (qBinom q d (k' + 1) : ℤ) := by
                have : ((q : ℤ) ^ (d - (k' + 1)) - 1) + ((q : ℤ) ^ (k' + 2) - 1) * (q : ℤ) ^ (d - (k' + 1)) =
                    (q : ℤ) ^ (d + 1) - 1 := by linear_combination hpow1
                linear_combination this * (qBinom q d (k' + 1) : ℤ)
          _ = ((q : ℤ) ^ (d - (k' + 1) + 1) - 1) * (qBinom q d (k' + 1) : ℤ) +
                (q : ℤ) ^ (d - (k' + 1) + 1) * (((q : ℤ) ^ (k' + 1) - 1) * (qBinom q d (k' + 1) : ℤ)) := by
                linear_combination -hpow2 * (qBinom q d (k' + 1) : ℤ)
          _ = ((q : ℤ) ^ (d - (k' + 1) + 1) - 1) * (qBinom q d (k' + 1) : ℤ) +
                (q : ℤ) ^ (d - (k' + 1) + 1) * (((q : ℤ) ^ (d - (k' + 1) + 1) - 1) * (qBinom q d k' : ℤ)) := by rw [hihk]
          _ = ((q : ℤ) ^ (d - (k' + 1) + 1) - 1) * ((qBinom q d (k' + 1) : ℤ) + (q : ℤ) ^ (d - k') * (qBinom q d k' : ℤ)) := by
                rw [hdk1]; ring

/-- Strict monotonicity `[d choose (r - 1)]_q < [d choose r]_q` for `1 ≤ r` and `2 * r < d`. -/
theorem qBinom_lt_of_two_mul_lt {q d r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (h2r : 2 * r < d) :
    qBinom q d (r - 1) < qBinom q d r := by
  have hid := qBinom_step_identity q hq d r hr (by omega)
  have hpos : 0 < qBinom q d (r - 1) := qBinom_pos_of_le hq (by omega)
  have hpow : q ^ r < q ^ (d - r + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have h1 : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
  have hlt : (q ^ r - 1) * qBinom q d (r - 1) < (q ^ r - 1) * qBinom q d r := by
    rw [hid]; exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Completeness of `isConnectedBipartiteB` on any connected symmetric bipartite `CompGraph m` (`2 ≤ m`). -/
theorem isConnectedBipartiteB_complete {m : ℕ} {G : CompGraph m} (hm : 0 < m)
    (hsym : ∀ u v : Fin m, G.adj u v = G.adj v u)
    (S₁ S₂ : Finset (Fin m)) (h1ne : S₁.Nonempty) (h2ne : S₂.Nonempty)
    (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Finset.univ)
    (hedge : ∀ u v : Fin m, G.adj u v = true → u ≠ v → ((u ∈ S₁ ∧ v ∈ S₂) ∨ (u ∈ S₂ ∧ v ∈ S₁)))
    (hconn : (⟨m, G.adj⟩ : GraphData).toGraph.Connected) :
    ∃ c0 c1 : List (Fin m), isConnectedBipartiteB G = some (c0, c1) ∧
      ((c0.toFinset = S₁ ∧ c1.toFinset = S₂) ∨ (c0.toFinset = S₂ ∧ c1.toFinset = S₁)) := by
  classical
  let v₀ : Fin m := ⟨0, hm⟩
  -- Let `A` be the side containing `v₀` and `B` the opposite side
  have hv0_mem : v₀ ∈ S₁ ∨ v₀ ∈ S₂ := Finset.mem_union.1 (hcov ▸ Finset.mem_univ v₀)
  let A : Finset (Fin m) := if v₀ ∈ S₁ then S₁ else S₂
  let B : Finset (Fin m) := if v₀ ∈ S₁ then S₂ else S₁
  have hAB_disj : Disjoint A B := by dsimp [A, B]; split_ifs; exact hdisj; exact hdisj.symm
  have hAB_cov : A ∪ B = Finset.univ := by dsimp [A, B]; split_ifs; exact hcov; rw [Finset.union_comm]; exact hcov
  have hA_v0 : v₀ ∈ A := by dsimp [A]; split_ifs with h; exact h; exact hv0_mem.resolve_left h
  have hB_ne : B.Nonempty := by dsimp [B]; split_ifs; exact h2ne; exact h1ne
  have hAB_edge : ∀ u v : Fin m, G.adj u v = true → u ≠ v → ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := fun u v ha hne => by
    dsimp [A, B]; split_ifs
    · exact hedge u v ha hne
    · exact (hedge u v ha hne).symm
  -- Express `isConnectedBipartiteB.loop G` as iterating one BFS step `step`!
  let step : List (Fin m) × List (Fin m) → List (Fin m) × List (Fin m) := fun ⟨c0, c1⟩ =>
    let c1' := (List.finRange m).filter fun y => decide (y ∈ c1) || c0.any fun x => x != y && G.adj x y
    let c0' := (List.finRange m).filter fun y => decide (y ∈ c0) || c1'.any fun x => x != y && G.adj x y
    (c0', c1')
  have hloop_step : ∀ (r : ℕ) (c0 c1 : List (Fin m)),
      isConnectedBipartiteB.loop G (r + 1) c0 c1 = step (isConnectedBipartiteB.loop G r c0 c1) := by
    intro r; induction r with
    | zero => intro c0 c1; rfl
    | succ r ih =>
      intro c0 c1
      change isConnectedBipartiteB.loop G (r + 1) (step (c0, c1)).1 (step (c0, c1)).2 = _
      exact ih (step (c0, c1)).1 (step (c0, c1)).2
  have hstep_AB : ∀ (p : List (Fin m) × List (Fin m)),
      (∀ x ∈ p.1, x ∈ A) → (∀ x ∈ p.2, x ∈ B) →
      (∀ x ∈ (step p).1, x ∈ A) ∧ (∀ x ∈ (step p).2, x ∈ B) := by
    rintro ⟨c0, c1⟩ h0 h1
    set c1' := (List.finRange m).filter fun y => decide (y ∈ c1) || c0.any fun x => x != y && G.adj x y
    have hc1' : ∀ y ∈ c1', y ∈ B := fun y hy => by
      simp only [c1', List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
        decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
      rcases hy with hy1 | ⟨x, hx0, hxy, hadj⟩
      · exact h1 y hy1
      · rcases hAB_edge x y hadj hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact hyB
        · exact False.elim (Finset.disjoint_left.1 hAB_disj (h0 x hx0) hxB)
    refine ⟨fun y hy => ?_, hc1'⟩
    change y ∈ (List.finRange m).filter (fun y => decide (y ∈ c0) || c1'.any fun x => x != y && G.adj x y) at hy
    simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
    rcases hy with hy0 | ⟨x, hx1, hxy, hadj⟩
    · exact h0 y hy0
    · rcases hAB_edge x y hadj hxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
      · exact False.elim (Finset.disjoint_left.1 hAB_disj hxA (hc1' x hx1))
      · exact hyA
  have hloop_AB : ∀ r : ℕ,
      (∀ x ∈ (isConnectedBipartiteB.loop G r [v₀] []).1, x ∈ A) ∧
      (∀ x ∈ (isConnectedBipartiteB.loop G r [v₀] []).2, x ∈ B) := by
    intro r; induction r with
    | zero => exact ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hA_v0, fun _ h => by cases h⟩
    | succ r ih => rw [hloop_step]; exact hstep_AB _ ih.1 ih.2
  have hstep_grow : ∀ (p : List (Fin m) × List (Fin m)),
      (∀ x ∈ p.1, x ∈ (step p).1) ∧ (∀ x ∈ p.2, x ∈ (step p).2) ∧
      (∀ x y : Fin m, (x ∈ p.1 ∨ x ∈ p.2) → (⟨m, G.adj⟩ : GraphData).toGraph.Adj x y →
        y ∈ (step p).1 ∨ y ∈ (step p).2) := by
    rintro ⟨c0, c1⟩
    have h1 : ∀ x ∈ c0, x ∈ (step (c0, c1)).1 := fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, by simp [hx]⟩
    have h2 : ∀ x ∈ c1, x ∈ (step (c0, c1)).2 := fun x hx => List.mem_filter.2 ⟨List.mem_finRange x, by simp [hx]⟩
    refine ⟨h1, h2, fun x y hx hadj => ?_⟩
    simp only [GraphData.toGraph] at hadj
    have hxy : x ≠ y := hadj.1
    have hGxy : G.adj x y = true := hadj.2.elim id (fun h => hsym x y ▸ h)
    rcases hx with hx0 | hx1
    · right; refine List.mem_filter.2 ⟨List.mem_finRange y, ?_⟩
      simp only [Bool.or_eq_true]; exact Or.inr (List.any_eq_true.2 ⟨x, hx0, by simp [hxy, hGxy]⟩)
    · left; refine List.mem_filter.2 ⟨List.mem_finRange y, ?_⟩
      simp only [Bool.or_eq_true]; exact Or.inr (List.any_eq_true.2 ⟨x, h2 x hx1, by simp [hxy, hGxy]⟩)
  have hloop_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      ∀ x, (x ∈ (isConnectedBipartiteB.loop G r₁ [v₀] []).1 ∨ x ∈ (isConnectedBipartiteB.loop G r₁ [v₀] []).2) →
        (x ∈ (isConnectedBipartiteB.loop G r₂ [v₀] []).1 ∨ x ∈ (isConnectedBipartiteB.loop G r₂ [v₀] []).2) := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact fun _ h => h
    | step _ ih =>
      intro x hx; rw [hloop_step]
      exact (ih x hx).elim (fun h => Or.inl ((hstep_grow _).1 x h)) (fun h => Or.inr ((hstep_grow _).2.1 x h))
  have hwalk_in : ∀ {x y : Fin m} (p : (⟨m, G.adj⟩ : GraphData).toGraph.Walk x y) (r : ℕ),
      (x ∈ (isConnectedBipartiteB.loop G r [v₀] []).1 ∨ x ∈ (isConnectedBipartiteB.loop G r [v₀] []).2) →
      (y ∈ (isConnectedBipartiteB.loop G (r + p.length) [v₀] []).1 ∨
       y ∈ (isConnectedBipartiteB.loop G (r + p.length) [v₀] []).2) := by
    intro x y p; induction p with
    | nil => intro r hr; simpa using hr
    | cons hadj q ih =>
      intro r hr
      have h1 := (hstep_grow (isConnectedBipartiteB.loop G r [v₀] [])).2.2 _ _ hr hadj
      rw [← hloop_step] at h1
      have h2 := ih (r + 1) h1
      rwa [SimpleGraph.Walk.length_cons, show r + (q.length + 1) = r + 1 + q.length by omega]
  have hcov_m : ∀ x : Fin m,
      x ∈ (isConnectedBipartiteB.loop G m [v₀] []).1 ∨ x ∈ (isConnectedBipartiteB.loop G m [v₀] []).2 := by
    intro x
    obtain ⟨w⟩ := hconn.preconnected v₀ x
    let p := w.toPath
    have hlen : p.1.length ≤ m := by
      have h1 := p.2.length_lt
      simpa [Fintype.card_fin] using h1.le
    exact hloop_mono p.1.length m hlen x (by simpa using hwalk_in p.1 0 (Or.inl List.mem_cons_self))
  rcases hres : isConnectedBipartiteB.loop G m [v₀] [] with ⟨c0, c1⟩
  have hAB := hloop_AB m; rw [hres] at hAB
  have hc0_eq : c0.toFinset = A := by
    ext x; simp only [List.mem_toFinset]; refine ⟨hAB.1 x, fun hxA => ?_⟩
    rcases hres ▸ hcov_m x with h0 | h1
    · exact h0
    · exact False.elim (Finset.disjoint_left.1 hAB_disj hxA (hAB.2 x h1))
  have hc1_eq : c1.toFinset = B := by
    ext x; simp only [List.mem_toFinset]; refine ⟨hAB.2 x, fun hxB => ?_⟩
    rcases hres ▸ hcov_m x with h0 | h1
    · exact False.elim (Finset.disjoint_left.1 hAB_disj (hAB.1 x h0) hxB)
    · exact h1
  have hok1 : (c0.all fun x => !(x ∈ c1)) = true :=
    List.all_eq_true.2 fun x hx0 => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun hx1 => Finset.disjoint_left.1 hAB_disj (hAB.1 x hx0) (hAB.2 x hx1)
  have hok2 : ((List.finRange m).all fun x => decide (x ∈ c0 || x ∈ c1)) = true :=
    List.all_eq_true.2 fun x _ => by
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      have hx := hcov_m x; rw [hres] at hx; exact hx
  have hok3 : (!c1.isEmpty) = true := by
    obtain ⟨b, hb⟩ := hB_ne
    have hb1 : b ∈ c1 := List.mem_toFinset.1 (hc1_eq.symm ▸ hb)
    cases c1 with | nil => cases hb1 | cons _ _ => rfl
  have hok4 : (c0.all fun x => c0.all fun y => x == y || !G.adj x y) = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun y hy => by
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [Bool.or_eq_true, Bool.not_eq_true']
        right; rw [Bool.eq_false_iff]; intro hadj
        rcases hAB_edge x y hadj hxy with ⟨_, hyB⟩ | ⟨hxB, _⟩
        · exact Finset.disjoint_left.1 hAB_disj (hAB.1 y hy) hyB
        · exact Finset.disjoint_left.1 hAB_disj (hAB.1 x hx) hxB
  have hok5 : (c1.all fun x => c1.all fun y => x == y || !G.adj x y) = true :=
    List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun y hy => by
      by_cases hxy : x = y
      · simp [hxy]
      · simp only [Bool.or_eq_true, Bool.not_eq_true']
        right; rw [Bool.eq_false_iff]; intro hadj
        rcases hAB_edge x y hadj hxy with ⟨hxA, _⟩ | ⟨_, hyA⟩
        · exact Finset.disjoint_left.1 hAB_disj hxA (hAB.2 x hx)
        · exact Finset.disjoint_left.1 hAB_disj hyA (hAB.2 y hy)
  refine ⟨c0, c1, ?_, ?_⟩
  · unfold isConnectedBipartiteB; rw [dite_eq_left hm]; dsimp only
    rw [hres]; simp only [hok1, hok2, hok3, hok4, hok5, Bool.and_self, ↓reduceIte]
  · dsimp only [A, B] at hc0_eq hc1_eq
    split_ifs at hc0_eq hc1_eq
    · exact Or.inl ⟨hc0_eq, hc1_eq⟩
    · exact Or.inr ⟨hc0_eq, hc1_eq⟩

/-! ## 2. `Algorithm G` (`grassStep`, `grassDescent`, `verifyGrassB`) Completeness on `J_q(d, r)` -/

/-- Canonical Grassmann graph `J_q(d, r)` on `Fin m` via bijection `e : Fin m ≃ Gr_r(K^d)`. -/
def JqGraph (K : Type*) [Field K] {d r m : ℕ}
    (e : Fin m ≃ { U : Submodule K (Fin d → K) // Module.finrank K U = r }) : CompGraph m :=
  ⟨fun u w => u != w && decide (Module.finrank K ((e u).1 ⊓ (e w).1 : Submodule K (Fin d → K)) = r - 1)⟩

/-- Cardinality of star clique `{ U ∈ Gr_r(K^d) | A ≤ U }` for `dim A = r - 1`: equals `[d - r + 1]_q`. -/
theorem card_star_clique (K : Type*) [Field K] [Fintype K] {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : Submodule K (Fin d → K)) (hA : Module.finrank K A = r - 1) :
    Nat.card { U : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ U.1 } =
      qBinom (Fintype.card K) (d - r + 1) 1 := by
  classical
  have hqdim : Module.finrank K ((Fin d → K) ⧸ A) = d - r + 1 := by
    have := Submodule.finrank_quotient_add_finrank A
    rw [Module.finrank_fin_fun, hA] at this; omega
  let eQ : (Fin (d - r + 1) → K) ≃ₗ[K] ((Fin d → K) ⧸ A) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hqdim])
  rw [← card_grassmann_eq_qBinom K (d - r + 1) 1]
  refine Nat.card_congr
    { toFun := fun ⟨⟨U, hU⟩, hAU⟩ =>
        ⟨(Submodule.map (Submodule.mkQ A) U).comap eQ.toLinearMap, by
          have h1 : Module.finrank K (Submodule.map (Submodule.mkQ A) U) = 1 := by
            have hker : LinearMap.ker (Submodule.mkQ A) ⊓ U = A := by
              rw [Submodule.ker_mkQ, inf_eq_left.2 hAU]
            have h2 := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ A).comp U.subtype)
            have hrng : LinearMap.range ((Submodule.mkQ A).comp U.subtype) = Submodule.map (Submodule.mkQ A) U := by
              ext y; simp [Submodule.mem_map]
            have hker2 : Module.finrank K (LinearMap.ker ((Submodule.mkQ A).comp U.subtype)) = r - 1 := by
              have hm : Submodule.map U.subtype (LinearMap.ker ((Submodule.mkQ A).comp U.subtype)) = A := by
                ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
                  Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨⟨v, hAU hv⟩, hv, rfl⟩⟩
              have hfr := (Submodule.equivMapOfInjective U.subtype (Submodule.injective_subtype _)
                (LinearMap.ker ((Submodule.mkQ A).comp U.subtype))).finrank_eq
              rw [hm, hA] at hfr; exact hfr
            rw [hrng, hker2, hU] at h2; omega
          have hfr := (Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective
            ((Submodule.map (Submodule.mkQ A) U).comap eQ.toLinearMap)).finrank_eq
          rw [Submodule.map_comap_eq_of_surjective eQ.surjective, h1] at hfr; exact hfr⟩
      invFun := fun ⟨L, hL⟩ =>
        let L' := Submodule.map eQ.toLinearMap L
        ⟨⟨L'.comap (Submodule.mkQ A), by
          have h1 := LinearMap.finrank_range_add_finrank_ker ((Submodule.mkQ A).comp (L'.comap (Submodule.mkQ A)).subtype)
          have hrng : LinearMap.range ((Submodule.mkQ A).comp (L'.comap (Submodule.mkQ A)).subtype) = L' := by
            ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype]
            constructor
            · rintro ⟨w, rfl⟩; exact w.2
            · intro hy; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective A y
              exact ⟨⟨v, hy⟩, rfl⟩
          have hker2 : Module.finrank K (LinearMap.ker ((Submodule.mkQ A).comp (L'.comap (Submodule.mkQ A)).subtype)) = r - 1 := by
            have hm : Submodule.map (L'.comap (Submodule.mkQ A)).subtype
                (LinearMap.ker ((Submodule.mkQ A).comp (L'.comap (Submodule.mkQ A)).subtype)) = A := by
              ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
                Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              refine ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hv => ⟨⟨v, ?_⟩, hv, rfl⟩⟩
              change Submodule.Quotient.mk v ∈ L'
              rw [(Submodule.Quotient.mk_eq_zero A).2 hv]; exact L'.zero_mem
            have hfr := (Submodule.equivMapOfInjective (L'.comap (Submodule.mkQ A)).subtype
              (Submodule.injective_subtype _)
              (LinearMap.ker ((Submodule.mkQ A).comp (L'.comap (Submodule.mkQ A)).subtype))).finrank_eq
            rw [hm, hA] at hfr; exact hfr
          have hL'dim : Module.finrank K L' = 1 := by
            rw [(Submodule.equivMapOfInjective eQ.toLinearMap eQ.injective L).finrank_eq.symm, hL]
          rw [hrng, hker2, hL'dim] at h1; omega⟩,
          fun v hv => by
            change Submodule.Quotient.mk v ∈ L'
            rw [(Submodule.Quotient.mk_eq_zero A).2 hv]; exact L'.zero_mem⟩
      left_inv := fun ⟨⟨U, _⟩, hAU⟩ => Subtype.ext (Subtype.ext (by
        dsimp only; rw [Submodule.map_comap_eq_of_surjective eQ.surjective, Submodule.comap_map_eq,
          Submodule.ker_mkQ, sup_eq_left.2 hAU]))
      right_inv := fun ⟨L, _⟩ => Subtype.ext (by
        dsimp only; rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A),
          Submodule.comap_map_eq_of_injective eQ.injective]) }

/-- Cardinality of top clique `{ U ∈ Gr_r(K^d) | U ≤ B }` for `dim B = r + 1`: equals `[r + 1]_q`. -/
theorem card_top_clique (K : Type*) [Field K] [Fintype K] {d r : ℕ} (_hrd : r + 1 ≤ d)
    (B : Submodule K (Fin d → K)) (hB : Module.finrank K B = r + 1) :
    Nat.card { U : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // U.1 ≤ B } =
      qBinom (Fintype.card K) (r + 1) 1 := by
  classical
  let eB : (Fin (r + 1) → K) ≃ₗ[K] B := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hB])
  have hsym : qBinom (Fintype.card K) (r + 1) r = qBinom (Fintype.card K) (r + 1) 1 := by
    rw [← card_grassmann_eq_qBinom K (r + 1) r, ← card_grassmann_eq_qBinom K (r + 1) 1]
    exact Nat.card_congr
      { toFun := fun ⟨U, hU⟩ => ⟨dotPerp U, by rw [finrank_dotPerp, hU]; omega⟩
        invFun := fun ⟨W, hW⟩ => ⟨dotPerp W, by rw [finrank_dotPerp, hW]; omega⟩
        left_inv := fun ⟨U, _⟩ => Subtype.ext (dotPerp_dotPerp U)
        right_inv := fun ⟨W, _⟩ => Subtype.ext (dotPerp_dotPerp W) }
  rw [← hsym, ← card_grassmann_eq_qBinom K (r + 1) r]
  refine Nat.card_congr
    { toFun := fun ⟨⟨U, hU⟩, hUB⟩ =>
        ⟨(U.comap B.subtype).comap eB.toLinearMap, by
          have h1 := (Submodule.equivMapOfInjective B.subtype (Submodule.injective_subtype _) (U.comap B.subtype)).finrank_eq
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hUB, hU] at h1
          have h2 := (Submodule.equivMapOfInjective eB.toLinearMap eB.injective
            ((U.comap B.subtype).comap eB.toLinearMap)).finrank_eq
          rw [Submodule.map_comap_eq_of_surjective eB.surjective, h1] at h2; exact h2⟩
      invFun := fun ⟨S, hS⟩ =>
        ⟨⟨Submodule.map B.subtype (Submodule.map eB.toLinearMap S), by
          rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq.symm,
            (Submodule.equivMapOfInjective _ eB.injective _).finrank_eq.symm, hS]⟩,
          by rintro _ ⟨v, _, rfl⟩; exact v.2⟩
      left_inv := fun ⟨⟨U, _⟩, hUB⟩ => Subtype.ext (Subtype.ext (by
        dsimp only; rw [Submodule.map_comap_eq_of_surjective eB.surjective, Submodule.map_comap_eq,
          Submodule.range_subtype, inf_eq_right.2 hUB]))
      right_inv := fun ⟨S, _⟩ => Subtype.ext (by
        dsimp only; rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
          Submodule.comap_map_eq_of_injective eB.injective]) }

/-- Cardinality of line `{ U ∈ Gr_r(K^d) | A ≤ U ∧ U ≤ B }` for `A ≤ B`, `dim A = r - 1`, `dim B = r + 1`:
equals `q + 1`. -/
theorem card_grass_line (K : Type*) [Field K] [Fintype K] {d r : ℕ} (hr : 1 ≤ r) (_hrd : r + 1 ≤ d)
    {A B : Submodule K (Fin d → K)} (hAB : A ≤ B) (hA : Module.finrank K A = r - 1) (hB : Module.finrank K B = r + 1) :
    Nat.card { U : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ U.1 ∧ U.1 ≤ B } =
      Fintype.card K + 1 := by
  classical
  let eB : (Fin (r + 1) → K) ≃ₗ[K] B := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hB])
  let A' : Submodule K (Fin (r + 1) → K) := (A.comap B.subtype).comap eB.toLinearMap
  have hA' : Module.finrank K A' = r - 1 := by
    have h1 := (Submodule.equivMapOfInjective B.subtype (Submodule.injective_subtype _) (A.comap B.subtype)).finrank_eq
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hAB, hA] at h1
    have h2 := (Submodule.equivMapOfInjective eB.toLinearMap eB.injective A').finrank_eq
    rw [Submodule.map_comap_eq_of_surjective eB.surjective, h1] at h2; exact h2
  have hstar := card_star_clique K (d := r + 1) (r := r) hr (by omega) A' hA'
  have hq2 : qBinom (Fintype.card K) ((r + 1) - r + 1) 1 = Fintype.card K + 1 := by
    rw [show (r + 1) - r + 1 = 2 by omega, qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
  rw [hq2] at hstar
  rw [← hstar]
  refine Nat.card_congr
    { toFun := fun ⟨⟨U, hU⟩, hAU, hUB⟩ =>
        ⟨⟨(U.comap B.subtype).comap eB.toLinearMap, by
          have h1 := (Submodule.equivMapOfInjective B.subtype (Submodule.injective_subtype _) (U.comap B.subtype)).finrank_eq
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.2 hUB, hU] at h1
          have h2 := (Submodule.equivMapOfInjective eB.toLinearMap eB.injective
            ((U.comap B.subtype).comap eB.toLinearMap)).finrank_eq
          rw [Submodule.map_comap_eq_of_surjective eB.surjective, h1] at h2; exact h2⟩,
          fun v hv => hAU hv⟩
      invFun := fun ⟨⟨S, hS⟩, hA'S⟩ =>
        ⟨⟨Submodule.map B.subtype (Submodule.map eB.toLinearMap S), by
          rw [(Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq.symm,
            (Submodule.equivMapOfInjective _ eB.injective _).finrank_eq.symm, hS]⟩,
          fun v hv => by
            refine ⟨eB (eB.symm ⟨v, hAB hv⟩), ⟨eB.symm ⟨v, hAB hv⟩, hA'S ?_, rfl⟩, by simp⟩
            show (eB (eB.symm ⟨v, hAB hv⟩)).1 ∈ A; simpa using hv,
          by rintro _ ⟨w, _, rfl⟩; exact w.2⟩
      left_inv := fun ⟨⟨U, _⟩, _, hUB⟩ => Subtype.ext (Subtype.ext (by
        dsimp only; rw [Submodule.map_comap_eq_of_surjective eB.surjective, Submodule.map_comap_eq,
          Submodule.range_subtype, inf_eq_right.2 hUB]))
      right_inv := fun ⟨⟨S, _⟩, _⟩ => Subtype.ext (Subtype.ext (by
        dsimp only; rw [Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
          Submodule.comap_map_eq_of_injective eB.injective])) }


end RecogComp

end GaloisGroups.E2E.Primitive

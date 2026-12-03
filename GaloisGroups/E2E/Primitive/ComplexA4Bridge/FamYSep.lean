import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree

/-!
# Family `(Y)` (`q ≥ 3`) QRH-free Bridge (`famYSepP`)

Implements `famYSepP` for primitive affine groups of type `(Y)` (`ASp_m(q) ≤ G ≤ AΓSp_m(q)` with
`m ≥ 4`, `q ≥ 3`) using `4`-tuple invariant sets `famYSet c₁ c₂` over `(c₁, c₂) ∈ Kˣ × Kˣ`,
separating all distinct pairs via `multilinearSepFamilyP`, picking a primitive element `prim` of
`Kˣ` via `mP` on `baseL`, computing `S₀`-cosets in `A₀` via `cosetsP`, and running `solveViaAlpha0P`.
-/

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Polynomial Equiv Equiv.Perm GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
  GaloisGroups.E2E.Geometry GaloisGroups.E2E.OuterSubs Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### Computable helpers for Family `(Y)` -/

/-- Subtraction in the coordinatized field `FeN Lb bs`. -/
def subFeN {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (x y : FeN Lb bs) : FeN Lb bs :=
  Geometry.aP Lb bs (k := k) x (Geometry.negP Lb bs (k := k) y)

/-- Nonzero elements of the coordinatized base line. -/
def famYNz {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ) :
    List (FeN Lb bs) :=
  (Geometry.baseL Lb bs (k := k)).filter fun c => decide (c ≠ Geometry.zP Lb bs (k := k))

/-- Pick a primitive element of `Kˣ` inside `baseL` by checking multiplicative orders via `mP`. -/
def primFeN {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ) :
    FeN Lb bs :=
  let nz := famYNz Lb bs k
  let qm1 := nz.length
  let isPrim (c : FeN Lb bs) : Bool :=
    0 < qm1 &&
    ((List.range qm1).foldl (fun (st : Bool × FeN Lb bs) r =>
      let ok := st.1 && (decide (r = 0) || decide (st.2 ≠ Geometry.oP Lb bs (k := k)))
      (ok, Geometry.mP Lb bs (k := k) st.2 c)) (true, Geometry.oP Lb bs (k := k))).1
  (nz.find? isPrim).getD (Geometry.oP Lb bs (k := k))

/-- The `4`-tuple invariant set
`{(v₀, v₁, v₂, v₄) | bformC (v₁ - v₀) (v₂ - v₀) = c₁ ∧ bformC (v₁ - v₀) (v₄ - v₀) = c₂}`. -/
def famYSet {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (β βn : ℕ → FeN Lb bs) (c₁ c₂ : FeN Lb bs) : List (Fin 4 → Fin n) :=
  (List.finRange n).flatMap fun v₀ =>
    let a₀ := Geometry.acoord (k := k) Lb bs v₀
    (List.finRange n).flatMap fun v₁ =>
      let dv₁ : Fin (k + 2) → FeN Lb bs := fun j =>
        subFeN Lb bs k (Geometry.acoord (k := k) Lb bs v₁ j) (a₀ j)
      (List.finRange n).flatMap fun v₂ =>
        let dv₂ : Fin (k + 2) → FeN Lb bs := fun j =>
          subFeN Lb bs k (Geometry.acoord (k := k) Lb bs v₂ j) (a₀ j)
        if Geometry.bformC Lb bs β βn dv₁ dv₂ = c₁ then
          (List.finRange n).filterMap fun v₄ =>
            let dv₄ : Fin (k + 2) → FeN Lb bs := fun j =>
              subFeN Lb bs k (Geometry.acoord (k := k) Lb bs v₄ j) (a₀ j)
            if Geometry.bformC Lb bs β βn dv₁ dv₄ = c₂ then some ![v₀, v₁, v₂, v₄] else none
        else []

/-- The list of all `famYSet c₁ c₂` for `(c₁, c₂) ∈ Kˣ × Kˣ`. -/
def famYFam {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) (k : ℕ)
    (β βn : ℕ → FeN Lb bs) : List (List (Fin 4 → Fin n)) :=
  let nz := famYNz Lb bs k
  nz.flatMap fun c₁ => nz.map fun c₂ => famYSet Lb bs k β βn c₁ c₂

/-- Distinct ordered pairs `(l[i], l[j])` with `i < j`. -/
def allDistinctPairs {α : Type*} : List α → List (α × α)
  | [] => []
  | x :: xs => (xs.map fun y => (x, y)) ++ allDistinctPairs xs

/-- QRH-free solver for Family `(Y)` (`m ≥ 4`, `q ≥ 3`).

Uncharged local steps: evaluating `Geometry.foundT`, `Geometry.sseq`, `Geometry.gramB`,
`Geometry.gramN`, `Geometry.gensSY`, `Geometry.gensAY`, `primFeN`, `famYFam`, `allDistinctPairs`,
and `comboMultilinearSLP`, bounded by `poly(n)` and charged via `stepsP (n ^ 6 + 1)`.
All oracle calls are charged inside `cosetsP`, `multilinearSepFamilyP`, and `solveViaAlpha0P`. -/
def famYSepP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (out3 : List (List (Finset (Fin f.natDegree)))) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  if hpos : 0 < f.natDegree then
    letI : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
    let n := f.natDegree
    let Lb := Geometry.lineB out3
    let k := Geometry.affK out3
    match Geometry.foundT out3 k (Geometry.dflt : Fin n) with
    | none => pure none
    | some T₀ => do
      let bs := Geometry.sseq (Geometry.zrB out3 T₀ (Geometry.dflt : Fin n)) (Geometry.dflt : Fin n)
      let β := Geometry.gramB Lb bs (k := k) out3 T₀
      let βn := Geometry.gramN Lb bs (k := k) out3 T₀
      let sGens := Geometry.gensSY Lb bs (k := k) β βn
      let aGens := Geometry.gensAY Lb bs (k := k) β βn
      let s0Gens := Geometry.sympL Lb bs (k := k) β βn
      let a0Gens := s0Gens ++ Geometry.dgBL Lb bs (k := k) ++ Geometry.frobYL Lb bs (k := k) β
      let prim := primFeN Lb bs k
      let fam := famYFam Lb bs k β βn
      let pairs := allDistinctPairs fam
      let T₁ := famYSet Lb bs k β βn (Geometry.oP Lb bs (k := k)) prim
      stepsP (n ^ 6 + 1)
      let cosetsOpt ← cosetsP n s0Gens a0Gens n
      match cosetsOpt with
      | none => pure none
      | some cosets =>
        let wsOpt ← multilinearSepFamilyP f a 4 n pairs
        match wsOpt with
        | none => pure none
        | some ws =>
          if decide (ws.length ≤ pairs.length) &&
              ws.all (fun q => decide (q.1.natAbs ≤ pairs.length)) then
            let theta := comboMultilinearSLP n 4 ws T₁
            solveViaAlpha0P f a sGens aGens cosets theta
          else pure none
  else pure none

#assert_computable famYSepP

/-! ### Structural and length bounds for `famYSepP` -/

theorem length_allDistinctPairs_le {α : Type*} (l : List α) :
    (allDistinctPairs l).length ≤ l.length * l.length := by
  induction l with
  | nil => simp [allDistinctPairs]
  | cons x xs ih =>
    simp only [allDistinctPairs, List.length_append, List.length_map, List.length_cons]
    nlinarith

theorem mem_allDistinctPairs_mem {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ allDistinctPairs l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [allDistinctPairs] at hp
  | cons x xs ih =>
    simp only [allDistinctPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ hy⟩
    · have h := ih hp'
      exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩

theorem allDistinctPairs_complete {α : Type*} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    (x, y) ∈ allDistinctPairs l ∨ (y, x) ∈ allDistinctPairs l := by
  induction l with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hne
    · exact Or.inl (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨y, hy, rfl⟩)))
    · exact Or.inr (List.mem_append.2 (Or.inl (List.mem_map.2 ⟨x, hx, rfl⟩)))
    · rcases ih hx hy with h | h
      · exact Or.inl (List.mem_append.2 (Or.inr h))
      · exact Or.inr (List.mem_append.2 (Or.inr h))

theorem allDistinctPairs_ne {α : Type*} {l : List α} (hl : l.Nodup) {p : α × α}
    (hp : p ∈ allDistinctPairs l) : p.1 ≠ p.2 := by
  induction l with
  | nil => simp [allDistinctPairs] at hp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [allDistinctPairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩ | hp'
    · intro h; dsimp only at h; subst h; exact hl.1 hy
    · exact ih hl.2 hp'

theorem eval_comboMultilinearSLP_relabel {n d : ℕ}
    (ws : List (ℤ × (Fin d → Fin n))) {S : List (Fin d → Fin n)} (hnd : S.Nodup)
    (s : Perm (Fin n)) (hs : ∀ u : Fin d → Fin n, u ∈ S ↔ (fun j => s (u j)) ∈ S)
    (x : Fin n → ℂ) :
    ((comboMultilinearSLP n d ws S).relabel s).eval x =
      (comboMultilinearSLP n d ws S).eval x := by
  rw [eval_relabel_eq, eval_comboMultilinearSLP_nodup ws hnd, eval_comboMultilinearSLP_nodup ws hnd]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  congr 1
  let eπ : (Fin d → Fin n) ≃ (Fin d → Fin n) :=
    ⟨fun u j => s (u j), fun u j => s⁻¹ (u j),
      fun u => funext fun j => s.symm_apply_apply (u j),
      fun u => funext fun j => s.apply_symm_apply (u j)⟩
  refine Finset.sum_bij (fun u _ => eπ u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [List.mem_toFinset] at hu ⊢
    exact (hs u).1 hu
  · intro u₁ _ u₂ _ h
    exact eπ.injective h
  · intro v hv
    rw [List.mem_toFinset] at hv
    refine ⟨eπ.symm v, List.mem_toFinset.2 ?_, eπ.apply_symm_apply v⟩
    have := (hs (eπ.symm v)).2
    have heq : (fun j => s (eπ.symm v j)) = v := funext fun j => s.apply_symm_apply (v j)
    rw [heq] at this
    exact this hv
  · intro u _
    rfl

theorem hatN_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n) :
    hatN Lb o ≤ 2 * n := by
  unfold hatN dirs
  have hle : ((List.finRange n).filter (isRep Lb o)).length ≤ (List.finRange n).length :=
    List.length_filter_le _ _
  rw [List.length_finRange] at hle
  omega

theorem baseL_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (Geometry.baseL Lb bs (k := k)).length ≤ 2 * n := by
  unfold Geometry.baseL baseList
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_finRange]
  exact hatN_le Lb (affO bs)

theorem baseL_nodup {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (Geometry.baseL Lb bs (k := k)).Nodup := by
  unfold Geometry.baseL baseList
  exact (List.nodup_finRange _).filter _

theorem famYNz_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (famYNz Lb bs k).length ≤ 2 * n := by
  unfold famYNz
  exact (List.length_filter_le _ _).trans (baseL_length_le Lb bs k)

theorem famYNz_nodup {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) :
    (famYNz Lb bs k).Nodup := by
  unfold famYNz
  exact (baseL_nodup Lb bs k).filter _

theorem nodup_filterMap_of_inj {α β : Type*} (f : α → Option β) {l : List α}
    (hl : l.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    cases hf : f a with
    | none =>
      simp only [List.filterMap_cons, hf]
      exact ih hl.2
    | some b =>
      simp only [List.filterMap_cons, hf, List.nodup_cons]
      refine ⟨?_, ih hl.2⟩
      intro hb
      rw [List.mem_filterMap] at hb
      obtain ⟨a', ha', hfa'⟩ := hb
      have heq := hinj a a' b hf hfa'
      subst heq
      exact hl.1 ha'

theorem nodup_flatMap_disjoint {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hnd : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → List.Disjoint (f a₁) (f a₂)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons]
    refine List.nodup_append.2 ⟨hnd a List.mem_cons_self,
      ih hl.2 (fun x hx => hnd x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy),
      ?_⟩
    intro b hb₁ b' hb₂ hbb'
    subst hbb'
    rw [List.mem_flatMap] at hb₂
    obtain ⟨a', ha', hb'⟩ := hb₂
    have hne : a ≠ a' := fun h => hl.1 (h ▸ ha')
    exact hdisj a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') hne hb₁ hb'

theorem famYSet_nodup {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) (β βn : ℕ → FeN Lb bs) (c₁ c₂ : FeN Lb bs) :
    (famYSet Lb bs k β βn c₁ c₂).Nodup := by
  unfold famYSet
  refine nodup_flatMap_disjoint (List.nodup_finRange n) (fun v₀ _ => ?_) (fun u₁ _ u₂ _ hne b hb₁ hb₂ => ?_)
  · refine nodup_flatMap_disjoint (List.nodup_finRange n) (fun v₁ _ => ?_) (fun w₁ _ w₂ _ hne b hb₁ hb₂ => ?_)
    · refine nodup_flatMap_disjoint (List.nodup_finRange n) (fun v₂ _ => ?_) (fun z₁ _ z₂ _ hne b hb₁ hb₂ => ?_)
      · dsimp only
        split_ifs
        · refine nodup_filterMap_of_inj _ (List.nodup_finRange n) fun y₁ y₂ b hy₁ hy₂ => ?_
          split_ifs at hy₁; split_ifs at hy₂
          have h1 := Option.some.inj hy₁
          have h2 := Option.some.inj hy₂
          have := congrArg (fun g : Fin 4 → Fin n => g 3) (h1.trans h2.symm)
          simpa using this
        · simp
      · dsimp only at hb₁ hb₂
        split_ifs at hb₁ hb₂ <;> simp only [List.not_mem_nil, List.mem_filterMap] at hb₁ hb₂
        all_goals (try exact False.elim hb₁); (try exact False.elim hb₂)
        obtain ⟨_, _, h1⟩ := hb₁
        obtain ⟨_, _, h2⟩ := hb₂
        split_ifs at h1; split_ifs at h2
        have h1' := Option.some.inj h1
        have h2' := Option.some.inj h2
        exact hne (by simpa using congrArg (fun g : Fin 4 → Fin n => g 2) (h1'.trans h2'.symm))
    · simp only [List.mem_flatMap] at hb₁ hb₂
      obtain ⟨z₁, _, hz₁⟩ := hb₁
      obtain ⟨z₂, _, hz₂⟩ := hb₂
      split_ifs at hz₁ hz₂ <;> simp only [List.not_mem_nil, List.mem_filterMap] at hz₁ hz₂
      all_goals (try exact False.elim hz₁); (try exact False.elim hz₂)
      obtain ⟨y₁, _, h1⟩ := hz₁
      obtain ⟨y₂, _, h2⟩ := hz₂
      split_ifs at h1; split_ifs at h2
      have h1' := Option.some.inj h1
      have h2' := Option.some.inj h2
      exact hne (by simpa using congrArg (fun g : Fin 4 → Fin n => g 1) (h1'.trans h2'.symm))
  · simp only [List.mem_flatMap] at hb₁ hb₂
    obtain ⟨w₁, _, z₁, _, hz₁⟩ := hb₁
    obtain ⟨w₂, _, z₂, _, hz₂⟩ := hb₂
    split_ifs at hz₁ hz₂ <;> simp only [List.not_mem_nil, List.mem_filterMap] at hz₁ hz₂
    all_goals (try exact False.elim hz₁); (try exact False.elim hz₂)
    obtain ⟨y₁, _, h1⟩ := hz₁
    obtain ⟨y₂, _, h2⟩ := hz₂
    split_ifs at h1; split_ifs at h2
    have h1' := Option.some.inj h1
    have h2' := Option.some.inj h2
    exact hne (by simpa using congrArg (fun g : Fin 4 → Fin n => g 0) (h1'.trans h2'.symm))

theorem famYSet_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)
    (k : ℕ) (β βn : ℕ → FeN Lb bs) (c₁ c₂ : FeN Lb bs) :
    (famYSet Lb bs k β βn c₁ c₂).length ≤ n ^ 4 := by
  have hsub : (famYSet Lb bs k β βn c₁ c₂).length ≤ Fintype.card (Fin 4 → Fin n) :=
    (famYSet_nodup Lb bs k β βn c₁ c₂).length_le_card
  simpa [Fintype.card_fun, Fintype.card_fin] using hsub

theorem famYFam_length_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) (β βn : ℕ → FeN Lb bs) :
    (famYFam Lb bs k β βn).length ≤ 4 * n ^ 2 := by
  unfold famYFam
  calc ((famYNz Lb bs k).flatMap fun c₁ => (famYNz Lb bs k).map fun c₂ =>
        famYSet Lb bs k β βn c₁ c₂).length
      = ((famYNz Lb bs k).map fun c₁ =>
          ((famYNz Lb bs k).map fun c₂ => famYSet Lb bs k β βn c₁ c₂).length).sum :=
        List.length_flatMap
    _ ≤ ((famYNz Lb bs k).map fun _ => 2 * n).sum :=
        List.sum_le_sum fun c₁ _ => by
          simp only [List.length_map]
          exact famYNz_length_le Lb bs k
    _ = (famYNz Lb bs k).length * (2 * n) := by simp
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul_right _ (famYNz_length_le Lb bs k)
    _ = 4 * n ^ 2 := by ring

private lemma foldl_maxPairLen_le {α : Type*}
    (pairs : List (List α × List α)) (M : ℕ) (m₀ : ℕ) (hm₀ : m₀ ≤ M)
    (hpairs : ∀ p ∈ pairs, p.1.length ≤ M ∧ p.2.length ≤ M) :
    pairs.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ M := by
  induction pairs generalizing m₀ with
  | nil => exact hm₀
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp := hpairs p List.mem_cons_self
    refine ih (max m₀ (max p.1.length p.2.length)) (by omega) ?_
    intro q hq
    exact hpairs q (List.mem_cons_of_mem _ hq)

theorem maxPairLen_fam_le {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)
    (bs : ℕ → Fin n) (k : ℕ) (β βn : ℕ → FeN Lb bs)
    {pairs : List (List (Fin 4 → Fin n) × List (Fin 4 → Fin n))}
    (hpairs : ∀ p ∈ pairs, p.1 ∈ famYFam Lb bs k β βn ∧ p.2 ∈ famYFam Lb bs k β βn) :
    maxPairLen pairs ≤ n ^ 4 := by
  have hmem : ∀ S ∈ famYFam Lb bs k β βn, S.length ≤ n ^ 4 := by
    intro S hS
    unfold famYFam at hS
    obtain ⟨c₁, _, c₂, _, rfl⟩ := by simpa [List.mem_flatMap, List.mem_map] using hS
    exact famYSet_length_le Lb bs k β βn c₁ c₂
  refine foldl_maxPairLen_le pairs (n ^ 4) 0 (Nat.zero_le _) fun p hp => ?_
  have hp' := hpairs p hp
  exact ⟨hmem p.1 hp'.1, hmem p.2 hp'.2⟩

/-! ### Correctness of `famYSepP` -/

section Correctness

lemma subFeN_spec {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {x y : FeN Lb bs} (hx : Bse (Lb := Lb) (bs := bs) (k := k) x)
    (hy : Bse (Lb := Lb) (bs := bs) (k := k) y) :
    Bse (Lb := Lb) (bs := bs) (k := k) (subFeN Lb bs k x y) ∧
      σ (subFeN Lb bs k x y) = σ x - σ y := by
  unfold subFeN
  obtain ⟨hny, hσny⟩ := negP_spec D hy
  refine ⟨aP_base D hx hny, ?_⟩
  rw [σ_aP D hx hny, hσny, sub_eq_add_neg]

private lemma mem_famYSet_iff {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {c₁ c₂ : FeN Lb bs} (hc₁ : Bse (Lb := Lb) (bs := bs) (k := k) c₁)
    (hc₂ : Bse (Lb := Lb) (bs := bs) (k := k) c₂)
    (u : Fin 4 → Fin n) :
    u ∈ famYSet Lb bs k β βn c₁ c₂ ↔
      Bg (m := k + 2) (fun a => σ (β a)) (κ (u 1) - κ (u 0)) (κ (u 2) - κ (u 0)) = σ c₁ ∧
      Bg (m := k + 2) (fun a => σ (β a)) (κ (u 1) - κ (u 0)) (κ (u 3) - κ (u 0)) = σ c₂ := by
  have hsub_sva : ∀ x y : Fin n,
      (fun j => σ (subFeN Lb bs k (acoord (k := k) Lb bs x j) (acoord (k := k) Lb bs y j))) =
      κ x - κ y := fun x y => by
    funext j
    have hx := D.base (ptN Lb bs x) j.succ
    have hy := D.base (ptN Lb bs y) j.succ
    have hs := (subFeN_spec D hx hy).2
    simpa [hκ, sva, acoord] using hs
  have hsub_base : ∀ x y j,
      Bse (Lb := Lb) (bs := bs) (k := k)
        (subFeN Lb bs k (acoord (k := k) Lb bs x j) (acoord (k := k) Lb bs y j)) :=
    fun x y j => (subFeN_spec D (D.base (ptN Lb bs x) j.succ) (D.base (ptN Lb bs y) j.succ)).1
  have hbf : ∀ x₀ x₁ x₂ : Fin n,
      (bformC Lb bs β βn
        (fun j => subFeN Lb bs k (acoord (k := k) Lb bs x₁ j) (acoord (k := k) Lb bs x₀ j))
        (fun j => subFeN Lb bs k (acoord (k := k) Lb bs x₂ j) (acoord (k := k) Lb bs x₀ j)) = c₁) ↔
      Bg (m := k + 2) (fun a => σ (β a)) (κ x₁ - κ x₀) (κ x₂ - κ x₀) = σ c₁ := fun x₀ x₁ x₂ => by
    have hsp := σ_bformC' D hβ hβn hneg (hsub_base x₁ x₀) (hsub_base x₂ x₀)
    have heq : (fun j => σ (subFeN Lb bs k (acoord (k := k) Lb bs x₁ j) (acoord (k := k) Lb bs x₀ j))) =
        κ x₁ - κ x₀ := hsub_sva x₁ x₀
    have heq2 : (fun j => σ (subFeN Lb bs k (acoord (k := k) Lb bs x₂ j) (acoord (k := k) Lb bs x₀ j))) =
        κ x₂ - κ x₀ := hsub_sva x₂ x₀
    constructor
    · intro h; rw [← h, hsp.2, heq, heq2]
    · intro h
      refine D.inj _ _ hsp.1 hc₁ ?_
      rw [hsp.2, heq, heq2, h]
  have hbf2 : ∀ x₀ x₁ x₃ : Fin n,
      (bformC Lb bs β βn
        (fun j => subFeN Lb bs k (acoord (k := k) Lb bs x₁ j) (acoord (k := k) Lb bs x₀ j))
        (fun j => subFeN Lb bs k (acoord (k := k) Lb bs x₃ j) (acoord (k := k) Lb bs x₀ j)) = c₂) ↔
      Bg (m := k + 2) (fun a => σ (β a)) (κ x₁ - κ x₀) (κ x₃ - κ x₀) = σ c₂ := fun x₀ x₁ x₃ => by
    have hsp := σ_bformC' D hβ hβn hneg (hsub_base x₁ x₀) (hsub_base x₃ x₀)
    have heq : (fun j => σ (subFeN Lb bs k (acoord (k := k) Lb bs x₁ j) (acoord (k := k) Lb bs x₀ j))) =
        κ x₁ - κ x₀ := hsub_sva x₁ x₀
    have heq2 : (fun j => σ (subFeN Lb bs k (acoord (k := k) Lb bs x₃ j) (acoord (k := k) Lb bs x₀ j))) =
        κ x₃ - κ x₀ := hsub_sva x₃ x₀
    constructor
    · intro h; rw [← h, hsp.2, heq, heq2]
    · intro h
      refine D.inj _ _ hsp.1 hc₂ ?_
      rw [hsp.2, heq, heq2, h]
  constructor
  · intro hu
    unfold famYSet at hu
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hu
    obtain ⟨v₀, v₁, v₂, hv⟩ := hu
    split_ifs at hv with h1
    · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hv
      obtain ⟨v₄, hv₄⟩ := hv
      split_ifs at hv₄ with h2
      have hvec : ![v₀, v₁, v₂, v₄] = u := Option.some.inj hv₄
      subst hvec
      exact ⟨(hbf v₀ v₁ v₂).1 h1, (hbf2 v₀ v₁ v₄).1 h2⟩
    · simp at hv
  · intro ⟨h1, h2⟩
    unfold famYSet
    simp only [List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨u 0, u 1, u 2, ?_⟩
    rw [if_pos ((hbf (u 0) (u 1) (u 2)).2 h1)]
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨u 3, ?_⟩
    rw [if_pos ((hbf2 (u 0) (u 1) (u 3)).2 h2)]
    congr 1
    ext i
    fin_cases i <;> rfl

lemma famYNz_mem_iff {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) (c : FeN Lb bs) :
    c ∈ famYNz Lb bs k ↔ Bse (Lb := Lb) (bs := bs) (k := k) c ∧ σ c ≠ 0 := by
  simp only [famYNz, Geometry.baseL, List.mem_filter, decide_eq_true_eq, mem_baseList]
  constructor
  · rintro ⟨hcB, hcne⟩
    exact ⟨hcB, fun h0 => hcne (D.inj _ _ hcB D.zeroB (h0.trans (σ_zP D).symm))⟩
  · rintro ⟨hcB, hcne⟩
    exact ⟨hcB, fun h => hcne (by rw [h, σ_zP D])⟩

lemma famYNz_length_eq {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) :
    (famYNz Lb bs k).length = Fintype.card Kˣ := by
  let φ : (famYNz Lb bs k).toFinset → Kˣ := fun c =>
    Units.mk0 (σ c.1) ((famYNz_mem_iff D c.1).1 (List.mem_toFinset.1 c.2)).2
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h => ?_, fun u => ?_⟩
    · have h1B := ((famYNz_mem_iff D c₁).1 (List.mem_toFinset.1 hc₁)).1
      have h2B := ((famYNz_mem_iff D c₂).1 (List.mem_toFinset.1 hc₂)).1
      exact Subtype.ext (D.inj _ _ h1B h2B (congrArg Units.val h))
    · obtain ⟨c, hcB, hcσ⟩ := D.surj (u : K)
      have hcne : σ c ≠ 0 := fun h => u.ne_zero (hcσ ▸ h)
      refine ⟨⟨c, List.mem_toFinset.2 ((famYNz_mem_iff D c).2 ⟨hcB, hcne⟩)⟩, Units.ext hcσ⟩
  rw [← List.toFinset_card_of_nodup (famYNz_nodup Lb bs k), ← Fintype.card_coe]
  exact Fintype.card_of_bijective hbij

private lemma primFeN_fold_spec {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {c : FeN Lb bs} (hcB : Bse (Lb := Lb) (bs := bs) (k := k) c) (m : ℕ) :
    let res := (List.range m).foldl (fun (st : Bool × FeN Lb bs) r =>
      let ok := st.1 && (decide (r = 0) || decide (st.2 ≠ Geometry.oP Lb bs (k := k)))
      (ok, Geometry.mP Lb bs (k := k) st.2 c)) (true, Geometry.oP Lb bs (k := k))
    Bse (Lb := Lb) (bs := bs) (k := k) res.2 ∧
      σ res.2 = σ c ^ m ∧
      (res.1 = true ↔ ∀ r : ℕ, 0 < r → r < m → σ c ^ r ≠ 1) := by
  induction m with
  | zero =>
    simp [oP_base D, σ_oP D]
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range m).foldl (fun (st : Bool × FeN Lb bs) r =>
      let ok := st.1 && (decide (r = 0) || decide (st.2 ≠ Geometry.oP Lb bs (k := k)))
      (ok, Geometry.mP Lb bs (k := k) st.2 c)) (true, Geometry.oP Lb bs (k := k))
    obtain ⟨hpB, hpσ, hpb⟩ := ih
    refine ⟨mP_base D hpB hcB, ?_, ?_⟩
    · rw [σ_mP D hpB hcB, hpσ, pow_succ]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq]
      constructor
      · rintro ⟨h1, h2⟩ r hrpos hrlt
        rcases Nat.lt_succ_iff_lt_or_eq.1 hrlt with hlt | rfl
        · exact (hpb.1 h1) r hrpos hlt
        · rcases h2 with rfl | hne
          · exact absurd hrpos (Nat.lt_irrefl 0)
          · intro heq
            exact hne (D.inj _ _ hpB (oP_base D) (by rw [hpσ, heq, σ_oP D]))
      · intro h
        refine ⟨hpb.2 fun r hr1 hr2 => h r hr1 (Nat.lt_succ_of_lt hr2), ?_⟩
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact Or.inl rfl
        · right
          intro heq
          exact h m hmpos (Nat.lt_succ_self m) (by rw [← hpσ, heq, σ_oP D])

lemma primFeN_spec {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) :
    ∃ hne : σ (primFeN Lb bs k) ≠ 0,
      Bse (Lb := Lb) (bs := bs) (k := k) (primFeN Lb bs k) ∧
      Subgroup.zpowers (Units.mk0 (σ (primFeN Lb bs k)) hne) = ⊤ := by
  classical
  haveI : IsCyclic Kˣ := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = Fintype.card Kˣ :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  obtain ⟨cg, hcgB, hcgσ⟩ := D.surj (g : K)
  have hcg_ne : σ cg ≠ 0 := by rw [hcgσ]; exact g.ne_zero
  have hcg_mem : cg ∈ famYNz Lb bs k := (famYNz_mem_iff D cg).2 ⟨hcgB, hcg_ne⟩
  have hqm1_eq : (famYNz Lb bs k).length = Fintype.card Kˣ := famYNz_length_eq D
  have hqm1_pos : 0 < (famYNz Lb bs k).length := by rw [hqm1_eq]; exact Fintype.card_pos
  let isPrim (c : FeN Lb bs) : Bool :=
    0 < (famYNz Lb bs k).length &&
    ((List.range (famYNz Lb bs k).length).foldl (fun (st : Bool × FeN Lb bs) r =>
      let ok := st.1 && (decide (r = 0) || decide (st.2 ≠ Geometry.oP Lb bs (k := k)))
      (ok, Geometry.mP Lb bs (k := k) st.2 c)) (true, Geometry.oP Lb bs (k := k))).1
  have hcg_prim : isPrim cg = true := by
    simp only [isPrim, hqm1_pos, decide_true, Bool.true_and]
    refine (primFeN_fold_spec D hcgB (famYNz Lb bs k).length).2.2.2 fun r hrpos hrlt heq => ?_
    rw [hqm1_eq, ← hord_g] at hrlt
    have hgu : g ^ r = 1 := Units.ext (by simpa [hcgσ] using heq)
    have hdvd : orderOf g ∣ r := orderOf_dvd_iff_pow_eq_one.2 hgu
    exact absurd (Nat.le_of_dvd hrpos hdvd) (by omega)
  have hfind : ∃ cp, (famYNz Lb bs k).find? isPrim = some cp := by
    cases hf : (famYNz Lb bs k).find? isPrim with
    | none =>
      exfalso
      have := List.find?_eq_none.1 hf cg hcg_mem
      simp [hcg_prim] at this
    | some cp => exact ⟨cp, rfl⟩
  obtain ⟨cp, hcp⟩ := hfind
  have hcp_mem : cp ∈ famYNz Lb bs k := List.mem_of_find?_eq_some hcp
  have hcp_prim : isPrim cp = true := List.find?_some hcp
  obtain ⟨hcpB, hcp_ne⟩ := (famYNz_mem_iff D cp).1 hcp_mem
  have hprim_eq : primFeN Lb bs k = cp := by
    change ((famYNz Lb bs k).find? isPrim).getD (Geometry.oP Lb bs (k := k)) = cp
    rw [hcp]; rfl
  rw [hprim_eq]
  refine ⟨hcp_ne, hcpB, ?_⟩
  simp only [isPrim, hqm1_pos, decide_true, Bool.true_and] at hcp_prim
  have hno_small := (primFeN_fold_spec D hcpB (famYNz Lb bs k).length).2.2.1 hcp_prim
  let u := Units.mk0 (σ cp) hcp_ne
  have hord_u : orderOf u = Fintype.card Kˣ := by
    have hdvd : orderOf u ∣ Fintype.card Kˣ := orderOf_dvd_card
    have hle : orderOf u ≤ Fintype.card Kˣ := Nat.le_of_dvd Fintype.card_pos hdvd
    rcases eq_or_lt_of_le hle with h | hlt
    · exact h
    · exfalso
      have hpow1 : (σ cp) ^ orderOf u = 1 := by
        change (u : K) ^ orderOf u = 1
        rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
      exact hno_small (orderOf u) (orderOf_pos u) (hqm1_eq ▸ hlt) hpow1
  have hcard_zp : Nat.card (Subgroup.zpowers u) = Nat.card Kˣ := by
    rw [Nat.card_zpowers, hord_u, Nat.card_eq_fintype_card]
  exact Subgroup.eq_top_of_card_eq _ hcard_zp

private lemma sp_gammaSp_norm {k : ℕ} {K : Type} [Field K]
    (B : LinearMap.BilinForm K (Fin (k + 2) → K))
    (x : Perm (Fin (k + 2) → K)) (hx : x ∈ GammaSp K (Fin (k + 2) → K) B)
    (s : Perm (Fin (k + 2) → K)) (hs : s ∈ Sp K (Fin (k + 2) → K) B) :
    x * s * x⁻¹ ∈ Sp K (Fin (k + 2) → K) B := by
  obtain ⟨L, hL, hLs⟩ := hs
  obtain ⟨σx, cx, _, hax, hsx, hbx⟩ := mem_GammaSp_iff.1 hx
  let L' : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K) :=
    { toFun := fun v => x (s (x.symm v))
      invFun := fun v => x (s.symm (x.symm v))
      left_inv := fun v => by simp
      right_inv := fun v => by simp
      map_add' := fun u w => by
        have hax_inv : x.symm (u + w) = x.symm u + x.symm w := by
          apply x.injective; rw [x.apply_symm_apply, hax, x.apply_symm_apply, x.apply_symm_apply]
        have hs_add : ∀ y z, s (y + z) = s y + s z := fun y z => by
          rw [← hLs]; exact L.map_add y z
        rw [hax_inv, hs_add, hax]
      map_smul' := fun r u => by
        have hsx_inv : x.symm (r • u) = σx.symm r • x.symm u := by
          apply x.injective
          rw [x.apply_symm_apply, hsx, RingEquiv.apply_symm_apply, x.apply_symm_apply]
        have hs_smul : ∀ (a : K) y, s (a • y) = a • s y := fun a y => by
          rw [← hLs]; exact L.map_smul a y
        rw [hsx_inv, hs_smul, hsx, RingEquiv.apply_symm_apply]; rfl }
  refine ⟨L', fun u w => ?_, rfl⟩
  change B (x (s (x.symm u))) (x (s (x.symm w))) = B u w
  have hs_isom : B (s (x.symm u)) (s (x.symm w)) = B (x.symm u) (x.symm w) := by
    rw [← hLs]; exact hL (x.symm u) (x.symm w)
  rw [hbx, hs_isom, ← hbx, x.apply_symm_apply, x.apply_symm_apply]

private lemma gammaSp_index_le {n : ℕ} [NeZero n] {k : ℕ} {K : Type} [Field K] [Fintype K]
    [DecidableEq K]
    (B : LinearMap.BilinForm K (Fin (k + 2) → K))
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (primU : Kˣ) (hprim : Subgroup.zpowers primU = ⊤) :
    ((tr κ.symm (Sp K (Fin (k + 2) → K) B)).subgroupOf
      (tr κ.symm (GammaSp K (Fin (k + 2) → K) B))).index ≤ (Fintype.card Kˣ) ^ 2 := by
  classical
  have htr_eq : ((tr κ.symm (Sp K (Fin (k + 2) → K) B)).subgroupOf
      (tr κ.symm (GammaSp K (Fin (k + 2) → K) B))).index =
      ((Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B)).index := by
    let eQ : GammaSp K (Fin (k + 2) → K) B ≃* tr κ.symm (GammaSp K (Fin (k + 2) → K) B) :=
      { toFun := fun g => ⟨(permCongrHom κ.symm) g.1, ⟨g.1, g.2, rfl⟩⟩
        invFun := fun g => ⟨(permCongrHom κ) g.1, by
          obtain ⟨h, hh, hgh⟩ := g.2
          have : (permCongrHom κ) g.1 = h := by rw [← hgh]; ext v; simp
          rwa [this]⟩
        left_inv := fun g => Subtype.ext (by ext v; simp)
        right_inv := fun g => Subtype.ext (by ext v; simp)
        map_mul' := fun g₁ g₂ => Subtype.ext (map_mul _ _ _) }
    have hmap : ((Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B)).map
        eQ.toMonoidHom =
        (tr κ.symm (Sp K (Fin (k + 2) → K) B)).subgroupOf
          (tr κ.symm (GammaSp K (Fin (k + 2) → K) B)) := by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.1, hy, rfl⟩
      · intro hx
        obtain ⟨s, hs, hsx⟩ := hx
        have heq : (permCongrHom κ) x.1 = s := by rw [← hsx]; ext v; simp
        have hinveq : (permCongrHom κ.symm) ((permCongrHom κ) x.1) = x.1 := by ext v; simp
        refine ⟨⟨(permCongrHom κ) x.1, heq ▸ Sp_le_GammaSp K B hs⟩, heq ▸ hs,
          Subtype.ext hinveq⟩
    have him := Subgroup.index_map_equiv
      ((Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B)) eQ
    rw [← him]
    exact congrArg Subgroup.index hmap.symm
  rw [htr_eq]
  let toPair : GammaSp K (Fin (k + 2) → K) B → Kˣ × Kˣ := fun g =>
    let σ := Classical.choose (mem_GammaSp_iff.1 g.2)
    let c := Classical.choose (Classical.choose_spec (mem_GammaSp_iff.1 g.2))
    let hc := (Classical.choose_spec (Classical.choose_spec (mem_GammaSp_iff.1 g.2))).1
    (Units.mk0 c hc, Units.mk0 (σ primU) (by simp))
  have hker : ∀ g₁ g₂ : GammaSp K (Fin (k + 2) → K) B, toPair g₁ = toPair g₂ →
      g₁ * g₂⁻¹ ∈ (Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B) := by
    intro g₁ g₂ hp
    dsimp only [toPair] at hp
    have h1 := Classical.choose_spec (Classical.choose_spec (mem_GammaSp_iff.1 g₁.2))
    have h2 := Classical.choose_spec (Classical.choose_spec (mem_GammaSp_iff.1 g₂.2))
    set σ₁ := Classical.choose (mem_GammaSp_iff.1 g₁.2)
    set c₁ := Classical.choose (Classical.choose_spec (mem_GammaSp_iff.1 g₁.2))
    set σ₂ := Classical.choose (mem_GammaSp_iff.1 g₂.2)
    set c₂ := Classical.choose (Classical.choose_spec (mem_GammaSp_iff.1 g₂.2))
    have hc_eq : c₁ = c₂ := congrArg (fun p : Kˣ × Kˣ => (p.1 : K)) hp
    have hσ_prim : σ₁ primU = σ₂ primU := congrArg (fun p : Kˣ × Kˣ => (p.2 : K)) hp
    have hσ_eq : σ₁ = σ₂ := by
      ext x
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · have hxu : Units.mk0 x hx0 ∈ Subgroup.zpowers primU := hprim ▸ Subgroup.mem_top _
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hxu
        have hxm : (x : K) = (primU : K) ^ m := by
          have := congrArg Units.val hm
          simpa using this.symm
        rw [hxm, map_zpow₀, map_zpow₀, hσ_prim]
    change (g₁ * g₂⁻¹ : Perm (Fin (k + 2) → K)) ∈ Sp K (Fin (k + 2) → K) B
    let L : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K) :=
      { toFun := fun v => g₁.1 (g₂.1.symm v)
        invFun := fun v => g₂.1 (g₁.1.symm v)
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        map_add' := fun u w => by
          have ha₂ : g₂.1.symm (u + w) = g₂.1.symm u + g₂.1.symm w := by
            apply g₂.1.injective
            rw [g₂.1.apply_symm_apply, h2.2.1, g₂.1.apply_symm_apply, g₂.1.apply_symm_apply]
          rw [ha₂, h1.2.1]
        map_smul' := fun r u => by
          have hs₂ : g₂.1.symm (r • u) = σ₂.symm r • g₂.1.symm u := by
            apply g₂.1.injective
            rw [g₂.1.apply_symm_apply, h2.2.2.1, RingEquiv.apply_symm_apply, g₂.1.apply_symm_apply]
          show g₁.1 (g₂.1.symm (r • u)) = r • g₁.1 (g₂.1.symm u)
          rw [hs₂, h1.2.2.1]
          change σ₁ (σ₂.symm r) • g₁.1 (g₂.1.symm u) = r • g₁.1 (g₂.1.symm u)
          rw [hσ_eq, RingEquiv.apply_symm_apply] }
    refine ⟨L, fun u w => ?_, Equiv.ext fun v => rfl⟩
    change B (g₁.1 (g₂.1.symm u)) (g₁.1 (g₂.1.symm w)) = B u w
    have hL1 := h1.2.2.2 (g₂.1.symm u) (g₂.1.symm w)
    have hL2 := h2.2.2.2 (g₂.1.symm u) (g₂.1.symm w)
    rw [g₂.1.apply_symm_apply, g₂.1.apply_symm_apply] at hL2
    rw [hL1, hL2, hc_eq]
    congr 2
  have hcard_q : Nat.card (GammaSp K (Fin (k + 2) → K) B ⧸
      (Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B)) ≤
      (Fintype.card Kˣ) ^ 2 := by
    let φ : (GammaSp K (Fin (k + 2) → K) B ⧸
        (Sp K (Fin (k + 2) → K) B).subgroupOf (GammaSp K (Fin (k + 2) → K) B)) → Kˣ × Kˣ :=
      fun q => toPair q.out
    have hinj : Function.Injective φ := by
      intro q₁ q₂ hq
      have hmem := hker q₁.out q₂.out hq
      have hinv_mem : q₁.out⁻¹ * q₂.out ∈ (Sp K (Fin (k + 2) → K) B).subgroupOf
          (GammaSp K (Fin (k + 2) → K) B) := by
        have hconj := sp_gammaSp_norm B q₁.out⁻¹.1 q₁.out⁻¹.2 (q₁.out * q₂.out⁻¹).1 hmem
        have heq_in : q₁.out⁻¹.1 * (q₁.out * q₂.out⁻¹).1 * q₁.out⁻¹.1⁻¹ = (q₂.out⁻¹ * q₁.out).1 := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
          group
        have h21 : q₂.out⁻¹ * q₁.out ∈ (Sp K (Fin (k + 2) → K) B).subgroupOf
            (GammaSp K (Fin (k + 2) → K) B) := by
          change (q₂.out⁻¹ * q₁.out).1 ∈ Sp K (Fin (k + 2) → K) B
          rw [← heq_in]; exact hconj
        have hinv := Subgroup.inv_mem _ h21
        have heq12 : (q₂.out⁻¹ * q₁.out)⁻¹ = q₁.out⁻¹ * q₂.out := by
          rw [mul_inv_rev, inv_inv]
        rwa [heq12] at hinv
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, QuotientGroup.eq]
      exact hinv_mem
    have hnc := Nat.card_le_card_of_injective φ hinj
    refine hnc.trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, sq]
  rw [Subgroup.index_eq_card]
  exact hcard_q

private lemma bg_single_zero_one {k : ℕ} {K : Type} [Field K] (g : ℕ → K) (c : K) :
    Bg (m := k + 2) g (Pi.single ⟨0, by omega⟩ 1) (Pi.single ⟨1, by omega⟩ c) = g 0 * c := by
  unfold Bg
  simp only [LinearMap.mk₂_apply]
  have hr : 0 ∈ Finset.range ((k + 2) / 2) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hr]
  have hzero : ∀ a ∈ (Finset.range ((k + 2) / 2)).erase 0,
      g a * (pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) (2 * a) *
        pe (Pi.single (⟨1, by omega⟩ : Fin (k + 2)) c) (2 * a + 1) -
        pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) (2 * a + 1) *
        pe (Pi.single (⟨1, by omega⟩ : Fin (k + 2)) c) (2 * a)) = 0 := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    have hp0 : pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) (2 * a) = 0 := by
      unfold pe
      split_ifs with hlt
      · exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _
      · rfl
    have hp1 : pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) (2 * a + 1) = 0 := by
      unfold pe
      split_ifs with hlt
      · exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) _
      · rfl
    rw [hp0, hp1]; ring
  rw [Finset.sum_eq_zero hzero, add_zero]
  have hpe00 : pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) 0 = 1 := by
    unfold pe; rw [dif_pos (by omega)]; exact Pi.single_eq_same _ _
  have hpe01 : pe (Pi.single (⟨0, by omega⟩ : Fin (k + 2)) (1 : K)) 1 = 0 := by
    unfold pe; rw [dif_pos (by omega)]; exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp)) _
  have hpe11 : pe (Pi.single (⟨1, by omega⟩ : Fin (k + 2)) c) 1 = c := by
    unfold pe; rw [dif_pos (by omega)]; exact Pi.single_eq_same _ _
  simp only [mul_zero, zero_add, hpe00, hpe01, hpe11]
  ring

private lemma famYSet_inj_on_params {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (hβ0 : σ (β 0) ≠ 0)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {c₁ c₂ c₁' c₂' : FeN Lb bs}
    (hc₁ : Bse (Lb := Lb) (bs := bs) (k := k) c₁) (hc₂ : Bse (Lb := Lb) (bs := bs) (k := k) c₂)
    (hc₁' : Bse (Lb := Lb) (bs := bs) (k := k) c₁') (hc₂' : Bse (Lb := Lb) (bs := bs) (k := k) c₂')
    (heq : (famYSet Lb bs k β βn c₁ c₂).toFinset = (famYSet Lb bs k β βn c₁' c₂').toFinset) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  let u₀ := κ.symm 0
  let u₁ := κ.symm (Pi.single ⟨0, by omega⟩ 1)
  let u₂ := κ.symm (Pi.single ⟨1, by omega⟩ (σ c₁ * (σ (β 0))⁻¹))
  let u₃ := κ.symm (Pi.single ⟨1, by omega⟩ (σ c₂ * (σ (β 0))⁻¹))
  let tup : Fin 4 → Fin n := ![u₀, u₁, u₂, u₃]
  have hsub1 : κ (tup 1) - κ (tup 0) = Pi.single ⟨0, by omega⟩ 1 := by
    simp [tup, u₀, u₁]
  have hsub2 : κ (tup 2) - κ (tup 0) = Pi.single ⟨1, by omega⟩ (σ c₁ * (σ (β 0))⁻¹) := by
    simp [tup, u₀, u₂]
  have hsub3 : κ (tup 3) - κ (tup 0) = Pi.single ⟨1, by omega⟩ (σ c₂ * (σ (β 0))⁻¹) := by
    simp [tup, u₀, u₃]
  have hmem1 : tup ∈ famYSet Lb bs k β βn c₁ c₂ := by
    rw [mem_famYSet_iff D hβ hβn hneg κ hκ hc₁ hc₂]
    rw [hsub1, hsub2, hsub3, bg_single_zero_one, bg_single_zero_one]
    exact ⟨by field_simp [hβ0], by field_simp [hβ0]⟩
  have hmem2 : tup ∈ famYSet Lb bs k β βn c₁' c₂' := by
    rw [← List.mem_toFinset, ← heq, List.mem_toFinset]; exact hmem1
  rw [mem_famYSet_iff D hβ hβn hneg κ hκ hc₁' hc₂', hsub1, hsub2, hsub3,
    bg_single_zero_one, bg_single_zero_one] at hmem2
  have hc1_eq : σ c₁ = σ c₁' := by
    have h1 := hmem2.1
    rw [mul_left_comm, mul_inv_cancel₀ hβ0, mul_one] at h1
    exact h1
  have hc2_eq : σ c₂ = σ c₂' := by
    have h2 := hmem2.2
    rw [mul_left_comm, mul_inv_cancel₀ hβ0, mul_one] at h2
    exact h2
  exact ⟨D.inj _ _ hc₁ hc₁' hc1_eq, D.inj _ _ hc₂ hc₂' hc2_eq⟩

private lemma famYSet_gammaSp_map {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x))
    {π : Perm (Fin n)} (hπ : π ∈ tr κ.symm (AGammaSp K (Bg (m := k + 2) (fun a => σ (β a)))))
    {c₁ c₂ : FeN Lb bs} (hc₁ : Bse (Lb := Lb) (bs := bs) (k := k) c₁) (hσ₁ : σ c₁ ≠ 0)
    (hc₂ : Bse (Lb := Lb) (bs := bs) (k := k) c₂) (hσ₂ : σ c₂ ≠ 0) :
    ∃ σg : K ≃+* K, ∃ μ : K, μ ≠ 0 ∧
      ∃ c₁' c₂' : FeN Lb bs, Bse (Lb := Lb) (bs := bs) (k := k) c₁' ∧ σ c₁' = μ * σg (σ c₁) ∧
        Bse (Lb := Lb) (bs := bs) (k := k) c₂' ∧ σ c₂' = μ * σg (σ c₂) ∧
        c₁' ∈ famYNz Lb bs k ∧ c₂' ∈ famYNz Lb bs k ∧
        (∀ u : Fin 4 → Fin n,
          u ∈ famYSet Lb bs k β βn c₁ c₂ ↔
            (fun j => π (u j)) ∈ famYSet Lb bs k β βn c₁' c₂') := by
  obtain ⟨π_aff, hπ_aff, hπ_eq⟩ := hπ
  obtain ⟨h, hh, b, haff⟩ := hπ_aff
  obtain ⟨σg, μ, hμ, hadd, -, hbg⟩ := mem_GammaSp_iff.1 hh
  obtain ⟨c₁', hc₁'B, hc₁'σ⟩ := D.surj (μ * σg (σ c₁))
  obtain ⟨c₂', hc₂'B, hc₂'σ⟩ := D.surj (μ * σg (σ c₂))
  have hc₁'ne : σ c₁' ≠ 0 := by rw [hc₁'σ]; exact mul_ne_zero hμ (by simpa using hσ₁)
  have hc₂'ne : σ c₂' ≠ 0 := by rw [hc₂'σ]; exact mul_ne_zero hμ (by simpa using hσ₂)
  refine ⟨σg, μ, hμ, c₁', c₂', hc₁'B, hc₁'σ, hc₂'B, hc₂'σ,
    (famYNz_mem_iff D c₁').2 ⟨hc₁'B, hc₁'ne⟩,
    (famYNz_mem_iff D c₂').2 ⟨hc₂'B, hc₂'ne⟩, fun u => ?_⟩
  have hκπ : ∀ x : Fin n, κ (π x) = h (κ x) + b := fun x => by
    have : π x = κ.symm (π_aff (κ x)) := by
      rw [← hπ_eq]; rfl
    rw [this, κ.apply_symm_apply, haff]
  have hsub : ∀ i j : Fin 4, κ (π (u i)) - κ (π (u j)) = h (κ (u i) - κ (u j)) := fun i j => by
    rw [hκπ, hκπ]
    have hadd_sub : h (κ (u i)) - h (κ (u j)) = h (κ (u i) - κ (u j)) := by
      have := hadd (κ (u i) - κ (u j)) (κ (u j))
      rw [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [add_sub_add_right_eq_sub, hadd_sub]
  rw [mem_famYSet_iff D hβ hβn hneg κ hκ hc₁ hc₂,
    mem_famYSet_iff D hβ hβn hneg κ hκ hc₁'B hc₂'B]
  rw [hsub 1 0, hsub 2 0, hsub 3 0, hbg, hbg, hc₁'σ, hc₂'σ]
  constructor
  · rintro ⟨e₁, e₂⟩
    exact ⟨by rw [e₁], by rw [e₂]⟩
  · rintro ⟨e₁, e₂⟩
    exact ⟨σg.injective (mul_left_cancel₀ hμ e₁), σg.injective (mul_left_cancel₀ hμ e₂)⟩

private lemma genGroup_sympL {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (hSp : SymplecticTransvectionsGenerate)
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (hβ0 : ∀ a, a < (k + 2) / 2 → σ (β a) ≠ 0)
    (hm : (k + 2) % 2 = 0)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x)) :
    genGroup (Geometry.sympL Lb bs (k := k) β βn) =
      tr κ.symm (Sp K (Fin (k + 2) → K) (Bg (m := k + 2) (fun a => σ (β a)))) := by
  set B := Bg (m := k + 2) (gS (k := k) σ β) with hB
  have hBg_eq : B = Bg (m := k + 2) (fun a => σ (β a)) := Bg_gS (k := k) σ β
  have hBa : B.IsAlt := Bg_isAlt _
  have hBn : B.Nondegenerate := Bg_nondegenerate _ hm fun a _ => gS_ne hβ0 a
  have hSpEq := hSp K (k + 2) B hBa hBn
  have hset : {g | g ∈ Geometry.sympL Lb bs (k := k) β βn} = (permCongrHom κ.symm).toMonoidHom ''
      {g : Perm (Fin (k + 2) → K) | ∃ (v : Fin (k + 2) → K) (c : K),
        ∀ x, g x = x + (c * B v x) • v} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_image]
    constructor
    · intro hg
      obtain ⟨y, c, hc, rfl⟩ := mem_sympL.1 hg
      have hcB := (mem_baseList _ _).1 hc
      refine ⟨sympPerm B hBa (κ y) (σ c), ⟨κ y, σ c, fun x => rfl⟩, ?_⟩
      rw [permA_symp D hβ hβn hneg hβ0 hm hκ y hcB]
      rfl
    · rintro ⟨g₀, ⟨v, c, hv⟩, rfl⟩
      obtain ⟨y, rfl⟩ := κ.surjective v
      obtain ⟨c₀, hc₀B, rfl⟩ := D.surj c
      refine mem_sympL.2 ⟨y, c₀, (mem_baseList _ _).2 hc₀B, ?_⟩
      have hg₀ : g₀ = sympPerm B hBa (κ y) (σ c₀) := Equiv.ext fun x => hv x
      rw [hg₀, permA_symp D hβ hβn hneg hβ0 hm hκ y hc₀B]
      rfl
  unfold genGroup
  rw [hset, ← MonoidHom.map_closure, ← hSpEq, hBg_eq]
  rfl

private lemma genGroup_a0GensY {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Fintype K] {σ : FeN Lb bs → K}
    {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (hSp : SymplecticTransvectionsGenerate)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (hβ0 : ∀ a, a < (k + 2) / 2 → σ (β a) ≠ 0)
    (hm : (k + 2) % 2 = 0)
    (κ : Fin n ≃ (Fin (k + 2) → K))
    (hκ : ∀ x, κ x = sva σ (acoord (k := k) Lb bs x)) :
    genGroup (Geometry.sympL Lb bs (k := k) β βn ++ Geometry.dgBL Lb bs (k := k) ++
        Geometry.frobYL Lb bs (k := k) β) =
      tr κ.symm (GammaSp K (Fin (k + 2) → K) (Bg (m := k + 2) (fun a => σ (β a)))) := by
  set B := Bg (m := k + 2) (gS (k := k) σ β) with hB
  have hBg_eq : B = Bg (m := k + 2) (fun a => σ (β a)) := Bg_gS (k := k) σ β
  have hBa : B.IsAlt := Bg_isAlt _
  have hg0 := gS_ne (k := k) hβ0
  have hBn : B.Nondegenerate := Bg_nondegenerate _ hm fun a _ => hg0 a
  have hset : {g | g ∈ Geometry.sympL Lb bs (k := k) β βn ++ Geometry.dgBL Lb bs (k := k) ++
        Geometry.frobYL Lb bs (k := k) β} =
      (permCongrHom κ.symm).toMonoidHom '' (gammaSpSet (m := k + 2) p (gS (k := k) σ β) hg0) := by
    ext g
    simp only [List.mem_append, Set.mem_setOf_eq, Set.mem_image]
    constructor
    · rintro ((hg | hg) | hg)
      · obtain ⟨y, c, hc, rfl⟩ := mem_sympL.1 hg
        have hcB := (mem_baseList _ _).1 hc
        refine ⟨sympPerm B hBa (κ y) (σ c), Or.inl (Or.inl ⟨κ y, σ c, fun x => rfl⟩), ?_⟩
        rw [permA_symp D hβ hβn hneg hβ0 hm hκ y hcB]; rfl
      · obtain ⟨c, hc, hc0, rfl⟩ := mem_dgBL.1 hg
        have hcB := (mem_baseList _ _).1 hc
        have hσ0 : σ c ≠ 0 := fun h => hc0 (D.inj _ _ hcB D.zeroB (h.trans D.zero.symm))
        refine ⟨dgPermS (fun _ => σ c) (fun _ => hσ0), Or.inl (Or.inr ⟨σ c, hσ0, rfl⟩), ?_⟩
        rw [permA_dgB D hβ hβn hneg hβ0 hm hκ hcB hσ0]; rfl
      · simp only [frobYL, List.mem_singleton] at hg
        subst hg
        refine ⟨frobPerm (m := k + 2) p (gS (k := k) σ β) hg0, Or.inr rfl, ?_⟩
        rw [permA_frobY D hβ hβn hneg hβ0 hm hκ p]; rfl
    · rintro ⟨g₀, ((⟨v, c, hv⟩ | ⟨c, hc0, rfl⟩) | rfl), rfl⟩
      · obtain ⟨y, rfl⟩ := κ.surjective v
        obtain ⟨c₀, hc₀B, rfl⟩ := D.surj c
        refine Or.inl (Or.inl (mem_sympL.2 ⟨y, c₀, (mem_baseList _ _).2 hc₀B, ?_⟩))
        have hg₀ : g₀ = sympPerm B hBa (κ y) (σ c₀) := Equiv.ext fun x => hv x
        rw [hg₀, permA_symp D hβ hβn hneg hβ0 hm hκ y hc₀B]; rfl
      · obtain ⟨c₀, hc₀B, rfl⟩ := D.surj c
        have hc0' : c₀ ≠ zP Lb bs (k := k) := fun h => hc0 (by rw [h, σ_zP D])
        refine Or.inl (Or.inr (mem_dgBL.2 ⟨c₀, (mem_baseList _ _).2 hc₀B, hc0', ?_⟩))
        rw [permA_dgB D hβ hβn hneg hβ0 hm hκ hc₀B hc0]; rfl
      · refine Or.inr ?_
        simp only [frobYL, List.mem_singleton]
        exact (permA_frobY D hβ hβn hneg hβ0 hm hκ p).symm
  unfold genGroup
  rw [hset, ← MonoidHom.map_closure, ← GammaSp_eq_closure p hSp (gS (k := k) σ β) hg0 hBn]
  unfold tr
  rw [← hB, hBg_eq]

private lemma Sp_smul {k : ℕ} {K : Type} [Field K]
    (B : LinearMap.BilinForm K (Fin (k + 2) → K)) {c : K} (hc : c ≠ 0) :
    Sp K (Fin (k + 2) → K) (c • B) = Sp K (Fin (k + 2) → K) B := by
  ext g
  simp only [Sp, Subgroup.mem_map, isometries, Subgroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L, fun x y => ?_, rfl⟩
    have := hL x y
    simp only [LinearMap.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hc this
  · rintro ⟨L, hL, rfl⟩
    refine ⟨L, fun x y => ?_, rfl⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, hL x y]

private lemma GammaSp_smul {k : ℕ} {K : Type} [Field K]
    (B : LinearMap.BilinForm K (Fin (k + 2) → K)) {c : K} (hc : c ≠ 0) :
    GammaSp K (Fin (k + 2) → K) (c • B) = GammaSp K (Fin (k + 2) → K) B := by
  ext g
  simp only [mem_GammaSp_iff]
  constructor
  · rintro ⟨σg, μ, hμ, ha, hs, hb⟩
    refine ⟨σg, c⁻¹ * μ * σg c, mul_ne_zero (mul_ne_zero (inv_ne_zero hc) hμ) (by simpa using hc),
      ha, hs, fun x y => ?_⟩
    have := hb x y
    simp only [LinearMap.smul_apply, smul_eq_mul] at this
    have : B (g x) (g y) = c⁻¹ * (μ * σg (c * B x y)) := by
      field_simp [hc] at this ⊢; linear_combination this
    rw [this, map_mul]; ring
  · rintro ⟨σg, μ, hμ, ha, hs, hb⟩
    refine ⟨σg, c * μ * (σg c)⁻¹,
      mul_ne_zero (mul_ne_zero hc hμ) (inv_ne_zero (by simpa using hc)), ha, hs, fun x y => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, hb x y, map_mul]
    have hσc : σg c ≠ 0 := by simpa using hc
    field_simp [hσc]

theorem famYSepP_spec {O : GOracle} (hO : Level0Spec O)
    (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hpos : 0 < f.natDegree)
    {out3 : List (List (Finset (Fin f.natDegree)))}
    (hout3 : (Core.setOrbP f a 3).run O = out3)
    (p e m : ℕ) [Fact p.Prime] (he : 1 ≤ e) (hm : 4 ≤ m)
    (hK : 3 ≤ Nat.card (GaloisField p e))
    (B : LinearMap.BilinForm (GaloisField p e) (Fin m → GaloisField p e))
    (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin f.natDegree ≃ (Fin m → GaloisField p e))
    (hS : ASp (GaloisField p e) B ≤ tr ι (GalLab f ℓ))
    (hA : tr ι (GalLab f ℓ) ≤ AGammaSp (GaloisField p e) B) :
    ∃ gens, (famYSepP f a out3).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  classical
  have : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
  have : Fintype (GaloisField p e) := Fintype.ofFinite _
  let n := f.natDegree
  have hout : OrbitOK (GalLab f ℓ) out3 := by
    have h := setOrb_spec hO hg 3
    dsimp only at h
    rw [hout3] at h
    exact ⟨h.1, h.2.2⟩
  have hk_eq : Geometry.affK out3 = m - 2 := by
    have hcard := card_fin_arrow (GaloisField p e) m ι
    have hq2 : 2 ≤ Nat.card (GaloisField p e) := by omega
    have hn2 : 2 ≤ f.natDegree := by
      have hm1 : 1 ≤ m := by omega
      have hpow : Nat.card (GaloisField p e) ^ 1 ≤ Nat.card (GaloisField p e) ^ m :=
        Nat.pow_le_pow_right (by omega) hm1
      rw [pow_one] at hpow
      rw [hcard]; exact hq2.trans hpow
    have hA' : tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin m → GaloisField p e) :=
      hA.trans (affineImage_mono (fun _ hg => GammaSp_add _ B hg)
        (fun _ hg => GammaL_add _ _ hg) (GammaSp_le_GammaL B))
    have hι : IsLineIso (LR (lineB out3)) (AffOnLine (K := GaloisField p e)) ι := by
      rw [LR_lineB hout]
      exact isLineIso_aff ι fun x y z hxy hxz hyz =>
        cstar_iff_Y hSp hm hBa hBn ι hS hA hxy hxz hyz
    have h01 : (⟨0, by omega⟩ : Fin f.natDegree) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hline : Nat.card {c : Fin m → GaloisField p e //
        AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} =
        Nat.card (GaloisField p e) := card_affLine (ι.injective.ne h01)
    have hls : Geometry.lineSizeB out3 = Nat.card (GaloisField p e) := by
      rw [Geometry.lineSizeB_eq hn2 ι hι, hline]
    unfold Geometry.affK
    rw [hls, hcard, Nat.log_pow (by omega)]
  set k := Geometry.affK out3
  have hm_eq : m = k + 2 := by dsimp only [k]; omega
  subst hm_eq
  clear hk_eq
  have hk2 : 2 ≤ k := by omega
  have heven : (k + 2) % 2 = 0 := by
    have := even_finrank hBa hBn
    rwa [Module.finrank_fin_fun] at this
  have h3 : ∃ μ : GaloisField p e, μ ≠ 0 ∧ μ ≠ 1 := exists_three_of_card hK
  have hfound : ∃ T₀, Geometry.foundT out3 k (Geometry.dflt : Fin n) = some T₀ := by
    obtain ⟨T₁, hT₁, _, hi1, hck1⟩ := compY_complete hSp hout hk2 h3 hBa hBn ι hS hA
      (Geometry.dflt : Fin n)
    have hpass : Geometry.passY out3 k (Geometry.dflt : Fin n) T₁ = true := by
      unfold Geometry.passY; simp [hi1, hck1]
    unfold Geometry.foundT
    rcases hf : (out3.filterMap List.head?).find? (Geometry.passY out3 k (Geometry.dflt : Fin n)) with _ | T₀
    · exfalso
      have := List.find?_eq_none.1 hf T₁ hT₁
      simp [hpass] at this
    · exact ⟨T₀, rfl⟩
  obtain ⟨T₀, hT₀⟩ := hfound
  have hmemT : T₀ ∈ out3.filterMap List.head? := by
    unfold Geometry.foundT at hT₀; exact List.mem_of_find?_eq_some hT₀
  have hp0 : Geometry.passY out3 k (Geometry.dflt : Fin n) T₀ = true := by
    unfold Geometry.foundT at hT₀; exact List.find?_some hT₀
  unfold Geometry.passY at hp0
  rw [Bool.and_eq_true] at hp0
  obtain ⟨hind, hchk⟩ := hp0
  set Lb := Geometry.lineB out3
  set bs := Geometry.sseq (Geometry.zrB out3 T₀ (Geometry.dflt : Fin n)) (Geometry.dflt : Fin n)
  set β := Geometry.gramB Lb bs (k := k) out3 T₀
  set βn := Geometry.gramN Lb bs (k := k) out3 T₀
  have hι : IsLineIso (LR Lb) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have hw := seq_aff_indep Lb h3 hι bs ((indepB_iff _ _ _).1 hind) (k + 2) le_rfl
  obtain ⟨P⟩ := exists_coordPack Lb bs h3 hι hw
  obtain ⟨-, hnz, hzr⟩ := checkG_unpack hchk
  have hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a) := gramB_base0 P.D out3 T₀
  have hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a) := gramN_base0 P.D out3 T₀
  have hneg : ∀ a, a < (k + 2) / 2 → P.σ (βn a) = - P.σ (β a) := fun a _ => gramN_neg P.D out3 T₀ a
  have hβ0 : ∀ a, a < (k + 2) / 2 → P.σ (β a) ≠ 0 := fun a ha h0 =>
    hnz a ha (P.D.inj _ _ (hβ a) (zP_base P.D) (by rw [h0, σ_zP P.D]))
  have hκ : ∀ x, kvE P x = sva P.σ (acoord (k := k) Lb bs x) := fun x => rfl
  -- Form Bg (fun a => P.σ (β a)) = c • Btr P B with c ≠ 0
  set B_coord := Bg (m := k + 2) (fun a => P.σ (β a))
  have hB_eq : B_coord = Bg (m := k + 2) (gS (k := k) P.σ β) := (Bg_gS (k := k) P.σ β).symm
  have hc_ex : ∃ c : GaloisField p e, c ≠ 0 ∧ B_coord = c • Btr P B := by
    -- Reuse the form-proportionality fact from `compY_sound`
    have hB'a : B_coord.IsAlt := Bg_isAlt _
    have hg0 := gS_ne (k := k) hβ0
    have hB'n : B_coord.Nondegenerate := by
      rw [hB_eq]; exact Bg_nondegenerate _ heven fun a _ => hg0 a
    have hB''a : (Btr P B).IsAlt := Btr_isAlt P hBa
    have hB''n : (Btr P B).Nondegenerate := Btr_nondegenerate P hBn
    have hA' : tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e) :=
      hA.trans (affineImage_mono (fun _ hg => GammaSp_add _ B hg)
        (fun _ hg => GammaL_add _ _ hg) (GammaSp_le_GammaL B))
    have hz_iff : ∀ x y, zrB out3 T₀ (affO bs) x y = true ↔ B_coord (kv P x) (kv P y) = 0 := by
      intro x y; rw [hzr x y]
      have hbf := σ_bformC' P.D hβ hβn hneg (fun j => acoord_base P x j) (fun j => acoord_base P y j)
      constructor
      · intro h; have := hbf.2; rw [h, σ_zP P.D] at this; exact this.symm
      · intro h; exact P.D.inj _ _ hbf.1 (zP_base P.D) (by rw [hbf.2, σ_zP P.D]; exact h)
    have hinv : ∀ h ∈ Sp (GaloisField p e) (Fin (k + 2) → GaloisField p e) (Btr P B), ∀ u w,
        B_coord u w = 0 → B_coord (h u) (h w) = 0 := by
      intro h hh u w huw
      have hhA : h ∈ ASp (GaloisField p e) (Btr P B) := mem_affineImage_of_mem _ _ hh
      obtain ⟨g, hgG, hgh⟩ := exists_of_mem_tr (ASp_le_trY P B hS hhA)
      have h0 : h 0 = 0 := GammaL_map_zero _ _ (GLV_le_GammaL _ _ (Sp_le_GLV _ _ _ hh))
      have ho : kvE P (affO bs) = 0 := by
        rw [kvE_apply, kv_eq]; simp only [sub_self, map_zero]; funext j; simp [vmap]
      have hgo : g (affO bs) = affO bs := by
        apply (kvE P).injective; rw [← hgh, ho, h0]
      obtain ⟨x, rfl⟩ := (kvE P).surjective u
      obtain ⟨y, rfl⟩ := (kvE P).surjective w
      have hxy := zrB_inv hout (heads_card hout hmemT) ι hι hA' hgG (affO bs) x y ((hz_iff x y).2 huw)
      rw [hgo] at hxy; rw [hgh x, hgh y]; exact (hz_iff _ _).1 hxy
    exact prop_of_inv hSp hB'a hB'n hB''a hB''n hinv
  obtain ⟨c_sc, hc_sc0, hc_scB⟩ := hc_ex
  -- `affO bs = dflt` since `bs 0 = sseq ... 0 = dflt`
  have haffO_eq : affO bs = (Geometry.dflt : Fin n) := rfl
  have hkv_dflt : kvE P (Geometry.dflt : Fin n) = 0 := by
    rw [← haffO_eq, kvE_apply, kv_eq]; simp only [sub_self, map_zero]; funext j; simp [vmap]
  -- Subgroups S, A, S₀, A₀
  set sGens := Geometry.gensSY Lb bs (k := k) β βn
  set aGens := Geometry.gensAY Lb bs (k := k) β βn
  set s0Gens := Geometry.sympL Lb bs (k := k) β βn
  set a0Gens := s0Gens ++ Geometry.dgBL Lb bs (k := k) ++ Geometry.frobYL Lb bs (k := k) β
  set S := tr (kvE P).symm (ASp (GaloisField p e) B_coord)
  set A := tr (kvE P).symm (AGammaSp (GaloisField p e) B_coord)
  set S₀ := tr (kvE P).symm (Sp (GaloisField p e) (Fin (k + 2) → GaloisField p e) B_coord)
  set A₀ := tr (kvE P).symm (GammaSp (GaloisField p e) (Fin (k + 2) → GaloisField p e) B_coord)
  have hsGens : genGroup sGens = S := by
    have h1 := genGroup_gensSY P.D hβ hβn hneg hβ0 heven hκ hSG
    rw [← hB_eq] at h1; exact h1
  have haGens : genGroup aGens = A := by
    have h1 := genGroup_gensAY P.D hβ hβn hneg hβ0 heven hκ hSG p
    rw [← hB_eq] at h1; exact h1
  have hs0Gens : genGroup s0Gens = S₀ := genGroup_sympL hSG P.D hβ hβn hneg hβ0 heven (kvE P) hκ
  have ha0Gens : genGroup a0Gens = A₀ := genGroup_a0GensY hSG p P.D hβ hβn hneg hβ0 heven (kvE P) hκ
  have hS_eq : S = tr ι.symm (ASp (GaloisField p e) B) := by
    rw [show S = tr (kvE P).symm (ASp _ (c_sc • Btr P B)) from by rw [← hc_scB],
      ASp_smul _ hc_sc0, trY_ASp P B]
  have hA_eq : A = tr ι.symm (AGammaSp (GaloisField p e) B) := by
    rw [show A = tr (kvE P).symm (AGammaSp _ (c_sc • Btr P B)) from by rw [← hc_scB],
      AGammaSp_smul _ hc_sc0, trY_AGammaSp P B]
  have hSG' : S ≤ GalLab f ℓ := by
    rw [hS_eq, tr_le_iff, Equiv.symm_symm]; exact hS
  have hGA' : GalLab f ℓ ≤ A := by
    rw [hA_eq, le_tr_iff, Equiv.symm_symm]; exact hA
  have hS_trans : ∀ i : Fin n, ∃ s ∈ S, s ⟨0, hpos⟩ = i := fun i => by
    let b : Fin (k + 2) → GaloisField p e := kvE P i - kvE P ⟨0, hpos⟩
    have htr : Equiv.addRight b ∈ ASp (GaloisField p e) B_coord :=
      ⟨1, (Sp _ _ _).one_mem, b, fun x => by simp [add_comm]⟩
    refine ⟨(permCongrHom (kvE P).symm) (Equiv.addRight b), ⟨Equiv.addRight b, htr, rfl⟩, ?_⟩
    change (kvE P).symm (kvE P ⟨0, hpos⟩ + (kvE P i - kvE P ⟨0, hpos⟩)) = i
    rw [add_sub_cancel, (kvE P).symm_apply_apply]
  have hS0_le : S₀ ≤ S := by
    rintro g ⟨h, hh, rfl⟩
    exact ⟨h, mem_affineImage_of_mem _ _ hh, rfl⟩
  have hA0_le : A₀ ≤ A := by
    rintro g ⟨h, hh, rfl⟩
    exact ⟨h, mem_affineImage_of_mem _ _ hh, rfl⟩
  have hA0_stab : ∀ g ∈ A₀, g ⟨0, hpos⟩ = ⟨0, hpos⟩ := fun g hg => by
    obtain ⟨h, hh, rfl⟩ := hg
    have h0 : h 0 = 0 := GammaL_map_zero _ _ (GammaSp_le_GammaL B_coord hh)
    change (kvE P).symm (h (kvE P ⟨0, hpos⟩)) = ⟨0, hpos⟩
    have hd0 : (⟨0, hpos⟩ : Fin n) = Geometry.dflt := rfl
    rw [hd0, hkv_dflt, h0, ← hkv_dflt, (kvE P).symm_apply_apply]
  have hS0_stab : ∀ s ∈ S₀, s ⟨0, hpos⟩ = ⟨0, hpos⟩ := fun s hs => by
    obtain ⟨h, hh, rfl⟩ := hs
    exact hA0_stab _ ⟨h, Sp_le_GammaSp (GaloisField p e) B_coord hh, rfl⟩
  have hA0_mem : ∀ g ∈ A, g ⟨0, hpos⟩ = ⟨0, hpos⟩ → g ∈ A₀ := fun g hg hfix => by
    obtain ⟨π, ⟨h, hh, b, haff⟩, hg_eq⟩ := hg
    have h0 : h 0 = 0 := GammaL_map_zero _ _ (GammaSp_le_GammaL B_coord hh)
    have hb0 : b = 0 := by
      have hfix' : kvE P (g ⟨0, hpos⟩) = kvE P ⟨0, hpos⟩ := congrArg (kvE P) hfix
      have hgp : kvE P (g ⟨0, hpos⟩) = π (kvE P ⟨0, hpos⟩) := by rw [← hg_eq]; simp
      have hd0 : (⟨0, hpos⟩ : Fin n) = Geometry.dflt := rfl
      rw [hgp, hd0, hkv_dflt, haff 0, h0, zero_add] at hfix'
      exact hfix'
    refine ⟨h, hh, ?_⟩
    rw [← hg_eq]; congr 1; ext v; rw [haff v, hb0, add_zero]
  have hS0Norm : ∀ x ∈ A₀, ∀ s ∈ S₀, x * s * x⁻¹ ∈ S₀ := fun x hx s hs => by
    obtain ⟨hx0, hhx, rfl⟩ := hx
    obtain ⟨hs0, hhs, rfl⟩ := hs
    refine ⟨hx0 * hs0 * hx0⁻¹, sp_gammaSp_norm B_coord hx0 hhx hs0 hhs, ?_⟩
    simp [map_mul, map_inv]
  -- Primitive element spec and cosetsP completeness
  obtain ⟨hprim_ne, hprimB, hprim_gen⟩ := primFeN_spec P.D
  set prim := primFeN Lb bs k
  set primU := Units.mk0 (P.σ prim) hprim_ne
  have hidx_le : (S₀.subgroupOf A₀).index ≤ (Fintype.card (GaloisField p e)ˣ) ^ 2 :=
    gammaSp_index_le B_coord (kvE P) primU hprim_gen
  have hcard_u : Fintype.card (GaloisField p e)ˣ = Nat.card (GaloisField p e) - 1 := by
    rw [Fintype.card_units, Nat.card_eq_fintype_card]
  have hq_pos : 3 ≤ Fintype.card (GaloisField p e) := by rwa [← Nat.card_eq_fintype_card]
  have hn_eq : n = (Fintype.card (GaloisField p e)) ^ (k + 2) := by
    have := card_fin_arrow (GaloisField p e) (k + 2) ι
    rwa [Nat.card_eq_fintype_card] at this
  have hidx_n : (S₀.subgroupOf A₀).index ≤ n := by
    refine hidx_le.trans ?_
    rw [Fintype.card_units, hn_eq]
    have hq1 : Fintype.card (GaloisField p e) - 1 ≤ Fintype.card (GaloisField p e) := Nat.sub_le _ _
    have hpow2 : (Fintype.card (GaloisField p e) - 1) ^ 2 ≤ (Fintype.card (GaloisField p e)) ^ 2 :=
      Nat.pow_le_pow_left hq1 2
    have hpowk : (Fintype.card (GaloisField p e)) ^ 2 ≤ (Fintype.card (GaloisField p e)) ^ (k + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact hpow2.trans hpowk
  obtain ⟨cosets, hcos_run⟩ := cosetsP_complete O (sGens := s0Gens) (aGens := a0Gens) hpos
    (by rw [hs0Gens, ha0Gens]; exact hidx_n)
  obtain ⟨hlen_cos, hc1, hcosA0', hcos', hcos_uniq'⟩ := cosetsP_sound O hcos_run
  rw [ha0Gens] at hcosA0'
  rw [hs0Gens, ha0Gens] at hcos'
  rw [hs0Gens] at hcos_uniq'
  -- Set family properties
  set fam := famYFam Lb bs k β βn
  set pairs := allDistinctPairs fam
  set T₁ := famYSet Lb bs k β βn (Geometry.oP Lb bs (k := k)) prim
  have hT₁_mem : T₁ ∈ fam := by
    unfold fam famYFam
    exact List.mem_flatMap.2 ⟨oP Lb bs (k := k), (famYNz_mem_iff P.D _).2 ⟨oP_base P.D, by
      rw [σ_oP P.D]; exact one_ne_zero⟩, List.mem_map.2 ⟨prim, (famYNz_mem_iff P.D prim).2 ⟨hprimB, hprim_ne⟩, rfl⟩⟩
  have hfam_len : fam.length ≤ n := by
    change (famYFam Lb bs k β βn).length ≤ n
    have hlen_map : ∀ c₁, ((famYNz Lb bs k).map fun c₂ => famYSet Lb bs k β βn c₁ c₂).length =
        (famYNz Lb bs k).length := fun _ => List.length_map _
    have hlen_nz : (famYNz Lb bs k).length = Fintype.card (GaloisField p e)ˣ := famYNz_length_eq P.D
    have hlen_fam : (famYFam Lb bs k β βn).length = (famYNz Lb bs k).length * (famYNz Lb bs k).length := by
      unfold famYFam; rw [List.length_flatMap]; simp [hlen_map]
    rw [hlen_fam, hlen_nz, ← sq]
    rw [Fintype.card_units, hn_eq]
    exact (Nat.pow_le_pow_left (Nat.sub_le _ _) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hfam_nd : ∀ S ∈ fam, S.Nodup := fun S hS => by
    unfold fam famYFam at hS
    obtain ⟨c₁, _, c₂, _, rfl⟩ := by simpa [List.mem_flatMap, List.mem_map] using hS
    exact famYSet_nodup Lb bs k β βn c₁ c₂
  have hfam_le : ∀ S ∈ fam, S.length ≤ maxPairLen pairs := fun S hS => by
    have hlen_nz : 2 ≤ (famYNz Lb bs k).length := by
      rw [famYNz_length_eq P.D, Fintype.card_units]; omega
    have hex_other : ∃ S' ∈ fam, S' ≠ S := by
      rcases hnz_l : famYNz Lb bs k with _ | ⟨x, _ | ⟨y, _⟩⟩
      · rw [hnz_l, List.length_nil] at hlen_nz; omega
      · rw [hnz_l, List.length_singleton] at hlen_nz; omega
      · have hx_mem : x ∈ famYNz Lb bs k := by rw [hnz_l]; exact List.mem_cons_self
        have hy_mem : y ∈ famYNz Lb bs k := by rw [hnz_l]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hnd_nz : (famYNz Lb bs k).Nodup := famYNz_nodup Lb bs k
        rw [hnz_l, List.nodup_cons] at hnd_nz
        have hxy : x ≠ y := fun h => by subst h; exact hnd_nz.1 List.mem_cons_self
        have hxS : famYSet Lb bs k β βn x x ∈ fam := by
          unfold fam famYFam; exact List.mem_flatMap.2 ⟨x, hx_mem, List.mem_map.2 ⟨x, hx_mem, rfl⟩⟩
        have hyS : famYSet Lb bs k β βn x y ∈ fam := by
          unfold fam famYFam; exact List.mem_flatMap.2 ⟨x, hx_mem, List.mem_map.2 ⟨y, hy_mem, rfl⟩⟩
        have hdisj : famYSet Lb bs k β βn x x ≠ famYSet Lb bs k β βn x y := fun h => by
          have hxB := ((famYNz_mem_iff P.D x).1 hx_mem).1
          have hyB := ((famYNz_mem_iff P.D y).1 hy_mem).1
          have := (famYSet_inj_on_params P.D hβ hβn hneg (hβ0 0 (by omega)) (kvE P) hκ
            hxB hxB hxB hyB (congrArg List.toFinset h)).2
          exact hxy this
        by_cases h1 : famYSet Lb bs k β βn x x = S
        · exact ⟨famYSet Lb bs k β βn x y, hyS, by rw [← h1]; exact hdisj.symm⟩
        · exact ⟨famYSet Lb bs k β βn x x, hxS, h1⟩
    obtain ⟨S', hS', hne⟩ := hex_other
    rcases allDistinctPairs_complete hS hS' hne.symm with hp | hp
    · exact (maxPairLen_spec pairs _ hp).1
    · exact (maxPairLen_spec pairs _ hp).2
  have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ fam ∧ p.2 ∈ fam := fun p hp => mem_allDistinctPairs_mem hp
  have hpairs_ne : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset := by
    intro p hp heq
    obtain ⟨c₁, hc₁m, c₂, hc₂m, hc12⟩ : ∃ c₁ ∈ famYNz Lb bs k, ∃ c₂ ∈ famYNz Lb bs k,
        p.1 = famYSet Lb bs k β βn c₁ c₂ := by
      have h := (mem_allDistinctPairs_mem hp).1
      unfold fam famYFam at h
      rw [List.mem_flatMap] at h
      obtain ⟨c₁, hc₁m, hc₂⟩ := h
      rw [List.mem_map] at hc₂
      obtain ⟨c₂, hc₂m, hc12⟩ := hc₂
      exact ⟨c₁, hc₁m, c₂, hc₂m, hc12.symm⟩
    obtain ⟨c₁', hc₁'m, c₂', hc₂'m, hc12'⟩ : ∃ c₁' ∈ famYNz Lb bs k, ∃ c₂' ∈ famYNz Lb bs k,
        p.2 = famYSet Lb bs k β βn c₁' c₂' := by
      have h := (mem_allDistinctPairs_mem hp).2
      unfold fam famYFam at h
      rw [List.mem_flatMap] at h
      obtain ⟨c₁', hc₁'m, hc₂'⟩ := h
      rw [List.mem_map] at hc₂'
      obtain ⟨c₂', hc₂'m, hc12'⟩ := hc₂'
      exact ⟨c₁', hc₁'m, c₂', hc₂'m, hc12'.symm⟩
    rw [hc12, hc12'] at heq
    have hc_eq := famYSet_inj_on_params P.D hβ hβn hneg (hβ0 0 (by omega)) (kvE P) hκ
      ((famYNz_mem_iff P.D c₁).1 hc₁m).1 ((famYNz_mem_iff P.D c₂).1 hc₂m).1
      ((famYNz_mem_iff P.D c₁').1 hc₁'m).1 ((famYNz_mem_iff P.D c₂').1 hc₂'m).1 heq
    have hp_eq : p.1 = p.2 := by rw [hc12, hc12', hc_eq.1, hc_eq.2]
    have hfam_nd_list : fam.Nodup := by
      unfold fam famYFam
      refine nodup_flatMap_disjoint (famYNz_nodup Lb bs k) (fun c₁ hc₁ => ?_)
        (fun a₁ ha₁ a₂ ha₂ hne b hb₁ hb₂ => ?_)
      · refine (famYNz_nodup Lb bs k).map_on fun c₂ hc₂ c₂' hc₂' h => ?_
        have := famYSet_inj_on_params P.D hβ hβn hneg (hβ0 0 (by omega)) (kvE P) hκ
          ((famYNz_mem_iff P.D c₁).1 hc₁).1 ((famYNz_mem_iff P.D c₂).1 hc₂).1
          ((famYNz_mem_iff P.D c₁).1 hc₁).1 ((famYNz_mem_iff P.D c₂').1 hc₂').1
          (congrArg List.toFinset h)
        exact this.2
      · rw [List.mem_map] at hb₁ hb₂
        obtain ⟨d₁, hd₁, hb₁⟩ := hb₁
        obtain ⟨d₂, hd₂, hb₂⟩ := hb₂
        have := famYSet_inj_on_params P.D hβ hβn hneg (hβ0 0 (by omega)) (kvE P) hκ
          ((famYNz_mem_iff P.D a₁).1 ha₁).1 ((famYNz_mem_iff P.D d₁).1 hd₁).1
          ((famYNz_mem_iff P.D a₂).1 ha₂).1 ((famYNz_mem_iff P.D d₂).1 hd₂).1
          (congrArg List.toFinset (hb₁.trans hb₂.symm))
        exact hne this.1
    exact allDistinctPairs_ne hfam_nd_list hp hp_eq
  have hgal_stable : ∀ π ∈ GalLab f ℓ, TupleFamilyStable fam π := fun π hπ => by
    have hπA : π ∈ A := hGA' hπ
    intro S hS
    unfold fam famYFam at hS
    obtain ⟨c₁, hc₁m, c₂, hc₂m, rfl⟩ := by simpa [List.mem_flatMap, List.mem_map] using hS
    obtain ⟨hc₁B, hσ₁⟩ := (famYNz_mem_iff P.D c₁).1 hc₁m
    obtain ⟨hc₂B, hσ₂⟩ := (famYNz_mem_iff P.D c₂).1 hc₂m
    obtain ⟨_, _, _, c₁', c₂', _, _, _, _, hc₁'m, hc₂'m, hmap⟩ :=
      famYSet_gammaSp_map P.D hβ hβn hneg (kvE P) hκ hπA hc₁B hσ₁ hc₂B hσ₂
    refine ⟨famYSet Lb bs k β βn c₁' c₂', ?_, hmap⟩
    unfold fam famYFam
    exact List.mem_flatMap.2 ⟨c₁', hc₁'m, List.mem_map.2 ⟨c₂', hc₂'m, rfl⟩⟩
  obtain ⟨ws, hws_run, hws_len, hws_W, hws_sep⟩ :=
    multilinearSepFamilyP_complete hO hg 4 n fam pairs hfam_len hfam_nd hfam_le hpairs_mem hpairs_ne
      hgal_stable
  set theta := comboMultilinearSLP n 4 ws T₁
  have htheta_inv : ∀ s ∈ S₀, ∀ x : Fin n → ℂ, (theta.relabel s).eval x = theta.eval x := by
    intro s hs x
    have hs_map : ∀ u : Fin 4 → Fin n, u ∈ T₁ ↔ (fun j => s (u j)) ∈ T₁ := by
      obtain ⟨h, hh, rfl⟩ := hs
      obtain ⟨L, hL, rfl⟩ := hh
      intro u
      have hκπ : ∀ z : Fin n, kvE P (((permCongrHom (kvE P).symm).toMonoidHom
          (linearToPerm (GaloisField p e) (Fin (k + 2) → GaloisField p e) L)) z) = L (kvE P z) := fun z => by
        change kvE P ((kvE P).symm (L (kvE P z))) = L (kvE P z)
        exact (kvE P).apply_symm_apply _
      have hsub : ∀ i j : Fin 4,
          kvE P (((permCongrHom (kvE P).symm).toMonoidHom
            (linearToPerm (GaloisField p e) (Fin (k + 2) → GaloisField p e) L)) (u i)) -
          kvE P (((permCongrHom (kvE P).symm).toMonoidHom
            (linearToPerm (GaloisField p e) (Fin (k + 2) → GaloisField p e) L)) (u j)) =
            L (kvE P (u i) - kvE P (u j)) := fun i j => by
        rw [hκπ, hκπ, map_sub]
      rw [mem_famYSet_iff P.D hβ hβn hneg (kvE P) hκ (oP_base P.D) hprimB,
        mem_famYSet_iff P.D hβ hβn hneg (kvE P) hκ (oP_base P.D) hprimB]
      rw [hsub 1 0, hsub 2 0, hsub 3 0, hL, hL]
    exact eval_comboMultilinearSLP_relabel ws (famYSet_nodup Lb bs k β βn _ _) s hs_map x
  have htheta_inj : Function.Injective (fun j : Fin cosets.length =>
      slpVal ℓ (theta.relabel (cosets.get j))) := by
    intro j₁ j₂ hj
    have hg₁ : cosets.get j₁ ∈ A₀ := hcosA0' (cosets.get j₁) (List.get_mem cosets j₁)
    have hg₂ : cosets.get j₂ ∈ A₀ := hcosA0' (cosets.get j₂) (List.get_mem cosets j₂)
    obtain ⟨σ₁, μ₁, hμ₁, c₁₁, c₂₁, hc₁₁B, hσ₁₁, hc₂₁B, hσ₂₁, hc₁₁m, hc₂₁m, hmap₁⟩ :=
      famYSet_gammaSp_map P.D hβ hβn hneg (kvE P) hκ (hA0_le hg₁) (oP_base P.D)
        (by rw [σ_oP P.D]; exact one_ne_zero) hprimB hprim_ne
    obtain ⟨σ₂, μ₂, hμ₂, c₁₂, c₂₂, hc₁₂B, hσ₁₂, hc₂₂B, hσ₂₂, hc₁₂m, hc₂₂m, hmap₂⟩ :=
      famYSet_gammaSp_map P.D hβ hβn hneg (kvE P) hκ (hA0_le hg₂) (oP_base P.D)
        (by rw [σ_oP P.D]; exact one_ne_zero) hprimB hprim_ne
    have hv1 := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
      (famYSet_nodup Lb bs k β βn _ _) (famYSet_nodup Lb bs k β βn _ _) (cosets.get j₁) hmap₁
    have hv2 := slpVal_relabel_comboMultilinear_map (ℓ := ℓ) ws
      (famYSet_nodup Lb bs k β βn _ _) (famYSet_nodup Lb bs k β βn _ _) (cosets.get j₂) hmap₂
    have heval_eq : slpVal ℓ (comboMultilinearSLP n 4 ws (famYSet Lb bs k β βn c₁₁ c₂₁)) =
        slpVal ℓ (comboMultilinearSLP n 4 ws (famYSet Lb bs k β βn c₁₂ c₂₂)) := by
      rw [← hv1, ← hv2]; exact hj
    have hc_same : c₁₁ = c₁₂ ∧ c₂₁ = c₂₂ := by
      by_contra hne
      have hS_ne : famYSet Lb bs k β βn c₁₁ c₂₁ ≠ famYSet Lb bs k β βn c₁₂ c₂₂ := fun h => by
        have := famYSet_inj_on_params P.D hβ hβn hneg (hβ0 0 (by omega)) (kvE P) hκ
          hc₁₁B hc₂₁B hc₁₂B hc₂₂B (congrArg List.toFinset h)
        exact hne this
      have hm1 : famYSet Lb bs k β βn c₁₁ c₂₁ ∈ fam := by
        unfold fam famYFam; exact List.mem_flatMap.2 ⟨c₁₁, hc₁₁m, List.mem_map.2 ⟨c₂₁, hc₂₁m, rfl⟩⟩
      have hm2 : famYSet Lb bs k β βn c₁₂ c₂₂ ∈ fam := by
        unfold fam famYFam; exact List.mem_flatMap.2 ⟨c₁₂, hc₁₂m, List.mem_map.2 ⟨c₂₂, hc₂₂m, rfl⟩⟩
      rcases allDistinctPairs_complete hm1 hm2 hS_ne with hp | hp
      · exact hws_sep _ hp heval_eq
      · exact hws_sep _ hp heval_eq.symm
    have hμ_eq : μ₁ = μ₂ := by
      have h1 : P.σ c₁₁ = μ₁ := by rw [hσ₁₁, σ_oP P.D, map_one, mul_one]
      have h2 : P.σ c₁₂ = μ₂ := by rw [hσ₁₂, σ_oP P.D, map_one, mul_one]
      rw [← h1, ← h2, hc_same.1]
    have hσ_prim : σ₁ (P.σ prim) = σ₂ (P.σ prim) := by
      have h := congrArg P.σ hc_same.2
      rw [hσ₂₁, hσ₂₂, hμ_eq] at h
      exact mul_left_cancel₀ hμ₂ h
    -- Wait: cosets.get j₁ ∈ A₀ gives SOME (σ₁', μ₁') with γSp property, which ALSO must match!
    -- Actually prove directly from `hmap₁` and `hmap₂` that `g₂⁻¹ * g₁ ∈ S₀`!
    obtain ⟨h₁, hh₁, h₁_eq⟩ := hg₁
    obtain ⟨h₂, hh₂, h₂_eq⟩ := hg₂
    obtain ⟨σa₁, ca₁, hca₁, haa₁, hsa₁, hba₁⟩ := mem_GammaSp_iff.1 hh₁
    obtain ⟨σa₂, ca₂, hca₂, haa₂, hsa₂, hba₂⟩ := mem_GammaSp_iff.1 hh₂
    -- Even better: in `famYSet_gammaSp_map`, the witness σg, μ comes from ANY decomposition of π; since b = 0 for A₀, use A₀ directly!
    -- Specifically, (h₂⁻¹ * h₁) stabilizes famYSet 1 prim as a set!
    have hstab_12 : ∀ u : Fin 4 → Fin n,
        u ∈ famYSet Lb bs k β βn (oP Lb bs (k := k)) prim ↔
          (fun r => ((cosets.get j₂)⁻¹ * cosets.get j₁) (u r)) ∈
            famYSet Lb bs k β βn (oP Lb bs (k := k)) prim := fun u => by
      have h1 := hmap₁ u
      have h2 := hmap₂ (fun r => ((cosets.get j₂)⁻¹ * cosets.get j₁) (u r))
      have heq_f : (fun r => cosets.get j₂ (((cosets.get j₂)⁻¹ * cosets.get j₁) (u r))) =
          fun r => cosets.get j₁ (u r) := funext fun r => by simp
      rw [heq_f, ← hc_same.1, ← hc_same.2] at h2
      exact h1.trans h2.symm
    have h21_in_S0 : (cosets.get j₂)⁻¹ * cosets.get j₁ ∈ S₀ := by
      have hh21 : h₂⁻¹ * h₁ ∈ GammaSp (GaloisField p e) (Fin (k + 2) → GaloisField p e) B_coord :=
        (GammaSp _ _ _).mul_mem ((GammaSp _ _ _).inv_mem hh₂) hh₁
      obtain ⟨σd, μd, hμd, had, hsd, hbd⟩ := mem_GammaSp_iff.1 hh21
      have htr21 : (cosets.get j₂)⁻¹ * cosets.get j₁ = (permCongrHom (kvE P).symm) (h₂⁻¹ * h₁) := by
        rw [← h₁_eq, ← h₂_eq, ← map_inv, ← map_mul]; rfl
      let u₀ := (kvE P).symm 0
      let u₁ := (kvE P).symm (Pi.single ⟨0, by omega⟩ 1)
      let u₂ := (kvE P).symm (Pi.single ⟨1, by omega⟩ (1 * (P.σ (β 0))⁻¹))
      let u₃ := (kvE P).symm (Pi.single ⟨1, by omega⟩ (P.σ prim * (P.σ (β 0))⁻¹))
      let tup : Fin 4 → Fin n := ![u₀, u₁, u₂, u₃]
      have htup_mem : tup ∈ T₁ := by
        rw [mem_famYSet_iff P.D hβ hβn hneg (kvE P) hκ (oP_base P.D) hprimB]
        change Bg (m := k + 2) (fun a => P.σ (β a)) (kvE P u₁ - kvE P u₀) (kvE P u₂ - kvE P u₀) =
            P.σ (oP Lb bs) ∧
          Bg (m := k + 2) (fun a => P.σ (β a)) (kvE P u₁ - kvE P u₀) (kvE P u₃ - kvE P u₀) =
            P.σ prim
        simp only [u₀, u₁, u₂, u₃, apply_symm_apply, sub_zero, σ_oP P.D]
        have hbg1 := bg_single_zero_one (k := k) (fun a => P.σ (β a)) (1 * (P.σ (β 0))⁻¹)
        have hbg2 := bg_single_zero_one (k := k) (fun a => P.σ (β a)) (P.σ prim * (P.σ (β 0))⁻¹)
        rw [hbg1, hbg2]
        have hβ0_ne : P.σ (β 0) ≠ 0 := hβ0 0 (by omega)
        exact ⟨by field_simp [hβ0_ne], by field_simp [hβ0_ne]⟩
      have htup_img := (hstab_12 tup).1 htup_mem
      rw [mem_famYSet_iff P.D hβ hβn hneg (kvE P) hκ (oP_base P.D) hprimB] at htup_img
      have hκ_act : ∀ x : Fin n, kvE P (((cosets.get j₂)⁻¹ * cosets.get j₁) x) = (h₂⁻¹ * h₁) (kvE P x) :=
        fun x => by rw [htr21]; simp [permCongrHom]
      have h0d : (h₂⁻¹ * h₁) 0 = 0 := GammaL_map_zero _ _ (GammaSp_le_GammaL B_coord hh21)
      have hκ_tup : ∀ r : Fin 4, kvE P (((cosets.get j₂)⁻¹ * cosets.get j₁) (tup r)) =
          (h₂⁻¹ * h₁) (kvE P (tup r)) := fun r => hκ_act (tup r)
      rw [hκ_tup 0, hκ_tup 1, hκ_tup 2, hκ_tup 3] at htup_img
      change Bg (m := k + 2) (fun a => P.σ (β a))
          ((h₂⁻¹ * h₁) (kvE P u₁) - (h₂⁻¹ * h₁) (kvE P u₀))
          ((h₂⁻¹ * h₁) (kvE P u₂) - (h₂⁻¹ * h₁) (kvE P u₀)) = P.σ (oP Lb bs) ∧
        Bg (m := k + 2) (fun a => P.σ (β a))
          ((h₂⁻¹ * h₁) (kvE P u₁) - (h₂⁻¹ * h₁) (kvE P u₀))
          ((h₂⁻¹ * h₁) (kvE P u₃) - (h₂⁻¹ * h₁) (kvE P u₀)) = P.σ prim at htup_img
      simp only [u₀, u₁, u₂, u₃, apply_symm_apply, h0d, sub_zero] at htup_img
      dsimp only [B_coord] at hbd
      have hbg1 := bg_single_zero_one (k := k) (fun a => P.σ (β a)) (1 * (P.σ (β 0))⁻¹)
      have hbg2 := bg_single_zero_one (k := k) (fun a => P.σ (β a)) (P.σ prim * (P.σ (β 0))⁻¹)
      rw [hbd, hbd, hbg1, hbg2, σ_oP P.D] at htup_img
      have h1d : μd * σd 1 = 1 := by
        have := htup_img.1
        have he1 : P.σ (β 0) * (1 * (P.σ (β 0))⁻¹) = 1 := by field_simp [hβ0 0 (by omega)]
        rwa [he1] at this
      have hμd_eq : μd = 1 := by simpa using h1d
      have h2d : σd (P.σ prim) = P.σ prim := by
        have := htup_img.2
        have he2 : P.σ (β 0) * (P.σ prim * (P.σ (β 0))⁻¹) = P.σ prim := by field_simp [hβ0 0 (by omega)]
        rw [he2, hμd_eq, one_mul] at this
        exact this
      have hσd_eq : σd = RingEquiv.refl (GaloisField p e) := by
        ext z
        rcases eq_or_ne z 0 with rfl | hz0
        · simp
        · have hzu : Units.mk0 z hz0 ∈ Subgroup.zpowers primU := hprim_gen ▸ Subgroup.mem_top _
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hzu
          have hzm : (z : GaloisField p e) = (primU : GaloisField p e) ^ m := by
            have := congrArg Units.val hm; simpa using this.symm
          rw [hzm, map_zpow₀, RingEquiv.refl_apply]
          congr 1
      let L : (Fin (k + 2) → GaloisField p e) ≃ₗ[GaloisField p e] (Fin (k + 2) → GaloisField p e) :=
        { toFun := (h₂⁻¹ * h₁ : Perm _)
          invFun := ((h₂⁻¹ * h₁)⁻¹ : Perm _)
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := had
          map_smul' := fun r v => by rw [hsd, hσd_eq]; rfl }
      refine ⟨(h₂⁻¹ * h₁ : Perm _), ⟨L, fun x y => ?_, rfl⟩, htr21.symm⟩
      change Bg (m := k + 2) (fun a => P.σ (β a)) ((h₂⁻¹ * h₁) x) ((h₂⁻¹ * h₁) y) =
        Bg (m := k + 2) (fun a => P.σ (β a)) x y
      rw [hbd, hμd_eq, hσd_eq]; simp
    have hcos_eq : cosets.get j₁ = cosets.get j₂ * ((cosets.get j₂)⁻¹ * cosets.get j₁) := by group
    exact hcos_uniq' j₁ j₂ _ h21_in_S0 hcos_eq
  obtain ⟨gens, hrun_s, hgen_s, _⟩ := solveViaAlpha0P_spec hO hg hpos S A S₀ A₀ sGens aGens
    hsGens haGens hSG' hGA' hS_trans hS0_le hS0_stab hA0_mem hA0_le hA0_stab hS0Norm
    cosets (fun j => hcosA0' (cosets.get j) (List.get_mem cosets j)) hc1 hcos' hcos_uniq'
    theta htheta_inv htheta_inj
  refine ⟨gens, ?_, hgen_s⟩
  unfold famYSepP
  rw [dif_pos hpos]
  dsimp only
  change (match Geometry.foundT out3 k (Geometry.dflt : Fin n) with
    | none => pure none
    | some T₀ => do
      let bs := Geometry.sseq (Geometry.zrB out3 T₀ (Geometry.dflt : Fin n)) (Geometry.dflt : Fin n)
      let β := Geometry.gramB Lb bs (k := k) out3 T₀
      let βn := Geometry.gramN Lb bs (k := k) out3 T₀
      let sGens := Geometry.gensSY Lb bs (k := k) β βn
      let aGens := Geometry.gensAY Lb bs (k := k) β βn
      let s0Gens := Geometry.sympL Lb bs (k := k) β βn
      let a0Gens := s0Gens ++ Geometry.dgBL Lb bs (k := k) ++ Geometry.frobYL Lb bs (k := k) β
      let prim := primFeN Lb bs k
      let fam := famYFam Lb bs k β βn
      let pairs := allDistinctPairs fam
      let T₁ := famYSet Lb bs k β βn (Geometry.oP Lb bs (k := k)) prim
      stepsP (n ^ 6 + 1)
      let cosetsOpt ← cosetsP n s0Gens a0Gens n
      match cosetsOpt with
      | none => pure none
      | some cosets =>
        let wsOpt ← multilinearSepFamilyP f a 4 n pairs
        match wsOpt with
        | none => pure none
        | some ws =>
          if decide (ws.length ≤ pairs.length) &&
              ws.all (fun q => decide (q.1.natAbs ≤ pairs.length)) then
            let theta := comboMultilinearSLP n 4 ws T₁
            solveViaAlpha0P f a sGens aGens cosets theta
          else pure none).run O = some gens
  rw [hT₀]
  dsimp only
  rw [Prog.run_bind, Prog.run_bind]
  rw [hcos_run]
  rw [Prog.run_bind, hws_run]
  dsimp only
  have hguard : (decide (ws.length ≤ pairs.length) &&
      ws.all (fun q => decide (q.1.natAbs ≤ pairs.length))) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨le_of_eq hws_len, fun q hq => decide_eq_true (hws_W q hq)⟩
  change (if (decide (ws.length ≤ pairs.length) &&
      ws.all (fun q => decide (q.1.natAbs ≤ pairs.length))) = true then
    solveViaAlpha0P f a sGens aGens cosets theta else pure none).run O = some gens
  rw [if_pos hguard]
  exact hrun_s

end Correctness

/-! ### Polynomial cost bound for `famYSepP` -/

theorem famYSepP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ))
      (out3 : List (List (Finset (Fin f.natDegree)))),
      (famYSepP f a out3).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  obtain ⟨Kc, hKc⟩ := cosetsP_cost hO
  obtain ⟨Km, hKm⟩ := cost_multilinearSepFamilyP hO hA
  obtain ⟨Ks, hKs⟩ := solveViaAlpha0P_cost hO hA
  let Bfn : ℕ → ℕ := fun X =>
    -- Uniform polynomial upper bound in `X = inSize f a` (note `n ≤ X`)
    K0 * 3 ^ K0 * (X ^ 6 + 1) +
    Kc * (X + ((X + 2) * (2 * X) + X * (2 * X)) + ((X + 2) * (2 * X) + X * (2 * X) + 2 * X + 1) + X + 2) ^ Kc +
    Km * (X + X ^ 4 + 16 * X ^ 4 + X ^ 4 + 4 + X + 2) ^ Km +
    Ks * (X + X + ((X + 2) * (2 * X) + X * (2 * X)) + ((X + 2) * (2 * X) + X * (2 * X) + 2 * X + 1) + X +
      ((16 * X ^ 4 * (X ^ 4 * (4 * (2 * X + 4) + 5) + 16 * X ^ 4 + 7) + 2) +
        (4 * (X + 1) + X ^ 4 + 16 * X ^ 4 + 4) + 1) + 2) ^ Ks
  have hB : PolyB Bfn := by
    have hX : PolyB (fun X => X) := polyB_id
    have hC : ∀ c : ℕ, PolyB (fun _ => c) := fun c => polyB_const c
    have hX2 : PolyB (fun X => X ^ 2) := by
      simpa [sq] using polyB_mul hX hX
    have hX4 : PolyB (fun X => X ^ 4) := by
      simpa [show ∀ x : ℕ, x ^ 4 = x ^ 2 * x ^ 2 from fun x => by ring] using polyB_mul hX2 hX2
    have hX6 : PolyB (fun X => X ^ 6) := by
      simpa [show ∀ x : ℕ, x ^ 6 = x ^ 4 * x ^ 2 from fun x => by ring] using polyB_mul hX4 hX2
    have h_l : PolyB (fun X => (X + 2) * (2 * X) + X * (2 * X)) :=
      polyB_add (polyB_mul (polyB_add hX (hC 2)) (polyB_mul (hC 2) hX)) (polyB_mul hX (polyB_mul (hC 2) hX))
    have h_a : PolyB (fun X => (X + 2) * (2 * X) + X * (2 * X) + 2 * X + 1) :=
      polyB_add (polyB_add h_l (polyB_mul (hC 2) hX)) (hC 1)
    have h_s0 : PolyB (fun X => K0 * 3 ^ K0 * (X ^ 6 + 1)) :=
      polyB_mul (hC _) (polyB_add hX6 (hC 1))
    have h_c0 : PolyB (fun X => Kc * (X + ((X + 2) * (2 * X) + X * (2 * X)) +
        ((X + 2) * (2 * X) + X * (2 * X) + 2 * X + 1) + X + 2) ^ Kc) :=
      polyB_mul (hC Kc) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add hX h_l) h_a) hX) (hC 2)) Kc)
    have h_m0 : PolyB (fun X => Km * (X + X ^ 4 + 16 * X ^ 4 + X ^ 4 + 4 + X + 2) ^ Km) :=
      polyB_mul (hC Km) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
        (polyB_add hX hX4) (polyB_mul (hC 16) hX4)) hX4) (hC 4)) hX) (hC 2)) Km)
    have h_th : PolyB (fun X => (16 * X ^ 4 * (X ^ 4 * (4 * (2 * X + 4) + 5) + 16 * X ^ 4 + 7) + 2) +
        (4 * (X + 1) + X ^ 4 + 16 * X ^ 4 + 4) + 1) := by
      have h16 : PolyB (fun X => 16 * X ^ 4) := polyB_mul (hC 16) hX4
      have h_sz : PolyB (fun X => 16 * X ^ 4 * (X ^ 4 * (4 * (2 * X + 4) + 5) + 16 * X ^ 4 + 7) + 2) :=
        polyB_add (polyB_mul h16 (polyB_add (polyB_add (polyB_mul hX4
          (polyB_add (polyB_mul (hC 4) (polyB_add (polyB_mul (hC 2) hX) (hC 4))) (hC 5))) h16) (hC 7))) (hC 2)
      have h_dg : PolyB (fun X => 4 * (X + 1) + X ^ 4 + 16 * X ^ 4 + 4) :=
        polyB_add (polyB_add (polyB_add (polyB_mul (hC 4) (polyB_add hX (hC 1))) hX4) h16) (hC 4)
      exact polyB_add (polyB_add h_sz h_dg) (hC 1)
    have h_s1 : PolyB (fun X => Ks * (X + X + ((X + 2) * (2 * X) + X * (2 * X)) +
        ((X + 2) * (2 * X) + X * (2 * X) + 2 * X + 1) + X +
        ((16 * X ^ 4 * (X ^ 4 * (4 * (2 * X + 4) + 5) + 16 * X ^ 4 + 7) + 2) +
          (4 * (X + 1) + X ^ 4 + 16 * X ^ 4 + 4) + 1) + 2) ^ Ks) :=
      polyB_mul (hC Ks) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hX hX)
        h_l) h_a) hX) h_th) (hC 2)) Ks)
    exact polyB_add (polyB_add (polyB_add h_s0 h_c0) h_m0) h_s1
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a out3 => ?_⟩
  refine le_trans ?_ (hK (inSize f a))
  unfold famYSepP
  split_ifs with hpos
  · let _ : NeZero f.natDegree := ⟨Nat.ne_of_gt hpos⟩
    let n := f.natDegree
    have hn_X : n ≤ inSize f a := Geometry.natDegree_le_inSize f a
    set Lb := Geometry.lineB out3
    set k := Geometry.affK out3
    have hk_le : k ≤ n := by
      unfold k Geometry.affK
      refine Nat.le_trans (Nat.sub_le _ _) ?_
      rcases hls : Geometry.lineSizeB out3 with _ | _ | m
      · simp
      · simp
      · exact Nat.log_le_self _ _
    change Prog.cost O (match Geometry.foundT out3 k (Geometry.dflt : Fin n) with
      | none => pure none
      | some T₀ => do
        let bs := Geometry.sseq (Geometry.zrB out3 T₀ (Geometry.dflt : Fin n)) (Geometry.dflt : Fin n)
        let β := Geometry.gramB Lb bs (k := k) out3 T₀
        let βn := Geometry.gramN Lb bs (k := k) out3 T₀
        let sGens := Geometry.gensSY Lb bs (k := k) β βn
        let aGens := Geometry.gensAY Lb bs (k := k) β βn
        let s0Gens := Geometry.sympL Lb bs (k := k) β βn
        let a0Gens := s0Gens ++ Geometry.dgBL Lb bs (k := k) ++ Geometry.frobYL Lb bs (k := k) β
        let prim := primFeN Lb bs k
        let fam := famYFam Lb bs k β βn
        let pairs := allDistinctPairs fam
        let T₁ := famYSet Lb bs k β βn (Geometry.oP Lb bs (k := k)) prim
        stepsP (n ^ 6 + 1)
        let cosetsOpt ← cosetsP n s0Gens a0Gens n
        match cosetsOpt with
        | none => pure none
        | some cosets =>
          let wsOpt ← multilinearSepFamilyP f a 4 n pairs
          match wsOpt with
          | none => pure none
          | some ws =>
            if decide (ws.length ≤ pairs.length) &&
                ws.all (fun q => decide (q.1.natAbs ≤ pairs.length)) then
              let theta := comboMultilinearSLP n 4 ws T₁
              solveViaAlpha0P f a sGens aGens cosets theta
            else pure none) ≤ Bfn (inSize f a)
    cases hfd : Geometry.foundT out3 k (Geometry.dflt : Fin n) with
    | none => simp [Bfn]
    | some T₀ =>
      dsimp only
      set bs := Geometry.sseq (Geometry.zrB out3 T₀ (Geometry.dflt : Fin n)) (Geometry.dflt : Fin n)
      set β := Geometry.gramB Lb bs (k := k) out3 T₀
      set βn := Geometry.gramN Lb bs (k := k) out3 T₀
      set sGens := Geometry.gensSY Lb bs (k := k) β βn
      set aGens := Geometry.gensAY Lb bs (k := k) β βn
      set s0Gens := Geometry.sympL Lb bs (k := k) β βn
      set a0Gens := s0Gens ++ Geometry.dgBL Lb bs (k := k) ++ Geometry.frobYL Lb bs (k := k) β
      set prim := primFeN Lb bs k
      set fam := famYFam Lb bs k β βn
      set pairs := allDistinctPairs fam
      set T₁ := famYSet Lb bs k β βn (Geometry.oP Lb bs (k := k)) prim
      have hbl := baseL_length_le Lb bs k
      have hs0_len : s0Gens.length ≤ n * (2 * n) := by
        dsimp only [s0Gens]; unfold Geometry.sympL
        rw [List.length_flatMap]
        calc ((List.finRange n).map fun y => ((Geometry.baseL Lb bs (k := k)).map fun _ => _).length).sum
            = ((List.finRange n).map fun _ => (Geometry.baseL Lb bs (k := k)).length).sum := by
              congr 1; refine List.map_congr_left fun _ _ => List.length_map _
          _ = n * (Geometry.baseL Lb bs (k := k)).length := by simp [List.length_finRange]
          _ ≤ n * (2 * n) := Nat.mul_le_mul_left _ hbl
      have hs_len : sGens.length ≤ (n + 2) * (2 * n) + n * (2 * n) := by
        dsimp only [sGens]; unfold Geometry.gensSY
        rw [List.length_append]
        have ht_len : (Geometry.tlistA Lb bs (k := k)).length ≤ (n + 2) * (2 * n) := by
          unfold Geometry.tlistA
          rw [List.length_flatMap]
          have : ((List.finRange (k + 2)).map fun i =>
              ((Geometry.baseL Lb bs (k := k)).map
                fun a => Geometry.permA Lb bs (Geometry.opTransA Lb bs i a)).length).sum =
              (k + 2) * (Geometry.baseL Lb bs (k := k)).length := by
            have h1 : ∀ i : Fin (k + 2), ((Geometry.baseL Lb bs (k := k)).map
                fun a => Geometry.permA Lb bs (Geometry.opTransA Lb bs i a)).length =
                (Geometry.baseL Lb bs (k := k)).length := fun _ => List.length_map _
            simp [h1, List.length_finRange]
          change ((List.finRange (k + 2)).map fun i =>
              ((Geometry.baseL Lb bs (k := k)).map
                fun a => Geometry.permA Lb bs (Geometry.opTransA Lb bs i a)).length).sum ≤
              (n + 2) * (2 * n)
          rw [this]
          exact Nat.mul_le_mul (by omega) hbl
        exact Nat.add_le_add ht_len hs0_len
      have ha0_len : a0Gens.length ≤ n * (2 * n) + 2 * n + 1 := by
        dsimp only [a0Gens]
        simp only [List.length_append, Geometry.frobYL, List.length_singleton]
        have hdg : (Geometry.dgBL Lb bs (k := k)).length ≤ 2 * n := by
          unfold Geometry.dgBL; rw [List.length_map]
          exact (List.length_filter_le _ _).trans hbl
        omega
      have ha_len : aGens.length ≤ (n + 2) * (2 * n) + n * (2 * n) + 2 * n + 1 := by
        dsimp only [aGens]
        unfold Geometry.gensAY
        rw [List.length_append, List.length_append]
        have hdg : (Geometry.dgBL Lb bs (k := k)).length ≤ 2 * n := by
          unfold Geometry.dgBL; rw [List.length_map]
          exact (List.length_filter_le _ _).trans hbl
        have hfrob : (Geometry.frobYL Lb bs (k := k) β).length = 1 := by
          simp [Geometry.frobYL]
        exact (Nat.add_le_add (Nat.add_le_add hs_len hdg) hfrob.le).trans (by omega)
      have hs0_le_s : s0Gens.length ≤ (n + 2) * (2 * n) + n * (2 * n) :=
        hs0_len.trans (Nat.le_add_left _ _)
      have ha0_le_a : a0Gens.length ≤ (n + 2) * (2 * n) + n * (2 * n) + 2 * n + 1 :=
        ha0_len.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_left _ _) _) _)
      have hfam_len : fam.length ≤ 4 * n ^ 2 := famYFam_length_le Lb bs k β βn
      have hpairs_len : pairs.length ≤ 16 * n ^ 4 := by
        refine (length_allDistinctPairs_le fam).trans ?_
        calc fam.length * fam.length ≤ (4 * n ^ 2) * (4 * n ^ 2) := Nat.mul_le_mul hfam_len hfam_len
          _ = 16 * n ^ 4 := by ring
      have hmpx_len : maxPairLen pairs ≤ n ^ 4 :=
        maxPairLen_fam_le Lb bs k β βn fun p hp => mem_allDistinctPairs_mem hp
      have hT1_len : T₁.length ≤ n ^ 4 := famYSet_length_le Lb bs k β βn _ _
      have hst_c : (stepsP (n ^ 6 + 1)).cost O ≤ K0 * 3 ^ K0 * (inSize f a ^ 6 + 1) := by
        refine (cost_stepsP hK0 _).trans ?_
        rw [Nat.mul_comm (n ^ 6 + 1)]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.pow_le_pow_left hn_X 6) 1)
      have hc_c : (cosetsP n s0Gens a0Gens n).cost O ≤
          Kc * (inSize f a + ((inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a)) +
            ((inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a) + 2 * inSize f a + 1) +
            inSize f a + 2) ^ Kc := by
        refine (hKc n s0Gens a0Gens n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Kc))
        have hs0' : s0Gens.length ≤ (inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a) := by
          refine hs0_le_s.trans ?_
          exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hn_X 2) (Nat.mul_le_mul_left 2 hn_X))
            (Nat.mul_le_mul hn_X (Nat.mul_le_mul_left 2 hn_X))
        have ha0' : a0Gens.length ≤ (inSize f a + 2) * (2 * inSize f a) +
            inSize f a * (2 * inSize f a) + 2 * inSize f a + 1 := by
          refine ha0_le_a.trans ?_
          have h1 := Nat.mul_le_mul (Nat.add_le_add_right hn_X 2) (Nat.mul_le_mul_left 2 hn_X)
          have h2 := Nat.mul_le_mul hn_X (Nat.mul_le_mul_left 2 hn_X)
          omega
        omega
      have hm_c : (multilinearSepFamilyP f a 4 n pairs).cost O ≤
          Km * (inSize f a + inSize f a ^ 4 + 16 * inSize f a ^ 4 + inSize f a ^ 4 + 4 +
            inSize f a + 2) ^ Km := by
        refine (hKm f a 4 n pairs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Km))
        have h4 : f.natDegree ^ 4 ≤ inSize f a ^ 4 := Nat.pow_le_pow_left hn_X 4
        have hp' : pairs.length ≤ 16 * inSize f a ^ 4 := hpairs_len.trans (Nat.mul_le_mul_left 16 h4)
        have hmx' : maxPairLen pairs ≤ inSize f a ^ 4 := hmpx_len.trans h4
        omega
      rw [Prog.cost_bind, Prog.cost_bind]
      cases hcos : (cosetsP n s0Gens a0Gens n).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact (Nat.add_le_add hst_c hc_c).trans (by dsimp only [Bfn]; omega)
      | some cosets =>
        dsimp only
        rw [Prog.cost_bind]
        have hcos_len : cosets.length ≤ n := (cosetsP_sound O hcos).1
        cases hws : (multilinearSepFamilyP f a 4 n pairs).run O with
        | none =>
          simp only [Prog.cost_pure', add_zero]
          exact (Nat.add_le_add hst_c (Nat.add_le_add hc_c hm_c)).trans (by dsimp only [Bfn]; omega)
        | some ws =>
          dsimp only
          by_cases hguard : (decide (ws.length ≤ pairs.length) &&
              ws.all (fun q => decide (q.1.natAbs ≤ pairs.length))) = true
          · rw [if_pos hguard]
            rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hguard
            have hws_len : ws.length ≤ pairs.length := hguard.1
            have hws_W : ∀ q ∈ ws, q.1.natAbs ≤ pairs.length := fun q hq =>
              of_decide_eq_true (hguard.2 q hq)
            set theta := comboMultilinearSLP n 4 ws T₁
            have hsz_th : theta.size ≤ 16 * inSize f a ^ 4 *
                (inSize f a ^ 4 * (4 * (2 * inSize f a + 4) + 5) + 16 * inSize f a ^ 4 + 7) + 2 := by
              refine (size_comboMultilinearSLP_le ws T₁ pairs.length hws_W).trans ?_
              have h4 : n ^ 4 ≤ inSize f a ^ 4 := Nat.pow_le_pow_left hn_X 4
              have hwl' : ws.length ≤ 16 * inSize f a ^ 4 :=
                hws_len.trans (hpairs_len.trans (Nat.mul_le_mul_left 16 h4))
              have hpl' : pairs.length ≤ 16 * inSize f a ^ 4 :=
                hpairs_len.trans (Nat.mul_le_mul_left 16 h4)
              have hT1' : T₁.length ≤ inSize f a ^ 4 := hT1_len.trans h4
              have hmul1 : 4 * (2 * n + 4) + 5 ≤ 4 * (2 * inSize f a + 4) + 5 := by omega
              have hmul2 : T₁.length * (4 * (2 * n + 4) + 5) + pairs.length + 7 ≤
                  inSize f a ^ 4 * (4 * (2 * inSize f a + 4) + 5) + 16 * inSize f a ^ 4 + 7 := by
                exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hT1' hmul1) hpl') (le_refl 7)
              exact Nat.add_le_add (Nat.mul_le_mul hwl' hmul2) (le_refl 2)
            have hdg_th : theta.deg ≤ 4 * (inSize f a + 1) + inSize f a ^ 4 + 16 * inSize f a ^ 4 + 4 := by
              refine (deg_comboMultilinearSLP_le ws T₁).trans ?_
              have h4 : n ^ 4 ≤ inSize f a ^ 4 := Nat.pow_le_pow_left hn_X 4
              have hwl' : ws.length ≤ 16 * inSize f a ^ 4 :=
                hws_len.trans (hpairs_len.trans (Nat.mul_le_mul_left 16 h4))
              have hT1' : T₁.length ≤ inSize f a ^ 4 := hT1_len.trans h4
              omega
            have hmeas_th : slpMeasure theta ≤
                (16 * inSize f a ^ 4 * (inSize f a ^ 4 * (4 * (2 * inSize f a + 4) + 5) +
                  16 * inSize f a ^ 4 + 7) + 2) +
                (4 * (inSize f a + 1) + inSize f a ^ 4 + 16 * inSize f a ^ 4 + 4) + 1 := by
              unfold slpMeasure
              omega
            have ha_c : (solveViaAlpha0P f a sGens aGens cosets theta).cost O ≤
                Ks * (inSize f a + inSize f a +
                  ((inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a)) +
                  ((inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a) + 2 * inSize f a + 1) +
                  inSize f a +
                  ((16 * inSize f a ^ 4 * (inSize f a ^ 4 * (4 * (2 * inSize f a + 4) + 5) +
                    16 * inSize f a ^ 4 + 7) + 2) +
                    (4 * (inSize f a + 1) + inSize f a ^ 4 + 16 * inSize f a ^ 4 + 4) + 1) + 2) ^ Ks := by
              refine (hKs f a sGens aGens cosets theta).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ Ks))
              have hs' : sGens.length ≤ (inSize f a + 2) * (2 * inSize f a) + inSize f a * (2 * inSize f a) := by
                refine hs_len.trans ?_
                exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hn_X 2) (Nat.mul_le_mul_left 2 hn_X))
                  (Nat.mul_le_mul hn_X (Nat.mul_le_mul_left 2 hn_X))
              have ha' : aGens.length ≤ (inSize f a + 2) * (2 * inSize f a) +
                  inSize f a * (2 * inSize f a) + 2 * inSize f a + 1 := by
                refine ha_len.trans ?_
                have h1 := Nat.mul_le_mul (Nat.add_le_add_right hn_X 2) (Nat.mul_le_mul_left 2 hn_X)
                have h2 := Nat.mul_le_mul hn_X (Nat.mul_le_mul_left 2 hn_X)
                omega
              have hcos' : cosets.length ≤ inSize f a := hcos_len.trans hn_X
              omega
            exact (Nat.add_le_add hst_c (Nat.add_le_add hc_c (Nat.add_le_add hm_c ha_c))).trans
              (by dsimp only [Bfn]; omega)
          · rw [if_neg hguard, Prog.cost_pure', add_zero]
            exact (Nat.add_le_add hst_c (Nat.add_le_add hc_c hm_c)).trans (by dsimp only [Bfn]; omega)
  · simp [Bfn]


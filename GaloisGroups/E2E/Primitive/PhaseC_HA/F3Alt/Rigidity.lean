import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.GraphGeometry

set_option autoImplicit false

/-!
# Slice rigidity (Rook(c) / J(c, 2)) and Aut(G_model) rigidity (PhaseC_HA/F3Alt/Rigidity.lean)
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section ModelRigidity

/-! ### Section 4: `Rook(c)` / `J(c, 2)` slice rigidity and global `Aut(Γ_model)` rigidity -/

/-- Off-diagonal Rook graph on `{p : Fin c × Fin c // p.1 ≠ p.2}`. -/
abbrev OffDiag (c : ℕ) := {pr : Fin c × Fin c // pr.1 ≠ pr.2}

def rookAdj (c : ℕ) (x y : OffDiag c) : Prop :=
  (x.1.1 = y.1.1 ∧ x.1.2 ≠ y.1.2) ∨ (x.1.2 = y.1.2 ∧ x.1.1 ≠ y.1.1)

/-- Every automorphism of the off-diagonal Rook graph (`5 ≤ c`) is `(i, j) ↦ (σ i, σ j)` or
`(i, j) ↦ (σ j, σ i)` for a permutation `σ : Perm (Fin c)`. -/
lemma rook_aut_rigidity {c : ℕ} (hc : 5 ≤ c) (φ : Equiv.Perm (OffDiag c))
    (hφ : ∀ x y, rookAdj c (φ x) (φ y) ↔ rookAdj c x y) :
    ∃ (σ : Perm (Fin c)) (flip : Bool), ∀ x : OffDiag c,
      (φ x).1 = if flip then (σ x.1.2, σ x.1.1) else (σ x.1.1, σ x.1.2) := by
  classical
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩; let i2 : Fin c := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have h02 : i0 ≠ i2 := by simp [Fin.ext_iff, i0, i2]
  have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
  let u01 : OffDiag c := ⟨(i0, i1), h01⟩; let u02 : OffDiag c := ⟨(i0, i2), h02⟩
  let tr : Equiv.Perm (OffDiag c) :=
    { toFun := fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩, invFun := fun x => ⟨(x.1.2, x.1.1), x.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have htr : ∀ x y, rookAdj c (tr x) (tr y) ↔ rookAdj c x y := fun _ _ => by
    simp [rookAdj, tr]; tauto
  have hcore : ∀ (ψ : Equiv.Perm (OffDiag c)),
      (∀ x y, rookAdj c (ψ x) (ψ y) ↔ rookAdj c x y) →
      (ψ u02).1.1 = (ψ u01).1.1 →
      ∃ σ : Perm (Fin c), ∀ x : OffDiag c, (ψ x).1 = (σ x.1.1, σ x.1.2) := by
    intro ψ hψ hrow0
    set a := (ψ u01).1.1
    set b := (ψ u01).1.2
    have hab : a ≠ b := (ψ u01).2
    -- Every `(i0, k)` (`k ≠ i0, i1`) has first coord `a` (since it is adjacent to both `u01` and `u02` or equals `u02`).
    have hL : ∀ k : Fin c, (hk : i0 ≠ k) → (ψ ⟨(i0, k), hk⟩).1.1 = a := by
      intro k hk
      by_cases hk1 : k = i1
      · subst hk1; rfl
      · by_cases hk2 : k = i2
        · subst hk2; exact hrow0
        · have hadj1 : rookAdj c (ψ u01) (ψ ⟨(i0, k), hk⟩) := (hψ _ _).2 (Or.inl ⟨rfl, fun h => hk1 h.symm⟩)
          have hadj2 : rookAdj c (ψ u02) (ψ ⟨(i0, k), hk⟩) := (hψ _ _).2 (Or.inl ⟨rfl, fun h => hk2 h.symm⟩)
          have h2ne : (ψ u02).1.2 ≠ b := by
            intro h; apply h12; have : u02 = u01 := ψ.injective (Subtype.ext (Prod.ext hrow0 h))
            exact (congrArg (fun z : OffDiag c => z.1.2) this).symm
          rcases hadj1 with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1.symm
          · rcases hadj2 with ⟨h2, _⟩ | ⟨h2, _⟩
            · exact h2.symm.trans hrow0
            · exact absurd (h2.trans h1.symm) h2ne
    -- Every `(k, i1)` (`k ≠ i0, i1`) has second coord `b` (adjacent to `u01`, NOT adjacent to `u02`).
    have hR : ∀ k : Fin c, (hk : k ≠ i1) → (ψ ⟨(k, i1), hk⟩).1.2 = b := by
      intro k hk
      by_cases hk0 : k = i0
      · subst hk0; rfl
      · have hadj1 : rookAdj c (ψ u01) (ψ ⟨(k, i1), hk⟩) := (hψ _ _).2 (Or.inr ⟨rfl, fun h => hk0 h.symm⟩)
        have hnadj2 : ¬ rookAdj c (ψ u02) (ψ ⟨(k, i1), hk⟩) := by
          rw [hψ]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · exact hk0 h1.symm
          · exact h02 (by have := congrArg id h1; exact absurd h1 h12.symm)
        rcases hadj1 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exfalso; apply hnadj2
          refine Or.inl ⟨hrow0.trans h1, fun he => ?_⟩
          have : u02 = ⟨(k, i1), hk⟩ := ψ.injective (Subtype.ext (Prod.ext (hrow0.trans h1) he))
          exact hk0 (congrArg (fun z : OffDiag c => z.1.1) this).symm
        · exact h1.symm
    -- Define `σ : Fin c → Fin c`: `σ i0 = a`, `σ k = (ψ (i0, k)).2` for `k ≠ i0`.
    let σFun : Fin c → Fin c := fun k => if hk : k = i0 then a else (ψ ⟨(i0, k), Ne.symm hk⟩).1.2
    have hσ0 : σFun i0 = a := by simp [σFun]
    have hσk : ∀ k : Fin c, (hk : i0 ≠ k) → σFun k = (ψ ⟨(i0, k), hk⟩).1.2 := fun k hk => by
      simp [σFun, hk.symm]
    have hσ1 : σFun i1 = b := by rw [hσk i1 h01]
    have hσ_inj : Function.Injective σFun := by
      intro x y hxy
      by_cases hx : x = i0 <;> by_cases hy : y = i0
      · exact hx.trans hy.symm
      · subst hx; rw [hσ0, hσk y (Ne.symm hy)] at hxy
        exact absurd (hL y (Ne.symm hy) |>.trans hxy) (ψ ⟨(i0, y), Ne.symm hy⟩).2
      · subst hy; rw [hσ0, hσk x (Ne.symm hx)] at hxy
        exact absurd (hL x (Ne.symm hx) |>.trans hxy.symm) (ψ ⟨(i0, x), Ne.symm hx⟩).2
      · rw [hσk x (Ne.symm hx), hσk y (Ne.symm hy)] at hxy
        have heq : (ψ ⟨(i0, x), Ne.symm hx⟩) = ψ ⟨(i0, y), Ne.symm hy⟩ :=
          Subtype.ext (Prod.ext ((hL x _).trans (hL y _).symm) hxy)
        exact congrArg (fun z : OffDiag c => z.1.2) (ψ.injective heq)
    let σ : Perm (Fin c) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.1 hσ_inj)
    -- Step 2: for every `k ∉ {i0, i1}`, `(ψ (k, i1)).1 = σ k` (unique `y ∈ Col_b` whose only common nbr with `(a, σ k)` is `(a, b)`).
    have hR_val : ∀ k : Fin c, (hk0 : k ≠ i0) → (hk1 : k ≠ i1) → (ψ ⟨(k, i1), hk1⟩).1 = (σ k, b) := by
      intro k hk0 hk1
      have h2 := hR k hk1
      refine Prod.ext ?_ h2
      by_contra hne
      -- In `Rook(c)`, if `(ψ (k, i1)).1 = r ≠ σ k`, then `(r, σ k)` is a valid OffDiag vertex adjacent to both `ψ (k, i1)` and `ψ (i0, k)`.
      have hr_ne_b : (ψ ⟨(k, i1), hk1⟩).1.1 ≠ b := by rw [← h2]; exact (ψ ⟨(k, i1), hk1⟩).2
      have hr_ne_a : (ψ ⟨(k, i1), hk1⟩).1.1 ≠ a := by
        intro ha; apply hk0
        have : (⟨(k, i1), hk1⟩ : OffDiag c) = u01 := ψ.injective (Subtype.ext (Prod.ext ha h2))
        exact congrArg (fun z : OffDiag c => z.1.1) this
      let w : OffDiag c := ⟨((ψ ⟨(k, i1), hk1⟩).1.1, σ k), hne⟩
      have hw1 : rookAdj c w (ψ ⟨(k, i1), hk1⟩) :=
        Or.inl ⟨rfl, by rw [h2, ← hσ1]; exact σ.injective.ne hk1⟩
      have hw2 : rookAdj c w (ψ ⟨(i0, k), hk0.symm⟩) :=
        Or.inr ⟨by rw [← hσk k hk0.symm]; rfl, by rw [hL k hk0.symm]; exact hr_ne_a⟩
      let z := ψ.symm w
      have hz1 : rookAdj c z ⟨(k, i1), hk1⟩ := (hψ _ _).1 (by simpa [z] using hw1)
      have hz2 : rookAdj c z ⟨(i0, k), hk0.symm⟩ := (hψ _ _).1 (by simpa [z] using hw2)
      -- Any common rook-neighbour of `(k, i1)` and `(i0, k)` MUST be `(i0, i1) = u01`!
      have hzu : z = u01 := by
        rcases hz1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hz2 with ⟨h2, _⟩ | ⟨h2, _⟩
        · exact absurd (h1.symm.trans h2) hk0
        · exact absurd (h1.trans h2.symm) z.2
        · exact Subtype.ext (Prod.ext h2 h1)
        · exact absurd (h1.symm.trans h2) hk1.symm
      have : w = ψ u01 := by rw [← hzu]; simp [z]
      exact hr_ne_a (by simpa [w] using congrArg (fun t : OffDiag c => t.1.1) this)
    -- Step 3: for every `i ≠ j` with `i ≠ i0, i ≠ i1, j ≠ i0, j ≠ i1`, `(ψ (i, j))` is adjacent to `(σ i, b)` and `(a, σ j)`!
    have hmid : ∀ (i j : Fin c) (hij : i ≠ j), i ≠ i0 → i ≠ i1 → j ≠ i0 → j ≠ i1 →
        (ψ ⟨(i, j), hij⟩).1 = (σ i, σ j) := by
      intro i j hij hi0 hi1 hj0 hj1
      have h1 : rookAdj c (ψ ⟨(i, j), hij⟩) (ψ ⟨(i, i1), hi1⟩) := (hψ _ _).2 (Or.inl ⟨rfl, hj1⟩)
      have h2 : rookAdj c (ψ ⟨(i, j), hij⟩) (ψ ⟨(i0, j), hj0.symm⟩) := (hψ _ _).2 (Or.inr ⟨rfl, hi0⟩)
      unfold rookAdj at h1 h2
      rw [hR_val i hi0 hi1] at h1
      have hL_j : (ψ ⟨(i0, j), hj0.symm⟩).1 = (a, σ j) := Prod.ext (hL j hj0.symm) (hσk j hj0.symm).symm
      rw [hL_j] at h2
      rcases h1 with ⟨h1a, _⟩ | ⟨h1b, _⟩
      · rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
        · exact absurd (h1a.symm.trans h2a) (by rw [← hσ0]; exact σ.injective.ne hi0)
        · exact Prod.ext h1a h2b
      · rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
        · exfalso
          have : (⟨(i, j), hij⟩ : OffDiag c) = u01 := ψ.injective (Subtype.ext (Prod.ext h2a h1b))
          exact hi0 (congrArg (fun t : OffDiag c => t.1.1) this)
        · exact absurd (h1b.symm.trans h2b) (by rw [← hσ1]; exact σ.injective.ne hj1.symm)
    -- Step 4: deduce the remaining two rows/cols (`i = i1` and `j = i0`) using two distinct elements of `Fin c \ {i0, i1, k}` (`c ≥ 5`).
    have hrow1 : ∀ j : Fin c, (hj : i1 ≠ j) → j ≠ i0 → (ψ ⟨(i1, j), hj⟩).1 = (σ i1, σ j) := by
      intro j hj hj0
      have hcol_j : (ψ ⟨(i1, j), hj⟩).1.2 = σ j := by
        obtain ⟨k, hk0, hk1, hkj⟩ : ∃ k : Fin c, k ≠ i0 ∧ k ≠ i1 ∧ k ≠ j := by
          have hc' : ({i0, i1, j}ᶜ : Finset (Fin c)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro he
            have := congrArg Finset.card he; rw [Finset.card_compl, Finset.card_empty, Fintype.card_fin] at this
            have hle3 : ({i0, i1, j} : Finset (Fin c)).card ≤ 3 :=
              (Finset.card_insert_le i0 {i1, j}).trans (by have := Finset.card_le_two (a := i1) (b := j); omega)
            omega
          obtain ⟨k, hk⟩ := hc'; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2.1, hk.2.2⟩
        have h1 : rookAdj c (ψ ⟨(i1, j), hj⟩) (ψ ⟨(i0, j), hj0.symm⟩) := (hψ _ _).2 (Or.inr ⟨rfl, h01.symm⟩)
        have h2 : rookAdj c (ψ ⟨(i1, j), hj⟩) (ψ ⟨(k, j), hkj⟩) := (hψ _ _).2 (Or.inr ⟨rfl, hk1.symm⟩)
        unfold rookAdj at h1 h2
        have hL_j : (ψ ⟨(i0, j), hj0.symm⟩).1 = (a, σ j) := Prod.ext (hL j hj0.symm) (hσk j hj0.symm).symm
        rw [hL_j] at h1
        rw [hmid k j hkj hk0 hk1 hj0 hj.symm] at h2
        rcases h1 with ⟨h1a, _⟩ | ⟨h1b, _⟩
        · rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
          · exact absurd (h1a.symm.trans h2a) (by rw [← hσ0]; exact σ.injective.ne hk0.symm)
          · exact h2b
        · exact h1b
      refine Prod.ext ?_ hcol_j
      set x0 := σ.symm (ψ ⟨(i1, j), hj⟩).1.1
      have hx0_eq : (ψ ⟨(i1, j), hj⟩).1.1 = σ x0 := (σ.apply_symm_apply _).symm
      by_contra hne
      have hx1 : x0 ≠ i1 := fun h => hne (by rw [hx0_eq, h])
      have hxj : x0 ≠ j := fun h => (ψ ⟨(i1, j), hj⟩).2 (by rw [hx0_eq, hcol_j, h])
      by_cases hx0 : x0 = i0
      · rw [hx0] at hx0_eq
        have heq : ψ ⟨(i1, j), hj⟩ = ψ ⟨(i0, j), hj0.symm⟩ :=
          Subtype.ext (Prod.ext (by rw [hx0_eq, show σ i0 = a from hσ0, hL j hj0.symm])
            (by rw [hcol_j, show σ j = _ from hσk j hj0.symm]))
        exact h01.symm (congrArg (fun t : OffDiag c => t.1.1) (ψ.injective heq))
      · have heq : ψ ⟨(i1, j), hj⟩ = ψ ⟨(x0, j), hxj⟩ :=
          Subtype.ext (Prod.ext (by rw [hx0_eq, hmid x0 j hxj hx0 hx1 hj0 hj.symm])
            (by rw [hcol_j, hmid x0 j hxj hx0 hx1 hj0 hj.symm]))
        exact hx1 (congrArg (fun t : OffDiag c => t.1.1) (ψ.injective heq)).symm
    have hne_j0 : ∀ (i j : Fin c) (hij : i ≠ j), j ≠ i0 → (ψ ⟨(i, j), hij⟩).1 = (σ i, σ j) := by
      intro i j hij hj0
      by_cases hi0 : i = i0
      · subst hi0; exact Prod.ext ((hL j hij).trans hσ0.symm) (hσk j hij).symm
      · by_cases hi1 : i = i1
        · subst hi1; exact hrow1 j hij hj0
        · by_cases hj1 : j = i1
          · subst hj1; exact (hR_val i hi0 hi1).trans (Prod.ext rfl hσ1.symm)
          · exact hmid i j hij hi0 hi1 hj0 hj1
    refine ⟨σ, fun ⟨⟨i, j⟩, hij⟩ => ?_⟩
    by_cases hj0 : j ≠ i0
    · exact hne_j0 i j hij hj0
    · push Not at hj0; subst hj0
      have hcard : ({i0, i}ᶜ : Finset (Fin c)).card ≥ 2 := by
        rw [Finset.card_compl, Finset.card_pair hij.symm, Fintype.card_fin]; omega
      obtain ⟨k₁, hk₁, k₂, hk₂, hk12⟩ := Finset.one_lt_card.1 hcard
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk₁ hk₂
      have h1 : rookAdj c (ψ ⟨(i, i0), hij⟩) (ψ ⟨(i, k₁), Ne.symm hk₁.2⟩) := (hψ _ _).2 (Or.inl ⟨rfl, Ne.symm hk₁.1⟩)
      have h2 : rookAdj c (ψ ⟨(i, i0), hij⟩) (ψ ⟨(i, k₂), Ne.symm hk₂.2⟩) := (hψ _ _).2 (Or.inl ⟨rfl, Ne.symm hk₂.1⟩)
      unfold rookAdj at h1 h2
      rw [hne_j0 i k₁ (Ne.symm hk₁.2) hk₁.1] at h1
      rw [hne_j0 i k₂ (Ne.symm hk₂.2) hk₂.1] at h2
      have hfst : (ψ ⟨(i, i0), hij⟩).1.1 = σ i := by
        rcases h1 with ⟨h1a, _⟩ | ⟨h1b, _⟩
        · exact h1a
        · rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
          · exact h2a
          · exact absurd (h1b.symm.trans h2b) (σ.injective.ne hk12)
      refine Prod.ext hfst ?_
      set y0 := σ.symm (ψ ⟨(i, i0), hij⟩).1.2
      have hy0_eq : (ψ ⟨(i, i0), hij⟩).1.2 = σ y0 := (σ.apply_symm_apply _).symm
      by_contra hne
      have hy0 : y0 ≠ i0 := fun h => hne (by rw [hy0_eq, h])
      have hyi : i ≠ y0 := fun h => (ψ ⟨(i, i0), hij⟩).2 (by rw [hfst, hy0_eq, h])
      have heq : ψ ⟨(i, i0), hij⟩ = ψ ⟨(i, y0), hyi⟩ :=
        Subtype.ext (Prod.ext (by rw [hfst, hne_j0 i y0 hyi hy0]) (by rw [hy0_eq, hne_j0 i y0 hyi hy0]))
      exact hy0 (congrArg (fun t : OffDiag c => t.1.2) (ψ.injective heq)).symm
  -- Apply `hcore` to `φ` or `tr * φ`.
  have hadj0 : rookAdj c (φ u01) (φ u02) := (hφ _ _).2 (Or.inl ⟨rfl, h12⟩)
  rcases hadj0 with ⟨h1, _⟩ | ⟨h2, _⟩
  · obtain ⟨σ, hσ⟩ := hcore φ hφ h1.symm
    exact ⟨σ, false, fun x => by simpa using hσ x⟩
  · obtain ⟨σ, hσ⟩ := hcore (tr * φ) (fun x y => (htr _ _).trans (hφ x y)) (by simpa [tr] using h2.symm)
    refine ⟨σ, true, fun x => ?_⟩
    have hx := hσ x; simp only [Equiv.Perm.mul_apply, tr, ↓reduceIte] at hx
    exact Prod.ext (congrArg Prod.snd hx) (congrArg Prod.fst hx)

private lemma mem_genW2Tensor_iff {p c b : ℕ} {OB : List (Fin b → ZMod p)}
    (z : Fin (altDim p c * b) → ZMod p) :
    z ∈ genW2Tensor p c b OB ↔
      ∃ w ∈ OB, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w := by
  simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨w, hw, a₁, a₂, h⟩; split_ifs at h with h12
    · exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩
  · rintro ⟨w, hw, a₁, a₂, h12, rfl⟩; exact ⟨w, hw, a₁, a₂, by simp [h12]⟩

private lemma modelGraph_adj_iff_sub_mem {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0) (a d : Fin (altDim p c * b) → ZMod p) :
    gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB))
      (zvecEquivFin p (altDim p c * b) hp a) (zvecEquivFin p (altDim p c * b) hp d) = true ↔
      d - a ∈ genW2Tensor p c b OB := by
  have hW_neg : ∀ z, z ∈ genW2Tensor p c b OB → -z ∈ genW2Tensor p c b OB := fun z hz => by
    obtain ⟨w, hw, a₁, a₂, h12, rfl⟩ := (mem_genW2Tensor_iff z).1 hz
    exact (mem_genW2Tensor_iff _).2 ⟨w, hw, a₂, a₁, h12.symm, (tensorVec_rootVecA_neg a₁ a₂ w).symm⟩
  rw [modelGraphOfGenList_adj_iff]
  simp only [Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact h1
    · simpa [neg_sub] using hW_neg _ h2
  · intro h1; refine ⟨fun h => ?_, Or.inl h1⟩
    subst h; rw [sub_self] at h1
    obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (mem_genW2Tensor_iff 0).1 h1
    exact tensorVec_rootVecA_ne_zero (by omega) hb h12 (hOB0 w hw) heq.symm

/-- Slice-action rigidity for `Aut(Γ_model)_0`: every automorphism `ψ` fixing `0` maps each
slice `S_{±w}` onto some slice `S_{±w'}` via a permutation `σ ∈ S_c` (`w' ∈ OB ∨ -w' ∈ OB`). -/
private lemma aut_model_slice_action {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b + 3 < c) {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (ψ : Perm (Fin (p ^ (altDim p c * b))))
    (hψ0 : ψ (zvecEquivFin p (altDim p c * b) hp 0) = zvecEquivFin p (altDim p c * b) hp 0)
    (hψ : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ x) (ψ y) =
                 gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y)
    (w : Fin b → ZMod p) (hw : w ∈ OB) :
    ∃ (σ : Perm (Fin c)) (w' : Fin b → ZMod p), (w' ∈ OB ∨ -w' ∈ OB) ∧
      ∀ i j : Fin c, i ≠ j →
        (zvecEquivFin p (altDim p c * b) hp).symm (ψ (zvecEquivFin p (altDim p c * b) hp
          (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w' := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let Γ := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  have hmem_W := mem_genW2Tensor_iff (p := p) (c := c) (b := b) (OB := OB)
  have hadj_iff := modelGraph_adj_iff_sub_mem hp hc hb hOB0
  have hhv_model : ∀ {i j k l : Fin c} (_ : i ≠ j) (_ : k ≠ l) {w₁ w₂ : Fin b → ZMod p}
      (_ : w₁ ∈ OB) (_ : w₂ ∈ OB),
      heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c i j) w₁))
        (e (tensorVec p (altDim p c) b (rootVecA p c k l) w₂)) = true ↔
        ∃ t : Fin c, t ≠ i ∧ t ≠ j ∧
          (tensorVec p (altDim p c) b (rootVecA p c k l) w₂ =
            tensorVec p (altDim p c) b (rootVecA p c i t) w₁ ∨
           tensorVec p (altDim p c) b (rootVecA p c k l) w₂ =
            tensorVec p (altDim p c) b (rootVecA p c t j) w₁) := by
    intro i j k l hij hkl w₁ w₂ hw₁ hw₂
    have h := heavyAdj_model_iff hp hc hb hpb hOB0 hij hkl hw₁ hw₂
    dsimp only at h; exact h
  let G : (Fin m → ZMod p) → (Fin m → ZMod p) := fun v => e.symm (ψ (e v))
  have hψ0' : ψ (e 0) = e 0 := hψ0
  have hψ' : ∀ x y, gAdj Γ (ψ x) (ψ y) = gAdj Γ x y := hψ
  have hG0 : G 0 = 0 := by dsimp only [G]; rw [hψ0', Equiv.symm_apply_apply]
  have hG_adj : ∀ a d, gAdj Γ (e (G a)) (e (G d)) = gAdj Γ (e a) (e d) := fun a d => by
    dsimp only [G]; rw [e.apply_symm_apply, e.apply_symm_apply]; exact hψ' (e a) (e d)
  have hG_heavy : ∀ u v : Fin Γ.N, heavyAdj Γ (e 0) c (ψ u) (ψ v) = heavyAdj Γ (e 0) c u v := by
    intro u v
    dsimp only [heavyAdj]
    have h1 : gAdj Γ (e 0) (ψ u) = gAdj Γ (e 0) u := by
      conv_lhs => rw [← hψ0']
      exact hψ' (e 0) u
    have h2 : gAdj Γ (e 0) (ψ v) = gAdj Γ (e 0) v := by
      conv_lhs => rw [← hψ0']
      exact hψ' (e 0) v
    have h3 : gAdj Γ (ψ u) (ψ v) = gAdj Γ u v := hψ' u v
    have hbij : ((commonNbrs Γ (ψ u) (ψ v)).filter fun z => gAdj Γ (e 0) z).length =
        ((commonNbrs Γ u v).filter fun z => gAdj Γ (e 0) z).length := by
      let e0 : Fin Γ.N := e 0
      let ψΓ : Perm (Fin Γ.N) := ψ
      have hψΓ : ∀ x y : Fin Γ.N, gAdj Γ (ψΓ x) (ψΓ y) = gAdj Γ x y := hψ'
      have hψΓ0 : ψΓ e0 = e0 := hψ0'
      have hcard_f : ∀ (a d : Fin Γ.N),
          ((commonNbrs Γ a d).filter fun z => gAdj Γ e0 z).length =
            (Finset.univ.filter fun z : Fin Γ.N =>
              gAdj Γ a z = true ∧ gAdj Γ d z = true ∧ gAdj Γ e0 z = true).card := fun a d => by
        unfold commonNbrs
        rw [← List.toFinset_card_of_nodup (((List.nodup_finRange Γ.N).filter _).filter _)]
        refine congrArg Finset.card (Finset.ext fun z => ?_)
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          Bool.and_eq_true, Finset.mem_filter, Finset.mem_univ, and_assoc]
      refine (hcard_f (ψΓ u) (ψΓ v)).trans ((Finset.card_bij (fun z _ => ψΓ.symm z) ?_
        (fun _ _ _ _ h => ψΓ.symm.injective h) ?_).trans (hcard_f u v).symm)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [← hψΓ u (ψΓ.symm z), ← hψΓ v (ψΓ.symm z), ← hψΓ e0 (ψΓ.symm z), hψΓ0, ψΓ.apply_symm_apply]; exact hz
      · intro z hz; refine ⟨ψΓ z, ?_, ψΓ.symm_apply_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hψΓ, hψΓ, ← hψΓ0, hψΓ]; exact hz
    rw [h1, h2, h3, hbij]
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have himg01 : G (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w) ∈ genW2Tensor p c b OB := by
    rw [← sub_zero (G _), ← hadj_iff, ← hG0, hG_adj, hadj_iff, sub_zero]
    exact (hmem_W _).2 ⟨w, hw, i0, i1, h01, rfl⟩
  obtain ⟨w', hw', a0, b0, hab0, hG01⟩ := (hmem_W _).1 himg01
  have hstep : ∀ (u₁ u₂ : Fin m → ZMod p),
      (∃ a₁ a₂, a₁ ≠ a₂ ∧ G u₁ = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w') →
      u₁ ∈ genW2Tensor p c b OB → u₂ ∈ genW2Tensor p c b OB →
      heavyAdj Γ (e 0) c (e u₁) (e u₂) = true →
      ∃ b₁ b₂, b₁ ≠ b₂ ∧ G u₂ = tensorVec p (altDim p c) b (rootVecA p c b₁ b₂) w' := by
    rintro u₁ u₂ ⟨a₁, a₂, ha12, hGu₁⟩ hu₁ hu₂ hhv
    have hGu₂_mem : G u₂ ∈ genW2Tensor p c b OB := by
      rw [← sub_zero (G u₂), ← hadj_iff, ← hG0, hG_adj, hadj_iff, sub_zero]; exact hu₂
    obtain ⟨w₂, hw₂, c₁, c₂, hc12, hGu₂⟩ := (hmem_W _).1 hGu₂_mem
    have hhv' : heavyAdj Γ (e 0) c (e (G u₁)) (e (G u₂)) = true := by
      simpa [G, e.apply_symm_apply] using (hG_heavy (e u₁) (e u₂)).trans hhv
    rw [hGu₁, hGu₂, hhv_model ha12 hc12 hw' hw₂] at hhv'
    obtain ⟨t, hta1, hta2, hL | hR⟩ := hhv'
    · exact ⟨a₁, t, hta1.symm, hGu₂.trans hL⟩
    · exact ⟨t, a₂, hta2, hGu₂.trans hR⟩
  have hin_slice : ∀ (i j : Fin c), i ≠ j →
      ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧
        G (tensorVec p (altDim p c) b (rootVecA p c i j) w) =
          tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w' := by
    have hhv_edge : ∀ (x y z : Fin c) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z),
        heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c x y) w))
          (e (tensorVec p (altDim p c) b (rootVecA p c x z) w)) = true := fun x y z hxy hxz hyz => by
      rw [hhv_model hxy hxz hw hw]
      exact ⟨z, hxz.symm, hyz.symm, Or.inl rfl⟩
    have hhv_edgeR : ∀ (x y z : Fin c) (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z),
        heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c x y) w))
          (e (tensorVec p (altDim p c) b (rootVecA p c z y) w)) = true := fun x y z hxy hzy hxz => by
      rw [hhv_model hxy hzy hw hw]
      exact ⟨z, hxz.symm, hzy, Or.inr rfl⟩
    have h0j : ∀ j : Fin c, i0 ≠ j → ∃ a₁ a₂, a₁ ≠ a₂ ∧
        G (tensorVec p (altDim p c) b (rootVecA p c i0 j) w) =
          tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w' := fun j hj => by
      by_cases hj1 : j = i1
      · subst hj1; exact ⟨a0, b0, hab0, hG01⟩
      · exact hstep _ _ ⟨a0, b0, hab0, hG01⟩ ((hmem_W _).2 ⟨w, hw, i0, i1, h01, rfl⟩)
          ((hmem_W _).2 ⟨w, hw, i0, j, hj, rfl⟩) (hhv_edge i0 i1 j h01 hj (Ne.symm hj1))
    intro i j hij
    by_cases hi0 : i = i0
    · subst hi0; exact h0j j hij
    · by_cases hj0 : j = i0
      · subst hj0
        obtain ⟨k, hk0, hki⟩ : ∃ k : Fin c, k ≠ i0 ∧ k ≠ i := by
          have : ({i0, i}ᶜ : Finset (Fin c)).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro he
            have := congrArg Finset.card he
            rw [Finset.card_compl, Finset.card_empty, Finset.card_pair (Ne.symm hi0), Fintype.card_fin] at this
            omega
          obtain ⟨k, hk⟩ := this; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact ⟨k, hk.1, hk.2⟩
        have h1 := h0j k hk0.symm
        have h2 := hstep _ _ h1 ((hmem_W _).2 ⟨w, hw, i0, k, hk0.symm, rfl⟩)
          ((hmem_W _).2 ⟨w, hw, i, k, hki.symm, rfl⟩) (hhv_edgeR i0 k i hk0.symm hki.symm (Ne.symm hi0))
        exact hstep _ _ h2 ((hmem_W _).2 ⟨w, hw, i, k, hki.symm, rfl⟩)
          ((hmem_W _).2 ⟨w, hw, i, i0, hij, rfl⟩) (hhv_edge i k i0 hki.symm hij hk0)
      · exact hstep _ _ (h0j j (Ne.symm hj0)) ((hmem_W _).2 ⟨w, hw, i0, j, Ne.symm hj0, rfl⟩)
          ((hmem_W _).2 ⟨w, hw, i, j, hij, rfl⟩) (hhv_edgeR i0 j i (Ne.symm hj0) hij (Ne.symm hi0))
  by_cases hp2 : p = 2
  · have hw_neg_eq : ∀ x : Fin b → ZMod p, -x = x := fun x => by
      funext k; subst hp2; exact CharTwo.neg_eq (x k)
    have hpair_of : ∀ S : {T : Finset (Fin c) // T.card = 2},
        ∃ i j : Fin c, i ≠ j ∧ S.1 = {i, j} := fun S => Finset.card_eq_two.1 S.2
    let vecOfJ2 : {T : Finset (Fin c) // T.card = 2} → Fin m → ZMod p := fun S =>
      let i := (hpair_of S).choose; let j := (hpair_of S).choose_spec.choose
      tensorVec p (altDim p c) b (rootVecA p c i j) w
    have hpair_ten_eq : ∀ (x₁ x₂ y₁ y₂ : Fin c) (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
        (w₀ : Fin b → ZMod p) (hw₀ : w₀ ≠ 0),
        ({x₁, x₂} : Finset (Fin c)) = {y₁, y₂} →
        tensorVec p (altDim p c) b (rootVecA p c x₁ x₂) w₀ =
          tensorVec p (altDim p c) b (rootVecA p c y₁ y₂) w₀ := by
      intro x₁ x₂ y₁ y₂ hx hy w₀ hw₀ hpe
      have h1 : x₁ = y₁ ∨ x₁ = y₂ := by
        have : x₁ ∈ ({y₁, y₂} : Finset (Fin c)) := by rw [← hpe]; simp
        simpa using this
      have h2 : x₂ = y₁ ∨ x₂ = y₂ := by
        have : x₂ ∈ ({y₁, y₂} : Finset (Fin c)) := by rw [← hpe]; simp
        simpa using this
      rw [tensorVec_rootVecA_eq_iff (by omega) hb hx hy hw₀ hw₀]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hx
      · exact Or.inl ⟨h1, h2, rfl⟩
      · exact Or.inr ⟨h1, h2, (hw_neg_eq w₀).symm⟩
      · exact absurd (h1.trans h2.symm) hx
    have hvecOfJ2 : ∀ (S : {T : Finset (Fin c) // T.card = 2}) (i j : Fin c),
        i ≠ j → S.1 = {i, j} → vecOfJ2 S = tensorVec p (altDim p c) b (rootVecA p c i j) w := by
      intro S i j hij hS
      dsimp only [vecOfJ2]
      exact hpair_ten_eq _ _ i j (hpair_of S).choose_spec.choose_spec.1 hij w (hOB0 w hw)
        ((hpair_of S).choose_spec.choose_spec.2.symm.trans hS)
    have hex_J2 : ∀ S : {T : Finset (Fin c) // T.card = 2},
        ∃! T : {T : Finset (Fin c) // T.card = 2},
          G (vecOfJ2 S) = tensorVec p (altDim p c) b (rootVecA p c (hpair_of T).choose (hpair_of T).choose_spec.choose) w' := by
      intro S
      obtain ⟨i, j, hij, hS⟩ := hpair_of S
      rw [hvecOfJ2 S i j hij hS]
      obtain ⟨a₁, a₂, ha12, hGij⟩ := hin_slice i j hij
      refine ⟨⟨{a₁, a₂}, Finset.card_pair ha12⟩, ?_, ?_⟩
      · rw [hGij]
        exact hpair_ten_eq a₁ a₂ _ _ ha12
          (hpair_of ⟨{a₁, a₂}, Finset.card_pair ha12⟩).choose_spec.choose_spec.1 w' (hOB0 w' hw')
          (hpair_of ⟨{a₁, a₂}, Finset.card_pair ha12⟩).choose_spec.choose_spec.2
      · intro T' hT'
        have hx12 := (hpair_of T').choose_spec.choose_spec.1
        have hTx := (hpair_of T').choose_spec.choose_spec.2
        rw [hGij] at hT'
        rcases (tensorVec_rootVecA_eq_iff (by omega) hb ha12 hx12 (hOB0 w' hw') (hOB0 w' hw')).1 hT' with
          ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        · exact Subtype.ext (hTx.trans (congrArg₂ (fun a b => ({a, b} : Finset (Fin c))) h1.symm h2.symm))
        · exact Subtype.ext (hTx.trans ((congrArg₂ (fun a b => ({a, b} : Finset (Fin c))) h2.symm h1.symm).trans (Finset.pair_comm a₂ a₁)))
    let φJFun : {T : Finset (Fin c) // T.card = 2} → {T : Finset (Fin c) // T.card = 2} :=
      fun S => (hex_J2 S).choose
    have hφJ_spec : ∀ S i j (hij : i ≠ j), S.1 = {i, j} →
        ∀ a₁ a₂ (ha12 : a₁ ≠ a₂), (φJFun S).1 = {a₁, a₂} →
          G (tensorVec p (altDim p c) b (rootVecA p c i j) w) =
            tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w' := by
      intro S i j hij hS a₁ a₂ ha12 hT
      have hs : G (vecOfJ2 S) = tensorVec p (altDim p c) b
          (rootVecA p c (hpair_of (φJFun S)).choose (hpair_of (φJFun S)).choose_spec.choose) w' :=
        (hex_J2 S).choose_spec.1
      rw [hvecOfJ2 S i j hij hS] at hs
      rw [hs]
      exact hpair_ten_eq _ _ a₁ a₂ (hpair_of (φJFun S)).choose_spec.choose_spec.1 ha12 w' (hOB0 w' hw')
        ((hpair_of (φJFun S)).choose_spec.choose_spec.2.symm.trans hT)
    have hφJ_inj : Function.Injective φJFun := by
      intro S₁ S₂ h12
      obtain ⟨i₁, j₁, h1, hS₁⟩ := hpair_of S₁
      obtain ⟨i₂, j₂, h2, hS₂⟩ := hpair_of S₂
      obtain ⟨a₁, a₂, ha, hT⟩ := hpair_of (φJFun S₁)
      have he1 := hφJ_spec S₁ i₁ j₁ h1 hS₁ a₁ a₂ ha hT
      have he2 := hφJ_spec S₂ i₂ j₂ h2 hS₂ a₁ a₂ ha (h12 ▸ hT)
      have hG_inj : Function.Injective G := e.symm.injective.comp (ψ.injective.comp e.injective)
      have heq := hG_inj (he1.trans he2.symm)
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb h1 h2 (hOB0 w hw) (hOB0 w hw)).1 heq with
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact Subtype.ext (hS₁.trans hS₂.symm)
      · exact Subtype.ext (hS₁.trans ((Finset.pair_comm _ _).trans hS₂.symm))
    let φJEquiv := Equiv.ofBijective φJFun (Finite.injective_iff_bijective.1 hφJ_inj)
    have hJ_adj : ∀ (S₁ S₂ : {T : Finset (Fin c) // T.card = 2}) (w₀ : Fin b → ZMod p) (hw₀ : w₀ ∈ OB),
        ∀ i₁ j₁ (h1 : i₁ ≠ j₁) (hS₁ : S₁.1 = {i₁, j₁}) i₂ j₂ (h2 : i₂ ≠ j₂) (hS₂ : S₂.1 = {i₂, j₂}),
        (johnsonGraph (Fin c) 2).Adj S₁ S₂ ↔
          heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w₀))
            (e (tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₀)) = true := by
      intro S₁ S₂ w₀ hw₀ i₁ j₁ h1 hS₁ i₂ j₂ h2 hS₂
      rw [hhv_model h1 h2 hw₀ hw₀]
      simp only [johnsonGraph_adj_iff, JAdj, S₁.2, S₂.2, true_and]
      rw [show (S₁.1 ∩ S₂.1).card + 1 = 2 ↔ (S₁.1 ∩ S₂.1).card = 1 from by omega]
      rw [hS₁, hS₂]
      constructor
      · intro hcard1
        have hne_set : ({i₁, j₁} : Finset (Fin c)) ≠ {i₂, j₂} := fun h => by
          rw [h, Finset.inter_self, Finset.card_pair h2] at hcard1; omega
        have hne_empty : ({i₁, j₁} ∩ {i₂, j₂} : Finset (Fin c)).Nonempty :=
          Finset.card_pos.1 (by omega)
        obtain ⟨x, hx⟩ := hne_empty
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.1 with hx1 | hx1 <;> rcases hx.2 with hx2 | hx2
        · have heq : i₂ = i₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
          exact ⟨j₂, h2.symm, fun h => hne_set (by simp [h]), Or.inl rfl⟩
        · have heq : j₂ = i₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
          exact ⟨i₂, h2, fun h => hne_set (by simp [h, Finset.pair_comm]),
            Or.inl (by rw [tensorVec_rootVecA_neg, ← tensorVec_neg_right, hw_neg_eq])⟩
        · have heq : i₂ = j₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
          exact ⟨j₂, fun h => hne_set (by simp [h, Finset.pair_comm]), h2.symm,
            Or.inr (by rw [tensorVec_rootVecA_neg, ← tensorVec_neg_right, hw_neg_eq])⟩
        · have heq : j₂ = j₁ := hx2.symm.trans hx1; rw [heq] at h2 hne_set ⊢
          exact ⟨i₂, fun h => hne_set (by simp [h]), h2, Or.inr rfl⟩
      · rintro ⟨t, hti, htj, hL | hR⟩
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 hti.symm (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hL with
            ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
          · rw [hA, hB]
            have : ({i₁, j₁} ∩ {i₁, t} : Finset (Fin c)) = {i₁} := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact rfl; exact rfl; exact absurd h h1.symm; exact absurd h.symm htj,
                     fun h => ⟨Or.inl h, Or.inl h⟩⟩
            rw [this, Finset.card_singleton]
          · rw [hA, hB]
            have : ({i₁, j₁} ∩ {t, i₁} : Finset (Fin c)) = {i₁} := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact rfl; exact rfl; exact absurd h.symm htj; exact absurd h h1.symm,
                     fun h => ⟨Or.inl h, Or.inr h⟩⟩
            rw [this, Finset.card_singleton]
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 htj (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hR with
            ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
          · rw [hA, hB]
            have : ({i₁, j₁} ∩ {t, j₁} : Finset (Fin c)) = {j₁} := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact absurd h.symm hti; exact absurd h h1; exact rfl; exact rfl,
                     fun h => ⟨Or.inr h, Or.inr h⟩⟩
            rw [this, Finset.card_singleton]
          · rw [hA, hB]
            have : ({i₁, j₁} ∩ {j₁, t} : Finset (Fin c)) = {j₁} := by
              ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨hL, hR⟩ => by rcases hL with rfl | rfl <;> rcases hR with h | h; exact absurd h h1; exact absurd h.symm hti; exact rfl; exact rfl,
                     fun h => ⟨Or.inr h, Or.inl h⟩⟩
            rw [this, Finset.card_singleton]
    let φIso : johnsonGraph (Fin c) 2 ≃g johnsonGraph (Fin c) 2 :=
      { toEquiv := φJEquiv
        map_rel_iff' := fun {S₁ S₂} => by
          obtain ⟨i₁, j₁, h1, hS₁⟩ := hpair_of S₁
          obtain ⟨i₂, j₂, h2, hS₂⟩ := hpair_of S₂
          obtain ⟨a₁, b₁, ha1, hT₁⟩ := hpair_of (φJFun S₁)
          obtain ⟨a₂, b₂, ha2, hT₂⟩ := hpair_of (φJFun S₂)
          change (johnsonGraph (Fin c) 2).Adj (φJFun S₁) (φJFun S₂) ↔ (johnsonGraph (Fin c) 2).Adj S₁ S₂
          rw [hJ_adj (φJFun S₁) (φJFun S₂) w' hw' a₁ b₁ ha1 hT₁ a₂ b₂ ha2 hT₂,
            hJ_adj S₁ S₂ w hw i₁ j₁ h1 hS₁ i₂ j₂ h2 hS₂,
            ← hφJ_spec S₁ i₁ j₁ h1 hS₁ a₁ b₁ ha1 hT₁, ← hφJ_spec S₂ i₂ j₂ h2 hS₂ a₂ b₂ ha2 hT₂]
          simpa [G, e.apply_symm_apply] using
            congrArg (· = true) (hG_heavy (e (tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w))
              (e (tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w))) }
    obtain ⟨σ, hσ⟩ := whitneyLineGraph_proved c (by omega) φIso
    refine ⟨σ, w', Or.inl hw', fun i j hij => ?_⟩
    let S : {T : Finset (Fin c) // T.card = 2} := ⟨{i, j}, Finset.card_pair hij⟩
    have hT : (φJFun S).1 = {σ i, σ j} := by
      have := hσ S; simpa [φIso, φJEquiv, S] using this
    exact hφJ_spec S i j hij rfl (σ i) (σ j) (σ.injective.ne hij) hT
  · -- `p ≥ 3`: `w' ≠ -w'`, so `S_{±w} ≃ OffDiag c` with `heavyAdj ↔ rookAdj`!
    have hp3 : 3 ≤ p := by omega
    have h2ne0 : (2 : ZMod p) ≠ 0 := by
      intro h; have := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h)
      have := Nat.le_of_dvd (by norm_num) this; omega
    have hne_neg : ∀ u : Fin b → ZMod p, u ≠ 0 → u ≠ -u := fun u hu h => by
      have h2u : (2 : ZMod p) • u = 0 := by
        funext k; have := congrFun h k; simp only [Pi.neg_apply] at this
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; linear_combination this
      exact hu (by funext k; have := congrFun h2u k; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
                   exact (mul_eq_zero.1 this).resolve_left h2ne0)
    have hex_OD : ∀ x : OffDiag c, ∃! y : OffDiag c,
        G (tensorVec p (altDim p c) b (rootVecA p c x.1.1 x.1.2) w) =
          tensorVec p (altDim p c) b (rootVecA p c y.1.1 y.1.2) w' := by
      intro ⟨⟨i, j⟩, hij⟩
      obtain ⟨a₁, a₂, ha12, hGij⟩ := hin_slice i j hij
      refine ⟨⟨(a₁, a₂), ha12⟩, hGij, fun ⟨⟨b₁, b₂⟩, hb12⟩ h => ?_⟩
      rw [hGij] at h
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb ha12 hb12 (hOB0 w' hw') (hOB0 w' hw')).1 h with
        ⟨rfl, rfl, _⟩ | ⟨_, _, hneg⟩
      · rfl
      · exact absurd hneg (hne_neg w' (hOB0 w' hw'))
    let φOFun : OffDiag c → OffDiag c := fun x => (hex_OD x).choose
    have hφO_spec : ∀ x : OffDiag c,
        G (tensorVec p (altDim p c) b (rootVecA p c x.1.1 x.1.2) w) =
          tensorVec p (altDim p c) b (rootVecA p c (φOFun x).1.1 (φOFun x).1.2) w' :=
      fun x => (hex_OD x).choose_spec.1
    have hφO_inj : Function.Injective φOFun := by
      intro x₁ x₂ h12
      have hG_inj : Function.Injective G := e.symm.injective.comp (ψ.injective.comp e.injective)
      have heq := hG_inj ((hφO_spec x₁).trans (by rw [h12, ← hφO_spec x₂]))
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb x₁.2 x₂.2 (hOB0 w hw) (hOB0 w hw)).1 heq with
        ⟨h1, h2, _⟩ | ⟨_, _, hneg⟩
      · exact Subtype.ext (Prod.ext h1 h2)
      · exact absurd hneg (hne_neg w (hOB0 w hw))
    let φO : Equiv.Perm (OffDiag c) := Equiv.ofBijective φOFun (Finite.injective_iff_bijective.1 hφO_inj)
    have hR_adj : ∀ (x y : OffDiag c) (w₀ : Fin b → ZMod p) (hw₀ : w₀ ∈ OB),
        rookAdj c x y ↔
          heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c x.1.1 x.1.2) w₀))
            (e (tensorVec p (altDim p c) b (rootVecA p c y.1.1 y.1.2) w₀)) = true := by
      intro ⟨⟨i₁, j₁⟩, h1⟩ ⟨⟨i₂, j₂⟩, h2⟩ w₀ hw₀
      rw [hhv_model h1 h2 hw₀ hw₀]
      constructor
      · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
        · exact ⟨j₂, h2.symm, hj.symm, Or.inl rfl⟩
        · exact ⟨i₂, hi.symm, h2, Or.inr rfl⟩
      · rintro ⟨t, hti, htj, hL | hR⟩
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 hti.symm (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hL with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hneg⟩
          · exact Or.inl ⟨rfl, htj.symm⟩
          · exact absurd hneg (hne_neg w₀ (hOB0 w₀ hw₀))
        · rcases (tensorVec_rootVecA_eq_iff (by omega) hb h2 htj (hOB0 w₀ hw₀) (hOB0 w₀ hw₀)).1 hR with
            ⟨rfl, rfl, _⟩ | ⟨_, _, hneg⟩
          · exact Or.inr ⟨rfl, hti.symm⟩
          · exact absurd hneg (hne_neg w₀ (hOB0 w₀ hw₀))
    have hφO_adj : ∀ x y, rookAdj c (φO x) (φO y) ↔ rookAdj c x y := fun x y => by
      rw [hR_adj (φO x) (φO y) w' hw', hR_adj x y w hw]
      change heavyAdj Γ (e 0) c (e (tensorVec p (altDim p c) b (rootVecA p c (φOFun x).1.1 (φOFun x).1.2) w'))
        (e (tensorVec p (altDim p c) b (rootVecA p c (φOFun y).1.1 (φOFun y).1.2) w')) = true ↔ _
      rw [← hφO_spec x, ← hφO_spec y]
      simpa [G, e.apply_symm_apply] using
        congrArg (· = true) (hG_heavy (e (tensorVec p (altDim p c) b (rootVecA p c x.1.1 x.1.2) w))
          (e (tensorVec p (altDim p c) b (rootVecA p c y.1.1 y.1.2) w)))
    obtain ⟨σ, flip, hσ⟩ := rook_aut_rigidity (by omega) φO hφO_adj
    cases flip with
    | false =>
      refine ⟨σ, w', Or.inl hw', fun i j hij => ?_⟩
      have hx := hσ ⟨(i, j), hij⟩; simp only [Bool.false_eq_true, ↓reduceIte] at hx
      have h1 : e.symm (ψ (e (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
          tensorVec p (altDim p c) b (rootVecA p c (φO ⟨(i, j), hij⟩).1.1 (φO ⟨(i, j), hij⟩).1.2) w' :=
        hφO_spec ⟨(i, j), hij⟩
      rw [h1, hx]
    | true =>
      refine ⟨σ, -w', Or.inr (by simpa using hw'), fun i j hij => ?_⟩
      have hx := hσ ⟨(i, j), hij⟩; simp only [↓reduceIte] at hx
      have h1 : e.symm (ψ (e (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
          tensorVec p (altDim p c) b (rootVecA p c (φO ⟨(i, j), hij⟩).1.1 (φO ⟨(i, j), hij⟩).1.2) w' :=
        hφO_spec ⟨(i, j), hij⟩
      rw [h1, hx]; exact (tensorVec_rootVecA_neg_neg (σ j) (σ i) w').symm

/-- `Aut(Γ_model)_0` linearity and slice-action decomposition (`10 ≤ c`, `p^b + 3 < c`, `OB` spanning `B`):
every automorphism `φ` of `Γ_model` fixing `0` is `ZMod p`-linear and acts on each slice `S_{±w}`
as `r_{ij} ⊗ w ↦ r_{σ_w(i), σ_w(j)} ⊗ (ε_w w')` (`σ_w ∈ S_c`, `w' ∈ OB`). -/
theorem aut_model_linear {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b + 3 < c) {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (hOBspan : Submodule.span (ZMod p) (OB.toFinset : Set (Fin b → ZMod p)) = ⊤)
    (φ : Perm (Fin (p ^ (altDim p c * b))))
    (hφ0 : φ (zvecEquivFin p (altDim p c * b) hp 0) = zvecEquivFin p (altDim p c * b) hp 0)
    (hφ : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ x) (φ y) =
                 gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y) :
    let m := altDim p c * b
    let e := zvecEquivFin p m hp
    let F : (Fin m → ZMod p) → (Fin m → ZMod p) := fun v => e.symm (φ (e v))
    (∀ u v, F (u + v) = F u + F v) ∧
    (∀ w ∈ OB, ∃ (σ : Perm (Fin c)) (w' : Fin b → ZMod p), (w' ∈ OB ∨ -w' ∈ OB) ∧
      ∀ i j : Fin c, i ≠ j →
        F (tensorVec p (altDim p c) b (rootVecA p c i j) w) =
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w') := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let Γ := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  let F : (Fin m → ZMod p) → (Fin m → ZMod p) := fun v => e.symm (φ (e v))
  have hF_bij : Function.Bijective F := e.symm.bijective.comp (φ.bijective.comp e.bijective)
  have hF0 : F 0 = 0 := by dsimp only [F, e, m]; rw [hφ0, Equiv.symm_apply_apply]
  have hmem_W := mem_genW2Tensor_iff (p := p) (c := c) (b := b) (OB := OB)
  have hadj_iff := modelGraph_adj_iff_sub_mem hp hc hb hOB0
  have hslice_action : ∀ (ψ : Perm (Fin (p ^ m))),
      ψ (e 0) = e 0 →
      (∀ x y, gAdj Γ (ψ x) (ψ y) = gAdj Γ x y) →
      ∀ w ∈ OB, ∃ (σ : Perm (Fin c)) (w' : Fin b → ZMod p), (w' ∈ OB ∨ -w' ∈ OB) ∧
        ∀ i j : Fin c, i ≠ j →
          e.symm (ψ (e (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
            tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w' :=
    fun ψ hψ0 hψ w hw => aut_model_slice_action hp hc hb hpb hOB0 ψ hψ0 hψ w hw
  have htrans_iso : ∀ x : Fin m → ZMod p,
      let ψ_x : Perm (Fin (p ^ m)) :=
        modelTransPerm p m (p ^ m) hp rfl (-F x) * φ * modelTransPerm p m (p ^ m) hp rfl x
      ψ_x (e 0) = e 0 ∧ (∀ a d, gAdj Γ (ψ_x a) (ψ_x d) = gAdj Γ a d) := by
    intro x; dsimp only
    have htr_adj : ∀ (t : Fin m → ZMod p) (a d : Fin (p ^ m)),
        gAdj Γ (modelTransPerm p m (p ^ m) hp rfl t a) (modelTransPerm p m (p ^ m) hp rfl t d) =
          gAdj Γ a d := by
      intro t a d; obtain ⟨av, rfl⟩ := e.surjective a; obtain ⟨dv, rfl⟩ := e.surjective d
      change gAdj Γ (modelTransPerm p m (p ^ m) hp rfl t ((finCongr rfl) (zvecEquivFin p m hp av)))
        (modelTransPerm p m (p ^ m) hp rfl t ((finCongr rfl) (zvecEquivFin p m hp dv))) = gAdj Γ (e av) (e dv)
      rw [modelTransPerm_apply, modelTransPerm_apply]
      change gAdj Γ (e (t + av)) (e (t + dv)) = gAdj Γ (e av) (e dv)
      apply Bool.eq_iff_iff.2; rw [hadj_iff, hadj_iff]; simp
    refine ⟨?_, fun a d => by
      simp only [Equiv.Perm.mul_apply]
      exact (htr_adj (-F x) _ _).trans ((hφ _ _).trans (htr_adj x a d))⟩
    simp only [Equiv.Perm.mul_apply]
    change modelTransPerm p m (p ^ m) hp rfl (-F x) (φ (modelTransPerm p m (p ^ m) hp rfl x ((finCongr rfl) (zvecEquivFin p m hp 0)))) = e 0
    rw [modelTransPerm_apply, add_zero]
    have hFx : φ (e x) = e (F x) := by simp [F]
    change modelTransPerm p m (p ^ m) hp rfl (-F x) (φ (e x)) = e 0
    rw [hFx]
    change modelTransPerm p m (p ^ m) hp rfl (-F x) ((finCongr rfl) (zvecEquivFin p m hp (F x))) = e 0
    rw [modelTransPerm_apply, neg_add_cancel]; rfl
  have hslice_x : ∀ (x : Fin m → ZMod p) (w : Fin b → ZMod p), w ∈ OB →
      ∃ (σ : Perm (Fin c)) (w' : Fin b → ZMod p), (w' ∈ OB ∨ -w' ∈ OB) ∧
        ∀ i j : Fin c, i ≠ j →
          F (x + tensorVec p (altDim p c) b (rootVecA p c i j) w) - F x =
            tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w' := by
    intro x w hw
    obtain ⟨h0, ha⟩ := htrans_iso x
    obtain ⟨σ, w', hw', hact⟩ := hslice_action _ h0 ha w hw
    refine ⟨σ, w', hw', fun i j hij => ?_⟩
    have h1 := hact i j hij
    have hrew : ∀ u : Fin m → ZMod p,
        e.symm ((modelTransPerm p m (p ^ m) hp rfl (-F x) * φ * modelTransPerm p m (p ^ m) hp rfl x) (e u)) =
          F (x + u) - F x := fun u => by
      simp only [Equiv.Perm.mul_apply]
      change e.symm (modelTransPerm p m (p ^ m) hp rfl (-F x) (φ (modelTransPerm p m (p ^ m) hp rfl x ((finCongr rfl) (zvecEquivFin p m hp u))))) = _
      rw [modelTransPerm_apply]
      have : φ (e (x + u)) = e (F (x + u)) := by simp [F]
      change e.symm (modelTransPerm p m (p ^ m) hp rfl (-F x) (φ (e (x + u)))) = _
      rw [this]
      change e.symm (modelTransPerm p m (p ^ m) hp rfl (-F x) ((finCongr rfl) (zvecEquivFin p m hp (F (x + u))))) = _
      rw [modelTransPerm_apply]
      change e.symm (e (-F x + F (x + u))) = F (x + u) - F x
      rw [Equiv.symm_apply_apply]; abel
    rwa [hrew] at h1
  -- Step 3: Shifting `x ↦ x + r_{mn} ⊗ w₂` preserves `Δ_F(x, r_{ij} ⊗ w)` for EVERY `w ∈ OB` and `i ≠ j`!
  have hshift_agree : ∀ (x : Fin m → ZMod p) (w₁ w₂ : Fin b → ZMod p), w₁ ∈ OB → w₂ ∈ OB →
      ∀ (m' n' : Fin c) (hmn : m' ≠ n'),
        let s := tensorVec p (altDim p c) b (rootVecA p c m' n') w₂
        ∀ (σ₁ σ₂ : Perm (Fin c)) (w₁' w₂' : Fin b → ZMod p),
          (w₁' ∈ OB ∨ -w₁' ∈ OB) → (w₂' ∈ OB ∨ -w₂' ∈ OB) →
          (∀ i j, i ≠ j → F (x + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) - F x =
            tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) w₁') →
          (∀ i j, i ≠ j → F (x + s + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) - F (x + s) =
            tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) w₂') →
          (∀ k : Fin c, k ≠ m' → k ≠ n' → σ₂ k = σ₁ k) ∧
          (w₂' = w₁' ∨ (p = 2 ∧ w₂' = -w₁')) := by
    intro x w₁ w₂ hw₁ hw₂ m' n' hmn s σ₁ σ₂ w₁' w₂' hw₁' hw₂' h1 h2
    have hw₁'0 : w₁' ≠ 0 := by rcases hw₁' with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
    have hw₂'0 : w₂' ≠ 0 := by rcases hw₂' with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
    -- Obtain the image of `s` at `x`: `F (x + s) - F x = r_{a₀ b₀} ⊗ ws'`
    obtain ⟨σs, ws', hws', hs_act⟩ := hslice_x x w₂ hw₂
    set a₀ := σs m'; set b₀ := σs n'
    have hab₀ : a₀ ≠ b₀ := σs.injective.ne hmn
    have hFs : F (x + s) - F x = tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) ws' :=
      hs_act m' n' hmn
    have hws'0 : ws' ≠ 0 := by rcases hws' with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
    -- For any `i ≠ j` disjoint from `{m', n'}` whose image `{σ₁ i, σ₁ j} ≠ {a₀, b₀}`,
    -- `F(x + s + u) - F(x + s) = F(x + u) - F x`!
    have hpara_eq : ∀ (i j : Fin c) (hij : i ≠ j),
        i ≠ m' → i ≠ n' → j ≠ m' → j ≠ n' →
        ¬ ({σ₁ i, σ₁ j} : Finset (Fin c)) = {a₀, b₀} →
        ((σ₁ i ≠ a₀ ∧ σ₁ i ≠ b₀ ∧ σ₁ j ≠ a₀ ∧ σ₁ j ≠ b₀) ∨ (w₁' ≠ ws' ∧ w₁' ≠ -ws')) →
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) w₂' =
          tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) w₁' := by
      intro i j hij him hin hjm hjn hne_ab hdisj_or
      set u := tensorVec p (altDim p c) b (rootVecA p c i j) w₁
      set u' := tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) w₁'
      set s' := tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) ws'
      have huniq : ∀ z : Fin m → ZMod p,
          (gAdj Γ (e (x + u)) (e z) = true ∧ gAdj Γ (e (x + s)) (e z) = true ∧
           z ≠ x ∧ gAdj Γ (e x) (e z) = false) ↔ z = x + (u + s) := by
        intro z
        have hp_z : (gAdj Γ (e u) (e (z - x)) = true ∧ gAdj Γ (e s) (e (z - x)) = true ∧
            z - x ≠ 0 ∧ gAdj Γ (e 0) (e (z - x)) = false) ↔ z - x = u + s :=
          para_unique_model hp hc hb hOB0 hij hmn ⟨him, hin, hjm, hjn⟩ hw₁ hw₂ (z - x)
        have hrew1 : ∀ a d : Fin m → ZMod p, gAdj Γ (e (x + a)) (e d) = gAdj Γ (e a) (e (d - x)) := fun a d => by
          apply Bool.eq_iff_iff.2; rw [hadj_iff, hadj_iff]; simp [sub_sub]
        have hrew0 : gAdj Γ (e x) (e z) = gAdj Γ (e 0) (e (z - x)) := by
          simpa using hrew1 0 z
        rw [hrew1 u z, hrew1 s z, hrew0, show (z ≠ x) ↔ (z - x ≠ 0) from sub_ne_zero.symm, hp_z]
        constructor <;> (intro h; linear_combination h)
      have hFu : F (x + u) = F x + u' := by linear_combination h1 i j hij
      have hFs' : F (x + s) = F x + s' := by linear_combination hFs
      have hus_ne0 : u' + s' ≠ 0 := by
        intro h0
        have heq : u' = tensorVec p (altDim p c) b (rootVecA p c b₀ a₀) ws' := by
          rw [tensorVec_rootVecA_neg a₀ b₀ ws']; exact eq_neg_of_add_eq_zero_left h0
        rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) hab₀.symm hw₁'0 hws'0).1 heq with
          ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩
        · exact hne_ab (by simp [h1', h2', Finset.pair_comm])
        · exact hne_ab (by simp [h1', h2'])
      have hus_notW : u' + s' ∉ genW2Tensor p c b OB := by
        intro hmem
        obtain ⟨w₃, hw₃, d₁, d₂, hd12, heq⟩ := (hmem_W _).1 hmem
        rcases tensorVec_rootVecA_sum_cases (by omega) hb hd12 (σ₁.injective.ne hij) hab₀
            (hOB0 w₃ hw₃) hw₁'0 hws'0 heq.symm with ⟨w'', hu'eq, hs'eq, _⟩ | ⟨t, htd1, htd2, hLR⟩
        · have hw''0 : w'' ≠ 0 := fun h0 => by
            subst h0; rw [tensorVec_zero_right] at hu'eq
            exact tensorVec_rootVecA_ne_zero (by omega) hb (σ₁.injective.ne hij) hw₁'0 hu'eq
          have hw30 : w₃ - w'' ≠ 0 := fun h0 => by
            rw [h0, tensorVec_zero_right] at hs'eq
            exact tensorVec_rootVecA_ne_zero (by omega) hb hab₀ hws'0 hs'eq
          have h1e := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) hd12 hw₁'0 hw''0).1 hu'eq
          have h2e := (tensorVec_rootVecA_eq_iff (by omega) hb hab₀ hd12 hws'0 hw30).1 hs'eq
          apply hne_ab
          rcases h1e with ⟨ha, hb', _⟩ | ⟨ha, hb', _⟩ <;> rcases h2e with ⟨hc', hd', _⟩ | ⟨hc', hd', _⟩ <;>
            simp [ha, hb', hc', hd', Finset.pair_comm]
        · have hs'_eq : s' = tensorVec p (altDim p c) b (rootVecA p c d₁ d₂) w₃ - u' := by
            rw [← heq]; abel
          rcases hLR with hL | hR
          · have hs't : s' = tensorVec p (altDim p c) b (rootVecA p c t d₂) w₃ := by
              rw [hs'_eq]; dsimp only [u']; rw [hL, ← rootVecA_add_chain d₁ t d₂, tensorVec_add_left]; abel
            rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) htd1.symm hw₁'0 (hOB0 w₃ hw₃)).1 hL with
              ⟨h1a, h1b, hw13⟩ | ⟨h1a, h1b, hw13⟩ <;>
            rcases (tensorVec_rootVecA_eq_iff (by omega) hb hab₀ htd2 hws'0 (hOB0 w₃ hw₃)).1 hs't with
              ⟨h2a, h2b, hws3⟩ | ⟨h2a, h2b, hws3⟩
            · rcases hdisj_or with hD | hW
              · exact hD.2.2.1 (h1b.trans h2a.symm)
              · exact hW.1 (hw13.trans hws3.symm)
            · rcases hdisj_or with hD | hW
              · exact hD.2.2.2 (h1b.trans h2b.symm)
              · exact hW.2 (hw13.trans (by rw [hws3, neg_neg]))
            · rcases hdisj_or with hD | hW
              · exact hD.1 (h1a.trans h2a.symm)
              · exact hW.2 (hw13.trans (by rw [hws3]))
            · rcases hdisj_or with hD | hW
              · exact hD.2.1 (h1a.trans h2b.symm)
              · exact hW.1 (hw13.trans hws3.symm)
          · have hs't : s' = tensorVec p (altDim p c) b (rootVecA p c d₁ t) w₃ := by
              rw [hs'_eq]; dsimp only [u']; rw [hR, ← rootVecA_add_chain d₁ t d₂, tensorVec_add_left]; abel
            rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) htd2 hw₁'0 (hOB0 w₃ hw₃)).1 hR with
              ⟨h1a, h1b, hw13⟩ | ⟨h1a, h1b, hw13⟩ <;>
            rcases (tensorVec_rootVecA_eq_iff (by omega) hb hab₀ htd1.symm hws'0 (hOB0 w₃ hw₃)).1 hs't with
              ⟨h2a, h2b, hws3⟩ | ⟨h2a, h2b, hws3⟩
            · rcases hdisj_or with hD | hW
              · exact hD.2.1 (h1a.trans h2b.symm)
              · exact hW.1 (hw13.trans hws3.symm)
            · rcases hdisj_or with hD | hW
              · exact hD.1 (h1a.trans h2a.symm)
              · exact hW.2 (hw13.trans (by rw [hws3, neg_neg]))
            · rcases hdisj_or with hD | hW
              · exact hD.2.2.2 (h1b.trans h2b.symm)
              · exact hW.2 (hw13.trans (by rw [hws3]))
            · rcases hdisj_or with hD | hW
              · exact hD.2.2.1 (h1b.trans h2a.symm)
              · exact hW.1 (hw13.trans hws3.symm)
      have hcand : gAdj Γ (e (F (x + u))) (e (F x + u' + s')) = true ∧
          gAdj Γ (e (F (x + s))) (e (F x + u' + s')) = true ∧
          F x + u' + s' ≠ F x ∧ gAdj Γ (e (F x)) (e (F x + u' + s')) = false := by
        refine ⟨?_, ?_, fun h => hus_ne0 (by linear_combination h), ?_⟩
        · rw [hFu, hadj_iff]; have : F x + u' + s' - (F x + u') = s' := by abel
          rw [this]; rcases hws' with h | h
          · exact (hmem_W _).2 ⟨ws', h, a₀, b₀, hab₀, rfl⟩
          · exact (hmem_W _).2 ⟨-ws', h, b₀, a₀, hab₀.symm, (tensorVec_rootVecA_neg_neg a₀ b₀ ws').symm⟩
        · rw [hFs', hadj_iff]; have : F x + u' + s' - (F x + s') = u' := by abel
          rw [this]; rcases hw₁' with h | h
          · exact (hmem_W _).2 ⟨w₁', h, σ₁ i, σ₁ j, σ₁.injective.ne hij, rfl⟩
          · exact (hmem_W _).2 ⟨-w₁', h, σ₁ j, σ₁ i, (σ₁.injective.ne hij).symm, (tensorVec_rootVecA_neg_neg (σ₁ i) (σ₁ j) w₁').symm⟩
        · rw [Bool.eq_false_iff]; intro h; rw [hadj_iff] at h
          have : F x + u' + s' - F x = u' + s' := by abel
          rw [this] at h; exact hus_notW h
      obtain ⟨z₀, hz₀⟩ := hF_bij.2 (F x + u' + s')
      have heF : ∀ y, e (F y) = φ (e y) := fun y => by simp [F]
      have hz₀' : e (F x + u' + s') = φ (e z₀) := by rw [← hz₀, heF]
      have hz₀_eq : z₀ = x + (u + s) := (huniq z₀).1
        ⟨by rw [← hφ (e (x + u)) (e z₀), ← heF, ← hz₀']; exact hcand.1,
         by rw [← hφ (e (x + s)) (e z₀), ← heF, ← hz₀']; exact hcand.2.1,
         fun h => hcand.2.2.1 (by rw [← hz₀, h]),
         by rw [← hφ (e x) (e z₀), ← heF, ← hz₀']; exact hcand.2.2.2⟩
      have hFinal : F (x + s + u) = F x + u' + s' := by
        rw [show x + s + u = z₀ by rw [hz₀_eq]; abel]; exact hz₀
      have := h2 i j hij; rw [hFinal, hFs'] at this
      calc tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) w₂'
          = F x + u' + s' - (F x + s') := this.symm
        _ = u' := by abel
    have hgood_pair : ∀ (i j : Fin c) (hij : i ≠ j),
        i ≠ m' → i ≠ n' → j ≠ m' → j ≠ n' →
        ¬ ({σ₁ i, σ₁ j} : Finset (Fin c)) = {a₀, b₀} →
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) w₂' =
          tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) w₁' := by
      intro i j hij him hin hjm hjn hne_ab
      by_cases hws : w₁' = ws' ∨ w₁' = -ws'
      · have hab_eq : ({a₀, b₀} : Finset (Fin c)) = {σ₁ m', σ₁ n'} := by
          set x₁ := σ₁.symm a₀; set y₁ := σ₁.symm b₀
          have hxy1 : x₁ ≠ y₁ := σ₁.symm.injective.ne hab₀
          have hFu1 : F (x + tensorVec p (altDim p c) b (rootVecA p c x₁ y₁) w₁) - F x =
              tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) w₁' := by
            simpa [x₁, y₁] using h1 x₁ y₁ hxy1
          have hs_eq : s = tensorVec p (altDim p c) b (rootVecA p c x₁ y₁) w₁ ∨
              s = tensorVec p (altDim p c) b (rootVecA p c y₁ x₁) w₁ := by
            rcases hws with heq | heq
            · left
              have : F (x + s) = F (x + tensorVec p (altDim p c) b (rootVecA p c x₁ y₁) w₁) := by
                have := hFs.trans (by rw [← heq, ← hFu1]); linear_combination this
              exact add_left_cancel (hF_bij.1 this)
            · right
              have hFu2 : F (x + tensorVec p (altDim p c) b (rootVecA p c y₁ x₁) w₁) - F x =
                  tensorVec p (altDim p c) b (rootVecA p c a₀ b₀) ws' := by
                have := h1 y₁ x₁ hxy1.symm
                simp only [x₁, y₁, Equiv.apply_symm_apply] at this
                rw [this, heq]; exact tensorVec_rootVecA_neg_neg a₀ b₀ ws'
              have : F (x + s) = F (x + tensorVec p (altDim p c) b (rootVecA p c y₁ x₁) w₁) := by
                have := hFs.trans hFu2.symm; linear_combination this
              exact add_left_cancel (hF_bij.1 this)
          rcases hs_eq with he | he
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb hmn hxy1 (hOB0 w₂ hw₂) (hOB0 w₁ hw₁)).1 he with
              ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩
            · simp [h1', h2', x₁, y₁]
            · simp [h1', h2', x₁, y₁, Finset.pair_comm]
          · rcases (tensorVec_rootVecA_eq_iff (by omega) hb hmn hxy1.symm (hOB0 w₂ hw₂) (hOB0 w₁ hw₁)).1 he with
              ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩
            · simp [h1', h2', x₁, y₁, Finset.pair_comm]
            · simp [h1', h2', x₁, y₁]
        have hD : σ₁ i ≠ a₀ ∧ σ₁ i ≠ b₀ ∧ σ₁ j ≠ a₀ ∧ σ₁ j ≠ b₀ := by
          have ha_mem : a₀ ∈ ({σ₁ m', σ₁ n'} : Finset (Fin c)) := by rw [← hab_eq]; simp
          have hb_mem : b₀ ∈ ({σ₁ m', σ₁ n'} : Finset (Fin c)) := by rw [← hab_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
          refine ⟨?_, ?_, ?_, ?_⟩
          · rcases ha_mem with h | h <;> rw [h] <;> [exact σ₁.injective.ne him; exact σ₁.injective.ne hin]
          · rcases hb_mem with h | h <;> rw [h] <;> [exact σ₁.injective.ne him; exact σ₁.injective.ne hin]
          · rcases ha_mem with h | h <;> rw [h] <;> [exact σ₁.injective.ne hjm; exact σ₁.injective.ne hjn]
          · rcases hb_mem with h | h <;> rw [h] <;> [exact σ₁.injective.ne hjm; exact σ₁.injective.ne hjn]
        exact hpara_eq i j hij him hin hjm hjn hne_ab (Or.inl hD)
      · push Not at hws
        exact hpara_eq i j hij him hin hjm hjn hne_ab (Or.inr hws)
    -- Deduce `σ₂ k = σ₁ k` for all `k ∉ {m', n'}` and `w₂' = w₁' ∨ (p = 2 ∧ w₂' = -w₁')`!
    have hσ_agree : ∀ k : Fin c, k ≠ m' → k ≠ n' → σ₂ k = σ₁ k := by
      intro k hkm hkn
      let S_bad : Finset (Fin c) := {m', n', k, σ₁.symm a₀, σ₁.symm b₀}
      have hcard_c : (S_badᶜ : Finset (Fin c)).card ≥ 2 := by
        rw [Finset.card_compl, Fintype.card_fin]
        have hle5 : S_bad.card ≤ 5 := by
          dsimp only [S_bad]
          have h1 := Finset.card_insert_le m' {n', k, σ₁.symm a₀, σ₁.symm b₀}
          have h2 := Finset.card_insert_le n' {k, σ₁.symm a₀, σ₁.symm b₀}
          have h3 := Finset.card_insert_le k {σ₁.symm a₀, σ₁.symm b₀}
          have h4 := Finset.card_le_two (a := σ₁.symm a₀) (b := σ₁.symm b₀)
          omega
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.1 hcard_c
      simp only [Finset.mem_compl, S_bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hj₁ hj₂
      have hne1 : ¬ ({σ₁ k, σ₁ j₁} : Finset (Fin c)) = {a₀, b₀} := by
        intro h; have : σ₁ j₁ ∈ ({a₀, b₀} : Finset (Fin c)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with he | he
        · exact hj₁.2.2.2.1 (by rw [← he, Equiv.symm_apply_apply])
        · exact hj₁.2.2.2.2 (by rw [← he, Equiv.symm_apply_apply])
      have hne2 : ¬ ({σ₁ k, σ₁ j₂} : Finset (Fin c)) = {a₀, b₀} := by
        intro h; have : σ₁ j₂ ∈ ({a₀, b₀} : Finset (Fin c)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with he | he
        · exact hj₂.2.2.2.1 (by rw [← he, Equiv.symm_apply_apply])
        · exact hj₂.2.2.2.2 (by rw [← he, Equiv.symm_apply_apply])
      have he1 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₂.injective.ne (Ne.symm hj₁.2.2.1))
        (σ₁.injective.ne (Ne.symm hj₁.2.2.1)) hw₂'0 hw₁'0).1
        (hgood_pair k j₁ (Ne.symm hj₁.2.2.1) hkm hkn hj₁.1 hj₁.2.1 hne1)
      have he2 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₂.injective.ne (Ne.symm hj₂.2.2.1))
        (σ₁.injective.ne (Ne.symm hj₂.2.2.1)) hw₂'0 hw₁'0).1
        (hgood_pair k j₂ (Ne.symm hj₂.2.2.1) hkm hkn hj₂.1 hj₂.2.1 hne2)
      rcases he1 with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact h1
      · rcases he2 with ⟨h2, _, _⟩ | ⟨h2, _, _⟩
        · exact h2
        · exact absurd (σ₁.injective (h1.symm.trans h2)) hj12
    refine ⟨hσ_agree, ?_⟩
    -- Pick one good pair `(j₁, j₂)` outside `{m', n', σ₁⁻¹ a₀, σ₁⁻¹ b₀}` to read off `w₂' = w₁'`.
    let S_bad : Finset (Fin c) := {m', n', σ₁.symm a₀, σ₁.symm b₀}
    have hcard_c : (S_badᶜ : Finset (Fin c)).card ≥ 2 := by
      rw [Finset.card_compl, Fintype.card_fin]
      have hle4 : S_bad.card ≤ 4 := by
        dsimp only [S_bad]
        have h1 := Finset.card_insert_le m' {n', σ₁.symm a₀, σ₁.symm b₀}
        have h2 := Finset.card_insert_le n' {σ₁.symm a₀, σ₁.symm b₀}
        have h3 := Finset.card_le_two (a := σ₁.symm a₀) (b := σ₁.symm b₀)
        omega
      omega
    obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.1 hcard_c
    simp only [Finset.mem_compl, S_bad, Finset.mem_insert, Finset.mem_singleton, not_or] at hj₁ hj₂
    have hne12 : ¬ ({σ₁ j₁, σ₁ j₂} : Finset (Fin c)) = {a₀, b₀} := by
      intro h; have : σ₁ j₁ ∈ ({a₀, b₀} : Finset (Fin c)) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with he | he
      · exact hj₁.2.2.1 (by rw [← he, Equiv.symm_apply_apply])
      · exact hj₁.2.2.2 (by rw [← he, Equiv.symm_apply_apply])
    have he := hgood_pair j₁ j₂ hj12 hj₁.1 hj₁.2.1 hj₂.1 hj₂.2.1 hne12
    rw [hσ_agree j₁ hj₁.1 hj₁.2.1, hσ_agree j₂ hj₂.1 hj₂.2.1] at he
    rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hj12) (σ₁.injective.ne hj12) hw₂'0 hw₁'0).1 he with
      ⟨_, _, hwe⟩ | ⟨hsw, _, _⟩
    · exact Or.inl hwe
    · exact absurd (σ₁.injective hsw) hj12
  -- Step 4: 3-line swap-exclusion `r_{mn} = r_{mk} + r_{kn}` proves `F(x + s + u) - F(x + s) = F(x + u) - F x`
  -- for ALL `x : Fin m → ZMod p`, ALL `s, u ∈ genW2Tensor p c b OB`!
  have hshift_exact : ∀ (x : Fin m → ZMod p) (w₁ w₂ : Fin b → ZMod p), w₁ ∈ OB → w₂ ∈ OB →
      ∀ (m' n' i j : Fin c), m' ≠ n' → i ≠ j →
        let s := tensorVec p (altDim p c) b (rootVecA p c m' n') w₂
        let u := tensorVec p (altDim p c) b (rootVecA p c i j) w₁
        F (x + s + u) - F (x + s) = F (x + u) - F x := by
    intro x w₁ w₂ hw₁ hw₂ m' n' i j hmn hij s u
    obtain ⟨k, hkm, hkn⟩ : ∃ k : Fin c, k ≠ m' ∧ k ≠ n' := by
      have : ({m', n'}ᶜ : Finset (Fin c)).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro he
        have := congrArg Finset.card he
        rw [Finset.card_compl, Finset.card_empty, Finset.card_pair hmn, Fintype.card_fin] at this; omega
      obtain ⟨k, hk⟩ := this; simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2⟩
    let s₁ := tensorVec p (altDim p c) b (rootVecA p c m' k) w₂
    let s₂ := tensorVec p (altDim p c) b (rootVecA p c k n') w₂
    have hs_eq : s = s₁ + s₂ := by
      dsimp only [s, s₁, s₂]; rw [← tensorVec_add_left, rootVecA_add_chain]
    obtain ⟨σ₀, w₀', hw₀', h0⟩ := hslice_x x w₁ hw₁
    obtain ⟨σ₁, w₁', hw₁', h1⟩ := hslice_x (x + s₁) w₁ hw₁
    obtain ⟨σ₂, w₂', hw₂', h2⟩ := hslice_x (x + s) w₁ hw₁
    have h2' : ∀ a d, a ≠ d → F (x + s₁ + s₂ + tensorVec p (altDim p c) b (rootVecA p c a d) w₁) - F (x + s₁ + s₂) =
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ a) (σ₂ d)) w₂' := by
      have hx : x + s₁ + s₂ = x + s := by rw [hs_eq, add_assoc]
      simpa [hx] using h2
    obtain ⟨h01_σ, _⟩ := hshift_agree x w₁ w₂ hw₁ hw₂ m' k hkm.symm σ₀ σ₁ w₀' w₁' hw₀' hw₁' h0 h1
    obtain ⟨h12_σ, _⟩ := hshift_agree (x + s₁) w₁ w₂ hw₁ hw₂ k n' hkn σ₁ σ₂ w₁' w₂' hw₁' hw₂' h1 h2'
    obtain ⟨h02_σ, h02_w⟩ := hshift_agree x w₁ w₂ hw₁ hw₂ m' n' hmn σ₀ σ₂ w₀' w₂' hw₀' hw₂' h0 h2
    -- Show `σ₂ = σ₀`: `τ₁ = σ₀⁻¹ σ₁` fixes everything outside `{m', k}`, `τ₂ = σ₁⁻¹ σ₂` fixes everything outside `{k, n'}`!
    have hσ_eq : σ₂ = σ₀ := by
      let τ₁ := σ₀⁻¹ * σ₁
      let τ₂ := σ₁⁻¹ * σ₂
      have hτ₁_fix : ∀ t : Fin c, t ≠ m' → t ≠ k → τ₁ t = t := fun t ht1 ht2 => by
        simp [τ₁, h01_σ t ht1 ht2]
      have hτ₂_fix : ∀ t : Fin c, t ≠ k → t ≠ n' → τ₂ t = t := fun t ht1 ht2 => by
        simp [τ₂, h12_σ t ht1 ht2]
      have hτ₁_cases : τ₁ = 1 ∨ τ₁ = Equiv.swap m' k := by
        by_cases hm : τ₁ m' = m'
        · left; refine Equiv.ext fun t => ?_
          by_cases ht1 : t = m'; · exact ht1 ▸ hm
          by_cases ht2 : t = k
          · subst t
            by_contra hne
            have h1' : τ₁ k ≠ m' := fun h => hkm (τ₁.injective (h.trans hm.symm))
            have h2' : τ₁ (τ₁ k) = τ₁ k := hτ₁_fix (τ₁ k) h1' hne
            exact hne (τ₁.injective h2')
          · exact hτ₁_fix t ht1 ht2
        · right
          have hmk : τ₁ m' = k := by
            by_contra hne; exact hm (τ₁.injective (hτ₁_fix (τ₁ m') hm hne))
          have hkm' : τ₁ k = m' := by
            by_contra hne; have hkk : τ₁ k ≠ k := fun h => hkm (τ₁.injective (h.trans hmk.symm))
            exact hkk (τ₁.injective (hτ₁_fix (τ₁ k) hne hkk))
          refine Equiv.ext fun t => ?_
          by_cases ht1 : t = m'; · subst t; simp [hmk]
          by_cases ht2 : t = k; · subst t; simp [hkm']
          simp [Equiv.swap_apply_of_ne_of_ne ht1 ht2, hτ₁_fix t ht1 ht2]
      have hτ₂_cases : τ₂ = 1 ∨ τ₂ = Equiv.swap k n' := by
        by_cases hk : τ₂ k = k
        · left; refine Equiv.ext fun t => ?_
          by_cases ht1 : t = k; · exact ht1 ▸ hk
          by_cases ht2 : t = n'
          · subst t
            by_contra hne
            have h1' : τ₂ n' ≠ k := fun h => hkn.symm (τ₂.injective (h.trans hk.symm))
            have h2' : τ₂ (τ₂ n') = τ₂ n' := hτ₂_fix (τ₂ n') h1' hne
            exact hne (τ₂.injective h2')
          · exact hτ₂_fix t ht1 ht2
        · right
          have hkn' : τ₂ k = n' := by
            by_contra hne; exact hk (τ₂.injective (hτ₂_fix (τ₂ k) hk hne))
          have hnk' : τ₂ n' = k := by
            by_contra hne; have hnn : τ₂ n' ≠ n' := fun h => hkn.symm (τ₂.injective (h.trans hkn'.symm))
            exact hnn (τ₂.injective (hτ₂_fix (τ₂ n') hne hnn))
          refine Equiv.ext fun t => ?_
          by_cases ht1 : t = k; · subst t; simp [hkn']
          by_cases ht2 : t = n'; · subst t; simp [hnk']
          simp [Equiv.swap_apply_of_ne_of_ne ht1 ht2, hτ₂_fix t ht1 ht2]
      have hprod_k : (τ₁ * τ₂) k = k := by
        have hmul : τ₁ * τ₂ = σ₀⁻¹ * σ₂ := by dsimp only [τ₁, τ₂]; group
        rw [hmul, Equiv.Perm.mul_apply, h02_σ k hkm hkn]
        exact Equiv.symm_apply_apply σ₀ k
      rcases hτ₁_cases with h1e | h1e <;> rcases hτ₂_cases with h2e | h2e
      · have : σ₀⁻¹ * σ₂ = 1 := by
          calc σ₀⁻¹ * σ₂ = τ₁ * τ₂ := by dsimp only [τ₁, τ₂]; group
            _ = 1 := by rw [h1e, h2e, mul_one]
        exact (inv_mul_eq_one.1 this).symm
      · rw [h1e, h2e, one_mul, Equiv.swap_apply_left] at hprod_k; exact absurd hprod_k.symm hkn
      · rw [h1e, h2e, mul_one, Equiv.swap_apply_right] at hprod_k; exact absurd hprod_k hkm.symm
      · rw [h1e, h2e, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hmn.symm hkn.symm] at hprod_k
        exact absurd hprod_k.symm hkn
    rw [h2 i j hij, h0 i j hij, hσ_eq]
    rcases h02_w with rfl | ⟨hp2, rfl⟩
    · rfl
    · funext t; simp only [tensorVec, matToVec, Pi.neg_apply, mul_neg]; subst hp2; exact CharTwo.neg_eq _
  -- Step 5: `W = genW2Tensor p c b OB` spans `Fin m → ZMod p`, so `F(x + y) = F x + F y` everywhere!
  have hW_span : Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB} = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv_sum : v = ∑ k : Fin b, tensorVec p (altDim p c) b
        (fun i => vecToMat p (altDim p c) b v i k) (Pi.single k 1) := by
      conv_lhs => rw [← matToVec_vecToMat hb v]
      funext t
      simp only [Finset.sum_apply, tensorVec, matToVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ (⟨t.1 % b, Nat.mod_lt _ (by omega)⟩ : Fin b)]
      simp [vecToMat]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hgen_w : ∀ w ∈ Submodule.span (ZMod p) (OB.toFinset : Set (Fin b → ZMod p)),
        tensorVec p (altDim p c) b (fun i => vecToMat p (altDim p c) b v i k) w ∈
          Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB} := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        have hw_mem : w ∈ OB := List.mem_toFinset.1 hw
        have hgen_u : ∀ u ∈ Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)},
            tensorVec p (altDim p c) b u w ∈
              Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB} := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨i, j, rfl⟩ := hu
            by_cases hij : i = j
            · subst hij
              have h0 : rootVecA p c i i = 0 := by funext t; simp [rootVecA, projAltVec]
              rw [h0]; convert Submodule.zero_mem _; funext t; simp [tensorVec, matToVec]
            · exact Submodule.subset_span ((hmem_W _).2 ⟨w, hw_mem, i, j, hij, rfl⟩)
          | zero => convert Submodule.zero_mem _; funext t; simp [tensorVec, matToVec]
          | add u₁ u₂ _ _ ih1 ih2 => rw [tensorVec_add_left]; exact Submodule.add_mem _ ih1 ih2
          | smul r u _ ih => rw [tensorVec_smul_left]; exact Submodule.smul_mem _ r ih
        exact hgen_u _ (by rw [rootVecA_span (by omega)]; trivial)
      | zero => convert Submodule.zero_mem _; funext t; simp [tensorVec, matToVec]
      | add w₁ w₂ _ _ ih1 ih2 => rw [tensorVec_add_right]; exact Submodule.add_mem _ ih1 ih2
      | smul r w _ ih => rw [tensorVec_smul_right]; exact Submodule.smul_mem _ r ih
    exact hgen_w _ (by rw [hOBspan]; trivial)
  have hshift_all : ∀ (y : Fin m → ZMod p) (u : Fin m → ZMod p), u ∈ genW2Tensor p c b OB →
      F (y + u) = F y + F u := by
    intro y u hu
    obtain ⟨w₁, hw₁, i, j, hij, rfl⟩ := (hmem_W u).1 hu
    have hy_mem : y ∈ Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB} := by
      rw [hW_span]; trivial
    have hkey : ∀ z ∈ Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB},
        ∀ x : Fin m → ZMod p,
          F (x + z + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) - F (x + z) =
            F (x + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) - F x := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem s hs =>
        intro x; obtain ⟨w₂, hw₂, m', n', hmn, rfl⟩ := (hmem_W s).1 hs
        exact hshift_exact x w₁ w₂ hw₁ hw₂ m' n' i j hmn hij
      | zero => intro x; simp
      | add z₁ z₂ _ _ ih1 ih2 =>
        intro x; rw [← add_assoc, ih2 (x + z₁), ih1 x]
      | smul r z _ ih =>
        intro x
        have hnat : ∀ n : ℕ, ∀ x' : Fin m → ZMod p,
            F (x' + (n : ZMod p) • z + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) -
              F (x' + (n : ZMod p) • z) =
              F (x' + tensorVec p (altDim p c) b (rootVecA p c i j) w₁) - F x' := by
          intro n; induction n with
          | zero => intro x'; simp
          | succ n ihn =>
            intro x'
            have h1 : x' + ((n + 1 : ℕ) : ZMod p) • z = (x' + (n : ZMod p) • z) + z := by
              push_cast; rw [add_smul, one_smul, add_assoc]
            rw [h1, ih (x' + (n : ZMod p) • z), ihn x']
        have hr_eq : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
        rw [hr_eq]; exact hnat r.val x
    have h0 := hkey y hy_mem 0
    simp only [zero_add, hF0, sub_zero] at h0
    linear_combination h0
  have hadd : ∀ u v : Fin m → ZMod p, F (u + v) = F u + F v := by
    intro u v
    have hv_mem : v ∈ Submodule.span (ZMod p) {z : Fin m → ZMod p | z ∈ genW2Tensor p c b OB} := by
      rw [hW_span]; trivial
    induction hv_mem using Submodule.span_induction generalizing u with
    | mem s hs => exact hshift_all u s hs
    | zero => simp [hF0]
    | add v₁ v₂ _ _ ih1 ih2 => rw [← add_assoc, ih2 (u + v₁), ih1 u, add_assoc, ih2 v₁]
    | smul r v _ ih =>
      have hnat : ∀ n : ℕ, ∀ u' : Fin m → ZMod p, F (u' + (n : ZMod p) • v) = F u' + (n : ZMod p) • F v := by
        intro n; induction n with
        | zero => intro u'; simp
        | succ n ihn =>
          intro u'
          have h1 : u' + ((n + 1 : ℕ) : ZMod p) • v = (u' + (n : ZMod p) • v) + v := by
            push_cast; rw [add_smul, one_smul, add_assoc]
          rw [h1, ih (u' + (n : ZMod p) • v), ihn u']
          push_cast; rw [add_smul, one_smul, add_assoc]
      have hFsmul : F ((r.val : ZMod p) • v) = (r.val : ZMod p) • F v := by
        have := hnat r.val 0; simpa [hF0] using this
      have hr_eq : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
      rw [hr_eq, hnat r.val u, hFsmul]
  exact ⟨hadd, hslice_action φ hφ0 hφ⟩

/-- `b = 1` rigidity (`10 ≤ c`, `p + 3 < c`, `OB` nonempty): every automorphism of `Γ_model`
lies in `V ⋊ (S_c × 𝔽_p^×)` (`modelTransPerm v * modelLinPermB1 σ r`). -/
theorem aut_model_b1_rigidity {p c : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c)
    (hpc : p + 3 < c) {OB : List (Fin 1 → ZMod p)} (hOBne : OB ≠ []) (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (φ : Perm (Fin (p ^ (altDim p c * 1))))
    (hφ : ∀ x y, gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (φ x) (φ y) =
                 gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) x y) :
    ∃ (v : Fin (altDim p c) → ZMod p) (σ : Perm (Fin c)) (r : ZMod p), r ≠ 0 ∧
      φ = (Equiv.permCongr (finCongr (by simp)))
        (modelTransPerm p (altDim p c) (p ^ altDim p c) hp rfl v *
         modelLinPermB1 p c (p ^ altDim p c) hp rfl σ r) := by
  classical
  set e1 := zvecEquivFin p (altDim p c * 1) hp
  set v0 := e1.symm (φ (e1 0))
  set ψ := modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0) * φ
  have hψ0 : ψ (e1 0) = e1 0 := by
    simp only [ψ, Equiv.Perm.mul_apply]
    have h1 : φ (e1 0) = e1 v0 := by simp [v0]
    rw [h1]
    change modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0)
      ((finCongr rfl) (zvecEquivFin p (altDim p c * 1) hp v0)) = e1 0
    rw [modelTransPerm_apply, neg_add_cancel]; rfl
  have hψ_adj : ∀ x y, gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (ψ x) (ψ y) =
      gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) x y := by
    intro x y
    have htr : ∀ a d, gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB))
        (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0) a)
        (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0) d) =
        gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) a d := by
      intro a d; obtain ⟨av, rfl⟩ := e1.surjective a; obtain ⟨dv, rfl⟩ := e1.surjective d
      change gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB))
        (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0) ((finCongr rfl) (e1 av)))
        (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl (-v0) ((finCongr rfl) (e1 dv))) =
        gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (e1 av) (e1 dv)
      rw [modelTransPerm_apply, modelTransPerm_apply]
      apply Bool.eq_iff_iff.2; rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
      simp [e1]
    exact (htr (φ x) (φ y)).trans (hφ x y)
  obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil OB hOBne
  have hw₀0 : w₀ 0 ≠ 0 := fun h => hOB0 w₀ hw₀ (funext fun k => by fin_cases k; exact h)
  have hOBspan : Submodule.span (ZMod p) (OB.toFinset : Set (Fin 1 → ZMod p)) = ⊤ := by
    rw [eq_top_iff]; intro u _
    have hu : u = (u 0 * (w₀ 0)⁻¹) • w₀ := by
      funext k; fin_cases k; simp [mul_assoc, inv_mul_cancel₀ hw₀0]
    rw [hu]; exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_toFinset.2 hw₀))
  obtain ⟨hadd, hslice⟩ := aut_model_linear hp hc le_rfl (by simpa using hpc) hOB0 hOBspan ψ hψ0 hψ_adj
  obtain ⟨σ, w', hw', hact⟩ := hslice w₀ hw₀
  have hw'0 : w' 0 ≠ 0 := by
    have hne : w' ≠ 0 := by rcases hw' with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
    intro h; exact hne (funext fun k => by fin_cases k; exact h)
  let r : ZMod p := w' 0 * (w₀ 0)⁻¹
  have hr0 : r ≠ 0 := mul_ne_zero hw'0 (inv_ne_zero hw₀0)
  -- Check that `F(x) = r • permActA σ x` on the spanning set `{rootVecA i j}`!
  let F : (Fin (altDim p c * 1) → ZMod p) → (Fin (altDim p c * 1) → ZMod p) := fun u => e1.symm (ψ (e1 u))
  have hF_add : ∀ u v, F (u + v) = F u + F v := hadd
  have hF_act : ∀ i j : Fin c, i ≠ j →
      F (tensorVec p (altDim p c) 1 (rootVecA p c i j) w₀) =
        tensorVec p (altDim p c) 1 (rootVecA p c (σ i) (σ j)) w' := hact
  have hF_smul : ∀ (c' : ZMod p) (u : Fin (altDim p c * 1) → ZMod p), F (c' • u) = c' • F u := by
    intro c' u
    have hnat : ∀ n : ℕ, F ((n : ZMod p) • u) = (n : ZMod p) • F u := by
      intro n; induction n with
      | zero => simp [F, hψ0]
      | succ n ih => push_cast; rw [add_smul, one_smul, hF_add, ih, add_smul, one_smul]
    rw [← ZMod.natCast_zmod_val c', hnat]
  have hc3 : 3 ≤ c := by omega
  have hF0 : F 0 = 0 := by simp [F, hψ0]
  have hp0 : permActA p c σ 0 = 0 := by
    apply (altVecEquivDeletedPerm p c hc3).injective
    rw [permActA_eq_equiv, map_zero, map_zero]
  have hF_eq : ∀ u : Fin (altDim p c) → ZMod p,
      let u1 : Fin (altDim p c * 1) → ZMod p := fun k => u ⟨k.1, by simpa using k.isLt⟩
      F u1 = fun k => (r • permActA p c σ u) ⟨k.1, by simpa using k.isLt⟩ := by
    intro u
    have hu_mem : u ∈ Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)} := by
      rw [rootVecA_span hc3]; trivial
    induction hu_mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, j, rfl⟩ := hx
      by_cases hij : i = j
      · subst hij
        have h0 : rootVecA p c i i = 0 := by funext t; simp [rootVecA, projAltVec]
        dsimp only
        simp only [h0, hp0, smul_zero, Pi.zero_apply]
        exact hF0
      · dsimp only
        have h1 := hF_act i j hij
        have hten : tensorVec p (altDim p c) 1 (rootVecA p c i j) w₀ =
            w₀ 0 • fun k => rootVecA p c i j ⟨k.1, by simpa using k.isLt⟩ := by
          funext k; simp only [tensorVec, matToVec, Pi.smul_apply, smul_eq_mul]
          have hmod : (⟨k.1 % 1, Nat.mod_lt k.1 Nat.one_pos⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one k.1)
          have hdiv : (⟨k.1 / 1, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using k.isLt)⟩ : Fin (altDim p c)) =
              ⟨k.1, by simpa using k.isLt⟩ := Fin.ext (Nat.div_one k.1)
          rw [hmod, hdiv, mul_comm]
        rw [hten, hF_smul] at h1
        have h2 := congrArg (fun z => (w₀ 0)⁻¹ • z) h1
        rw [smul_smul, inv_mul_cancel₀ hw₀0, one_smul] at h2
        rw [h2]; funext k
        simp only [tensorVec, matToVec, Pi.smul_apply, smul_eq_mul, permActA_rootVecA hc3, r]
        have hdiv : (⟨k.1 / 1, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using k.isLt)⟩ : Fin (altDim p c)) =
            ⟨k.1, by simpa using k.isLt⟩ := Fin.ext (Nat.div_one k.1)
        have hmod : (⟨k.1 % 1, Nat.mod_lt k.1 Nat.one_pos⟩ : Fin 1) = 0 := Fin.ext (Nat.mod_one k.1)
        rw [hdiv, hmod]; ring
    | zero =>
      dsimp only
      simp only [hp0, smul_zero, Pi.zero_apply]
      exact hF0
    | add x y _ _ ihx ihy =>
      dsimp only at ihx ihy ⊢
      have h1 : (fun k : Fin (altDim p c * 1) => (x + y) ⟨k.1, by simpa using k.isLt⟩) =
          (fun k => x ⟨k.1, by simpa using k.isLt⟩) + (fun k => y ⟨k.1, by simpa using k.isLt⟩) := rfl
      rw [h1, hF_add, ihx, ihy]
      funext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, permActA_add hc3]; ring
    | smul c' x _ ihx =>
      dsimp only at ihx ⊢
      have h1 : (fun k : Fin (altDim p c * 1) => (c' • x) ⟨k.1, by simpa using k.isLt⟩) =
          c' • (fun k => x ⟨k.1, by simpa using k.isLt⟩) := rfl
      rw [h1, hF_smul, ihx]
      funext k; simp only [Pi.smul_apply, smul_eq_mul, permActA_smul hc3]; ring
  let v : Fin (altDim p c) → ZMod p := fun k => v0 ⟨k.1, by omega⟩
  refine ⟨v, σ, r, hr0, ?_⟩
  refine Equiv.ext fun x => ?_
  obtain ⟨u1, rfl⟩ := e1.surjective x
  let u : Fin (altDim p c) → ZMod p := fun k => u1 ⟨k.1, by omega⟩
  have hu1_eq : u1 = fun k : Fin (altDim p c * 1) => u ⟨k.1, by simpa using k.isLt⟩ := rfl
  have hφ_eq : φ (e1 u1) = e1 (v0 + F u1) := by
    have hψ_e : ψ (e1 u1) = e1 (F u1) := by simp [F]
    have hmul : φ (e1 u1) = modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl v0 (ψ (e1 u1)) := by
      simp only [ψ, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (modelTransPerm _ _ _ hp rfl v0),
        ← modelTransPerm_add, add_neg_cancel, modelTransPerm_zero, Equiv.Perm.one_apply]
    rw [hmul, hψ_e]
    change modelTransPerm _ _ _ hp rfl v0 ((finCongr rfl) (e1 (F u1))) = e1 (v0 + F u1)
    rw [modelTransPerm_apply]; rfl
  rw [hφ_eq, hu1_eq, hF_eq u]
  have hcast : ∀ w : Fin (altDim p c) → ZMod p,
      finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1)) (zvecEquivFin p (altDim p c) hp w) =
      e1 (fun k => w ⟨k.1, by simpa using k.isLt⟩) := fun w => by
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, e1, zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
    exact digitsToNat_eq_of_eq (mul_one (altDim p c)).symm _ _ fun _ => rfl
  simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  have he1_back : (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1))).symm (e1 (fun k => u ⟨k.1, by simpa using k.isLt⟩)) =
      zvecEquivFin p (altDim p c) hp u := by
    apply (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1))).injective
    rw [Equiv.apply_symm_apply, hcast u]
  rw [he1_back]
  symm
  change (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1)))
    (modelTransPerm p (altDim p c) (p ^ altDim p c) hp rfl v
      (modelLinPermB1 p c (p ^ altDim p c) hp rfl σ r ((finCongr rfl) (zvecEquivFin p (altDim p c) hp u)))) = _
  rw [modelLinPermB1_apply_vec hc3 hp rfl σ hr0 u, modelTransPerm_apply]
  simp only [finCongr_refl, Equiv.refl_apply]
  rw [hcast (v + r • permActA p c σ u)]; rfl

/-- `b ≥ 2` aligned rigidity (`10 ≤ c`, `p^b + 3 < c`, `OB` spanning `B`): if `φ ∈ Aut(Γ_model)`
fixes `0` and induces a **single** permutation `σ : Perm (Fin c)` across all slices `w ∈ OB`
(certified by `E_diag` in `BGe2Branch`), then `φ = modelLinPerm σ T Tinv` for some `(T, Tinv) ∈ allGLB`! -/
theorem aut_model_bGe2_of_aligned {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b + 3 < c) {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (hOBspan : Submodule.span (ZMod p) (OB.toFinset : Set (Fin b → ZMod p)) = ⊤)
    (φ : Perm (Fin (p ^ (altDim p c * b))))
    (hφ0 : φ (zvecEquivFin p (altDim p c * b) hp 0) = zvecEquivFin p (altDim p c * b) hp 0)
    (hφ : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ x) (φ y) =
                 gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y)
    (σ : Perm (Fin c))
    (haligned : ∀ w ∈ OB, ∃ w' : Fin b → ZMod p, (w' ∈ OB ∨ -w' ∈ OB) ∧
      ∀ i j : Fin c, i ≠ j →
        (zvecEquivFin p (altDim p c * b) hp).symm (φ (zvecEquivFin p (altDim p c * b) hp
          (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
          tensorVec p (altDim p c) b (rootVecA p c (σ i) (σ j)) w') :
    ∃ T Tinv : Fin b → Fin b → ZMod p,
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      φ = modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let F : (Fin m → ZMod p) → (Fin m → ZMod p) := fun v => e.symm (φ (e v))
  obtain ⟨hadd, _⟩ := aut_model_linear hp hc hb hpb hOB0 hOBspan φ hφ0 hφ
  have hF_add : ∀ u v : Fin m → ZMod p, F (u + v) = F u + F v := hadd
  have hF0 : F 0 = 0 := by dsimp only [F, e, m]; rw [hφ0, Equiv.symm_apply_apply]
  have hF_smul : ∀ (r : ZMod p) (v : Fin m → ZMod p), F (r • v) = r • F v := by
    intro r v
    have hnat : ∀ n : ℕ, F ((n : ZMod p) • v) = (n : ZMod p) • F v := by
      intro n; induction n with
      | zero => simp [hF0]
      | succ n ih => push_cast; rw [add_smul, one_smul, hF_add, ih, add_smul, one_smul]
    rw [← ZMod.natCast_zmod_val r, hnat]
  let Flin : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    LinearEquiv.ofBijective { toFun := F, map_add' := hadd, map_smul' := hF_smul }
      (e.symm.bijective.comp (φ.bijective.comp e.bijective))
  -- Pick `i0 ≠ i1`, and note `r_{i0 i1} ≠ 0`, so there is a coordinate `a₀ : Fin (altDim p c)` with `rootVecA i0 i1 a₀ ≠ 0`.
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
  have hr_ne : rootVecA p c (σ i0) (σ i1) ≠ 0 := by
    intro h0; exact tensorVec_rootVecA_ne_zero (by omega) hb (σ.injective.ne h01)
      (by intro h; exact one_ne_zero (congrFun h ⟨0, hb⟩) : (fun _ : Fin b => (1 : ZMod p)) ≠ 0)
      (by funext k; simp [tensorVec, matToVec, h0])
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin (altDim p c), rootVecA p c (σ i0) (σ i1) a₀ ≠ 0 :=
    Function.ne_iff.1 hr_ne
  -- Define `Tlin : (Fin b → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p)` by extracting coordinate `a₀` of `Flin (r_{i0 i1} ⊗ w)`!
  let Tlin : (Fin b → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p) :=
    { toFun := fun w s => (rootVecA p c (σ i0) (σ i1) a₀)⁻¹ *
        vecToMat p (altDim p c) b (Flin (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w)) a₀ s
      map_add' := fun w₁ w₂ => by
        funext s; simp [tensorVec_add_right, map_add, vecToMat, mul_add]
      map_smul' := fun r w => by
        funext s; simp only [tensorVec_smul_right, map_smul, vecToMat, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hF_tensor : ∀ (u : Fin (altDim p c) → ZMod p) (w : Fin b → ZMod p),
      Flin (tensorVec p (altDim p c) b u w) = tensorVec p (altDim p c) b (permActA p c σ u) (Tlin w) := by
    intro u w
    have hw_mem : w ∈ Submodule.span (ZMod p) (OB.toFinset : Set (Fin b → ZMod p)) := by rw [hOBspan]; trivial
    induction hw_mem using Submodule.span_induction with
    | mem w₀ hw₀ =>
      obtain ⟨w', _, hw'act⟩ := haligned w₀ (List.mem_toFinset.1 hw₀)
      have hTw₀ : Tlin w₀ = w' := by
        funext s; dsimp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk]
        change (rootVecA p c (σ i0) (σ i1) a₀)⁻¹ *
          vecToMat p (altDim p c) b (F (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₀)) a₀ s = w' s
        have hact01 : F (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₀) =
            tensorVec p (altDim p c) b (rootVecA p c (σ i0) (σ i1)) w' := hw'act i0 i1 h01
        rw [hact01, tensorVec, vecToMat_matToVec hb]
        rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
      rw [hTw₀]
      have hu_mem : u ∈ Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)} := by
        rw [rootVecA_span (by omega)]; trivial
      have htzL : ∀ w' : Fin b → ZMod p, tensorVec p (altDim p c) b 0 w' = 0 := fun w' => by
        funext k; simp [tensorVec, matToVec]
      induction hu_mem using Submodule.span_induction with
      | mem u₀ hu₀ =>
        obtain ⟨i, j, rfl⟩ := hu₀
        by_cases hij : i = j
        · subst hij
          have h0 : rootVecA p c i i = 0 := by funext t; simp [rootVecA, projAltVec]
          have hp0 : permActA p c σ 0 = 0 := by
            apply (altVecEquivDeletedPerm p c (by omega)).injective
            rw [permActA_eq_equiv, map_zero, map_zero]
          rw [h0, hp0, htzL, htzL, map_zero]
        · rw [permActA_rootVecA (by omega)]; exact hw'act i j hij
      | zero =>
        have hp0 : permActA p c σ 0 = 0 := by
          apply (altVecEquivDeletedPerm p c (by omega)).injective
          rw [permActA_eq_equiv, map_zero, map_zero]
        rw [hp0, htzL, htzL, map_zero]
      | add u₁ u₂ _ _ ih1 ih2 =>
        rw [tensorVec_add_left, map_add, ih1, ih2, permActA_add (by omega), tensorVec_add_left]
      | smul r u₁ _ ih =>
        rw [tensorVec_smul_left, map_smul, ih, permActA_smul (by omega), tensorVec_smul_left]
    | zero => rw [tensorVec_zero_right, map_zero, map_zero, tensorVec_zero_right]
    | add w₁ w₂ _ _ ih1 ih2 => rw [tensorVec_add_right, map_add, map_add, ih1, ih2, tensorVec_add_right]
    | smul r w₁ _ ih => rw [tensorVec_smul_right, map_smul, map_smul, ih, tensorVec_smul_right]
  -- `Tlin` is injective (hence bijective), since `Flin` is injective!
  have hT_inj : Function.Injective Tlin := by
    intro w₁ w₂ h12
    have hEq : Flin (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₁) =
        Flin (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w₂) := by
      rw [hF_tensor, hF_tensor, h12]
    have hV := Flin.injective hEq
    have h0 : tensorVec p (altDim p c) b (rootVecA p c i0 i1) (w₁ - w₂) = 0 := by
      rw [sub_eq_add_neg, tensorVec_add_right, ← neg_one_smul (ZMod p) w₂, tensorVec_smul_right,
        neg_one_smul, hV, add_neg_cancel]
    by_contra hne
    exact tensorVec_rootVecA_ne_zero (by omega) hb h01 (sub_ne_zero.2 hne) h0
  let Teq : (Fin b → ZMod p) ≃ₗ[ZMod p] (Fin b → ZMod p) :=
    LinearEquiv.ofBijective Tlin (Finite.injective_iff_bijective.1 hT_inj)
  let T : Fin b → Fin b → ZMod p := fun j k => Teq (Pi.single k 1) j
  let Tinv : Fin b → Fin b → ZMod p := fun j k => Teq.symm (Pi.single k 1) j
  have hTeq_apply : ∀ w : Fin b → ZMod p, Teq w = fun j => ∑ k : Fin b, T j k * w k := by
    intro w; funext j
    have hw_exp : w = ∑ k : Fin b, w k • Pi.single k (1 : ZMod p) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_exp]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => by simp [T, mul_comm]
  have hTinv_apply : ∀ w : Fin b → ZMod p, Teq.symm w = fun j => ∑ k : Fin b, Tinv j k * w k := by
    intro w; funext j
    have hw_exp : w = ∑ k : Fin b, w k • Pi.single k (1 : ZMod p) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_exp]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => by simp [Tinv, mul_comm]
  have h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true := by
    unfold isIdMatZMod; rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
    rw [decide_eq_true_eq]
    have := congrFun (hTeq_apply (Teq.symm (Pi.single j 1))) i
    rw [Teq.apply_symm_apply] at this
    simpa [matMulZMod, Tinv, Pi.single_apply, eq_comm] using this.symm
  have h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true := by
    unfold isIdMatZMod; rw [List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
    rw [decide_eq_true_eq]
    have := congrFun (hTinv_apply (Teq (Pi.single j 1))) i
    rw [Teq.symm_apply_apply] at this
    simpa [matMulZMod, T, Pi.single_apply, eq_comm] using this.symm
  refine ⟨T, Tinv, h1, h2, ?_⟩
  refine Equiv.ext fun x => ?_
  obtain ⟨v, rfl⟩ := e.surjective x
  change φ ((finCongr rfl) (zvecEquivFin p m hp v)) =
    modelLinPerm p c b (p ^ m) hp rfl σ T Tinv ((finCongr rfl) (zvecEquivFin p m hp v))
  rw [modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv h1 h2 v]
  simp only [finCongr_refl, Equiv.refl_apply]
  apply e.symm.injective
  rw [e.symm_apply_apply]
  change F v = tensorActVec p c b σ T v
  have hv_sum : v = ∑ k : Fin b, tensorVec p (altDim p c) b
      (fun i => vecToMat p (altDim p c) b v i k) (Pi.single k 1) := by
    conv_lhs => rw [← matToVec_vecToMat hb v]
    funext t
    simp only [Finset.sum_apply, tensorVec, matToVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (⟨t.1 % b, Nat.mod_lt _ (by omega)⟩ : Fin b)]
    simp [vecToMat]
  conv_lhs => rw [hv_sum]
  change Flin (∑ k : Fin b, _) = _
  rw [map_sum]
  have hsum_t : (∑ k : Fin b, Flin (tensorVec p (altDim p c) b (fun i => vecToMat p (altDim p c) b v i k) (Pi.single k 1))) =
      ∑ k : Fin b, tensorVec p (altDim p c) b (permActA p c σ (fun i => vecToMat p (altDim p c) b v i k))
        (fun j => T j k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hF_tensor]; rfl
  rw [hsum_t]; funext t
  simp [Finset.sum_apply, tensorVec, tensorActVec, matToVec]


end ModelRigidity

end GaloisGroups.E2E.Primitive.PhaseC_HA

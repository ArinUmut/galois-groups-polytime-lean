import GaloisGroups.E2E.Geometry.Y2Comp3

/-!
# Family (Y), q = 2: the doubling invariant propagates (step 4)

`Y2Inv_succ`: `Y2Inv j → Y2Inv (j + 1)` for `j < m`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
  {ι : Fin n ≃ (Fin m → ZMod 2)}

theorem firstNone_none (A : Asg n m) (h : ∃ x, (A x).isNone) :
    (A (firstNone o A)).isNone := by
  unfold firstNone
  rcases hf : (List.finRange n).find? fun x => (A x).isNone with _ | x
  · exfalso
    obtain ⟨x, hx⟩ := h
    have := List.find?_eq_none.1 hf x (List.mem_finRange x)
    simp [hx] at this
  · simpa using List.find?_some hf

theorem sum_unitV (D : Fin m → Fin m → ZMod 2) (j : ℕ) (hj : j < m) :
    ∑ i, unitV m j i • D i = D ⟨j, hj⟩ := by
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin m)]
  · simp [unitV]
  · intro i _ hne
    have : i.1 ≠ j := fun h => hne (Fin.ext h)
    simp [unitV, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_split (D : Fin m → Fin m → ZMod 2) (v : Fin m → ZMod 2) (k : Fin m) :
    ∑ i, v i • D i = ∑ i, (Function.update v k 0) i • D i + v k • D k := by
  have : v = Function.update v k 0 + Pi.single k (v k) := by
    funext i
    by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi, Pi.single_apply, hi]
  conv_lhs => rw [this]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hne; simp [Pi.single_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Y2Inv_succ (hcp : ∀ x y z w, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (cp x y z w = true ↔ ι w = ι x + ι y + ι z))
    (hn : n = 2 ^ m) {j : ℕ} (hj : j < m) (h : Y2Inv cp o ι j) : Y2Inv cp o ι (j + 1) := by
  classical
  have hchar : ∀ v : Fin m → ZMod 2, v + v = 0 := add_self_two card_zmod2
  set A := asgR (m := m) cp o j with hA
  set q := firstNone (m := m) o A with hq
  have hqn : (A q).isNone := firstNone_none A (exists_none hn hj h)
  have hoS : (A o).isSome := (h.2.1 o).2 ⟨0, fun _ _ => rfl, by simp⟩
  have hqo : q ≠ o := by
    intro e
    rw [e, Option.isNone_iff_eq_none] at hqn
    rw [hqn] at hoS
    simp at hoS
  set jj : Fin m := ⟨j, hj⟩ with hjj
  have hDj : frameD cp o ι jj = ι q - ι o := rfl
  have hstep : ∀ x, asgR (m := m) cp o (j + 1) x = stepN cp o j A x := fun x => rfl
  -- values of the step
  have hval : ∀ x v, asgR (m := m) cp o (j + 1) x = some v →
      (∀ i : Fin m, j + 1 ≤ i.1 → v i = 0) ∧ ι x - ι o = ∑ i, v i • frameD cp o ι i := by
    intro x v hx
    rw [hstep] at hx
    unfold stepN at hx
    rcases hAx : A x with _ | v'
    · rw [hAx] at hx
      simp only at hx
      by_cases hxq : x = q
      · rw [if_pos hxq] at hx
        cases hx
        refine ⟨fun i hi => ?_, ?_⟩
        · simp [unitV]; omega
        · rw [sum_unitV _ j hj, hDj, hxq]
      · rw [if_neg hxq] at hx
        rcases hf : (List.finRange n).find? (fun s =>
            decide (s ≠ o) && (A s).isSome && cp s (firstNone o A) o x) with _ | s
        · rw [hf] at hx; simp at hx
        · rw [hf] at hx
          have hs := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨⟨hso, hsS⟩, hcps⟩ := hs
          obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 hsS
          dsimp only at hx
          rw [hvs] at hx
          simp only [Option.map_some] at hx
          cases hx
          obtain ⟨hsup, hsum⟩ := h.1 s vs hvs
          have hxS : (A x).isNone := by rw [hAx]; rfl
          have hsq : s ≠ q := fun e => by
            rw [e] at hvs; rw [hvs] at hqn; simp at hqn
          have hsx : s ≠ x := fun e => by
            rw [e] at hvs; rw [hvs] at hxS; simp at hxS
          have hox : o ≠ x := fun e => by
            rw [← e] at hxS; rw [Option.isNone_iff_eq_none] at hxS; rw [hxS] at hoS; simp at hoS
          have hqx : q ≠ x := fun e => hxq e.symm
          have hι := (hcp s q o x hsq hso hsx hqo hqx hox).1 hcps
          refine ⟨fun i hi => ?_, ?_⟩
          · simp only [Pi.add_apply, unitV]
            rw [hsup i (by omega), if_neg (by omega)]; simp
          · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            rw [← hsum, sum_unitV _ j hj, hDj]
            have h2 : ι o + ι o = 0 := hchar (ι o)
            rw [hι]
            linear_combination h2
    · rw [hAx] at hx
      simp only at hx
      have e := Option.some.inj hx
      obtain ⟨hsup, hsum⟩ := h.1 x v' hAx
      rw [← e]
      exact ⟨fun i hi => hsup i (by omega), hsum⟩
  have hunit : ∀ x, A x = none → x = q → (asgR (m := m) cp o (j + 1) x).isSome := by
    intro x hAx hxq
    have hxq' : x = firstNone (m := m) o A := hxq
    rw [hstep]; unfold stepN; rw [hAx]
    simp only
    rw [if_pos hxq']; rfl
  have hkeep : ∀ x, (A x).isSome → (asgR (m := m) cp o (j + 1) x).isSome := by
    intro x hAx
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hAx
    rw [hstep]; unfold stepN; rw [hw]; rfl
  have hsupp' : ∀ v : Fin m → ZMod 2, (∀ i : Fin m, j + 1 ≤ i.1 → v i = 0) →
      ∀ i : Fin m, j ≤ i.1 → Function.update v jj 0 i = 0 := by
    intro v hv i hi
    by_cases hij : i = jj
    · subst hij; simp
    · rw [Function.update_of_ne hij]
      exact hv i (by
        have : i.1 ≠ j := fun e => hij (Fin.ext e)
        omega)
  refine ⟨hval, ?_, ?_⟩
  · intro x
    constructor
    · intro hS
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hS
      exact ⟨v, hval x v hv⟩
    · rintro ⟨v, hsupp, hsum⟩
      have hsplit := sum_split (frameD cp o ι) v jj
      have hu := hsupp' v hsupp
      rcases eq_zero_or_one_of_card_two card_zmod2 (v jj) with hv0 | hv1
      · exact hkeep x ((h.2.1 x).2 ⟨_, hu, by rw [hsum, hsplit, hv0, zero_smul, add_zero]⟩)
      · by_cases hAx : (A x).isSome
        · exact hkeep x hAx
        · have hAxn : A x = none := by simpa using hAx
          by_cases hxq : x = q
          · exact hunit x hAxn hxq
          · set u := Function.update v jj 0 with hudef
            have hxu : ι x - ι o = ∑ i, u i • frameD cp o ι i + (ι q - ι o) := by
              rw [hsum, hsplit, hv1, one_smul, hDj]
            obtain ⟨y, hy⟩ : ∃ y, ι y = ι o + ∑ i, u i • frameD cp o ι i :=
              ⟨ι.symm _, Equiv.apply_symm_apply _ _⟩
            have hyS : (A y).isSome := (h.2.1 y).2 ⟨u, hu, by rw [hy]; abel⟩
            by_cases hyo : y = o
            · exfalso
              apply hxq
              apply ι.injective
              have : ∑ i, u i • frameD cp o ι i = 0 := by
                rw [hyo] at hy
                have := hy
                simpa using this
              rw [this, zero_add] at hxu
              exact sub_left_injective hxu
            · have hyq : y ≠ q := fun e => by
                rw [e] at hyS; rw [Option.isNone_iff_eq_none] at hqn; rw [hqn] at hyS; simp at hyS
              have hyx : y ≠ x := fun e => by
                rw [e] at hyS; rw [hAxn] at hyS; simp at hyS
              have hox : o ≠ x := fun e => by
                rw [← e] at hAxn; rw [hAxn] at hoS; simp at hoS
              have hcpy : cp y q o x = true := by
                rw [hcp y q o x hyq hyo hyx hqo (Ne.symm hxq) hox]
                have h2 : ι o + ι o = 0 := hchar (ι o)
                have e1 : ι x = (ι x - ι o) + ι o := by abel
                rw [e1, hxu, hy]
                linear_combination (-1 : Fin m → ZMod 2) * h2
              rw [hstep]; unfold stepN; rw [hAxn]
              simp only
              have hxq' : ¬ x = firstNone (m := m) o A := hxq
              rw [if_neg hxq']
              rcases hf : (List.finRange n).find? (fun s =>
                  decide (s ≠ o) && (A s).isSome && cp s (firstNone o A) o x) with _ | s
              · exfalso
                have := List.find?_eq_none.1 hf y (List.mem_finRange y)
                simp only [hyo, hyS, decide_not, Bool.and_true] at this
                rw [← hq] at this
                simp [hcpy] at this
              · have hs := List.find?_some hf
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
                obtain ⟨⟨-, hsS⟩, -⟩ := hs
                obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 hsS
                simp [hvs]
  · intro v hsupp hz
    have hsplit := sum_split (frameD cp o ι) v jj
    have hu := hsupp' v hsupp
    rcases eq_zero_or_one_of_card_two card_zmod2 (v jj) with hv0 | hv1
    · have : Function.update v jj 0 = v := by
        rw [← hv0]; exact Function.update_eq_self _ _
      rw [this] at hu
      exact h.2.2 v hu hz
    · exfalso
      have hz' : ∑ i, (Function.update v jj 0) i • frameD cp o ι i + (ι q - ι o) = 0 := by
        rw [hsplit, hv1, one_smul, hDj] at hz; exact hz
      have heq := eq_of_add_two card_zmod2 hz'
      have : (A q).isSome := (h.2.1 q).2 ⟨_, hu, heq.symm⟩
      rw [Option.isNone_iff_eq_none] at hqn
      rw [hqn] at this
      simp at this

end GaloisGroups.E2E.Geometry
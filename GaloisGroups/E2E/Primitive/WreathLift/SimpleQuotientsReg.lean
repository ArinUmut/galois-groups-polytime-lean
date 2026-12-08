import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt

/-!
# Regular Nonabelian Simplicity Checker for `SimpleQuotients`

Decides in polynomial time `poly(B + |qGens|)` whether `Q = ⟨qGens⟩ ≤ Perm (Fin B)` is a
regular nonabelian simple permutation group of order and degree `B ≥ 60`, matching
`MatchesTarget (.order B)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Regular Nonabelian Simplicity Checker (`isNonabelianSimpleRegularP`) -/

section RegularSimple

/-- Decide whether `Q = ⟨qGens⟩ ≤ Perm (Fin B)` is a regular nonabelian simple permutation group
of degree and order `B ≥ 60`.

Uncharged local steps: `groupOrderP`, `allGroupEltsP`, `commutatorSubgroupP`,
`normalClosureP`, and scanning the `B` elements of `Q`. -/
def isNonabelianSimpleRegularP (B : ℕ) (qGens : List (Perm (Fin B))) : GProg Bool := do
  if hB : B < 60 then pure false
  else
    let ord ← groupOrderP B qGens
    if ord ≠ B then pure false
    else
      let elts ← allGroupEltsP B qGens B
      let h0 : Fin B := ⟨0, by omega⟩
      if !(elts.all fun g => decide (g h0 = h0 → g = 1)) then pure false
      else
        let cg ← commutatorSubgroupP B qGens qGens
        let cOrd ← groupOrderP B cg
        if cOrd ≠ B then pure false
        else
          elts.foldlM (fun acc x =>
            if acc then
              if x = 1 then pure true
              else do
                let nc ← normalClosureP B qGens [x]
                let ncOrd ← groupOrderP B nc
                pure (decide (ncOrd = B))
            else pure false) true

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.isNonabelianSimpleRegularP

private lemma foldl_bool_and_eq_true {α : Type*} (f : α → Bool) (l : List α) :
    l.foldl (fun acc x => if acc then f x else false) true = true ↔ ∀ x ∈ l, f x = true := by
  have hgen : ∀ init : Bool,
      l.foldl (fun acc x => if acc then f x else false) init = true ↔
        init = true ∧ ∀ x ∈ l, f x = true := by
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih]
      cases init
      · simp
      · simp [List.mem_cons]
  simpa using hgen true

private lemma normalClosureGen_singleton_subset {n : ℕ} (aGens : List (Perm (Fin n)))
    {x : Perm (Fin n)} (hx : x ∈ genGroup aGens) :
    normalClosureGen aGens [x] ≤ genGroup aGens :=
  normalClosureGen_le
    (by rw [genGroup_le_iff]; intro y hy; rcases List.mem_singleton.1 hy with rfl; exact hx)
    (fun a ha k hk => (genGroup aGens).mul_mem ((genGroup aGens).mul_mem ha hk)
      ((genGroup aGens).inv_mem ha))

private lemma matchesTarget_order_iff {B : ℕ} (Q : Subgroup (Perm (Fin B))) :
    MatchesTarget (.order B) Q ↔
      60 ≤ B ∧ Nat.card Q = B ∧ IsSimpleGroup Q ∧
      (⁅(⊤ : Subgroup Q), ⊤⁆ : Subgroup Q) = ⊤ ∧ ∀ g ∈ Q, ∀ x : Fin B, g x = x → g = 1 :=
  Iff.rfl

theorem isNonabelianSimpleRegularP_spec (O : GOracle) (B : ℕ) (qGens : List (Perm (Fin B))) :
    (isNonabelianSimpleRegularP B qGens).run O = true ↔
      MatchesTarget (.order B) (genGroup qGens) := by
  dsimp only [isNonabelianSimpleRegularP]
  refine Iff.trans ?_ (matchesTarget_order_iff (genGroup qGens)).symm
  by_cases hB : B < 60
  · rw [dite_eq_left hB]; simp only [Prog.run_pure', Bool.false_eq_true, false_iff]
    intro h; omega
  · rw [dite_eq_right hB]
    simp only [Prog.run_bind, run_groupOrderP]
    by_cases hord : Nat.card (genGroup qGens) ≠ B
    · rw [ite_eq_left hord]; simp only [Prog.run_pure', Bool.false_eq_true, false_iff]
      intro h; exact hord h.2.1
    · rw [ite_eq_right hord, Prog.run_bind]
      have hcard : Nat.card (genGroup qGens) = B := not_not.1 hord
      have hB60 : 60 ≤ B := by omega
      have hB1 : 1 ≤ B := by omega
      have helts := allGroupEltsP_spec O qGens hB1 hcard.le
      let h0 : Fin B := ⟨0, by omega⟩
      by_cases hreg : (!((allGroupEltsP B qGens B).run O |>.all fun g => decide (g h0 = h0 → g = 1))) = true
      · rw [ite_eq_left hreg]; simp only [Prog.run_pure', Bool.false_eq_true, false_iff]
        rintro ⟨_, _, _, _, hstab⟩
        rw [Bool.not_eq_true'] at hreg
        have htrue : ((allGroupEltsP B qGens B).run O |>.all fun g => decide (g h0 = h0 → g = 1)) = true := by
          rw [List.all_eq_true]
          intro g hg
          simp only [decide_eq_true_eq]
          exact hstab g ((helts.2.2.2 g).1 hg) h0
        rw [htrue] at hreg
        cases hreg
      · rw [ite_eq_right hreg, Prog.run_bind, Prog.run_bind, run_groupOrderP]
        have hfix0 : ∀ g ∈ genGroup qGens, g h0 = h0 → g = 1 := by
          intro g hg hgh0
          have hg_elts := (helts.2.2.2 g).2 hg
          rw [Bool.not_eq_true', Bool.not_eq_false] at hreg
          have hg_dec := List.all_eq_true.1 hreg g hg_elts
          simp only [decide_eq_true_eq] at hg_dec
          exact hg_dec hgh0
        have hstab : ∀ g ∈ genGroup qGens, ∀ x : Fin B, g x = x → g = 1 := by
          let f : genGroup qGens → Fin B := fun g => g.1 h0
          have hinj : Function.Injective f := by
            intro g₁ g₂ heq
            have hinv : (g₂⁻¹ * g₁).1 h0 = h0 := by
              change g₂.1⁻¹ (g₁.1 h0) = h0
              rw [show g₁.1 h0 = g₂.1 h0 from heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
            have h1 := hfix0 (g₂⁻¹ * g₁).1 (g₂⁻¹ * g₁).2 hinv
            exact (eq_of_inv_mul_eq_one (Subtype.ext h1)).symm
          have : Fintype (genGroup qGens) := Fintype.ofFinite _
          have hbij : Function.Bijective f :=
            (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fin]⟩
          intro g hg x hgx
          obtain ⟨q, hqx⟩ := hbij.2 x
          have hqx' : q.1 h0 = x := hqx
          have hqinv : (q.1⁻¹ * g * q.1) h0 = h0 := by
            rw [Perm.mul_apply, Perm.mul_apply, hqx', hgx, ← hqx', ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
          have h1 : q.1⁻¹ * g * q.1 = 1 := hfix0 _
            ((genGroup qGens).mul_mem ((genGroup qGens).mul_mem ((genGroup qGens).inv_mem q.2) hg) q.2)
            hqinv
          calc g = q.1 * (q.1⁻¹ * g * q.1) * q.1⁻¹ := by group
            _ = q.1 * 1 * q.1⁻¹ := by rw [h1]
            _ = 1 := by group
        have hcomm_sub : ⁅genGroup qGens, genGroup qGens⁆ ≤ genGroup qGens := by
          rw [Subgroup.commutator_le]
          intro x hx y hy
          rw [commutatorElement_def]
          exact (genGroup qGens).mul_mem
            ((genGroup qGens).mul_mem ((genGroup qGens).mul_mem hx hy) ((genGroup qGens).inv_mem hx))
            ((genGroup qGens).inv_mem hy)
        have hcomm_eq : genGroup ((commutatorSubgroupP B qGens qGens).run O) =
            ⁅genGroup qGens, genGroup qGens⁆ := (commutatorSubgroupP_spec O B qGens qGens).1
        by_cases hcOrd : Nat.card (genGroup ((commutatorSubgroupP B qGens qGens).run O)) ≠ B
        · rw [ite_eq_left hcOrd]; simp only [Prog.run_pure', Bool.false_eq_true, false_iff]
          rintro ⟨_, _, _, hperf, _⟩
          apply hcOrd
          rw [hcomm_eq]
          have hsub : ⁅genGroup qGens, genGroup qGens⁆ = genGroup qGens := by
            calc ⁅genGroup qGens, genGroup qGens⁆
                = ⁅(⊤ : Subgroup (genGroup qGens)).map (genGroup qGens).subtype,
                    (⊤ : Subgroup (genGroup qGens)).map (genGroup qGens).subtype⁆ := by
                  rw [Subgroup.map_top, Subgroup.range_subtype]
              _ = (⁅(⊤ : Subgroup (genGroup qGens)), (⊤ : Subgroup (genGroup qGens))⁆).map
                    (genGroup qGens).subtype := (Subgroup.map_commutator _ _ _).symm
              _ = (⊤ : Subgroup (genGroup qGens)).map (genGroup qGens).subtype :=
                  congrArg (fun S : Subgroup (genGroup qGens) => S.map (genGroup qGens).subtype) hperf
              _ = genGroup qGens := by rw [Subgroup.map_top, Subgroup.range_subtype]
          rw [hsub, hcard]
        · rw [ite_eq_right hcOrd]
          have hcomm_top : (⁅(⊤ : Subgroup (genGroup qGens)), (⊤ : Subgroup (genGroup qGens))⁆ :
              Subgroup (genGroup qGens)) = ⊤ := by
            have hcg_card : Nat.card (⁅genGroup qGens, genGroup qGens⁆ : Subgroup (Perm (Fin B))) = B := by
              rw [← hcomm_eq]; exact not_not.1 hcOrd
            have hsub : ⁅genGroup qGens, genGroup qGens⁆ = genGroup qGens :=
              Subgroup.eq_of_le_of_card_ge hcomm_sub (by rw [hcg_card, hcard])
            apply (Subgroup.map_injective (genGroup qGens).subtype_injective)
            rw [Subgroup.map_commutator, Subgroup.map_top, Subgroup.range_subtype, hsub]
          rw [run_foldlM]
          have hstep_eq : ∀ x,
              (if x = 1 then (pure true : GProg Bool)
               else do let nc ← normalClosureP B qGens [x]; let ncOrd ← groupOrderP B nc; pure (decide (ncOrd = B))).run O =
              decide (x = 1 ∨ Nat.card (normalClosureGen qGens [x]) = B) := by
            intro x
            by_cases hx1 : x = 1
            · simp [hx1]
            · simp only [hx1, ↓reduceIte, Prog.run_bind, run_groupOrderP, Prog.run_pure']
              rw [(normalClosureP_spec O B qGens [x]).1]
              simp
          have hfold_eq : (((allGroupEltsP B qGens B).run O).foldl
              (fun acc x => (if acc then
                if x = 1 then pure true
                else do let nc ← normalClosureP B qGens [x]; let ncOrd ← groupOrderP B nc; pure (decide (ncOrd = B))
                else pure false : GProg Bool).run O) true = true) ↔
              ∀ x ∈ genGroup qGens, x = 1 ∨ Nat.card (normalClosureGen qGens [x]) = B := by
            have hcongr : ∀ l : List (Perm (Fin B)), ∀ init : Bool,
                l.foldl (fun acc x => (if acc then
                  if x = 1 then pure true
                  else do let nc ← normalClosureP B qGens [x]; let ncOrd ← groupOrderP B nc; pure (decide (ncOrd = B))
                  else pure false : GProg Bool).run O) init =
                l.foldl (fun acc x => if acc then decide (x = 1 ∨ Nat.card (normalClosureGen qGens [x]) = B) else false) init := by
              intro l
              induction l with
              | nil => intro init; rfl
              | cons a l ih =>
                intro init
                rw [List.foldl_cons, List.foldl_cons, ih]
                cases init
                · rfl
                · rw [ite_eq_left rfl, hstep_eq a, ite_eq_left rfl]
            rw [hcongr, foldl_bool_and_eq_true]
            constructor
            · intro h x hx
              simpa using h x ((helts.2.2.2 x).2 hx)
            · intro h x hx
              simpa using h x ((helts.2.2.2 x).1 hx)
          rw [hfold_eq]
          constructor
          · intro hnc
            refine ⟨hB60, hcard, ?_, hcomm_top, hstab⟩
            have : Nontrivial (genGroup qGens) :=
              Finite.one_lt_card_iff_nontrivial.1 (by rw [hcard]; omega)
            refine ⟨fun N hN => ?_⟩
            by_cases hbot : N = ⊥
            · exact Or.inl hbot
            · right
              have hex : ∃ x : genGroup qGens, x ∈ N ∧ x ≠ 1 := by
                by_contra hno
                apply hbot
                rw [eq_bot_iff]
                intro x hx
                rw [Subgroup.mem_bot]
                by_contra hx1
                exact hno ⟨x, hx, hx1⟩
              obtain ⟨x, hxN, hx1⟩ := hex
              have hx1' : x.1 ≠ 1 := fun h => hx1 (Subtype.ext h)
              rcases hnc x.1 x.2 with hbad | hnc_card
              · exact absurd hbad hx1'
              · have hnc_eq : normalClosureGen qGens [x.1] = genGroup qGens :=
                  Subgroup.eq_of_le_of_card_ge (normalClosureGen_singleton_subset qGens x.2)
                    (by rw [hnc_card, hcard])
                have hNmap : genGroup [x.1] ≤ N.map (genGroup qGens).subtype := by
                  rw [genGroup_le_iff]
                  intro y hy
                  rcases List.mem_singleton.1 hy with rfl
                  exact ⟨x, hxN, rfl⟩
                have hnorm_map : ∀ a ∈ genGroup qGens, ∀ k ∈ N.map (genGroup qGens).subtype,
                    a * k * a⁻¹ ∈ N.map (genGroup qGens).subtype := by
                  rintro a ha _ ⟨y, hyN, rfl⟩
                  refine ⟨⟨a, ha⟩ * y * ⟨a, ha⟩⁻¹, hN.conj_mem _ hyN ⟨a, ha⟩, rfl⟩
                have hle : genGroup qGens ≤ N.map (genGroup qGens).subtype :=
                  hnc_eq.symm.le.trans (normalClosureGen_le hNmap hnorm_map)
                rw [eq_top_iff]
                intro y _
                have hy := hle y.2
                rcases Subgroup.mem_map.1 hy with ⟨z, hzN, hzy⟩
                have : z = y := Subtype.ext hzy
                rwa [← this]
          · rintro ⟨_, _, hsimp, _, _⟩ x hx
            by_cases hx1 : x = 1
            · exact Or.inl hx1
            · right
              let K : Subgroup (genGroup qGens) := (normalClosureGen qGens [x]).subgroupOf (genGroup qGens)
              have hK_norm : K.Normal := by
                refine ⟨fun k hk a => ?_⟩
                exact conj_mem_normalClosureGen a.2 hk
              have hx_mem : (⟨x, hx⟩ : genGroup qGens) ∈ K :=
                genGroup_le_normalClosureGen qGens [x] (mem_genGroup_of_mem List.mem_cons_self)
              have hKne : K ≠ ⊥ := by
                intro hbot
                rw [hbot, Subgroup.mem_bot] at hx_mem
                exact hx1 (congrArg Subtype.val hx_mem)
              have : K.Normal := hK_norm
              have hKtop : K = ⊤ := (hsimp.eq_bot_or_eq_top_of_normal K).resolve_left hKne
              have hle_G : genGroup qGens ≤ normalClosureGen qGens [x] := by
                intro g hg
                have : (⟨g, hg⟩ : genGroup qGens) ∈ (⊤ : Subgroup (genGroup qGens)) := trivial
                rw [← hKtop] at this
                exact this
              have heq := le_antisymm (normalClosureGen_singleton_subset qGens hx) hle_G
              rw [heq, hcard]

theorem cost_isNonabelianSimpleRegularP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (B : ℕ) (qGens : List (Perm (Fin B))),
      (isNonabelianSimpleRegularP B qGens).cost O ≤ K * (B + qGens.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ka, hKa⟩ := cost_allGroupEltsP hO
  obtain ⟨Kc, hKc⟩ := cost_commutatorSubgroupP hO
  obtain ⟨Kn, hKn⟩ := cost_normalClosureP hO
  let F : ℕ → ℕ := fun X =>
    Ko * (X + 2) ^ Ko + (Ka * (2 * (X + 2)) ^ Ka + (Kc * (2 * (X + 2)) ^ Kc +
      (Ko * ((X + 2) * (X + 2)) ^ Ko + (X + 2) * (Kn * (2 * (X + 2)) ^ Kn + Ko * ((X + 2) * (X + 2)) ^ Ko))))
  have hF : PolyB F := by
    have hXp2 : PolyB (fun X => X + 2) := polyB_add polyB_id (polyB_const 2)
    have h2Xp2 : PolyB (fun X => 2 * (X + 2)) := polyB_mul (polyB_const 2) hXp2
    have hX2 : PolyB (fun X => (X + 2) * (X + 2)) := polyB_mul hXp2 hXp2
    exact polyB_add (polyB_mul (polyB_const Ko) (polyB_pow hXp2 Ko))
      (polyB_add (polyB_mul (polyB_const Ka) (polyB_pow h2Xp2 Ka))
        (polyB_add (polyB_mul (polyB_const Kc) (polyB_pow h2Xp2 Kc))
          (polyB_add (polyB_mul (polyB_const Ko) (polyB_pow hX2 Ko))
            (polyB_mul hXp2 (polyB_add (polyB_mul (polyB_const Kn) (polyB_pow h2Xp2 Kn))
              (polyB_mul (polyB_const Ko) (polyB_pow hX2 Ko)))))))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun B qGens => ?_⟩
  set N0 := B + qGens.length
  set N := N0 + 2
  have hN1 : 1 ≤ N := by omega
  dsimp only [isNonabelianSimpleRegularP]
  by_cases hB : B < 60
  · rw [dite_eq_left hB]; simp only [Prog.cost_pure']; omega
  · rw [dite_eq_right hB, Prog.cost_bind, run_groupOrderP]
    have h1 : (groupOrderP B qGens).cost O ≤ Ko * N ^ Ko :=
      (hKo B qGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    by_cases hord : Nat.card (genGroup qGens) ≠ B
    · rw [ite_eq_left hord, Prog.cost_pure']
      exact h1.trans ((by dsimp only [F]; exact Nat.le_add_right _ _ : Ko * N ^ Ko ≤ F N0).trans (hK N0))
    · rw [ite_eq_right hord, Prog.cost_bind]
      have hcard : Nat.card (genGroup qGens) = B := not_not.1 hord
      have helts := allGroupEltsP_spec O qGens (by omega) hcard.le
      have h2 : (allGroupEltsP B qGens B).cost O ≤ Ka * (2 * N) ^ Ka :=
        (hKa B qGens B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N, N0]; omega) _))
      by_cases hreg : (!((allGroupEltsP B qGens B).run O |>.all fun g => decide (g ⟨0, by omega⟩ = ⟨0, by omega⟩ → g = 1))) = true
      · rw [ite_eq_left hreg, Prog.cost_pure']
        exact (Nat.add_le_add h1 h2).trans ((by dsimp only [F]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _ : Ko * N ^ Ko + Ka * (2 * N) ^ Ka ≤ F N0).trans (hK N0))
      · rw [ite_eq_right hreg, Prog.cost_bind, Prog.cost_bind, run_groupOrderP]
        have h3 : (commutatorSubgroupP B qGens qGens).cost O ≤ Kc * (2 * N) ^ Kc :=
          (hKc B qGens qGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N, N0]; omega) _))
        have hcg_len := (commutatorSubgroupP_spec O B qGens qGens).2
        have h4 : (groupOrderP B ((commutatorSubgroupP B qGens qGens).run O)).cost O ≤
            Ko * (N * N) ^ Ko := by
          refine (hKo B _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
          have hBB : B * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
          have hBN : B + 2 ≤ N := by omega
          nlinarith
        by_cases hcOrd : Nat.card (genGroup ((commutatorSubgroupP B qGens qGens).run O)) ≠ B
        · rw [ite_eq_left hcOrd, Prog.cost_pure']
          exact (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))).trans
            ((by dsimp only [F]; exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _) _ : Ko * N ^ Ko + (Ka * (2 * N) ^ Ka + (Kc * (2 * N) ^ Kc + Ko * (N * N) ^ Ko)) ≤ F N0).trans (hK N0))
        · rw [ite_eq_right hcOrd]
          let body : Bool → Perm (Fin B) → GProg Bool := fun acc x =>
            if acc then
              if x = 1 then pure true
              else do
                let nc ← normalClosureP B qGens [x]
                let ncOrd ← groupOrderP B nc
                pure (decide (ncOrd = B))
            else pure false
          have hbody : ∀ acc : Bool, ∀ x ∈ (allGroupEltsP B qGens B).run O,
              (body acc x).cost O ≤ Kn * (2 * N) ^ Kn + Ko * (N * N) ^ Ko := by
            intro acc x _
            cases acc
            · simp [body]
            · dsimp only [body]
              rw [ite_eq_left rfl]
              by_cases hx1 : x = 1
              · simp [hx1]
              · rw [ite_eq_right hx1, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
                have hn1 : (normalClosureP B qGens [x]).cost O ≤ Kn * (2 * N) ^ Kn :=
                  (hKn B qGens [x]).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N, N0]; simp; omega) _))
                have hnc_len := (normalClosureP_spec O B qGens [x]).2
                have hn2 : (groupOrderP B ((normalClosureP B qGens [x]).run O)).cost O ≤
                    Ko * (N * N) ^ Ko := by
                  refine (hKo B _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
                  have hBB : B * B ≤ (B + 1) * (B + 1) := Nat.mul_le_mul (by omega) (by omega)
                  have hBN : B + 2 ≤ N := by dsimp only [N, N0]; omega
                  nlinarith
                exact Nat.add_le_add hn1 hn2
          have h5 := (Prog.cost_foldlM_le O body _ true hbody).trans
            (Nat.mul_le_mul_right _ (by have := helts.2.2.1; omega))
          have h5B : B * (Kn * (2 * N) ^ Kn + Ko * (N * N) ^ Ko) ≤ N * (Kn * (2 * N) ^ Kn + Ko * (N * N) ^ Ko) :=
            Nat.mul_le_mul_right _ (by omega)
          have hsum : (groupOrderP B qGens).cost O + ((allGroupEltsP B qGens B).cost O +
              ((commutatorSubgroupP B qGens qGens).cost O +
                ((groupOrderP B ((commutatorSubgroupP B qGens qGens).run O)).cost O +
                  ((allGroupEltsP B qGens B).run O |>.foldlM body true).cost O))) ≤ F N0 := by
            dsimp only [F]
            exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 (h5.trans h5B))))
          exact hsum.trans (hK N0)

end RegularSimple

end GaloisGroups.E2E.Primitive.SimpleQuotients

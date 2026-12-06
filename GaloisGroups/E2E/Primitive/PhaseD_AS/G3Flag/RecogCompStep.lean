import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogGrassEquiv

/-!
# Family `G3` Grassmann Step Completeness (`PhaseD_AS.G3Flag.RecogCompStep`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open scoped LinearAlgebra.Projectivization Matrix

section RecogCompStep

private def mkEdgeResults {m : ℕ} (G : CompGraph m) (edges : List (Fin m × Fin m)) :=
  edges.map fun (u, w) =>
    let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
    let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
    let R := C.filter fun x => !(x ∈ L')
    match splitTwoCliquesB G R with
    | none => none
    | some (K₁, K₂) =>
      some (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂))

private def mkOkInter {m m' : ℕ} (S : Fin m' → List (Fin m)) : Bool :=
  (List.finRange m').all fun i => (List.finRange m').all fun j =>
    i == j || decide ((interFinList (S i) (S j)).length ≤ 1)

private def grassStepTail {m : ℕ} (edgeResults : List (Option (ℕ × List (Fin m) × List (Fin m)))) :
    Option (ℕ × (Σ m' : ℕ, (Fin m' → List (Fin m)) × CompGraph m')) :=
  if edgeResults.any Option.isNone then none
  else
    let unboxed := edgeResults.filterMap id
    let qs := (unboxed.map (·.1)).eraseDups
    match qs with
    | [q] =>
      if !isPrimePowerB q then none
      else
        let calC := ((unboxed.flatMap fun p => [p.2.1, p.2.2])).eraseDups
        let sizes := (calC.map List.length).eraseDups
        let selectS : Option (List (List (Fin m))) :=
          match sizes with
          | [s₁, s₂] =>
            let big := max s₁ s₂
            some (calC.filter fun s => s.length == big)
          | [_] =>
            let K := calC.length
            let B_adj : CompGraph K :=
              ⟨fun i j =>
                let σi := calC[i.1]'i.2
                let σj := calC[j.1]'j.2
                i != j && (interFinList σi σj).length == q + 1⟩
            match isConnectedBipartiteB B_adj with
            | some (c0, _) => some (c0.map fun (i : Fin K) => calC[i.1]'i.2)
            | none => none
          | _ => none
        match selectS with
        | none => none
        | some S =>
          if S.length < m then
            let K := S.length
            let okInter := (List.finRange K).all fun i => (List.finRange K).all fun j =>
              i == j || (interFinList (S[i.1]'i.2) (S[j.1]'j.2)).length ≤ 1
            if !okInter then none
            else
              let G' : CompGraph K := ⟨fun i j =>
                i != j && !(interFinList (S[i.1]'i.2) (S[j.1]'j.2)).isEmpty⟩
              some (q, ⟨K, (fun i => S[i.1]'i.2), G'⟩)
          else none
    | _ => none

set_option maxHeartbeats 600000 in
/-- One step of `grassStep` on `JqGraph K d r` (`2 ≤ r`, `2 * r < d`, `K = GaloisField p e`):
strictly hits the 2-size branch (`isStrictGrassStepB = true`), returning `q = p^e`, `S` indexing
all star cliques `Gr_{r - 1}(K^d)`, and `G' = JqGraph K d (r - 1)`. -/
theorem grassStep_Jq_complete (p : ℕ) [Fact p.Prime] {e d r m : ℕ} (he : 1 ≤ e) (hr : 2 ≤ r) (h2r : 2 * r < d)
    (ev : Fin m ≃ { U : Submodule (GaloisField p e) (Fin d → GaloisField p e) // Module.finrank (GaloisField p e) U = r }) :
    let K := GaloisField p e
    let G := JqGraph K ev
    isStrictGrassStepB G = true ∧
    ∃ (m' : ℕ) (S : Fin m' → List (Fin m)) (G' : CompGraph m')
      (ev' : Fin m' ≃ { A : Submodule K (Fin d → K) // Module.finrank K A = r - 1 }),
      grassStep G = some (p ^ e, ⟨m', S, G'⟩) ∧
      m' < m ∧
      (∀ (i : Fin m') (u : Fin m), u ∈ S i ↔ (ev' i).1 ≤ (ev u).1) ∧
      G' = JqGraph K ev' := by
  classical
  set K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hq_eq : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ p ^ e := hq_eq ▸ Fintype.one_lt_card
  set G := JqGraph K ev
  have hm_eq : m = qBinom (p ^ e) d r := by
    have := Nat.card_congr ev; rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_grassmann_eq_qBinom, hq_eq] at this
    exact this
  -- On any edge `(u, w)` of `G`, characterize `C, L', R, K₁, K₂` explicitly!
  have hedge_analysis : ∀ u w : Fin m, G.adj u w = true →
      let U := (ev u).1; let W := (ev w).1
      let A := U ⊓ W; let B := U ⊔ W
      let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
      let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
      let R := C.filter fun x => !(x ∈ L')
      Module.finrank K A = r - 1 ∧ Module.finrank K B = r + 1 ∧
      (∀ x : Fin m, x ∈ C ↔ x ≠ u ∧ x ≠ w ∧ (A ≤ (ev x).1 ∨ (ev x).1 ≤ B)) ∧
      (∀ x : Fin m, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ A ≤ (ev x).1 ∧ (ev x).1 ≤ B) ∧
      L'.length + 1 = p ^ e ∧
      ∃ K₁ K₂ : List (Fin m), splitTwoCliquesB G R = some (K₁, K₂) ∧
        (((∀ x, x ∈ canonFinList ([u, w] ++ L' ++ K₁) ↔ A ≤ (ev x).1) ∧
          (∀ x, x ∈ canonFinList ([u, w] ++ L' ++ K₂) ↔ (ev x).1 ≤ B)) ∨
         ((∀ x, x ∈ canonFinList ([u, w] ++ L' ++ K₁) ↔ (ev x).1 ≤ B) ∧
          (∀ x, x ∈ canonFinList ([u, w] ++ L' ++ K₂) ↔ A ≤ (ev x).1))) := by
    intro u w huw
    simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at huw
    obtain ⟨huw_ne, hAdim⟩ := huw
    set U := (ev u).1; set W := (ev w).1; set A := U ⊓ W; set B := U ⊔ W
    have hUdim : Module.finrank K U = r := (ev u).2
    have hWdim : Module.finrank K W = r := (ev w).2
    have hAdim' : Module.finrank K A = r - 1 := hAdim
    have hBdim : Module.finrank K B = r + 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq U W
      change Module.finrank K B + Module.finrank K A = Module.finrank K U + Module.finrank K W at this
      rw [hUdim, hWdim, hAdim'] at this; omega
    set C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
    have hC_iff : ∀ x : Fin m, x ∈ C ↔ x ≠ u ∧ x ≠ w ∧ (A ≤ (ev x).1 ∨ (ev x).1 ≤ B) := fun x => by
      simp only [C, G, JqGraph, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        bne_iff_ne, ne_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨hx1, hx2⟩, ⟨_, hUX⟩⟩, ⟨_, hWX⟩⟩
        refine ⟨hx1, hx2, ?_⟩
        by_cases hAX : A ≤ (ev x).1
        · exact Or.inl hAX
        · right
          -- `U ∩ X ≠ W ∩ X` (otherwise `U ∩ X ≤ U ∩ W = A`, forcing `U ∩ X = A ≤ X`, contradiction!)
          have hne : U ⊓ (ev x).1 ≠ W ⊓ (ev x).1 := fun heq => hAX (by
            have hle : U ⊓ (ev x).1 ≤ A := le_inf inf_le_left (heq ▸ inf_le_left)
            have heqA := Submodule.eq_of_le_of_finrank_eq hle (by rw [hUX, hAdim'])
            exact heqA ▸ inf_le_right)
          have hlt : U ⊓ (ev x).1 < (U ⊓ (ev x).1) ⊔ (W ⊓ (ev x).1) :=
            lt_of_le_of_ne le_sup_left fun h => hne
              (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [hWX, hUX])).symm
          have hgt := Submodule.finrank_lt_finrank_of_lt hlt
          have hleX : (U ⊓ (ev x).1) ⊔ (W ⊓ (ev x).1) ≤ (ev x).1 := sup_le inf_le_right inf_le_right
          have hXeq := Submodule.eq_of_le_of_finrank_eq hleX (by
            have h1 := Submodule.finrank_mono hleX; rw [hUX] at hgt; rw [(ev x).2] at h1 ⊢; omega)
          rw [← hXeq]; exact sup_le (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_right)
      · rintro ⟨hx1, hx2, hAX | hXB⟩
        · have hdim : ∀ (Y : Submodule K (Fin d → K)), Module.finrank K Y = r → A ≤ Y → Y ≠ (ev x).1 →
              Module.finrank K (Y ⊓ (ev x).1 : Submodule K (Fin d → K)) = r - 1 := fun Y hY hAY hne => by
            have h1 := Submodule.finrank_mono (le_inf hAY hAX)
            have hlt : Y ⊓ (ev x).1 < Y := lt_of_le_of_ne inf_le_left fun h => hne
              (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [hY, (ev x).2]))
            have h2 := Submodule.finrank_lt_finrank_of_lt hlt
            change Module.finrank K (Y ⊓ (ev x).1 : Submodule K (Fin d → K)) < Module.finrank K Y at h2
            change Module.finrank K A ≤ Module.finrank K (Y ⊓ (ev x).1 : Submodule K (Fin d → K)) at h1
            rw [hAdim'] at h1; rw [hY] at h2; omega
          exact ⟨⟨⟨hx1, hx2⟩, Ne.symm hx1, hdim U (ev u).2 inf_le_left (fun h => hx1 (ev.injective (Subtype.ext h)).symm)⟩,
            Ne.symm hx2, hdim W (ev w).2 inf_le_right (fun h => hx2 (ev.injective (Subtype.ext h)).symm)⟩
        · have hdim : ∀ (Y : Submodule K (Fin d → K)), Module.finrank K Y = r → Y ≤ B → Y ≠ (ev x).1 →
              Module.finrank K (Y ⊓ (ev x).1 : Submodule K (Fin d → K)) = r - 1 := fun Y hY hYB hne => by
            have hsup : Y ⊔ (ev x).1 = B := by
              have hlt : Y < Y ⊔ (ev x).1 := lt_of_le_of_ne le_sup_left fun h => hne
                (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [(ev x).2, hY])).symm
              have h1 := Submodule.finrank_lt_finrank_of_lt hlt
              have h2 := Submodule.finrank_mono (sup_le hYB hXB)
              exact Submodule.eq_of_le_of_finrank_eq (sup_le hYB hXB) (by rw [hY] at h1; rw [hBdim] at h2 ⊢; omega)
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq Y (ev x).1
            rw [hsup, hBdim, hY, (ev x).2] at h1; omega
          exact ⟨⟨⟨hx1, hx2⟩, Ne.symm hx1, hdim U (ev u).2 le_sup_left (fun h => hx1 (ev.injective (Subtype.ext h)).symm)⟩,
            Ne.symm hx2, hdim W (ev w).2 le_sup_right (fun h => hx2 (ev.injective (Subtype.ext h)).symm)⟩
    -- Nonemptiness of `S \ T` and `T \ S`!
    have hST_card : Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B } = p ^ e + 1 :=
      hq_eq ▸ card_grass_line K (by omega) (by omega) (inf_le_left.trans le_sup_left) hAdim' hBdim
    have hS_card : Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 } = qBinom (p ^ e) (d - r + 1) 1 :=
      hq_eq ▸ card_star_clique K (by omega) (by omega) A hAdim'
    have hT_card : Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B } = qBinom (p ^ e) (r + 1) 1 :=
      hq_eq ▸ card_top_clique K (by omega) B hBdim
    have hq_2_lt : p ^ e + 1 < qBinom (p ^ e) (r + 1) 1 := by
      have h1 : p ^ e + 1 = qBinom (p ^ e) 2 1 := by rw [qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
      rw [h1]; exact qBinom_one_strictMono hq2 (by omega)
    have hT_lt_S : qBinom (p ^ e) (r + 1) 1 < qBinom (p ^ e) (d - r + 1) 1 :=
      qBinom_one_strictMono hq2 (by omega)
    have hex_S_notT : ∃ x : Fin m, A ≤ (ev x).1 ∧ ¬ (ev x).1 ≤ B := by
      by_contra h; push Not at h
      have hle : Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 } ≤
          Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B } := by
        let _ : Fintype { U : Submodule K (Fin d → K) // Module.finrank K U = r } := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let f : { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 } →
            { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B } :=
          fun X => ⟨X.1, X.2, by obtain ⟨x, hx⟩ := ev.surjective X.1; rw [← hx]; exact h x (hx.symm ▸ X.2)⟩
        exact Fintype.card_le_of_injective f fun a b h0 => Subtype.ext (congrArg (fun z => z.1) h0)
      rw [hS_card, hST_card] at hle; omega
    have hex_T_notS : ∃ x : Fin m, (ev x).1 ≤ B ∧ ¬ A ≤ (ev x).1 := by
      by_contra h; push Not at h
      have hle : Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B } ≤
          Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B } := by
        let _ : Fintype { U : Submodule K (Fin d → K) // Module.finrank K U = r } := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        let f : { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B } →
            { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B } :=
          fun X => ⟨X.1, by obtain ⟨x, hx⟩ := ev.surjective X.1; rw [← hx]; exact h x (hx.symm ▸ X.2), X.2⟩
        exact Fintype.card_le_of_injective f fun a b h0 => Subtype.ext (congrArg (fun z => z.1) h0)
      rw [hT_card, hST_card] at hle; omega
    -- No edges between `S \ T` and `T \ S`!
    have hno_edge_ST : ∀ x y : Fin m, A ≤ (ev x).1 → ¬ (ev x).1 ≤ B → (ev y).1 ≤ B → ¬ A ≤ (ev y).1 → G.adj x y = false := by
      intro x y hAx hxB hyB hyA
      rw [Bool.eq_false_iff]; simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      rintro ⟨_, hXY⟩
      -- If `dim(X ∩ Y) = r - 1`: `X ∩ Y ≤ Y ≤ B`, and `A ≤ X`; if `A = X ∩ Y` then `A ≤ Y`, contra `hyA`!
      -- Otherwise `A ≠ X ∩ Y`, so `A ⊔ (X ∩ Y) = X` (since both have dim `r - 1` inside `X` of dim `r`),
      -- hence `X = A ⊔ (X ∩ Y) ≤ B`, contra `hxB`!
      have hne : A ≠ (ev x).1 ⊓ (ev y).1 := fun h => hyA (h ▸ inf_le_right)
      have hlt : A < A ⊔ ((ev x).1 ⊓ (ev y).1) :=
        lt_of_le_of_ne le_sup_left fun h => hne (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [hXY, hAdim'])).symm
      have hleX : A ⊔ ((ev x).1 ⊓ (ev y).1) ≤ (ev x).1 := sup_le hAx inf_le_left
      have hXeq := Submodule.eq_of_le_of_finrank_eq hleX (by
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono hleX; rw [hAdim'] at h1; rw [(ev x).2] at h2 ⊢; omega)
      exact hxB (hXeq ▸ sup_le (inf_le_left.trans le_sup_left) (inf_le_right.trans hyB))
    have hclq_S : ∀ x y : Fin m, A ≤ (ev x).1 → A ≤ (ev y).1 → x = y ∨ G.adj x y = true := fun x y hx hy => by
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right; simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        refine ⟨hxy, ?_⟩
        have h1 := Submodule.finrank_mono (le_inf hx hy)
        have hlt : (ev x).1 ⊓ (ev y).1 < (ev x).1 := lt_of_le_of_ne inf_le_left fun h => hxy
          (ev.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [(ev x).2, (ev y).2]))))
        have h2 := Submodule.finrank_lt_finrank_of_lt hlt
        change Module.finrank K A ≤ Module.finrank K ((ev x).1 ⊓ (ev y).1 : Submodule K (Fin d → K)) at h1
        change Module.finrank K ((ev x).1 ⊓ (ev y).1 : Submodule K (Fin d → K)) < Module.finrank K (ev x).1 at h2
        rw [hAdim'] at h1; rw [(ev x).2] at h2; omega
    have hclq_T : ∀ x y : Fin m, (ev x).1 ≤ B → (ev y).1 ≤ B → x = y ∨ G.adj x y = true := fun x y hx hy => by
      by_cases hxy : x = y
      · exact Or.inl hxy
      · right; simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        refine ⟨hxy, ?_⟩
        have hlt : (ev x).1 < (ev x).1 ⊔ (ev y).1 := lt_of_le_of_ne le_sup_left fun h => hxy
          (ev.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [(ev y).2, (ev x).2])))).symm
        have h1 := Submodule.finrank_lt_finrank_of_lt hlt
        have h2 := Submodule.finrank_mono (sup_le hx hy)
        have hsup := Submodule.eq_of_le_of_finrank_eq (sup_le hx hy) (by
          change Module.finrank K (ev x).1 < Module.finrank K ((ev x).1 ⊔ (ev y).1 : Submodule K (Fin d → K)) at h1
          change Module.finrank K ((ev x).1 ⊔ (ev y).1 : Submodule K (Fin d → K)) ≤ Module.finrank K B at h2
          change Module.finrank K ((ev x).1 ⊔ (ev y).1 : Submodule K (Fin d → K)) = Module.finrank K B
          rw [(ev x).2] at h1; rw [hBdim] at h2 ⊢; omega)
        have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ev x).1 (ev y).1
        change Module.finrank K ((ev x).1 ⊔ (ev y).1 : Submodule K (Fin d → K)) +
          Module.finrank K ((ev x).1 ⊓ (ev y).1 : Submodule K (Fin d → K)) =
          Module.finrank K (ev x).1 + Module.finrank K (ev y).1 at h3
        rw [hsup, hBdim, (ev x).2, (ev y).2] at h3; omega
    -- Characterize `L'` and `L'.length + 1 = p^e`
    set L' := C.filter fun x => C.all fun y => x == y || G.adj x y
    have hL'_iff : ∀ x : Fin m, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ A ≤ (ev x).1 ∧ (ev x).1 ≤ B := fun x => by
      simp only [L', List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, hC_iff]
      constructor
      · rintro ⟨⟨hx1, hx2, hAX | hXB⟩, hall⟩
        · refine ⟨hx1, hx2, hAX, ?_⟩
          by_contra hxB
          obtain ⟨y, hyB, hyA⟩ := hex_T_notS
          have hy1 : y ≠ u := fun h => hyA (h ▸ inf_le_left)
          have hy2 : y ≠ w := fun h => hyA (h ▸ inf_le_right)
          rcases hall y ⟨hy1, hy2, Or.inr hyB⟩ with rfl | hadj
          · exact hyA hAX
          · rw [hno_edge_ST x y hAX hxB hyB hyA] at hadj; cases hadj
        · refine ⟨hx1, hx2, ?_, hXB⟩
          by_contra hxA
          obtain ⟨y, hyA, hyB⟩ := hex_S_notT
          have hy1 : y ≠ u := fun h => hyB (h ▸ le_sup_left)
          have hy2 : y ≠ w := fun h => hyB (h ▸ le_sup_right)
          rcases hall y ⟨hy1, hy2, Or.inl hyA⟩ with rfl | hadj
          · exact hxA hyA
          · have hsymG : G.adj y x = G.adj x y := by
              rw [Bool.eq_iff_iff]
              simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
              exact and_congr ne_comm (by rw [inf_comm])
            rw [← hsymG, hno_edge_ST y x hyA hyB hXB hxA] at hadj; cases hadj
      · rintro ⟨hx1, hx2, hAX, hXB⟩
        refine ⟨⟨hx1, hx2, Or.inl hAX⟩, fun y hy => ?_⟩
        rcases hy with ⟨_, _, hAY | hYB⟩
        · exact hclq_S x y hAX hAY
        · exact hclq_T x y hXB hYB
    have hL'_len : L'.length + 1 = p ^ e := by
      have hnd : L'.Nodup := ((List.nodup_finRange m).filter _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hcard_line : (Finset.univ.filter fun x : Fin m => A ≤ (ev x).1 ∧ (ev x).1 ≤ B).card = p ^ e + 1 := by
        rw [← hST_card, ← Fintype.card_subtype]
        let _ : Fintype { U : Submodule K (Fin d → K) // Module.finrank K U = r } := Fintype.ofFinite _
        have := Fintype.card_congr
          ({ toFun := fun ⟨x, hx⟩ => ⟨ev x, hx⟩
             invFun := fun ⟨X, hX⟩ => ⟨ev.symm X, by simpa using hX⟩
             left_inv := fun ⟨x, _⟩ => Subtype.ext (ev.symm_apply_apply x)
             right_inv := fun ⟨X, _⟩ => Subtype.ext (ev.apply_symm_apply X) } :
            { x : Fin m // A ≤ (ev x).1 ∧ (ev x).1 ≤ B } ≃
              { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 ∧ X.1 ≤ B })
        rw [Nat.card_eq_fintype_card]; exact this
      have hsplit : (Finset.univ.filter fun x : Fin m => A ≤ (ev x).1 ∧ (ev x).1 ≤ B) =
          insert u (insert w L'.toFinset) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          List.mem_toFinset, hL'_iff]
        constructor
        · intro h; by_cases h1 : x = u
          · exact Or.inl h1
          · by_cases h2 : x = w
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨h1, h2, h⟩)
        · rintro (rfl | rfl | ⟨_, _, h⟩)
          · exact ⟨inf_le_left, le_sup_left⟩
          · exact ⟨inf_le_right, le_sup_right⟩
          · exact h
      rw [hsplit, Finset.card_insert_of_notMem (by simp [huw_ne, hL'_iff]),
        Finset.card_insert_of_notMem (by simp [hL'_iff])] at hcard_line
      omega
    -- `splitTwoCliquesB G R` splits `R` into `(S \ T, T \ S)` (or swapped)!
    set R := C.filter fun x => !(x ∈ L')
    have hR_iff : ∀ x : Fin m, x ∈ R ↔ (A ≤ (ev x).1 ∧ ¬ (ev x).1 ≤ B) ∨ ((ev x).1 ≤ B ∧ ¬ A ≤ (ev x).1) := fun x => by
      simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hC_iff, hL'_iff]
      constructor
      · rintro ⟨⟨hx1, hx2, h1 | h2⟩, hnot⟩
        · exact Or.inl ⟨h1, fun hB => hnot ⟨hx1, hx2, h1, hB⟩⟩
        · exact Or.inr ⟨h2, fun hA => hnot ⟨hx1, hx2, hA, h2⟩⟩
      · rintro (⟨hA, hB⟩ | ⟨hB, hA⟩)
        · exact ⟨⟨fun h => hB (h ▸ le_sup_left), fun h => hB (h ▸ le_sup_right), Or.inl hA⟩, fun h => hB h.2.2.2⟩
        · exact ⟨⟨fun h => hA (h ▸ inf_le_left), fun h => hA (h ▸ inf_le_right), Or.inr hB⟩, fun h => hA h.2.2.1⟩
    obtain ⟨xS, hxSA, hxSB⟩ := hex_S_notT
    obtain ⟨xT, hxTB, hxTA⟩ := hex_T_notS
    have hR_ne : R ≠ [] := List.ne_nil_of_mem ((hR_iff xS).2 (Or.inl ⟨hxSA, hxSB⟩))
    cases hRc : R with
    | nil => exact absurd hRc hR_ne
    | cons a₀ rs =>
      have ha0 := (hR_iff a₀).1 (hRc ▸ List.mem_cons_self)
      set K₁ := (a₀ :: rs).filter fun x => x == a₀ || G.adj a₀ x
      set K₂ := (a₀ :: rs).filter fun x => !(x == a₀ || G.adj a₀ x)
      have hsymG : ∀ x y, G.adj x y = G.adj y x := fun x y => by
        rw [Bool.eq_iff_iff]
        simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
        exact and_congr ne_comm (by rw [inf_comm])
      have hK_char : ((∀ x, x ∈ K₁ ↔ A ≤ (ev x).1 ∧ ¬ (ev x).1 ≤ B) ∧ (∀ x, x ∈ K₂ ↔ (ev x).1 ≤ B ∧ ¬ A ≤ (ev x).1)) ∨
          ((∀ x, x ∈ K₁ ↔ (ev x).1 ≤ B ∧ ¬ A ≤ (ev x).1) ∧ (∀ x, x ∈ K₂ ↔ A ≤ (ev x).1 ∧ ¬ (ev x).1 ≤ B)) := by
        rcases ha0 with ⟨haA, haB⟩ | ⟨haB, haA⟩
        · left; constructor <;> intro x <;>
            simp only [K₁, K₂, ← hRc, List.mem_filter, hR_iff, Bool.or_eq_true, beq_iff_eq,
              Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          · constructor
            · rintro ⟨h1 | h2, hxa⟩
              · exact h1
              · exfalso; rcases hxa with rfl | hadj
                · exact h2.2 haA
                · rw [hno_edge_ST a₀ x haA haB h2.1 h2.2] at hadj; cases hadj
            · intro hx; exact ⟨Or.inl hx, (hclq_S a₀ x haA hx.1).imp Eq.symm id⟩
          · constructor
            · rintro ⟨h1 | h2, hne, hna⟩
              · exfalso; rcases hclq_S a₀ x haA h1.1 with rfl | h
                · exact hne rfl
                · rw [h] at hna; cases hna
              · exact h2
            · intro hx; exact ⟨Or.inr hx, fun h => hx.2 (h ▸ haA), hno_edge_ST a₀ x haA haB hx.1 hx.2⟩
        · right; constructor <;> intro x <;>
            simp only [K₁, K₂, ← hRc, List.mem_filter, hR_iff, Bool.or_eq_true, beq_iff_eq,
              Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          · constructor
            · rintro ⟨h1 | h2, hxa⟩
              · exfalso; rcases hxa with rfl | hadj
                · exact haA h1.1
                · rw [hsymG, hno_edge_ST x a₀ h1.1 h1.2 haB haA] at hadj; cases hadj
              · exact h2
            · intro hx; exact ⟨Or.inr hx, (hclq_T a₀ x haB hx.1).imp Eq.symm id⟩
          · constructor
            · rintro ⟨h1 | h2, hne, hna⟩
              · exact h1
              · exfalso; rcases hclq_T a₀ x haB h2.1 with rfl | h
                · exact hne rfl
                · rw [h] at hna; cases hna
            · intro hx; exact ⟨Or.inl hx, fun h => haA (h ▸ hx.1), by rw [hsymG]; exact hno_edge_ST x a₀ hx.1 hx.2 haB haA⟩
      have hsp_ok : splitTwoCliquesB G R = some (K₁, K₂) := by
        unfold splitTwoCliquesB; rw [hRc]; dsimp only
        have hcond : (!K₁.isEmpty && !K₂.isEmpty && isCliqueB G K₁ && isCliqueB G K₂ &&
            K₁.all (fun x => K₂.all fun y => !G.adj x y)) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            g3_ne_nil_iff_exists_mem, isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
          rcases hK_char with ⟨hK1, hK2⟩ | ⟨hK1, hK2⟩
          · exact ⟨⟨⟨⟨⟨xS, (hK1 xS).2 ⟨hxSA, hxSB⟩⟩, ⟨xT, (hK2 xT).2 ⟨hxTB, hxTA⟩⟩⟩,
              fun x hx y hy => hclq_S x y ((hK1 x).1 hx).1 ((hK1 y).1 hy).1⟩,
              fun x hx y hy => hclq_T x y ((hK2 x).1 hx).1 ((hK2 y).1 hy).1⟩,
              fun x hx y hy => hno_edge_ST x y ((hK1 x).1 hx).1 ((hK1 x).1 hx).2 ((hK2 y).1 hy).1 ((hK2 y).1 hy).2⟩
          · exact ⟨⟨⟨⟨⟨xT, (hK1 xT).2 ⟨hxTB, hxTA⟩⟩, ⟨xS, (hK2 xS).2 ⟨hxSA, hxSB⟩⟩⟩,
              fun x hx y hy => hclq_T x y ((hK1 x).1 hx).1 ((hK1 y).1 hy).1⟩,
              fun x hx y hy => hclq_S x y ((hK2 x).1 hx).1 ((hK2 y).1 hy).1⟩,
              fun x hx y hy => by rw [hsymG]; exact hno_edge_ST y x ((hK2 y).1 hy).1 ((hK2 y).1 hy).2 ((hK1 x).1 hx).1 ((hK1 x).1 hx).2⟩
        rw [ite_eq_left hcond]
      refine ⟨hAdim, hBdim, hC_iff, hL'_iff, hL'_len, K₁, K₂, hsp_ok, ?_⟩
      have hcanon_mem : ∀ (L : List (Fin m)) (x : Fin m), x ∈ canonFinList L ↔ x ∈ L := fun L x => by
        simp [canonFinList]
      have hL'_mem : ∀ x : Fin m, x ∈ List.filter (fun x => C.all fun y => x == y || G.adj x y) C ↔
          x ≠ u ∧ x ≠ w ∧ A ≤ (ev x).1 ∧ (ev x).1 ≤ B := hL'_iff
      rcases hK_char with ⟨hK1, hK2⟩ | ⟨hK1, hK2⟩
      · left; constructor <;> intro x <;>
          simp only [hcanon_mem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL'_mem, hK1, hK2]
        · constructor
          · rintro (((rfl | rfl) | ⟨_, _, hA, _⟩) | ⟨hA, _⟩)
            · exact inf_le_left
            · exact inf_le_right
            · exact hA
            · exact hA
          · intro hA; by_cases h1 : x = u
            · exact Or.inl (Or.inl (Or.inl h1))
            · by_cases h2 : x = w
              · exact Or.inl (Or.inl (Or.inr h2))
              · by_cases hB : (ev x).1 ≤ B
                · exact Or.inl (Or.inr ⟨h1, h2, hA, hB⟩)
                · exact Or.inr ⟨hA, hB⟩
        · constructor
          · rintro (((rfl | rfl) | ⟨_, _, _, hB⟩) | ⟨hB, _⟩)
            · exact le_sup_left
            · exact le_sup_right
            · exact hB
            · exact hB
          · intro hB; by_cases h1 : x = u
            · exact Or.inl (Or.inl (Or.inl h1))
            · by_cases h2 : x = w
              · exact Or.inl (Or.inl (Or.inr h2))
              · by_cases hA : A ≤ (ev x).1
                · exact Or.inl (Or.inr ⟨h1, h2, hA, hB⟩)
                · exact Or.inr ⟨hB, hA⟩
      · right; constructor <;> intro x <;>
          simp only [hcanon_mem, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL'_mem, hK1, hK2]
        · constructor
          · rintro (((rfl | rfl) | ⟨_, _, _, hB⟩) | ⟨hB, _⟩)
            · exact le_sup_left
            · exact le_sup_right
            · exact hB
            · exact hB
          · intro hB; by_cases h1 : x = u
            · exact Or.inl (Or.inl (Or.inl h1))
            · by_cases h2 : x = w
              · exact Or.inl (Or.inl (Or.inr h2))
              · by_cases hA : A ≤ (ev x).1
                · exact Or.inl (Or.inr ⟨h1, h2, hA, hB⟩)
                · exact Or.inr ⟨hB, hA⟩
        · constructor
          · rintro (((rfl | rfl) | ⟨_, _, hA, _⟩) | ⟨hA, _⟩)
            · exact inf_le_left
            · exact inf_le_right
            · exact hA
            · exact hA
          · intro hA; by_cases h1 : x = u
            · exact Or.inl (Or.inl (Or.inl h1))
            · by_cases h2 : x = w
              · exact Or.inl (Or.inl (Or.inr h2))
              · by_cases hB : (ev x).1 ≤ B
                · exact Or.inl (Or.inr ⟨h1, h2, hA, hB⟩)
                · exact Or.inr ⟨hA, hB⟩
  -- Every star `A ∈ Gr_{r - 1}` and every top `B ∈ Gr_{r + 1}` arises from some edge `u.1 < w.1`!
  have hstar_ex : ∀ A : Submodule K (Fin d → K), Module.finrank K A = r - 1 →
      ∃ u w : Fin m, u.1 < w.1 ∧ G.adj u w = true ∧ (ev u).1 ⊓ (ev w).1 = A := by
    intro A hA
    have hcard : 2 ≤ Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 } := by
      rw [card_star_clique K (by omega) (by omega) A hA, hq_eq]
      have h1 : 2 < qBinom (p ^ e) (d - r + 1) 1 := by
        calc 2 ≤ p ^ e := hq2
          _ < p ^ e + 1 := by omega
          _ = qBinom (p ^ e) 2 1 := by rw [qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
          _ < qBinom (p ^ e) (d - r + 1) 1 := qBinom_one_strictMono hq2 (by omega)
      omega
    let _ : Fintype { U : Submodule K (Fin d → K) // Module.finrank K U = r } := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    have : Nontrivial { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 } :=
      Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨⟨X₁, hX1⟩, ⟨X₂, hX2⟩, hne⟩ :=
      exists_pair_ne { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // A ≤ X.1 }
    have hX12 : X₁ ≠ X₂ := fun h => hne (Subtype.ext h)
    let u0 := ev.symm X₁; let w0 := ev.symm X₂
    have huw0 : u0 ≠ w0 := fun h => hX12 (ev.symm.injective h)
    have hinf_eq : ∀ a b : Fin m, a ≠ b → A ≤ (ev a).1 → A ≤ (ev b).1 → (ev a).1 ⊓ (ev b).1 = A := fun a b hab ha hb => by
      have hlt : (ev a).1 ⊓ (ev b).1 < (ev a).1 := lt_of_le_of_ne inf_le_left fun h => hab
        (ev.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ inf_le_right) (by rw [(ev a).2, (ev b).2]))))
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_mono (le_inf ha hb)
      change Module.finrank K ((ev a).1 ⊓ (ev b).1 : Submodule K (Fin d → K)) < Module.finrank K (ev a).1 at h1
      change Module.finrank K A ≤ Module.finrank K ((ev a).1 ⊓ (ev b).1 : Submodule K (Fin d → K)) at h2
      rw [(ev a).2] at h1; rw [hA] at h2
      exact (Submodule.eq_of_le_of_finrank_eq (le_inf ha hb) (by
        change Module.finrank K A = Module.finrank K ((ev a).1 ⊓ (ev b).1 : Submodule K (Fin d → K))
        rw [hA]; omega)).symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw0) with hlt | hgt
    · have hi := hinf_eq u0 w0 huw0 (by simpa [u0] using hX1) (by simpa [w0] using hX2)
      refine ⟨u0, w0, hlt, ?_, hi⟩
      simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨huw0, by change Module.finrank K ((ev u0).1 ⊓ (ev w0).1 : Submodule K (Fin d → K)) = r - 1; rw [hi, hA]⟩
    · have hi := hinf_eq w0 u0 huw0.symm (by simpa [w0] using hX2) (by simpa [u0] using hX1)
      refine ⟨w0, u0, hgt, ?_, hi⟩
      simp only [G, JqGraph, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨huw0.symm, by change Module.finrank K ((ev w0).1 ⊓ (ev u0).1 : Submodule K (Fin d → K)) = r - 1; rw [hi, hA]⟩
  have htop_ex : ∀ B : Submodule K (Fin d → K), Module.finrank K B = r + 1 →
      ∃ u w : Fin m, u.1 < w.1 ∧ G.adj u w = true ∧ (ev u).1 ⊔ (ev w).1 = B := by
    intro B hB
    have hcard : 2 ≤ Nat.card { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B } := by
      rw [card_top_clique K (by omega) B hB, hq_eq]
      have h1 : 2 < qBinom (p ^ e) (r + 1) 1 := by
        calc 2 ≤ p ^ e := hq2
          _ < p ^ e + 1 := by omega
          _ = qBinom (p ^ e) 2 1 := by rw [qBinom_one_eq_sum]; simp [Finset.sum_range_succ]; omega
          _ < qBinom (p ^ e) (r + 1) 1 := qBinom_one_strictMono hq2 (by omega)
      omega
    let _ : Fintype { U : Submodule K (Fin d → K) // Module.finrank K U = r } := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hcard
    have : Nontrivial { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B } :=
      Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨⟨X₁, hX1⟩, ⟨X₂, hX2⟩, hne⟩ :=
      exists_pair_ne { X : { U : Submodule K (Fin d → K) // Module.finrank K U = r } // X.1 ≤ B }
    have hX12 : X₁ ≠ X₂ := fun h => hne (Subtype.ext h)
    let u0 := ev.symm X₁; let w0 := ev.symm X₂
    have huw0 : u0 ≠ w0 := fun h => hX12 (ev.symm.injective h)
    have hsup_eq : ∀ a b : Fin m, a ≠ b → (ev a).1 ≤ B → (ev b).1 ≤ B →
        (ev a).1 ⊔ (ev b).1 = B ∧ Module.finrank K ((ev a).1 ⊓ (ev b).1 : Submodule K (Fin d → K)) = r - 1 := fun a b hab ha hb => by
      have hlt : (ev a).1 < (ev a).1 ⊔ (ev b).1 := lt_of_le_of_ne le_sup_left fun h => hab
        (ev.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [(ev b).2, (ev a).2])))).symm
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := Submodule.finrank_mono (sup_le ha hb)
      change Module.finrank K (ev a).1 < Module.finrank K ((ev a).1 ⊔ (ev b).1 : Submodule K (Fin d → K)) at h1
      change Module.finrank K ((ev a).1 ⊔ (ev b).1 : Submodule K (Fin d → K)) ≤ Module.finrank K B at h2
      rw [(ev a).2] at h1; rw [hB] at h2
      have hs := Submodule.eq_of_le_of_finrank_eq (sup_le ha hb) (by
        change Module.finrank K ((ev a).1 ⊔ (ev b).1 : Submodule K (Fin d → K)) = Module.finrank K B
        rw [hB]; omega)
      have h3 := Submodule.finrank_sup_add_finrank_inf_eq (ev a).1 (ev b).1
      change Module.finrank K ((ev a).1 ⊔ (ev b).1 : Submodule K (Fin d → K)) +
        Module.finrank K ((ev a).1 ⊓ (ev b).1 : Submodule K (Fin d → K)) =
        Module.finrank K (ev a).1 + Module.finrank K (ev b).1 at h3
      rw [hs, hB, (ev a).2, (ev b).2] at h3; exact ⟨hs, by omega⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw0) with hlt | hgt
    · obtain ⟨hs, hi⟩ := hsup_eq u0 w0 huw0 (by simpa [u0] using hX1) (by simpa [w0] using hX2)
      exact ⟨u0, w0, hlt, by simp [G, JqGraph, huw0, hi], hs⟩
    · obtain ⟨hs, hi⟩ := hsup_eq w0 u0 huw0.symm (by simpa [w0] using hX2) (by simpa [u0] using hX1)
      exact ⟨w0, u0, hgt, by simp [G, JqGraph, huw0.symm, hi], hs⟩
  -- Unfold `isStrictGrassStepB` and `grassStep` on `G`!
  set edges := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w => if u.1 < w.1 && G.adj u w then some (u, w) else none
  have hedges_ne : edges ≠ [] := by
    have hA_ex : ∃ A : Submodule K (Fin d → K), Module.finrank K A = r - 1 := by
      refine ⟨Submodule.span K (Set.range fun j : Fin (r - 1) => (Pi.single ⟨j.1, by omega⟩ (1 : K) : Fin d → K)), ?_⟩
      have hli : LinearIndependent K (fun j : Fin (r - 1) => (Pi.single ⟨j.1, by omega⟩ (1 : K) : Fin d → K)) := by
        rw [Fintype.linearIndependent_iff]; intro c hc j
        have hj := congrFun hc ⟨j.1, by omega⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
        rw [Finset.sum_eq_single j] at hj
        · simpa using hj
        · intro i _ hij; simp [Pi.single_eq_of_ne (show (⟨j.1, by omega⟩ : Fin d) ≠ ⟨i.1, by omega⟩ by
            intro h; exact hij (Fin.ext (by simpa using (congrArg Fin.val h).symm)))]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨A, hA⟩ := hA_ex
    obtain ⟨u, w, hlt, hadj, -⟩ := hstar_ex A hA
    exact List.ne_nil_of_mem (a := (u, w)) (List.mem_flatMap.2 ⟨u, List.mem_finRange u,
      List.mem_filterMap.2 ⟨w, List.mem_finRange w, by simp [hlt, hadj]⟩⟩)
  -- Star and top clique sizes
  set sBig := qBinom (p ^ e) (d - r + 1) 1
  set sSmall := qBinom (p ^ e) (r + 1) 1
  have hs_lt : sSmall < sBig := qBinom_one_strictMono hq2 (by omega)
  have hstar_len : ∀ (A : Submodule K (Fin d → K)), Module.finrank K A = r - 1 →
      ((List.finRange m).filter fun x => decide (A ≤ (ev x).1)).length = sBig := fun A hA => by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    have hcard := card_star_clique K (by omega) (by omega) A hA
    rw [hq_eq] at hcard; dsimp only [sBig]; rw [← hcard, Nat.card_eq_fintype_card]
    have heq : ((List.finRange m).filter fun x => decide (A ≤ (ev x).1)).toFinset.card =
        Fintype.card { x : Fin m // A ≤ (ev x).1 } := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [heq]; exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨ev x, hx⟩, invFun := fun ⟨X, hX⟩ => ⟨ev.symm X, by simpa using hX⟩,
        left_inv := fun ⟨x, _⟩ => Subtype.ext (ev.symm_apply_apply x),
        right_inv := fun ⟨X, _⟩ => Subtype.ext (ev.apply_symm_apply X) }
  have htop_len : ∀ (B : Submodule K (Fin d → K)), Module.finrank K B = r + 1 →
      ((List.finRange m).filter fun x => decide ((ev x).1 ≤ B)).length = sSmall := fun B hB => by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    have hcard := card_top_clique K (by omega) B hB
    rw [hq_eq] at hcard; dsimp only [sSmall]; rw [← hcard, Nat.card_eq_fintype_card]
    have heq : ((List.finRange m).filter fun x => decide ((ev x).1 ≤ B)).toFinset.card =
        Fintype.card { x : Fin m // (ev x).1 ≤ B } := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    rw [heq]; exact Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨ev x, hx⟩, invFun := fun ⟨X, hX⟩ => ⟨ev.symm X, by simpa using hX⟩,
        left_inv := fun ⟨x, _⟩ => Subtype.ext (ev.symm_apply_apply x),
        right_inv := fun ⟨X, _⟩ => Subtype.ext (ev.apply_symm_apply X) }
  -- Now evaluate `isStrictGrassStepB G` and `grassStep G`!
  unfold isStrictGrassStepB grassStep; dsimp only
  cases hed : edges with
  | nil => exact absurd hed hedges_ne
  | cons e₀ es =>
    dsimp only [edges] at hed
    rw [hed]
    set edgeResults := mkEdgeResults G (e₀ :: es)
    have hmem_e : ∀ p ∈ e₀ :: es, p.1.1 < p.2.1 ∧ G.adj p.1 p.2 = true := fun ⟨u, w⟩ h => by
      rw [← hed, List.mem_flatMap] at h
      obtain ⟨u', -, hw'⟩ := h; obtain ⟨w', -, hif⟩ := List.mem_filterMap.1 hw'
      split_ifs at hif with hc; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
      simpa [Bool.and_eq_true] using hc
    have hany_false : edgeResults.any Option.isNone = false := by
      rw [Bool.eq_false_iff]; intro h; obtain ⟨o, ho, hoN⟩ := List.any_eq_true.1 h
      obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 ho
      obtain ⟨-, -, -, -, -, K₁, K₂, hsp, -⟩ := hedge_analysis u w (hmem_e (u, w) huw).2
      dsimp only at hoN
      have hsp' : splitTwoCliquesB G (List.filter (fun x => !decide (x ∈ List.filter (fun x => (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)).all fun y => x == y || G.adj x y) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)))) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m))) = some (K₁, K₂) := by
        convert hsp using 2
      rw [hsp'] at hoN; simp at hoN
    rw [ite_eq_right (by intro h; change edgeResults.any Option.isNone = true at h; rw [h] at hany_false; cases hany_false)]
    set unboxed := edgeResults.filterMap id
    have hunb_q : ∀ x ∈ unboxed, x.1 = p ^ e := by
      intro x hx; obtain ⟨o, ho, hx'⟩ := List.mem_filterMap.1 hx
      obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 ho
      obtain ⟨-, -, -, -, hLlen, K₁, K₂, hsp, -⟩ := hedge_analysis u w (hmem_e (u, w) huw).2
      dsimp only at hx'
      have hsp' : splitTwoCliquesB G (List.filter (fun x => !decide (x ∈ List.filter (fun x => (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)).all fun y => x == y || G.adj x y) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)))) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m))) = some (K₁, K₂) := by
        convert hsp using 2
      rw [hsp'] at hx'; obtain ⟨rfl⟩ := Option.some.inj hx'; exact hLlen
    have hqs : (unboxed.map (·.1)).eraseDups = [p ^ e] := by
      have hne_u : unboxed ≠ [] := by
        rcases ho : edgeResults.head (by simp [edgeResults, mkEdgeResults]) with _ | x
        · exfalso
          have hmem : none ∈ edgeResults := ho ▸ List.head_mem (by simp [edgeResults, mkEdgeResults])
          have htrue : edgeResults.any Option.isNone = true := List.any_eq_true.2 ⟨none, hmem, rfl⟩
          rw [htrue] at hany_false; cases hany_false
        · exact List.ne_nil_of_mem (List.mem_filterMap.2 ⟨some x, ho ▸ List.head_mem (by simp [edgeResults, mkEdgeResults]), rfl⟩)
      have hmem_pe : p ^ e ∈ (unboxed.map (·.1)).eraseDups := by
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil unboxed hne_u
        rw [List.mem_eraseDups, List.mem_map]; exact ⟨x, hx, hunb_q x hx⟩
      have hall_pe : ∀ y ∈ (unboxed.map (·.1)).eraseDups, y = p ^ e := fun y hy => by
        rw [List.mem_eraseDups, List.mem_map] at hy
        obtain ⟨x, hx, rfl⟩ := hy; exact hunb_q x hx
      cases hqlist : (unboxed.map (·.1)).eraseDups with
      | nil => rw [hqlist] at hmem_pe; cases hmem_pe
      | cons a l =>
        have ha : a = p ^ e := hall_pe a (hqlist ▸ List.mem_cons_self)
        subst ha; cases l with
        | nil => rfl
        | cons b l' =>
          have hb : b = p ^ e := hall_pe b (hqlist ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          have hnd := g3_nodup_eraseDups _ (unboxed.map (·.1)) le_rfl; rw [hqlist, hb, List.nodup_cons] at hnd
          exact absurd List.mem_cons_self hnd.1
    set calC := (unboxed.flatMap fun x => [x.2.1, x.2.2]).eraseDups
    -- Characterize `calC`: every element is either a star `(List.finRange m).filter (A ≤ ev x)` or a top `((ev x) ≤ B)`!
    have hcalC_mem : ∀ s : List (Fin m), s ∈ calC ↔
        (∃ A : Submodule K (Fin d → K), Module.finrank K A = r - 1 ∧ s = (List.finRange m).filter fun x => decide (A ≤ (ev x).1)) ∨
        (∃ B : Submodule K (Fin d → K), Module.finrank K B = r + 1 ∧ s = (List.finRange m).filter fun x => decide ((ev x).1 ≤ B)) := by
      intro s; rw [List.mem_eraseDups, List.mem_flatMap]; constructor
      · rintro ⟨x, hx, hxs⟩
        obtain ⟨o, ho, hx'⟩ := List.mem_filterMap.1 hx
        obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 ho
        obtain ⟨hAdim, hBdim, -, -, -, K₁, K₂, hsp, hor⟩ := hedge_analysis u w (hmem_e (u, w) huw).2
        dsimp only at hx'
        have hsp' : splitTwoCliquesB G (List.filter (fun x => !decide (x ∈ List.filter (fun x => (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)).all fun y => x == y || G.adj x y) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)))) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m))) = some (K₁, K₂) := by
          convert hsp using 2
        rw [hsp'] at hx'; obtain ⟨rfl⟩ := Option.some.inj hx'
        have hcanon_eq : ∀ (L : List (Fin m)) (P : Fin m → Prop) [DecidablePred P],
            (∀ z, z ∈ canonFinList L ↔ P z) → canonFinList L = (List.finRange m).filter fun z => decide (P z) := by
          intro L P _ hP; unfold canonFinList; congr 1; funext z
          rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
          have := hP z; simpa [canonFinList] using this
        rcases List.mem_cons.1 hxs with rfl | hxs'
        · rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl ⟨(ev u).1 ⊓ (ev w).1, hAdim, hcanon_eq _ _ h1⟩
          · exact Or.inr ⟨(ev u).1 ⊔ (ev w).1, hBdim, hcanon_eq _ _ h1⟩
        · rw [List.mem_singleton.1 hxs']
          rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr ⟨(ev u).1 ⊔ (ev w).1, hBdim, hcanon_eq _ _ h2⟩
          · exact Or.inl ⟨(ev u).1 ⊓ (ev w).1, hAdim, hcanon_eq _ _ h2⟩
      · rintro (⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩)
        · obtain ⟨u, w, hlt, hadj, hinf⟩ := hstar_ex A hA
          have huw : (u, w) ∈ e₀ :: es := by
            rw [← hed, List.mem_flatMap]; exact ⟨u, List.mem_finRange u, List.mem_filterMap.2 ⟨w, List.mem_finRange w, by simp [hlt, hadj]⟩⟩
          obtain ⟨-, -, -, -, -, K₁, K₂, hsp, hor⟩ := hedge_analysis u w hadj
          let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
          let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
          have hx_unb : (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂)) ∈ unboxed := by
            rw [List.mem_filterMap]; refine ⟨some _, List.mem_map.2 ⟨(u, w), huw, ?_⟩, rfl⟩
            dsimp only
            have hsp' : splitTwoCliquesB G (List.filter (fun x => !decide (x ∈ List.filter (fun x => (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)).all fun y => x == y || G.adj x y) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)))) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m))) = some (K₁, K₂) := by
              convert hsp using 2
            rw [hsp']
          refine ⟨_, hx_unb, ?_⟩
          have hcanon_eq : ∀ (L : List (Fin m)), (∀ z, z ∈ canonFinList L ↔ A ≤ (ev z).1) →
              (List.finRange m).filter (fun z => decide (A ≤ (ev z).1)) = canonFinList L := fun L hP => by
            unfold canonFinList; congr 1; funext z; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            have h := hP z; simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
            exact h.symm
          rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [hcanon_eq ([u, w] ++ L' ++ K₁) (fun z => by rw [← hinf]; exact h1 z)]; exact List.mem_cons_self
          · rw [hcanon_eq ([u, w] ++ L' ++ K₂) (fun z => by rw [← hinf]; exact h2 z)]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain ⟨u, w, hlt, hadj, hsup⟩ := htop_ex B hB
          have huw : (u, w) ∈ e₀ :: es := by
            rw [← hed, List.mem_flatMap]; exact ⟨u, List.mem_finRange u, List.mem_filterMap.2 ⟨w, List.mem_finRange w, by simp [hlt, hadj]⟩⟩
          obtain ⟨-, -, -, -, -, K₁, K₂, hsp, hor⟩ := hedge_analysis u w hadj
          let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
          let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
          have hx_unb : (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂)) ∈ unboxed := by
            rw [List.mem_filterMap]; refine ⟨some _, List.mem_map.2 ⟨(u, w), huw, ?_⟩, rfl⟩
            dsimp only
            have hsp' : splitTwoCliquesB G (List.filter (fun x => !decide (x ∈ List.filter (fun x => (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)).all fun y => x == y || G.adj x y) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m)))) (List.filter (fun x => x != u && x != w && G.adj u x && G.adj w x) (List.finRange m))) = some (K₁, K₂) := by
              convert hsp using 2
            rw [hsp']
          refine ⟨_, hx_unb, ?_⟩
          have hcanon_eq : ∀ (L : List (Fin m)), (∀ z, z ∈ canonFinList L ↔ (ev z).1 ≤ B) →
              (List.finRange m).filter (fun z => decide ((ev z).1 ≤ B)) = canonFinList L := fun L hP => by
            unfold canonFinList; congr 1; funext z; rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
            have h := hP z; simp only [canonFinList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
            exact h.symm
          rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
          · rw [hcanon_eq ([u, w] ++ L' ++ K₂) (fun z => by rw [← hsup]; exact h2 z)]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hcanon_eq ([u, w] ++ L' ++ K₁) (fun z => by rw [← hsup]; exact h1 z)]; exact List.mem_cons_self
    -- Show `(calC.map List.length).eraseDups` has length 2 (`{sBig, sSmall}`), with `max = sBig`!
    have hsBig_mem : sBig ∈ (calC.map List.length).eraseDups := by
      obtain ⟨hAdim, -, -, -, -, -, -, -, -⟩ := hedge_analysis e₀.1 e₀.2 (hmem_e e₀ List.mem_cons_self).2
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨_, (hcalC_mem _).2 (Or.inl ⟨(ev e₀.1).1 ⊓ (ev e₀.2).1, hAdim, rfl⟩), hstar_len _ hAdim⟩
    have hsSmall_mem : sSmall ∈ (calC.map List.length).eraseDups := by
      obtain ⟨-, hBdim, -, -, -, -, -, -, -⟩ := hedge_analysis e₀.1 e₀.2 (hmem_e e₀ List.mem_cons_self).2
      rw [List.mem_eraseDups, List.mem_map]
      exact ⟨_, (hcalC_mem _).2 (Or.inr ⟨(ev e₀.1).1 ⊔ (ev e₀.2).1, hBdim, rfl⟩), htop_len _ hBdim⟩
    have hsz_all : ∀ s ∈ (calC.map List.length).eraseDups, s = sBig ∨ s = sSmall := fun s hs => by
      rw [List.mem_eraseDups, List.mem_map] at hs
      obtain ⟨L, hL, rfl⟩ := hs
      rcases (hcalC_mem L).1 hL with ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩
      · exact Or.inl (hstar_len A hA)
      · exact Or.inr (htop_len B hB)
    have hsz_pair : (calC.map List.length).eraseDups = [sBig, sSmall] ∨
        (calC.map List.length).eraseDups = [sSmall, sBig] := by
      have hnd := g3_nodup_eraseDups _ (calC.map List.length) le_rfl
      rcases hsz : (calC.map List.length).eraseDups with _ | ⟨a, rest⟩
      · rw [hsz] at hsBig_mem; cases hsBig_mem
      · rcases rest with _ | ⟨b, rest'⟩
        · have ha := hsz_all a (hsz ▸ List.mem_cons_self)
          have hb1 : sBig = a := by simpa [hsz] using hsBig_mem
          have hb2 : sSmall = a := by simpa [hsz] using hsSmall_mem
          omega
        · cases rest' with
          | nil =>
            rw [hsz] at hnd; simp only [List.nodup_cons, List.mem_singleton] at hnd
            rcases hsz_all a (hsz ▸ List.mem_cons_self) with rfl | rfl <;>
              rcases hsz_all b (hsz ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
            · exact absurd rfl hnd.1
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hnd.1
          | cons c rest'' =>
            rw [hsz] at hnd
            have h1 := hsz_all a (hsz ▸ List.mem_cons_self)
            have h2 := hsz_all b (hsz ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            have h3 := hsz_all c (hsz ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            simp only [List.nodup_cons, List.mem_cons] at hnd
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl
            all_goals first | exact absurd (Or.inl rfl) hnd.1 | exact absurd (Or.inr (Or.inl rfl)) hnd.1 | exact absurd (Or.inl rfl) hnd.2.1
    have hstr_true : ((calC.map List.length).eraseDups.length == 2) = true := by
      rcases hsz_pair with h | h <;> simp [h]
    refine ⟨hstr_true, ?_⟩
    -- Both `[sBig, sSmall]` and `[sSmall, sBig]` give `big = sBig`!
    set Slist := calC.filter fun s => s.length == sBig
    -- Build bijection `ev' : Fin Slist.length ≃ Gr_{r - 1}(K^d)`!
    have hS_iff : ∀ s : List (Fin m), s ∈ Slist ↔
        ∃ A : Submodule K (Fin d → K), Module.finrank K A = r - 1 ∧
          s = (List.finRange m).filter fun x => decide (A ≤ (ev x).1) := fun s => by
      simp only [Slist, List.mem_filter, hcalC_mem, beq_iff_eq]; constructor
      · rintro ⟨⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩, hlen⟩
        · exact ⟨A, hA, rfl⟩
        · rw [htop_len B hB] at hlen; omega
      · rintro ⟨A, hA, rfl⟩; exact ⟨Or.inl ⟨A, hA, rfl⟩, hstar_len A hA⟩
    have hA_inj : ∀ A₁ A₂ : { A : Submodule K (Fin d → K) // Module.finrank K A = r - 1 },
        ((List.finRange m).filter fun x => decide (A₁.1 ≤ (ev x).1)) =
        ((List.finRange m).filter fun x => decide (A₂.1 ≤ (ev x).1)) → A₁ = A₂ := fun A₁ A₂ heq => by
      obtain ⟨u, w, -, -, hinf⟩ := hstar_ex A₁.1 A₁.2
      have hu2 : A₂.1 ≤ (ev u).1 := by
        have hu1 : u ∈ (List.finRange m).filter fun x => decide (A₁.1 ≤ (ev x).1) :=
          List.mem_filter.2 ⟨List.mem_finRange u, decide_eq_true (hinf ▸ inf_le_left)⟩
        rw [heq] at hu1; exact of_decide_eq_true (List.mem_filter.1 hu1).2
      have hw2 : A₂.1 ≤ (ev w).1 := by
        have hw1 : w ∈ (List.finRange m).filter fun x => decide (A₁.1 ≤ (ev x).1) :=
          List.mem_filter.2 ⟨List.mem_finRange w, decide_eq_true (hinf ▸ inf_le_right)⟩
        rw [heq] at hw1; exact of_decide_eq_true (List.mem_filter.1 hw1).2
      exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (hinf ▸ le_inf hu2 hw2) (by rw [A₂.2, A₁.2])).symm
    have hS_ex : ∀ i : Fin Slist.length, ∃ A : { A : Submodule K (Fin d → K) // Module.finrank K A = r - 1 },
        Slist[i.1]'i.2 = (List.finRange m).filter fun x => decide (A.1 ≤ (ev x).1) := fun i => by
      obtain ⟨A, hA, heq⟩ := (hS_iff _).1 (List.getElem_mem i.2); exact ⟨⟨A, hA⟩, heq⟩
    have hA_ex : ∀ A : { A : Submodule K (Fin d → K) // Module.finrank K A = r - 1 },
        ∃ i : Fin Slist.length, Slist[i.1]'i.2 = (List.finRange m).filter fun x => decide (A.1 ≤ (ev x).1) := fun A => by
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 ((hS_iff _).2 ⟨A.1, A.2, rfl⟩)
      exact ⟨⟨i, hi⟩, heq⟩
    have hSnd : Slist.Nodup := (g3_nodup_eraseDups _ _ le_rfl).filter _
    let ev' : Fin Slist.length ≃ { A : Submodule K (Fin d → K) // Module.finrank K A = r - 1 } :=
      { toFun := fun i => Classical.choose (hS_ex i)
        invFun := fun A => Classical.choose (hA_ex A)
        left_inv := fun i => Fin.ext ((List.Nodup.getElem_inj_iff hSnd).1
          ((Classical.choose_spec (hA_ex (Classical.choose (hS_ex i)))).trans (Classical.choose_spec (hS_ex i)).symm))
        right_inv := fun A => hA_inj _ _ ((Classical.choose_spec (hS_ex (Classical.choose (hA_ex A)))).symm.trans
          (Classical.choose_spec (hA_ex A))) }
    have hev'_spec : ∀ i : Fin Slist.length,
        Slist[i.1]'i.2 = (List.finRange m).filter fun x => decide ((ev' i).1 ≤ (ev x).1) :=
      fun i => Classical.choose_spec (hS_ex i)
    have hSlen_lt : Slist.length < m := by
      have hc : Slist.length = qBinom (p ^ e) d (r - 1) := by
        have := Nat.card_congr ev'
        rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_grassmann_eq_qBinom, hq_eq] at this; exact this
      rw [hc, hm_eq]; exact qBinom_lt_of_two_mul_lt hq2 (by omega) h2r
    have hokInter : mkOkInter (fun i : Fin Slist.length => Slist[i.1]'i.2) = true := by
      unfold mkOkInter
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      intro i j; by_cases hij : i = j
      · exact Or.inl hij
      · right; unfold interFinList
        rw [hev'_spec i, ← List.toFinset_card_of_nodup (((List.nodup_finRange m).filter _).filter _)]
        refine Finset.card_le_one.2 fun x hx y hy => ?_
        simp only [hev'_spec, List.mem_toFinset, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq] at hx hy
        have hneA : (ev' i).1 ≠ (ev' j).1 := fun h => hij (ev'.injective (Subtype.ext h))
        have hltA : (ev' i).1 < (ev' i).1 ⊔ (ev' j).1 :=
          lt_of_le_of_ne le_sup_left fun h => hneA (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [(ev' j).2, (ev' i).2])).symm
        have hgt := Submodule.finrank_lt_finrank_of_lt hltA
        change Module.finrank K (ev' i).1 < Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) at hgt
        rw [(ev' i).2] at hgt
        have hx_eq := Submodule.eq_of_le_of_finrank_eq (sup_le hx.1 hx.2) (by
          have hle := Submodule.finrank_mono (sup_le hx.1 hx.2)
          change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) ≤ Module.finrank K (ev x).1 at hle
          rw [(ev x).2] at hle
          change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) = Module.finrank K (ev x).1
          rw [(ev x).2]; omega)
        have hy_eq := Submodule.eq_of_le_of_finrank_eq (sup_le hy.1 hy.2) (by
          have hle := Submodule.finrank_mono (sup_le hy.1 hy.2)
          change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) ≤ Module.finrank K (ev y).1 at hle
          rw [(ev y).2] at hle
          change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) = Module.finrank K (ev y).1
          rw [(ev y).2]; omega)
        exact ev.injective (Subtype.ext (hx_eq.symm.trans hy_eq))
    let G' : CompGraph Slist.length :=
      ⟨fun i j => i != j && !(interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).isEmpty⟩
    refine ⟨Slist.length, fun i => Slist[i.1]'i.2, G', ev', ?_, hSlen_lt, fun i u => ?_, ?_⟩
    · change grassStepTail edgeResults =
        some (p ^ e, (⟨Slist.length, fun i => Slist[i.1]'i.2, G'⟩ : Σ m' : ℕ, (Fin m' → List (Fin m)) × CompGraph m'))
      unfold grassStepTail
      rw [ite_eq_right (by intro h; rw [h] at hany_false; cases hany_false)]
      dsimp only
      change (match (unboxed.map (·.1)).eraseDups with | [q] => _ | _ => none) = _
      rw [hqs]; dsimp only
      have hpp : (!isPrimePowerB (p ^ e)) = false := by
        simp [isPrimePowerB_of_prime_pow (Fact.out (p := p.Prime)) he]
      rw [ite_eq_right (by intro h; rw [h] at hpp; cases hpp)]
      have hsel : (match (calC.map List.length).eraseDups with
          | [s₁, s₂] => some (calC.filter fun (s : List (Fin m)) => s.length == max s₁ s₂)
          | [_] =>
            let K := calC.length
            let B_adj : CompGraph K :=
              ⟨fun i j =>
                let σi := calC[i.1]'i.2
                let σj := calC[j.1]'j.2
                i != j && (interFinList σi σj).length == p ^ e + 1⟩
            match isConnectedBipartiteB B_adj with
            | some (c0, _) => some (c0.map fun (i : Fin K) => calC[i.1]'i.2)
            | none => none
          | _ => none) = some Slist := by
        rcases hsz_pair with h | h <;> rw [h]
        · simp [Slist, max_eq_left hs_lt.le]
        · simp [Slist, max_eq_right hs_lt.le]
      change (match (match (calC.map List.length).eraseDups with
          | [s₁, s₂] => some (calC.filter fun (s : List (Fin m)) => s.length == max s₁ s₂)
          | [_] =>
            let K := calC.length
            let B_adj : CompGraph K :=
              ⟨fun i j =>
                let σi := calC[i.1]'i.2
                let σj := calC[j.1]'j.2
                i != j && (interFinList σi σj).length == p ^ e + 1⟩
            match isConnectedBipartiteB B_adj with
            | some (c0, _) => some (c0.map fun (i : Fin K) => calC[i.1]'i.2)
            | none => none
          | _ => none) with | none => none | some S => _) = _
      rw [hsel]; dsimp only
      rw [ite_eq_left hSlen_lt, ite_eq_right (by
        intro h; change (!mkOkInter (fun i : Fin Slist.length => Slist[i.1]'i.2)) = true at h
        rw [hokInter] at h; cases h)]
    · dsimp only; rw [hev'_spec i]; simp [List.mem_filter]
    · dsimp only [G']; congr 1; funext i j; rw [Bool.eq_iff_iff]
      simp only [interFinList, hev'_spec, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      refine and_congr_right fun hij => ?_
      have hneA : (ev' i).1 ≠ (ev' j).1 := fun h => hij (ev'.injective (Subtype.ext h))
      have hltA : (ev' i).1 < (ev' i).1 ⊔ (ev' j).1 :=
        lt_of_le_of_ne le_sup_left fun h => hneA (Submodule.eq_of_le_of_finrank_eq (h ▸ le_sup_right) (by rw [(ev' j).2, (ev' i).2])).symm
      have hgt := Submodule.finrank_lt_finrank_of_lt hltA
      have hsf := Submodule.finrank_sup_add_finrank_inf_eq (ev' i).1 (ev' j).1
      change Module.finrank K (ev' i).1 < Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) at hgt
      change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) +
        Module.finrank K ((ev' i).1 ⊓ (ev' j).1 : Submodule K (Fin d → K)) =
        Module.finrank K (ev' i).1 + Module.finrank K (ev' j).1 at hsf
      rw [(ev' i).2] at hgt
      rw [(ev' i).2, (ev' j).2] at hsf
      constructor
      · rintro ⟨x, hx1, hx2⟩
        have hle := Submodule.finrank_mono (sup_le hx1 hx2)
        change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) ≤ Module.finrank K (ev x).1 at hle
        rw [(ev x).2] at hle
        change Module.finrank K ((ev' i).1 ⊓ (ev' j).1 : Submodule K (Fin d → K)) = r - 1 - 1
        omega
      · intro hinf
        change Module.finrank K ((ev' i).1 ⊓ (ev' j).1 : Submodule K (Fin d → K)) = r - 1 - 1 at hinf
        have hsup_dim : Module.finrank (GaloisField p e) ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) = r := by
          change Module.finrank K ((ev' i).1 ⊔ (ev' j).1 : Submodule K (Fin d → K)) = r; omega
        let x := ev.symm ⟨(ev' i).1 ⊔ (ev' j).1, hsup_dim⟩
        exact ⟨x, by simp [x], by simp [x]⟩


end RecogCompStep

end GaloisGroups.E2E.Primitive

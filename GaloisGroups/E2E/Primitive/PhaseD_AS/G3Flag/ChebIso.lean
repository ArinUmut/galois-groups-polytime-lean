import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogGrassEquiv
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogCompAux
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound

/-!
# Family `G3` Graph-Isomorphism Existence of `FlagK_Reduce` (`PhaseD_AS.G3Flag.ChebIso`)

Proves `flagKExtractPure_isSome_of_iso`: if `Γ₁ ≃g Γ₂` via `φ : Perm (Fin n)` and
`flagKExtractPure n Γ₁ = some D₁`, then `∃ D₂, flagKExtractPure n Γ₂ = some D₂`.

This unconditional isomorphism transfer guarantees that the residue coordinatizer `g3CoordP`
succeeds at every good prime `p ∉ badSet` for ANY valid `G3Model` (without assuming `IsG3Flag`),
as required by `OuterShared.cyclicNormalChebCertP_sound`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Geometry (LR IsLineIso VYHolds vyB vyB_iff)

noncomputable section ChebIso

/-! ## 1. `splitTwoCliquesB` and `strictGrassStep` Isomorphism Existence -/

private theorem cheb_canonFinList_toFinset {m : ℕ} (L : List (Fin m)) :
    (canonFinList L).toFinset = L.toFinset := by
  ext x; simp [canonFinList]

private theorem canonFinList_nodup {m : ℕ} (L : List (Fin m)) :
    (canonFinList L).Nodup :=
  (List.nodup_finRange m).filter _

private theorem canonFinList_eq_iff_toFinset {m : ℕ} (L₁ L₂ : List (Fin m)) :
    canonFinList L₁ = canonFinList L₂ ↔ L₁.toFinset = L₂.toFinset := by
  constructor
  · intro h; rw [← cheb_canonFinList_toFinset L₁, ← cheb_canonFinList_toFinset L₂, h]
  · intro h; unfold canonFinList; congr 1; funext x
    have := congrArg (x ∈ ·) h
    simpa [List.mem_toFinset] using this

private theorem splitTwoCliquesB_isSome_of_iso {m : ℕ} {G₁ G₂ : CompGraph m} (φ : Perm (Fin m))
    (hsym : ∀ u v : Fin m, G₁.adj u v = G₁.adj v u)
    (hiso : ∀ u v : Fin m, G₂.adj (φ u) (φ v) = G₁.adj u v)
    {R₁ R₂ : List (Fin m)} (hR : R₁.toFinset.map φ.toEmbedding = R₂.toFinset)
    {K₁ K₂ : List (Fin m)} (hsp : splitTwoCliquesB G₁ R₁ = some (K₁, K₂)) :
    ∃ K₁' K₂', splitTwoCliquesB G₂ R₂ = some (K₁', K₂') ∧
      ((K₁.toFinset.map φ.toEmbedding = K₁'.toFinset ∧ K₂.toFinset.map φ.toEmbedding = K₂'.toFinset) ∨
       (K₁.toFinset.map φ.toEmbedding = K₂'.toFinset ∧ K₂.toFinset.map φ.toEmbedding = K₁'.toFinset)) := by
  classical
  unfold splitTwoCliquesB at hsp
  cases hR1 : R₁ with
  | nil => rw [hR1] at hsp; cases hsp
  | cons a₁ t₁ =>
    rw [hR1] at hsp hR; dsimp only at hsp
    split_ifs at hsp with hok
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        g3_ne_nil_iff_exists_mem, isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩, hcl1⟩, hcl2⟩, hno⟩ := hok
      have hno : ∀ x ∈ (a₁ :: t₁).filter (fun x => x == a₁ || G₁.adj a₁ x),
          ∀ y ∈ (a₁ :: t₁).filter (fun x => !(x == a₁ || G₁.adj a₁ x)), G₁.adj x y ≠ true :=
        fun x hx y hy => Bool.eq_false_iff.1 (hno x hx y hy)
      have hR2_ne : R₂ ≠ [] := by
        intro hnil
        have hmem : φ a₁ ∈ R₂.toFinset := by
          rw [← hR]; exact Finset.mem_map.2 ⟨a₁, List.mem_toFinset.2 List.mem_cons_self, rfl⟩
        rw [hnil] at hmem; simp at hmem
      cases hR2 : R₂ with
      | nil => exact absurd hR2 hR2_ne
      | cons a₂ t₂ =>
        rw [hR2] at hR
        set K1 := (a₁ :: t₁).filter fun x => x == a₁ || G₁.adj a₁ x
        set K2 := (a₁ :: t₁).filter fun x => !(x == a₁ || G₁.adj a₁ x)
        set K1' := (a₂ :: t₂).filter fun y => y == a₂ || G₂.adj a₂ y
        set K2' := (a₂ :: t₂).filter fun y => !(y == a₂ || G₂.adj a₂ y)
        have hmemR : ∀ x : Fin m, φ x ∈ a₂ :: t₂ ↔ x ∈ a₁ :: t₁ := fun x => by
          have := congrArg (φ x ∈ ·) hR
          constructor
          · intro hx
            obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hx))
            exact (φ.injective hzx) ▸ List.mem_toFinset.1 hz
          · intro hx
            exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩))
        set b := φ.symm a₂
        have hbR : b ∈ a₁ :: t₁ := (hmemR b).1 (by simp [b])
        have hno_sym : ∀ x ∈ K2, ∀ y ∈ K1, G₁.adj x y ≠ true := fun x hx y hy h =>
          hno y hy x hx (by rwa [hsym])
        have hK12_disj : ∀ x, x ∈ K1 → x ∉ K2 := fun x hx1 hx2 => by
          simp only [K1, K2, List.mem_filter, Bool.not_eq_true'] at hx1 hx2
          rw [hx1.2] at hx2; cases hx2.2
        have hsets :
            (K1.toFinset.map φ.toEmbedding = K1'.toFinset ∧ K2.toFinset.map φ.toEmbedding = K2'.toFinset) ∨
            (K1.toFinset.map φ.toEmbedding = K2'.toFinset ∧ K2.toFinset.map φ.toEmbedding = K1'.toFinset) := by
          by_cases hb1 : b ∈ K1
          · left; constructor <;> (
              ext y; obtain ⟨x, rfl⟩ := φ.surjective y
              simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
                exists_eq_right, List.mem_toFinset, K1', K2', List.mem_filter,
                Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq])
            · constructor
              · intro hx
                refine ⟨(hmemR x).2 (List.mem_filter.1 hx).1, ?_⟩
                rcases hcl1 b hb1 x hx with rfl | hadj
                · exact Or.inl (by simp [b])
                · right; have := hiso b x; simpa [b] using this.trans hadj
              · rintro ⟨hxR, hor⟩
                have hx1 := (hmemR x).1 hxR
                by_contra hnx
                have hx2 : x ∈ K2 := List.mem_filter.2 ⟨hx1, by
                  simp only [K1, List.mem_filter] at hnx
                  cases hc : (x == a₁ || G₁.adj a₁ x)
                  · rfl
                  · exact absurd ⟨hx1, hc⟩ hnx⟩
                rcases hor with heq | hadj
                · have hxb : x = b := φ.injective (by simpa [b] using heq)
                  exact hK12_disj b hb1 (hxb ▸ hx2)
                · exact hno b hb1 x hx2 (by have hbx := hiso b x; dsimp only [b] at hbx; rw [Equiv.apply_symm_apply] at hbx; exact hbx.symm.trans hadj)
            · constructor
              · intro hx
                refine ⟨(hmemR x).2 (List.mem_filter.1 hx).1, ?_⟩
                rw [Bool.eq_false_iff]; intro hor
                simp only [Bool.or_eq_true, beq_iff_eq] at hor
                rcases hor with heq | hadj
                · have hxb : x = b := φ.injective (by simpa [b] using heq)
                  exact hK12_disj b hb1 (hxb ▸ hx)
                · exact hno b hb1 x hx (by have hbx := hiso b x; dsimp only [b] at hbx; rw [Equiv.apply_symm_apply] at hbx; exact hbx.symm.trans hadj)
              · rintro ⟨hxR, hnot⟩
                have hx1 := (hmemR x).1 hxR
                by_contra hnx
                have hxK1 : x ∈ K1 := List.mem_filter.2 ⟨hx1, by
                  simp only [K2, List.mem_filter, Bool.not_eq_true'] at hnx
                  cases hc : (x == a₁ || G₁.adj a₁ x)
                  · exact absurd ⟨hx1, hc⟩ hnx
                  · rfl⟩
                rw [Bool.eq_false_iff] at hnot
                apply hnot; simp only [Bool.or_eq_true, beq_iff_eq]
                rcases hcl1 b hb1 x hxK1 with rfl | hadj
                · exact Or.inl (by simp [b])
                · right; have := hiso b x; simpa [b] using this.trans hadj
          · have hb2 : b ∈ K2 := List.mem_filter.2 ⟨hbR, by
              simp only [K1, List.mem_filter] at hb1
              cases hc : (b == a₁ || G₁.adj a₁ b)
              · rfl
              · exact absurd ⟨hbR, hc⟩ hb1⟩
            right; constructor <;> (
              ext y; obtain ⟨x, rfl⟩ := φ.surjective y
              simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
                exists_eq_right, List.mem_toFinset, K1', K2', List.mem_filter,
                Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq])
            · constructor
              · intro hx
                refine ⟨(hmemR x).2 (List.mem_filter.1 hx).1, ?_⟩
                rw [Bool.eq_false_iff]; intro hor
                simp only [Bool.or_eq_true, beq_iff_eq] at hor
                rcases hor with heq | hadj
                · have hxb : x = b := φ.injective (by simpa [b] using heq)
                  exact hK12_disj x hx (hxb ▸ hb2)
                · exact hno_sym b hb2 x hx (by have hbx := hiso b x; dsimp only [b] at hbx; rw [Equiv.apply_symm_apply] at hbx; exact hbx.symm.trans hadj)
              · rintro ⟨hxR, hnot⟩
                have hx1 := (hmemR x).1 hxR
                by_contra hnx
                have hxK2 : x ∈ K2 := List.mem_filter.2 ⟨hx1, by
                  simp only [K1, List.mem_filter] at hnx
                  cases hc : (x == a₁ || G₁.adj a₁ x)
                  · rfl
                  · exact absurd ⟨hx1, hc⟩ hnx⟩
                rw [Bool.eq_false_iff] at hnot
                apply hnot; simp only [Bool.or_eq_true, beq_iff_eq]
                rcases hcl2 b hb2 x hxK2 with rfl | hadj
                · exact Or.inl (by simp [b])
                · right; have := hiso b x; simpa [b] using this.trans hadj
            · constructor
              · intro hx
                refine ⟨(hmemR x).2 (List.mem_filter.1 hx).1, ?_⟩
                rcases hcl2 b hb2 x hx with rfl | hadj
                · exact Or.inl (by simp [b])
                · right; have := hiso b x; simpa [b] using this.trans hadj
              · rintro ⟨hxR, hor⟩
                have hx1 := (hmemR x).1 hxR
                by_contra hnx
                have hxK1 : x ∈ K1 := List.mem_filter.2 ⟨hx1, by
                  simp only [K2, List.mem_filter, Bool.not_eq_true'] at hnx
                  cases hc : (x == a₁ || G₁.adj a₁ x)
                  · exact absurd ⟨hx1, hc⟩ hnx
                  · rfl⟩
                rcases hor with heq | hadj
                · have hxb : x = b := φ.injective (by simpa [b] using heq)
                  exact hK12_disj b (hxb ▸ hxK1) hb2
                · exact hno_sym b hb2 x hxK1 (by have hbx := hiso b x; dsimp only [b] at hbx; rw [Equiv.apply_symm_apply] at hbx; exact hbx.symm.trans hadj)
        have hok2 : (!K1'.isEmpty && !K2'.isEmpty && isCliqueB G₂ K1' && isCliqueB G₂ K2' &&
            K1'.all (fun x => K2'.all fun y => !G₂.adj x y)) = true := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
            g3_ne_nil_iff_exists_mem, isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
          have hmem_of : ∀ {A B : List (Fin m)}, A.toFinset.map φ.toEmbedding = B.toFinset →
              ∀ y, y ∈ B ↔ φ.symm y ∈ A := fun {A B} hAB y => by
            have := congrArg (y ∈ ·) hAB
            constructor
            · intro hy
              obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hy))
              exact (φ.injective (hxy.trans (φ.apply_symm_apply y).symm)) ▸ List.mem_toFinset.1 hx
            · intro hx
              exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨φ.symm y, List.mem_toFinset.2 hx, by simp⟩))
          rcases hsets with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨⟨⟨⟨⟨φ u1, (hmem_of h1 _).2 (by simpa using hu1)⟩,
              ⟨φ u2, (hmem_of h2 _).2 (by simpa using hu2)⟩⟩,
              fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩, fun x hx y hy => Bool.eq_false_iff.2 fun hadj => ?_⟩
            · rcases hcl1 _ ((hmem_of h1 x).1 hx) _ ((hmem_of h1 y).1 hy) with h | h
              · exact Or.inl (φ.symm.injective h)
              · right; have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.trans h
            · rcases hcl2 _ ((hmem_of h2 x).1 hx) _ ((hmem_of h2 y).1 hy) with h | h
              · exact Or.inl (φ.symm.injective h)
              · right; have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.trans h
            · exact hno _ ((hmem_of h1 x).1 hx) _ ((hmem_of h2 y).1 hy) (by
                have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.symm.trans hadj)
          · refine ⟨⟨⟨⟨⟨φ u2, (hmem_of h2 _).2 (by simpa using hu2)⟩,
              ⟨φ u1, (hmem_of h1 _).2 (by simpa using hu1)⟩⟩,
              fun x hx y hy => ?_⟩, fun x hx y hy => ?_⟩, fun x hx y hy => Bool.eq_false_iff.2 fun hadj => ?_⟩
            · rcases hcl2 _ ((hmem_of h2 x).1 hx) _ ((hmem_of h2 y).1 hy) with h | h
              · exact Or.inl (φ.symm.injective h)
              · right; have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.trans h
            · rcases hcl1 _ ((hmem_of h1 x).1 hx) _ ((hmem_of h1 y).1 hy) with h | h
              · exact Or.inl (φ.symm.injective h)
              · right; have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.trans h
            · exact hno_sym _ ((hmem_of h2 x).1 hx) _ ((hmem_of h1 y).1 hy) (by
                have hxy := hiso (φ.symm x) (φ.symm y); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hxy; exact hxy.symm.trans hadj)
        refine ⟨K1', K2', ?_, hsets⟩
        unfold splitTwoCliquesB; dsimp only
        rw [ite_eq_left hok2]

set_option maxHeartbeats 600000 in
/-- If `G₁ ≃g G₂` and `grassStep G₁` takes the strict two-size branch and succeeds,
then `grassStep G₂` also takes the strict two-size branch and succeeds with the same `q`. -/
theorem strictGrassStep_isSome_of_iso {m : ℕ} {G₁ G₂ : CompGraph m} (φ : Perm (Fin m))
    (hsym : ∀ u v : Fin m, G₁.adj u v = G₁.adj v u)
    (hiso : ∀ u v : Fin m, G₂.adj (φ u) (φ v) = G₁.adj u v)
    (hstr1 : isStrictGrassStepB G₁ = true)
    {q m₁ : ℕ} {S₁ : Fin m₁ → List (Fin m)} {G₁' : CompGraph m₁}
    (hgs1 : grassStep G₁ = some (q, ⟨m₁, S₁, G₁'⟩)) :
    isStrictGrassStepB G₂ = true ∧
    ∃ (m₂ : ℕ) (S₂ : Fin m₂ → List (Fin m)) (G₂' : CompGraph m₂),
      grassStep G₂ = some (q, ⟨m₂, S₂, G₂'⟩) := by
  classical
  have hsym2 : ∀ u v : Fin m, G₂.adj u v = G₂.adj v u := fun u v => by
    have h1 := hiso (φ.symm u) (φ.symm v)
    have h2 := hiso (φ.symm v) (φ.symm u)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2, hsym]
  unfold grassStep at hgs1
  unfold isStrictGrassStepB at hstr1
  set edges1 := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w => if u.1 < w.1 && G₁.adj u w then some (u, w) else none
  set edges2 := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w => if u.1 < w.1 && G₂.adj u w then some (u, w) else none
  cases he1 : edges1 with
  | nil => rw [he1] at hgs1; cases hgs1
  | cons e₀ es =>
    rw [he1] at hgs1 hstr1; dsimp only at hgs1 hstr1
    have hedge1_mem : ∀ u w : Fin m, (u, w) ∈ e₀ :: es ↔ u.1 < w.1 ∧ G₁.adj u w = true := fun u w => by
      rw [← he1, List.mem_flatMap]; constructor
      · rintro ⟨a, -, hw⟩; obtain ⟨b, -, hab⟩ := List.mem_filterMap.1 hw
        split_ifs at hab with hc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab)
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
      · rintro ⟨hlt, hadj⟩
        exact ⟨u, List.mem_finRange u, List.mem_filterMap.2 ⟨w, List.mem_finRange w, by simp [hlt, hadj]⟩⟩
    have hedge2_mem : ∀ u w : Fin m, (u, w) ∈ edges2 ↔ u.1 < w.1 ∧ G₂.adj u w = true := fun u w => by
      simp only [edges2, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
      constructor
      · rintro ⟨a, b, hab⟩; split_ifs at hab with hc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hab)
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
      · rintro ⟨hlt, hadj⟩; exact ⟨u, w, by simp [hlt, hadj]⟩
    -- Nonemptiness of `edges2`
    have he2_ne : edges2 ≠ [] := by
      intro hnil
      have h0 := (hedge1_mem e₀.1 e₀.2).1 List.mem_cons_self
      have hne : φ e₀.1 ≠ φ e₀.2 := φ.injective.ne (Fin.ne_of_lt h0.1)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hm := (hedge2_mem (φ e₀.1) (φ e₀.2)).2 ⟨hlt, by rw [hiso]; exact h0.2⟩
        rw [hnil] at hm; cases hm
      · have hm := (hedge2_mem (φ e₀.2) (φ e₀.1)).2 ⟨hgt, by rw [hiso, hsym]; exact h0.2⟩
        rw [hnil] at hm; cases hm
    cases he2 : edges2 with
    | nil => exact absurd he2 he2_ne
    | cons f₀ fs =>
      -- Unpack `edgeResults1`
      set er1 := (e₀ :: es).map fun (u, w) =>
        let C := (List.finRange m).filter fun x => x != u && x != w && G₁.adj u x && G₁.adj w x
        let L' := C.filter fun x => C.all fun y => x == y || G₁.adj x y
        let R := C.filter fun x => !(x ∈ L')
        match splitTwoCliquesB G₁ R with
        | none => none
        | some (K₁, K₂) =>
          some (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂))
      set er2 := (f₀ :: fs).map fun (u, w) =>
        let C := (List.finRange m).filter fun x => x != u && x != w && G₂.adj u x && G₂.adj w x
        let L' := C.filter fun x => C.all fun y => x == y || G₂.adj x y
        let R := C.filter fun x => !(x ∈ L')
        match splitTwoCliquesB G₂ R with
        | none => none
        | some (K₁, K₂) =>
          some (L'.length + 1, canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂))
      split_ifs at hgs1 with hany1
      · change ¬(er1.any Option.isNone = true) at hany1
        change (if er1.any Option.isNone then false else _) = true at hstr1
        rw [ite_eq_right hany1] at hstr1
        have her1_some : ∀ u w : Fin m, (u, w) ∈ e₀ :: es →
            let C := (List.finRange m).filter fun x => x != u && x != w && G₁.adj u x && G₁.adj w x
            let L' := C.filter fun x => C.all fun y => x == y || G₁.adj x y
            let R := C.filter fun x => !(x ∈ L')
            ∃ K₁ K₂, splitTwoCliquesB G₁ R = some (K₁, K₂) := fun u w huw => by
          set C := (List.finRange m).filter fun x => x != u && x != w && G₁.adj u x && G₁.adj w x
          set L' := C.filter fun x => C.all fun y => x == y || G₁.adj x y
          set R := C.filter fun x => !(x ∈ L')
          cases hsp : splitTwoCliquesB G₁ R with
          | none =>
            exfalso; apply hany1
            refine List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨(u, w), huw, ?_⟩, rfl⟩
            dsimp only; rw [hsp]
          | some p => exact ⟨p.1, p.2, hsp⟩
        -- Edge transfer between `(u₁, w₁) ∈ e₀ :: es` and `(u₂, w₂) ∈ f₀ :: fs`
        have hedge_xfer : ∀ (u₁ w₁ u₂ w₂ : Fin m),
            ({φ u₁, φ w₁} : Finset (Fin m)) = {u₂, w₂} →
            let C₁ := (List.finRange m).filter fun x => x != u₁ && x != w₁ && G₁.adj u₁ x && G₁.adj w₁ x
            let L₁ := C₁.filter fun x => C₁.all fun y => x == y || G₁.adj x y
            let R₁ := C₁.filter fun x => !(x ∈ L₁)
            let C₂ := (List.finRange m).filter fun x => x != u₂ && x != w₂ && G₂.adj u₂ x && G₂.adj w₂ x
            let L₂ := C₂.filter fun x => C₂.all fun y => x == y || G₂.adj x y
            let R₂ := C₂.filter fun x => !(x ∈ L₂)
            C₁.toFinset.map φ.toEmbedding = C₂.toFinset ∧
            L₁.toFinset.map φ.toEmbedding = L₂.toFinset ∧
            R₁.toFinset.map φ.toEmbedding = R₂.toFinset ∧
            L₁.length = L₂.length := by
          intro u₁ w₁ u₂ w₂ hpair
          have hcase : (φ u₁ = u₂ ∧ φ w₁ = w₂) ∨ (φ u₁ = w₂ ∧ φ w₁ = u₂) := by
            have hu : φ u₁ ∈ ({u₂, w₂} : Finset _) := hpair ▸ Finset.mem_insert_self _ _
            have hw : φ w₁ ∈ ({u₂, w₂} : Finset _) := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            have hu2 : u₂ ∈ ({φ u₁, φ w₁} : Finset _) := hpair.symm ▸ Finset.mem_insert_self _ _
            have hw2 : w₂ ∈ ({φ u₁, φ w₁} : Finset _) := hpair.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw hu2 hw2
            rcases hu with h1 | h1 <;> rcases hw with h2 | h2 <;> tauto
          set C₁ := (List.finRange m).filter fun x => x != u₁ && x != w₁ && G₁.adj u₁ x && G₁.adj w₁ x
          set L₁ := C₁.filter fun x => C₁.all fun y => x == y || G₁.adj x y
          set R₁ := C₁.filter fun x => !(x ∈ L₁)
          set C₂ := (List.finRange m).filter fun x => x != u₂ && x != w₂ && G₂.adj u₂ x && G₂.adj w₂ x
          set L₂ := C₂.filter fun x => C₂.all fun y => x == y || G₂.adj x y
          set R₂ := C₂.filter fun x => !(x ∈ L₂)
          have hC : C₁.toFinset.map φ.toEmbedding = C₂.toFinset := by
            ext y; obtain ⟨x, rfl⟩ := φ.surjective y
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
              List.mem_toFinset, C₁, C₂, List.mem_filter, List.mem_finRange, true_and,
              Bool.and_eq_true, bne_iff_ne, ne_eq]
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp [hiso]
            · simp only [hiso, φ.injective.ne_iff]; tauto
          have hC_iff : ∀ x, φ x ∈ C₂ ↔ x ∈ C₁ := fun x => by
            have := congrArg (φ x ∈ ·) hC
            constructor
            · intro h; obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 h))
              exact (φ.injective hzx) ▸ List.mem_toFinset.1 hz
            · intro h; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 h, rfl⟩))
          have hL : L₁.toFinset.map φ.toEmbedding = L₂.toFinset := by
            ext y; obtain ⟨x, rfl⟩ := φ.surjective y
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
              List.mem_toFinset, L₁, L₂, List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, hC_iff]
            refine and_congr_right fun _ => ⟨fun hall z hz => ?_, fun hall z hz => ?_⟩
            · obtain ⟨z0, rfl⟩ := φ.surjective z
              exact (hall z0 ((hC_iff z0).1 hz)).imp (congrArg φ) (fun h => by rwa [hiso])
            · exact (hall (φ z) ((hC_iff z).2 hz)).imp (fun h => φ.injective h) (fun h => by rwa [hiso] at h)
          have hL_iff : ∀ x, φ x ∈ L₂ ↔ x ∈ L₁ := fun x => by
            have := congrArg (φ x ∈ ·) hL
            constructor
            · intro h; obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 h))
              exact (φ.injective hzx) ▸ List.mem_toFinset.1 hz
            · intro h; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 h, rfl⟩))
          have hR : R₁.toFinset.map φ.toEmbedding = R₂.toFinset := by
            ext y; obtain ⟨x, rfl⟩ := φ.surjective y
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
              List.mem_toFinset, R₁, R₂, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
              hC_iff, hL_iff]
          have hLlen : L₁.length = L₂.length := by
            rw [← List.toFinset_card_of_nodup (((List.nodup_finRange m).filter _).filter _),
                ← List.toFinset_card_of_nodup (((List.nodup_finRange m).filter _).filter _),
                ← hL, Finset.card_map]
          exact ⟨hC, hL, hR, hLlen⟩
        -- Show `er2.any Option.isNone = false`
        have hany2 : er2.any Option.isNone = false := by
          rw [Bool.eq_false_iff]; intro htrue
          obtain ⟨o, ho, his⟩ := List.any_eq_true.1 htrue
          obtain ⟨⟨u₂, w₂⟩, huw2, rfl⟩ := List.mem_map.1 ho
          have h2 := (hedge2_mem u₂ w₂).1 (he2 ▸ huw2)
          have hne1 : φ.symm u₂ ≠ φ.symm w₂ := φ.symm.injective.ne (Fin.ne_of_lt h2.1)
          have hadj1 : G₁.adj (φ.symm u₂) (φ.symm w₂) = true := by
            have h12 := hiso (φ.symm u₂) (φ.symm w₂); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h12
            exact h12.symm.trans h2.2
          obtain ⟨u₁, w₁, huw1, hpair⟩ : ∃ u₁ w₁, (u₁, w₁) ∈ e₀ :: es ∧ ({φ u₁, φ w₁} : Finset (Fin m)) = {u₂, w₂} := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne1) with hlt | hgt
            · exact ⟨φ.symm u₂, φ.symm w₂, (hedge1_mem _ _).2 ⟨hlt, hadj1⟩, by simp⟩
            · exact ⟨φ.symm w₂, φ.symm u₂, (hedge1_mem _ _).2 ⟨hgt, by rwa [hsym]⟩, by simp [Finset.pair_comm]⟩
          obtain ⟨-, -, hR, -⟩ := hedge_xfer u₁ w₁ u₂ w₂ hpair
          obtain ⟨K₁, K₂, hsp1⟩ := her1_some u₁ w₁ huw1
          obtain ⟨K₁', K₂', hsp2, -⟩ := splitTwoCliquesB_isSome_of_iso φ hsym hiso hR hsp1
          dsimp only at his; rw [hsp2] at his; simp at his
        -- Unpack `qs1 = [q]` and `isPrimePowerB q = true`
        set unb1 := er1.filterMap id
        set unb2 := er2.filterMap id
        change (match (unb1.map (·.1)).eraseDups with | [q'] => _ | _ => none) = some _ at hgs1
        rcases hqs1 : (unb1.map (·.1)).eraseDups with _ | ⟨q1, rq1⟩
        · rw [hqs1] at hgs1; cases hgs1
        · cases rq1 with
          | cons _ _ => rw [hqs1] at hgs1; cases hgs1
          | nil =>
            rw [hqs1] at hgs1; dsimp only at hgs1
            split_ifs at hgs1 with hpp
            · -- Every `p ∈ unb1` has `p.1 = q` and every `p ∈ unb2` has `p.1 = q`!
              have hq_all1 : ∀ p ∈ unb1, p.1 = q1 := fun p hp => by
                have hm : p.1 ∈ (unb1.map (·.1)).eraseDups := List.mem_eraseDups.2 (List.mem_map_of_mem hp)
                rw [hqs1] at hm; exact List.mem_singleton.1 hm
              have hunb_push : ∀ p₁ ∈ unb1, ∃ p₂ ∈ unb2, p₁.1 = p₂.1 ∧
                  ((p₁.2.1.toFinset.map φ.toEmbedding = p₂.2.1.toFinset ∧ p₁.2.2.toFinset.map φ.toEmbedding = p₂.2.2.toFinset) ∨
                   (p₁.2.1.toFinset.map φ.toEmbedding = p₂.2.2.toFinset ∧ p₁.2.2.toFinset.map φ.toEmbedding = p₂.2.1.toFinset)) := by
                intro p₁ hp₁
                obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.1 hp₁
                obtain ⟨⟨u₁, w₁⟩, huw1, rfl⟩ := List.mem_map.1 ho
                obtain ⟨K₁, K₂, hsp1⟩ := her1_some u₁ w₁ huw1
                simp only [hsp1, id_eq, Option.some.injEq] at hoid
                subst hoid
                have h1 := (hedge1_mem u₁ w₁).1 huw1
                obtain ⟨u₂, w₂, huw2, hpair⟩ : ∃ u₂ w₂, (u₂, w₂) ∈ f₀ :: fs ∧ ({φ u₁, φ w₁} : Finset (Fin m)) = {u₂, w₂} := by
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (φ.injective.ne (Fin.ne_of_lt h1.1))) with hlt | hgt
                  · exact ⟨φ u₁, φ w₁, he2 ▸ (hedge2_mem _ _).2 ⟨hlt, by rw [hiso]; exact h1.2⟩, rfl⟩
                  · exact ⟨φ w₁, φ u₁, he2 ▸ (hedge2_mem _ _).2 ⟨hgt, by rw [hiso, hsym]; exact h1.2⟩, Finset.pair_comm _ _⟩
                obtain ⟨-, hL, hR, hLlen⟩ := hedge_xfer u₁ w₁ u₂ w₂ hpair
                obtain ⟨K₁', K₂', hsp2, hK⟩ := splitTwoCliquesB_isSome_of_iso φ hsym hiso hR hsp1
                set C₁ := (List.finRange m).filter fun x => x != u₁ && x != w₁ && G₁.adj u₁ x && G₁.adj w₁ x
                set L₁ := C₁.filter fun x => C₁.all fun y => x == y || G₁.adj x y
                set C₂ := (List.finRange m).filter fun x => x != u₂ && x != w₂ && G₂.adj u₂ x && G₂.adj w₂ x
                set L₂ := C₂.filter fun x => C₂.all fun y => x == y || G₂.adj x y
                have hmem2 : (L₂.length + 1, canonFinList ([u₂, w₂] ++ L₂ ++ K₁'), canonFinList ([u₂, w₂] ++ L₂ ++ K₂')) ∈ unb2 := by
                  refine List.mem_filterMap.2 ⟨some _, List.mem_map.2 ⟨(u₂, w₂), huw2, ?_⟩, rfl⟩
                  dsimp only; rw [hsp2]
                refine ⟨_, hmem2, congrArg (· + 1) hLlen, ?_⟩
                have hcomb : ∀ (Ka Kb : List (Fin m)), Ka.toFinset.map φ.toEmbedding = Kb.toFinset →
                    (canonFinList ([u₁, w₁] ++ L₁ ++ Ka)).toFinset.map φ.toEmbedding =
                    (canonFinList ([u₂, w₂] ++ L₂ ++ Kb)).toFinset := fun Ka Kb hKab => by
                  rw [canonFinList_toFinset, canonFinList_toFinset]
                  have hpair' : insert (φ u₁) (insert (φ w₁) (∅ : Finset (Fin m))) = insert u₂ (insert w₂ (∅ : Finset (Fin m))) := by simpa using hpair
                  simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                    Finset.map_union, Finset.map_insert, Finset.map_empty, Equiv.coe_toEmbedding,
                    hL, hKab, hpair']
                exact hK.imp (fun ⟨h1, h2⟩ => ⟨hcomb _ _ h1, hcomb _ _ h2⟩)
                  (fun ⟨h1, h2⟩ => ⟨hcomb _ _ h1, hcomb _ _ h2⟩)
              have hunb_pull : ∀ p₂ ∈ unb2, ∃ p₁ ∈ unb1, p₁.1 = p₂.1 ∧
                  ((p₁.2.1.toFinset.map φ.toEmbedding = p₂.2.1.toFinset ∧ p₁.2.2.toFinset.map φ.toEmbedding = p₂.2.2.toFinset) ∨
                   (p₁.2.1.toFinset.map φ.toEmbedding = p₂.2.2.toFinset ∧ p₁.2.2.toFinset.map φ.toEmbedding = p₂.2.1.toFinset)) := by
                intro p₂ hp₂
                obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.1 hp₂
                obtain ⟨⟨u₂, w₂⟩, huw2, rfl⟩ := List.mem_map.1 ho
                have h2 := (hedge2_mem u₂ w₂).1 (he2 ▸ huw2)
                have hadj1 : G₁.adj (φ.symm u₂) (φ.symm w₂) = true := by
                  have h12 := hiso (φ.symm u₂) (φ.symm w₂); rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h12
                  exact h12.symm.trans h2.2
                obtain ⟨u₁, w₁, huw1, hpair⟩ : ∃ u₁ w₁, (u₁, w₁) ∈ e₀ :: es ∧ ({φ u₁, φ w₁} : Finset (Fin m)) = {u₂, w₂} := by
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (φ.symm.injective.ne (Fin.ne_of_lt h2.1))) with hlt | hgt
                  · exact ⟨φ.symm u₂, φ.symm w₂, (hedge1_mem _ _).2 ⟨hlt, hadj1⟩, by simp⟩
                  · exact ⟨φ.symm w₂, φ.symm u₂, (hedge1_mem _ _).2 ⟨hgt, by rwa [hsym]⟩, by simp [Finset.pair_comm]⟩
                obtain ⟨-, hL, hR, hLlen⟩ := hedge_xfer u₁ w₁ u₂ w₂ hpair
                obtain ⟨K₁, K₂, hsp1⟩ := her1_some u₁ w₁ huw1
                obtain ⟨K₁', K₂', hsp2, hK⟩ := splitTwoCliquesB_isSome_of_iso φ hsym hiso hR hsp1
                simp only [hsp2, id_eq, Option.some.injEq] at hoid
                subst hoid
                set C₁ := (List.finRange m).filter fun x => x != u₁ && x != w₁ && G₁.adj u₁ x && G₁.adj w₁ x
                set L₁ := C₁.filter fun x => C₁.all fun y => x == y || G₁.adj x y
                set C₂ := (List.finRange m).filter fun x => x != u₂ && x != w₂ && G₂.adj u₂ x && G₂.adj w₂ x
                set L₂ := C₂.filter fun x => C₂.all fun y => x == y || G₂.adj x y
                have hmem1 : (L₁.length + 1, canonFinList ([u₁, w₁] ++ L₁ ++ K₁), canonFinList ([u₁, w₁] ++ L₁ ++ K₂)) ∈ unb1 := by
                  refine List.mem_filterMap.2 ⟨some _, List.mem_map.2 ⟨(u₁, w₁), huw1, ?_⟩, rfl⟩
                  dsimp only; rw [hsp1]
                refine ⟨_, hmem1, congrArg (· + 1) hLlen, ?_⟩
                have hcomb : ∀ (Ka Kb : List (Fin m)), Ka.toFinset.map φ.toEmbedding = Kb.toFinset →
                    (canonFinList ([u₁, w₁] ++ L₁ ++ Ka)).toFinset.map φ.toEmbedding =
                    (canonFinList ([u₂, w₂] ++ L₂ ++ Kb)).toFinset := fun Ka Kb hKab => by
                  rw [canonFinList_toFinset, canonFinList_toFinset]
                  have hpair' : insert (φ u₁) (insert (φ w₁) (∅ : Finset (Fin m))) = insert u₂ (insert w₂ (∅ : Finset (Fin m))) := by simpa using hpair
                  simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
                    Finset.map_union, Finset.map_insert, Finset.map_empty, Equiv.coe_toEmbedding,
                    hL, hKab, hpair']
                exact hK.imp (fun ⟨h1, h2⟩ => ⟨hcomb _ _ h1, hcomb _ _ h2⟩)
                  (fun ⟨h1, h2⟩ => ⟨hcomb _ _ h1, hcomb _ _ h2⟩)
              have hqs2 : (unb2.map (·.1)).eraseDups = [q1] := by
                obtain ⟨K₁, K₂, hsp0⟩ := her1_some e₀.1 e₀.2 List.mem_cons_self
                set C₀ := (List.finRange m).filter fun x => x != e₀.1 && x != e₀.2 && G₁.adj e₀.1 x && G₁.adj e₀.2 x
                set L₀ := C₀.filter fun x => C₀.all fun y => x == y || G₁.adj x y
                have hp0 : (L₀.length + 1, canonFinList ([e₀.1, e₀.2] ++ L₀ ++ K₁), canonFinList ([e₀.1, e₀.2] ++ L₀ ++ K₂)) ∈ unb1 :=
                  List.mem_filterMap.2 ⟨some _, List.mem_map.2 ⟨e₀, List.mem_cons_self, by dsimp only; rw [hsp0]⟩, rfl⟩
                obtain ⟨p₂, hp₂, hp12, -⟩ := hunb_push _ hp0
                have hmem_q : q1 ∈ (unb2.map (·.1)).eraseDups := by
                  rw [List.mem_eraseDups, List.mem_map]
                  exact ⟨p₂, hp₂, hp12.symm.trans (hq_all1 _ hp0)⟩
                have hall_q : ∀ x ∈ (unb2.map (·.1)).eraseDups, x = q1 := fun x hx => by
                  rw [List.mem_eraseDups, List.mem_map] at hx
                  obtain ⟨p, hp, rfl⟩ := hx
                  obtain ⟨p₁, hp₁, heq, -⟩ := hunb_pull p hp
                  exact heq.symm.trans (hq_all1 p₁ hp₁)
                have hnd := g3_nodup_eraseDups _ (unb2.map (·.1)) le_rfl
                cases hq2 : (unb2.map (·.1)).eraseDups with
                | nil => rw [hq2] at hmem_q; cases hmem_q
                | cons a l =>
                  have ha := hall_q a (hq2 ▸ List.mem_cons_self)
                  subst ha; cases l with
                  | nil => rfl
                  | cons b l' =>
                    have hb := hall_q b (hq2 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                    rw [hq2, hb, List.nodup_cons] at hnd
                    exact absurd List.mem_cons_self hnd.1
              -- Compare `calC1` and `calC2`
              set calC1 := (unb1.flatMap fun p => [p.2.1, p.2.2]).eraseDups
              set calC2 := (unb2.flatMap fun p => [p.2.1, p.2.2]).eraseDups
              have hcan1 : ∀ s ∈ calC1, canonFinList s = s ∧ s.Nodup := fun s hs => by
                rw [List.mem_eraseDups, List.mem_flatMap] at hs
                obtain ⟨p, hp, hsp⟩ := hs
                obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.1 hp
                obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 ho
                obtain ⟨K₁, K₂, hsp1⟩ := her1_some u w huw
                simp only [hsp1, id_eq, Option.some.injEq] at hoid; subst hoid
                rcases List.mem_cons.1 hsp with rfl | hsp'
                · exact ⟨by simp [canonFinList], canonFinList_nodup _⟩
                · rw [List.mem_singleton.1 hsp']; exact ⟨by simp [canonFinList], canonFinList_nodup _⟩
              have hcan2 : ∀ s ∈ calC2, canonFinList s = s ∧ s.Nodup := fun s hs => by
                rw [List.mem_eraseDups, List.mem_flatMap] at hs
                obtain ⟨p, hp, hsp⟩ := hs
                obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.1 hp
                obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 ho
                set C₂ := (List.finRange m).filter fun x => x != u && x != w && G₂.adj u x && G₂.adj w x
                set L₂ := C₂.filter fun x => C₂.all fun y => x == y || G₂.adj x y
                set R₂ := C₂.filter fun x => !(x ∈ L₂)
                cases hsp2 : splitTwoCliquesB G₂ R₂ with
                | none => dsimp only at hoid; rw [hsp2] at hoid; cases hoid
                | some K =>
                  rcases K with ⟨K₁, K₂⟩
                  dsimp only at hoid; rw [hsp2] at hoid; obtain ⟨rfl⟩ := Option.some.inj hoid
                  rcases List.mem_cons.1 hsp with rfl | hsp'
                  · exact ⟨by simp [canonFinList], canonFinList_nodup _⟩
                  · rw [List.mem_singleton.1 hsp']; exact ⟨by simp [canonFinList], canonFinList_nodup _⟩
              have hC_push : ∀ s₁ ∈ calC1, ∃ s₂ ∈ calC2, s₁.toFinset.map φ.toEmbedding = s₂.toFinset := fun s₁ hs₁ => by
                rw [List.mem_eraseDups, List.mem_flatMap] at hs₁
                obtain ⟨p₁, hp₁, hsp₁⟩ := hs₁
                obtain ⟨p₂, hp₂, -, hor⟩ := hunb_push p₁ hp₁
                rcases List.mem_cons.1 hsp₁ with rfl | hsp₁'
                · rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact ⟨p₂.2.1, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₂, hp₂, List.mem_cons_self⟩), h1⟩
                  · exact ⟨p₂.2.2, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₂, hp₂, List.mem_cons_of_mem _ List.mem_cons_self⟩), h1⟩
                · rw [List.mem_singleton.1 hsp₁']
                  rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact ⟨p₂.2.2, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₂, hp₂, List.mem_cons_of_mem _ List.mem_cons_self⟩), h2⟩
                  · exact ⟨p₂.2.1, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₂, hp₂, List.mem_cons_self⟩), h2⟩
              have hC_pull : ∀ s₂ ∈ calC2, ∃ s₁ ∈ calC1, s₁.toFinset.map φ.toEmbedding = s₂.toFinset := fun s₂ hs₂ => by
                rw [List.mem_eraseDups, List.mem_flatMap] at hs₂
                obtain ⟨p₂, hp₂, hsp₂⟩ := hs₂
                obtain ⟨p₁, hp₁, -, hor⟩ := hunb_pull p₂ hp₂
                rcases List.mem_cons.1 hsp₂ with rfl | hsp₂'
                · rcases hor with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact ⟨p₁.2.1, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_cons_self⟩), h1⟩
                  · exact ⟨p₁.2.2, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_cons_of_mem _ List.mem_cons_self⟩), h2⟩
                · rw [List.mem_singleton.1 hsp₂']
                  rcases hor with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact ⟨p₁.2.2, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_cons_of_mem _ List.mem_cons_self⟩), h2⟩
                  · exact ⟨p₁.2.1, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨p₁, hp₁, List.mem_cons_self⟩), h1⟩
              have hlen_eq : ∀ s₁ ∈ calC1, ∀ s₂ ∈ calC2,
                  s₁.toFinset.map φ.toEmbedding = s₂.toFinset → s₁.length = s₂.length := fun s₁ hs1 s₂ hs2 h => by
                rw [← List.toFinset_card_of_nodup (hcan1 s₁ hs1).2,
                    ← List.toFinset_card_of_nodup (hcan2 s₂ hs2).2, ← h, Finset.card_map]
              have hsz_iff : ∀ k : ℕ, k ∈ (calC1.map List.length).eraseDups ↔ k ∈ (calC2.map List.length).eraseDups := fun k => by
                simp only [List.mem_eraseDups, List.mem_map]; constructor
                · rintro ⟨s₁, hs₁, rfl⟩
                  obtain ⟨s₂, hs₂, h⟩ := hC_push s₁ hs₁
                  exact ⟨s₂, hs₂, (hlen_eq s₁ hs₁ s₂ hs₂ h).symm⟩
                · rintro ⟨s₂, hs₂, rfl⟩
                  obtain ⟨s₁, hs₁, h⟩ := hC_pull s₂ hs₂
                  exact ⟨s₁, hs₁, hlen_eq s₁ hs₁ s₂ hs₂ h⟩
              -- Extract the 2 distinct sizes `[s₁, s₂]` from `hstr1`
              have hlen2 : (calC1.map List.length).eraseDups.length = 2 := beq_iff_eq.1 hstr1
              rcases hsz1 : (calC1.map List.length).eraseDups with _ | ⟨a₁, r1⟩
              · rw [hsz1] at hlen2; simp at hlen2
              · rcases r1 with _ | ⟨a₂, r1'⟩
                · rw [hsz1] at hlen2; simp at hlen2
                · cases r1' with
                  | cons _ _ => rw [hsz1] at hlen2; simp at hlen2
                  | nil =>
                    have ha12_ne : a₁ ≠ a₂ := by
                      have hnd := g3_nodup_eraseDups _ (calC1.map List.length) le_rfl
                      rw [hsz1, List.nodup_cons] at hnd
                      exact fun h => hnd.1 (h ▸ List.mem_singleton_self _)
                    have hsz2 : (calC2.map List.length).eraseDups = [a₁, a₂] ∨
                        (calC2.map List.length).eraseDups = [a₂, a₁] := by
                      have hnd2 := g3_nodup_eraseDups _ (calC2.map List.length) le_rfl
                      have hmem1 : a₁ ∈ (calC2.map List.length).eraseDups := (hsz_iff a₁).1 (hsz1 ▸ List.mem_cons_self)
                      have hmem2 : a₂ ∈ (calC2.map List.length).eraseDups := (hsz_iff a₂).1 (hsz1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                      have hall2 : ∀ x ∈ (calC2.map List.length).eraseDups, x = a₁ ∨ x = a₂ := fun x hx => by
                        have := (hsz_iff x).2 hx; rw [hsz1] at this; simpa using this
                      cases h2 : (calC2.map List.length).eraseDups with
                      | nil => rw [h2] at hmem1; cases hmem1
                      | cons x rest =>
                        rcases hall2 x (h2 ▸ List.mem_cons_self) with rfl | rfl
                        · cases rest with
                          | nil => rw [h2] at hmem2; simp [ha12_ne.symm] at hmem2
                          | cons y rest' =>
                            rcases hall2 y (h2 ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                            · rw [h2, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
                            · cases rest' with
                              | nil => exact Or.inl rfl
                              | cons z _ =>
                                rw [h2, List.nodup_cons, List.nodup_cons] at hnd2
                                rcases hall2 z (h2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                                · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                                · exact absurd List.mem_cons_self hnd2.2.1
                        · cases rest with
                          | nil => rw [h2] at hmem1; simp [ha12_ne] at hmem1
                          | cons y rest' =>
                            rcases hall2 y (h2 ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                            · cases rest' with
                              | nil => exact Or.inr rfl
                              | cons z _ =>
                                rw [h2, List.nodup_cons, List.nodup_cons] at hnd2
                                rcases hall2 z (h2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                                · exact absurd List.mem_cons_self hnd2.2.1
                                · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                            · rw [h2, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
                    have hstr2 : isStrictGrassStepB G₂ = true := by
                      unfold isStrictGrassStepB; dsimp only
                      rw [show (List.finRange m).flatMap (fun u => (List.finRange m).filterMap fun w =>
                        if decide (u.1 < w.1) && G₂.adj u w then some (u, w) else none) = edges2 from rfl, he2]
                      dsimp only
                      change (if er2.any Option.isNone then false else ((calC2.map List.length).eraseDups.length == 2)) = true
                      rw [hany2]; rcases hsz2 with h | h <;> simp [h]
                    -- Finish `grassStep G₂`
                    set big := max a₁ a₂
                    set S1L := calC1.filter fun (s : List (Fin m)) => s.length == big
                    set S2L := calC2.filter fun (s : List (Fin m)) => s.length == big
                    change (match match (calC1.map List.length).eraseDups with
                      | [s₁, s₂] => some (calC1.filter fun (s : List (Fin m)) => s.length == max s₁ s₂)
                      | [_] => _ | _ => none with | none => none | some S => _) = _ at hgs1
                    rw [hsz1] at hgs1; dsimp only at hgs1
                    split_ifs at hgs1 with hlt1 hok1
                    · obtain ⟨rfl, hsig⟩ := Prod.mk.inj (Option.some.inj hgs1); cases hsig
                      -- Bijection between `S1L` and `S2L` preserving `.toFinset.map φ`
                      have hS1_nd : S1L.Nodup := (g3_nodup_eraseDups _ _ le_rfl).filter _
                      have hS2_nd : S2L.Nodup := (g3_nodup_eraseDups _ _ le_rfl).filter _
                      have hS_inj : ∀ (L : List (List (Fin m))), L.Nodup → (∀ s ∈ L, canonFinList s = s) →
                          Function.Injective fun i : Fin L.length => (L[i.1]'i.2).toFinset := fun L hnd hcan i j hij => by
                        have heq : L[i.1]'i.2 = L[j.1]'j.2 := by
                          rw [← hcan _ (List.getElem_mem i.2), ← hcan _ (List.getElem_mem j.2), canonFinList_eq_iff_toFinset]
                          exact hij
                        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 heq)
                      have hS1_inj := hS_inj S1L hS1_nd fun s hs => (hcan1 s (List.mem_filter.1 hs).1).1
                      have hS2_inj := hS_inj S2L hS2_nd fun s hs => (hcan2 s (List.mem_filter.1 hs).1).1
                      have hS_push : ∀ i : Fin S1L.length, ∃ j : Fin S2L.length,
                          (S1L[i.1]'i.2).toFinset.map φ.toEmbedding = (S2L[j.1]'j.2).toFinset := fun i => by
                        have hi := List.mem_filter.1 (List.getElem_mem i.2)
                        obtain ⟨s₂, hs₂, hset⟩ := hC_push _ hi.1
                        have hs2_in : s₂ ∈ S2L := List.mem_filter.2 ⟨hs₂, by
                          rw [beq_iff_eq, ← hlen_eq _ hi.1 s₂ hs₂ hset]; exact beq_iff_eq.1 hi.2⟩
                        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs2_in
                        exact ⟨⟨j, hj⟩, hset⟩
                      have hS_pull : ∀ j : Fin S2L.length, ∃ i : Fin S1L.length,
                          (S1L[i.1]'i.2).toFinset.map φ.toEmbedding = (S2L[j.1]'j.2).toFinset := fun j => by
                        have hj := List.mem_filter.1 (List.getElem_mem j.2)
                        obtain ⟨s₁, hs₁, hset⟩ := hC_pull _ hj.1
                        have hs1_in : s₁ ∈ S1L := List.mem_filter.2 ⟨hs₁, by
                          rw [beq_iff_eq, hlen_eq s₁ hs₁ _ hj.1 hset]; exact beq_iff_eq.1 hj.2⟩
                        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs1_in
                        exact ⟨⟨i, hi⟩, hset⟩
                      let eS : Fin S1L.length ≃ Fin S2L.length :=
                        { toFun := fun i => Classical.choose (hS_push i)
                          invFun := fun j => Classical.choose (hS_pull j)
                          left_inv := fun i => hS1_inj (Finset.map_injective φ.toEmbedding
                            ((Classical.choose_spec (hS_pull (Classical.choose (hS_push i)))).trans
                              (Classical.choose_spec (hS_push i)).symm))
                          right_inv := fun j => hS2_inj ((Classical.choose_spec (hS_push (Classical.choose (hS_pull j)))).symm.trans
                            (Classical.choose_spec (hS_pull j))) }
                      have heS : ∀ i, (S1L[i.1]'i.2).toFinset.map φ.toEmbedding = (S2L[(eS i).1]'(eS i).2).toFinset :=
                        fun i => Classical.choose_spec (hS_push i)
                      have hS2_len : S2L.length = S1L.length := by simpa using (Fintype.card_congr eS).symm
                      have hok2 : ((List.finRange S2L.length).all fun i => (List.finRange S2L.length).all fun j =>
                          i == j || decide ((interFinList (S2L[i.1]'i.2) (S2L[j.1]'j.2)).length ≤ 1)) = true := by
                        have hok1_true : ((List.finRange S1L.length).all fun i => (List.finRange S1L.length).all fun j =>
                            i == j || decide ((interFinList (S1L[i.1]'i.2) (S1L[j.1]'j.2)).length ≤ 1)) = true := by
                          by_contra h
                          exact hok1 (by rw [Bool.eq_false_iff.2 h]; rfl)
                        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
                          beq_iff_eq, decide_eq_true_eq] at hok1_true ⊢
                        intro i j
                        obtain ⟨i0, rfl⟩ := eS.surjective i; obtain ⟨j0, rfl⟩ := eS.surjective j
                        rcases hok1_true i0 j0 with rfl | hle
                        · exact Or.inl rfl
                        · right
                          have hcard : ∀ (L₁ L₂ : List (Fin m)), L₁.Nodup →
                              (interFinList L₁ L₂).length = (L₁.toFinset ∩ L₂.toFinset).card := fun L₁ L₂ hnd => by
                            unfold interFinList
                            rw [← List.toFinset_card_of_nodup (hnd.filter _)]
                            congr 1; ext x; simp
                          have hnd1 : (S1L[i0.1]'i0.2).Nodup :=
                            (hcan1 _ (List.mem_of_mem_filter (List.getElem_mem i0.2))).2
                          have hnd2 : (S2L[(eS i0).1]'(eS i0).2).Nodup :=
                            (hcan2 _ (List.mem_of_mem_filter (List.getElem_mem (eS i0).2))).2
                          rw [hcard _ _ hnd2, ← heS i0, ← heS j0, ← Finset.map_inter, Finset.card_map, ← hcard _ _ hnd1]
                          exact hle
                      refine ⟨hstr2, S2L.length, (fun i => S2L[i.1]'i.2),
                        { adj := fun i j => i != j && !(interFinList (S2L[i.1]'i.2) (S2L[j.1]'j.2)).isEmpty }, ?_⟩
                      unfold grassStep; dsimp only
                      rw [show (List.finRange m).flatMap (fun u => (List.finRange m).filterMap fun w =>
                        if decide (u.1 < w.1) && G₂.adj u w then some (u, w) else none) = edges2 from rfl, he2]
                      dsimp only
                      rw [ite_eq_right (by change ¬(er2.any Option.isNone = true); rw [hany2]; decide)]
                      split
                      · rename_i q' hq'
                        have hq1_eq : q' = q1 := by
                          change (unb2.map (·.1)).eraseDups = [q'] at hq'
                          rw [hqs2] at hq'; exact (List.cons.inj hq').1.symm
                        subst hq1_eq
                        rw [ite_eq_right hpp]
                        split
                        · rename_i hnone; exfalso
                          revert hnone; split
                          · intro h; cases h
                          · rename_i s₁ hs; change (calC2.map List.length).eraseDups = [s₁] at hs
                            rcases hsz2 with h | h <;> rw [h] at hs <;> cases hs
                          · rename_i x hs1 _; intro _
                            rcases hsz2 with h | h
                            · exact hs1 a₁ a₂ h
                            · exact hs1 a₂ a₁ h
                        · rename_i S hS
                          have hS_eq : S = S2L := by
                            revert hS; split
                            · rename_i s₁ s₂ hs
                              change (calC2.map List.length).eraseDups = [s₁, s₂] at hs
                              intro hS; obtain ⟨rfl⟩ := Option.some.inj hS
                              rcases hsz2 with h | h <;> rw [h] at hs
                              · obtain ⟨rfl, rfl⟩ := by simpa using hs
                                rfl
                              · obtain ⟨rfl, rfl⟩ := by simpa using hs
                                dsimp only [S2L, big]; rw [max_comm]; rfl
                            · rename_i s₁ hs; change (calC2.map List.length).eraseDups = [s₁] at hs
                              rcases hsz2 with h | h <;> rw [h] at hs <;> cases hs
                            · rename_i x hs1 _; intro _
                              exfalso
                              rcases hsz2 with h | h
                              · exact hs1 a₁ a₂ h
                              · exact hs1 a₂ a₁ h
                          subst hS_eq
                          rw [ite_eq_left (hS2_len.symm ▸ hlt1), ite_eq_right (by simp [hok2])]
                      · rename_i _ hne; exfalso; exact hne q1 hqs2

/-! ## 2. `strictGrassDescent` Existence and `verifyGrassB` Invariance -/

/-- Completeness/existence transfer of strict `grassDescent` under graph isomorphism `G₁ ≃g G₂`,
also tracking the line lists `lines₁, lines₂` (each `Nodup` and canonical) and their `ePt`-matching. -/
theorem strictGrassDescent_isSome_of_iso : ∀ (m : ℕ) (G₁ G₂ : CompGraph m) (φ : Perm (Fin m)),
    (∀ u v : Fin m, G₁.adj u v = G₁.adj v u) →
    (∀ u v : Fin m, G₂.adj (φ u) (φ v) = G₁.adj u v) →
    isStrictGrassB G₁ = true →
    ∀ {q M₁ : ℕ} {lines₁ : List (List (Fin M₁))} {psi₁ : Fin m → List (Fin M₁)},
    grassDescent G₁ = some ⟨q, M₁, lines₁, psi₁⟩ →
    isStrictGrassB G₂ = true ∧
    ∃ (M₂ : ℕ) (lines₂ : List (List (Fin M₂))) (psi₂ : Fin m → List (Fin M₂)) (ePt : Fin M₁ ≃ Fin M₂),
      grassDescent G₂ = some ⟨q, M₂, lines₂, psi₂⟩ ∧
      (∀ u : Fin m, (psi₁ u).toFinset.map ePt.toEmbedding = (psi₂ (φ u)).toFinset) ∧
      (∀ l₁ ∈ lines₁, ∃ l₂ ∈ lines₂, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset) ∧
      (∀ l₂ ∈ lines₂, ∃ l₁ ∈ lines₁, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset) ∧
      lines₁.Nodup ∧ lines₂.Nodup ∧
      (∀ l ∈ lines₁, l.Nodup ∧ canonFinList l = l) ∧
      (∀ l ∈ lines₂, l.Nodup ∧ canonFinList l = l) := by
  classical
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G₁ G₂ φ hsym hiso hsg1 q M₁ lines₁ psi₁ hd1
    have hcomp_eq : isCompleteGraphB G₂ = isCompleteGraphB G₁ := by
      rw [Bool.eq_iff_iff]
      simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange,
        true_implies, Bool.or_eq_true, beq_iff_eq]
      exact ⟨fun h u v => (h (φ u) (φ v)).imp (fun hx => φ.injective hx) (fun ha => by rwa [hiso] at ha),
        fun h u v => by obtain ⟨u0, rfl⟩ := φ.surjective u; obtain ⟨v0, rfl⟩ := φ.surjective v; rw [hiso]; exact (h u0 v0).imp (congrArg φ) id⟩
    rw [isStrictGrassB] at hsg1
    rw [grassDescent] at hd1
    split_ifs at hd1 with hc1
    · rw [ite_eq_right hc1] at hsg1
      split_ifs at hsg1 with hst1
      · have hst1_true : isStrictGrassStepB G₁ = true := by
          by_contra h; exact hst1 (by simp [Bool.eq_false_iff.2 h])
        rcases hgs1 : grassStep G₁ with _ | ⟨q1, ⟨m₁, S₁, G₁'⟩⟩
        · rw [hgs1] at hd1; cases hd1
        · rw [hgs1] at hd1 hsg1; dsimp only at hd1 hsg1
          obtain ⟨hst2_true, m₂, S₂, G₂', hgs2⟩ := strictGrassStep_isSome_of_iso φ hsym hiso hst1_true hgs1
          obtain ⟨e, heS, heG⟩ := strictGrassStep_equivariant φ hsym hiso hst1_true hst2_true hgs1 hgs2
          have hm12 : m₁ = m₂ := by simpa using Fintype.card_congr e
          subst hm12
          have hcomp'_eq : isCompleteGraphB G₂' = isCompleteGraphB G₁' := by
            rw [Bool.eq_iff_iff]
            simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange,
              true_implies, Bool.or_eq_true, beq_iff_eq]
            exact ⟨fun h u v => (h (e u) (e v)).imp (fun hx => e.injective hx) (fun ha => by rwa [heG] at ha),
              fun h u v => by obtain ⟨u0, rfl⟩ := e.surjective u; obtain ⟨v0, rfl⟩ := e.surjective v; rw [heG]; exact (h u0 v0).imp (congrArg e) id⟩
          split_ifs at hd1 with hm1 hc1'
          · obtain ⟨rfl⟩ := Option.some.inj hd1
            have hsg2 : isStrictGrassB G₂ = true := by
              unfold isStrictGrassB; rw [hcomp_eq, ite_eq_right hc1, ite_eq_right (by simp [hst2_true]), hgs2]
              dsimp only; rw [dite_eq_left hm1, hcomp'_eq, ite_eq_left hc1']
            have hd2 : grassDescent G₂ = some ⟨q, M₁,
                ((List.finRange m).map fun v => (List.finRange M₁).filter fun p => v ∈ S₂ p).eraseDups,
                fun v => (List.finRange M₁).filter fun p => v ∈ S₂ p⟩ := by
              unfold grassDescent; rw [hcomp_eq, ite_eq_right hc1, hgs2]
              dsimp only; rw [dite_eq_left hm1, hcomp'_eq, ite_eq_left hc1']
            have hpsi_match : ∀ u : Fin m,
                ((List.finRange M₁).filter fun p => u ∈ S₁ p).toFinset.map e.toEmbedding =
                ((List.finRange M₁).filter fun p => φ u ∈ S₂ p).toFinset := fun u => by
              ext p2; obtain ⟨p1, rfl⟩ := e.surjective p2
              simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
                List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
              have := congrArg (φ u ∈ ·) (heS p1)
              constructor
              · intro hu1; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨u, List.mem_toFinset.2 hu1, rfl⟩))
              · intro hu2
                obtain ⟨u', hu', hu'eq⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hu2))
                exact (φ.injective hu'eq) ▸ List.mem_toFinset.1 hu'
            refine ⟨hsg2, M₁, _, _, e, hd2, hpsi_match, ?_, ?_, g3_nodup_eraseDups _ _ le_rfl,
              g3_nodup_eraseDups _ _ le_rfl, ?_, ?_⟩
            · intro l₁ hl₁
              rw [List.mem_eraseDups, List.mem_map] at hl₁
              obtain ⟨u, -, rfl⟩ := hl₁
              exact ⟨_, List.mem_eraseDups.2 (List.mem_map.2 ⟨φ u, List.mem_finRange _, rfl⟩), hpsi_match u⟩
            · intro l₂ hl₂
              rw [List.mem_eraseDups, List.mem_map] at hl₂
              obtain ⟨v, -, rfl⟩ := hl₂
              exact ⟨_, List.mem_eraseDups.2 (List.mem_map.2 ⟨φ.symm v, List.mem_finRange _, rfl⟩), by
                simpa using hpsi_match (φ.symm v)⟩
            · intro l hl
              rw [List.mem_eraseDups, List.mem_map] at hl; obtain ⟨u, -, rfl⟩ := hl
              refine ⟨(List.nodup_finRange M₁).filter _, ?_⟩
              unfold canonFinList; congr 1; funext p; simp
            · intro l hl
              rw [List.mem_eraseDups, List.mem_map] at hl; obtain ⟨v, -, rfl⟩ := hl
              refine ⟨(List.nodup_finRange M₁).filter _, ?_⟩
              unfold canonFinList; congr 1; funext p; simp
          · rw [dite_eq_left hm1, ite_eq_right hc1'] at hsg1
            rcases hrec1 : grassDescent G₁' with _ | ⟨qb₁, N₁, lb₁, psb₁⟩
            · rw [hrec1] at hd1; cases hd1
            · rw [hrec1] at hd1; dsimp only at hd1
              split_ifs at hd1 with hqb
              · have hqb_eq : qb₁ = q1 := by
                  by_contra h; exact hqb (by simp [h])
                subst hqb_eq
                obtain ⟨rfl⟩ := Option.some.inj hd1
                have hsym1' : ∀ i j : Fin m₁, G₁'.adj i j = G₁'.adj j i := by
                  -- `G₁'.adj i j = (i != j && !(interFinList (S₁ i) (S₁ j)).isEmpty)` from `grassStep`
                  unfold grassStep at hgs1
                  cases he1 : ((List.finRange m).flatMap fun u => (List.finRange m).filterMap fun w => if u.1 < w.1 && G₁.adj u w then some (u, w) else none) with
                  | nil => rw [he1] at hgs1; cases hgs1
                  | cons _ _ =>
                    rw [he1] at hgs1; dsimp only at hgs1
                    split_ifs at hgs1
                    · split at hgs1
                      · split_ifs at hgs1
                        · split at hgs1
                          · cases hgs1
                          · split_ifs at hgs1
                            · obtain ⟨_, hsig⟩ := Prod.mk.inj (Option.some.inj hgs1); cases hsig
                              intro i j; rw [Bool.eq_iff_iff]
                              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq,
                                Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem,
                                interFinList, List.mem_filter, decide_eq_true_eq]
                              exact and_congr ne_comm ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
                      · cases hgs1
                obtain ⟨hsg2', M₂, lb₂, psb₂, ePt, hrec2, hePt, hl_push, hl_pull, hnd1, hnd2, hcan1, hcan2⟩ :=
                  ih m₁ hm1 G₁' G₂' e hsym1' heG hsg1 hrec1
                have hsg2 : isStrictGrassB G₂ = true := by
                  unfold isStrictGrassB; rw [hcomp_eq, ite_eq_right hc1, ite_eq_right (by simp [hst2_true]), hgs2]
                  dsimp only; rw [dite_eq_left hm1, hcomp'_eq, ite_eq_right hc1']; exact hsg2'
                have hd2 : grassDescent G₂ = some ⟨q, M₂, lb₂,
                    fun v => canonFinList ((List.finRange m₁).flatMap fun s => if v ∈ S₂ s then psb₂ s else [])⟩ := by
                  unfold grassDescent; rw [hcomp_eq, ite_eq_right hc1, hgs2]
                  dsimp only; rw [dite_eq_left hm1, hcomp'_eq, ite_eq_right hc1', hrec2]; simp
                refine ⟨hsg2, M₂, lb₂, _, ePt, hd2, fun u => ?_, hl_push, hl_pull, hnd1, hnd2, hcan1, hcan2⟩
                ext p2; obtain ⟨p1, rfl⟩ := ePt.surjective p2
                simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
                  canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                  decide_eq_true_eq, List.mem_flatMap]
                constructor
                · rintro ⟨s1, hs1u⟩
                  refine ⟨e s1, ?_⟩
                  by_cases hu1 : u ∈ S₁ s1
                  · simp only [hu1, ↓reduceIte] at hs1u
                    have hu2 : φ u ∈ S₂ (e s1) := by
                      have := congrArg (φ u ∈ ·) (heS s1)
                      exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨u, List.mem_toFinset.2 hu1, rfl⟩))
                    rw [ite_eq_left hu2]
                    have := congrArg (ePt p1 ∈ ·) (hePt s1)
                    exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨p1, List.mem_toFinset.2 hs1u, rfl⟩))
                  · simp only [hu1, ↓reduceIte, List.not_mem_nil] at hs1u
                · rintro ⟨s2, hs2u⟩
                  obtain ⟨s1, rfl⟩ := e.surjective s2
                  refine ⟨s1, ?_⟩
                  by_cases hu2 : φ u ∈ S₂ (e s1)
                  · simp only [hu2, ↓reduceIte] at hs2u
                    have hu1 : u ∈ S₁ s1 := by
                      have := congrArg (φ u ∈ ·) (heS s1)
                      obtain ⟨u', hu', hu'eq⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hu2))
                      exact (φ.injective hu'eq) ▸ List.mem_toFinset.1 hu'
                    rw [ite_eq_left hu1]
                    have := congrArg (ePt p1 ∈ ·) (hePt s1)
                    obtain ⟨p', hp', hp'eq⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hs2u))
                    exact (ePt.injective hp'eq) ▸ List.mem_toFinset.1 hp'
                  · simp only [hu2, ↓reduceIte, List.not_mem_nil] at hs2u

set_option maxHeartbeats 600000 in
/-- `verifyGrassB` returns the exact same `Option (ℕ × ℕ)` on isomorphic `(G, lines, psiTop)`. -/
theorem verifyGrassB_eq_of_iso {N q M₁ M₂ : ℕ} {G₁ G₂ : CompGraph N} (φ : Perm (Fin N))
    (hiso : ∀ u v : Fin N, G₂.adj (φ u) (φ v) = G₁.adj u v)
    (ePt : Fin M₁ ≃ Fin M₂)
    {lines₁ : List (List (Fin M₁))} {lines₂ : List (List (Fin M₂))}
    {psi₁ : Fin N → List (Fin M₁)} {psi₂ : Fin N → List (Fin M₂)}
    (hpsi : ∀ u : Fin N, (psi₁ u).toFinset.map ePt.toEmbedding = (psi₂ (φ u)).toFinset)
    (hl_push : ∀ l₁ ∈ lines₁, ∃ l₂ ∈ lines₂, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset)
    (hl_pull : ∀ l₂ ∈ lines₂, ∃ l₁ ∈ lines₁, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset)
    (hnd1 : lines₁.Nodup) (hnd2 : lines₂.Nodup)
    (hcan1 : ∀ l ∈ lines₁, l.Nodup ∧ canonFinList l = l)
    (hcan2 : ∀ l ∈ lines₂, l.Nodup ∧ canonFinList l = l) :
    verifyGrassB G₂ q M₂ lines₂ psi₂ = verifyGrassB G₁ q M₁ lines₁ psi₁ := by
  classical
  have hM : M₁ = M₂ := by simpa using Fintype.card_congr ePt
  subst hM
  unfold verifyGrassB
  by_cases hbase : (!isPrimePowerB q || M₁ < 4) = true
  · rw [ite_eq_left hbase, ite_eq_left hbase]
  · rw [ite_eq_right hbase, ite_eq_right hbase]
    have hlineSized : (!lines₂.isEmpty && lines₂.all fun l => l.length == q + 1 && l.Nodup) =
        (!lines₁.isEmpty && lines₁.all fun l => l.length == q + 1 && l.Nodup) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        g3_ne_nil_iff_exists_mem, List.all_eq_true, beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨l₂, hl₂⟩, hall⟩
        obtain ⟨l₁, hl₁, -⟩ := hl_pull l₂ hl₂
        refine ⟨⟨l₁, hl₁⟩, fun l hmem => ?_⟩
        obtain ⟨l', hl', hset⟩ := hl_push l hmem
        have hlen : l.length = l'.length := by
          rw [← List.toFinset_card_of_nodup (hcan1 l hmem).1,
              ← List.toFinset_card_of_nodup (hcan2 l' hl').1, ← hset, Finset.card_map]
        exact ⟨hlen.trans (hall l' hl').1, (hcan1 l hmem).1⟩
      · rintro ⟨⟨l₁, hl₁⟩, hall⟩
        obtain ⟨l₂, hl₂, -⟩ := hl_push l₁ hl₁
        refine ⟨⟨l₂, hl₂⟩, fun l hmem => ?_⟩
        obtain ⟨l', hl', hset⟩ := hl_pull l hmem
        have hlen : l.length = l'.length := by
          rw [← List.toFinset_card_of_nodup (hcan2 l hmem).1,
              ← List.toFinset_card_of_nodup (hcan1 l' hl').1, ← hset, Finset.card_map]
        exact ⟨hlen.trans (hall l' hl').1, (hcan2 l hmem).1⟩
    rw [hlineSized]
    by_cases hls : (!(!lines₁.isEmpty && lines₁.all fun l => l.length == q + 1 && l.Nodup)) = true
    · rw [ite_eq_left hls, ite_eq_left hls]
    · rw [ite_eq_right hls, ite_eq_right hls]
      -- Match `lineOf` via `ePt`
      set lineOf1 : Fin M₁ → Fin M₁ → Option (List (Fin M₁)) := fun x y =>
        match lines₁.filter fun l => x ∈ l && y ∈ l with | [l] => some l | _ => none
      set lineOf2 : Fin M₁ → Fin M₁ → Option (List (Fin M₁)) := fun x y =>
        match lines₂.filter fun l => x ∈ l && y ∈ l with | [l] => some l | _ => none
      have hfilt_eq : ∀ x y : Fin M₁,
          (lines₁.filter fun l => x ∈ l && y ∈ l).length =
          (lines₂.filter fun l => ePt x ∈ l && ePt y ∈ l).length ∧
          (∀ l₁ ∈ lines₁.filter (fun l => x ∈ l && y ∈ l),
            ∃ l₂ ∈ lines₂.filter (fun l => ePt x ∈ l && ePt y ∈ l), l₁.toFinset.map ePt.toEmbedding = l₂.toFinset) := by
        intro x y
        set F1 := lines₁.filter fun l => x ∈ l && y ∈ l
        set F2 := lines₂.filter fun l => ePt x ∈ l && ePt y ∈ l
        have hpushF : ∀ l₁ ∈ F1, ∃ l₂ ∈ F2, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset := fun l₁ hl₁ => by
          obtain ⟨hl₁m, hxy⟩ := List.mem_filter.1 hl₁
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨l₂, hl₂, hset⟩ := hl_push l₁ hl₁m
          refine ⟨l₂, List.mem_filter.2 ⟨hl₂, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact
            ⟨List.mem_toFinset.1 (hset ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hxy.1, rfl⟩),
             List.mem_toFinset.1 (hset ▸ Finset.mem_map.2 ⟨y, List.mem_toFinset.2 hxy.2, rfl⟩)⟩⟩, hset⟩
        have hpullF : ∀ l₂ ∈ F2, ∃ l₁ ∈ F1, l₁.toFinset.map ePt.toEmbedding = l₂.toFinset := fun l₂ hl₂ => by
          obtain ⟨hl₂m, hxy⟩ := List.mem_filter.1 hl₂
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
          obtain ⟨l₁, hl₁, hset⟩ := hl_pull l₂ hl₂m
          have hmem : ∀ z : Fin M₁, ePt z ∈ l₂ → z ∈ l₁ := fun z hz => by
            obtain ⟨z', hz', hzz⟩ := Finset.mem_map.1 (hset.symm ▸ List.mem_toFinset.2 hz)
            exact (ePt.injective hzz) ▸ List.mem_toFinset.1 hz'
          refine ⟨l₁, List.mem_filter.2 ⟨hl₁, by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact
            ⟨hmem x hxy.1, hmem y hxy.2⟩⟩, hset⟩
        have hinj1 : Function.Injective fun i : Fin F1.length => (F1[i.1]'i.2).toFinset := fun i j hij => by
          have hi := (List.mem_filter.1 (List.getElem_mem i.2)).1
          have hj := (List.mem_filter.1 (List.getElem_mem j.2)).1
          have heq : F1[i.1]'i.2 = F1[j.1]'j.2 := by
            rw [← (hcan1 _ hi).2, ← (hcan1 _ hj).2, canonFinList_eq_iff_toFinset]; exact hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff (hnd1.filter _)).1 heq)
        have hinj2 : Function.Injective fun i : Fin F2.length => (F2[i.1]'i.2).toFinset := fun i j hij => by
          have hi := (List.mem_filter.1 (List.getElem_mem i.2)).1
          have hj := (List.mem_filter.1 (List.getElem_mem j.2)).1
          have heq : F2[i.1]'i.2 = F2[j.1]'j.2 := by
            rw [← (hcan2 _ hi).2, ← (hcan2 _ hj).2, canonFinList_eq_iff_toFinset]; exact hij
          exact Fin.ext ((List.Nodup.getElem_inj_iff (hnd2.filter _)).1 heq)
        have hf1 : ∀ i : Fin F1.length, ∃ j : Fin F2.length,
            (F1[i.1]'i.2).toFinset.map ePt.toEmbedding = (F2[j.1]'j.2).toFinset := fun i => by
          obtain ⟨l₂, hl₂, hset⟩ := hpushF _ (List.getElem_mem i.2)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl₂; exact ⟨⟨j, hj⟩, hset⟩
        have hf2 : ∀ j : Fin F2.length, ∃ i : Fin F1.length,
            (F1[i.1]'i.2).toFinset.map ePt.toEmbedding = (F2[j.1]'j.2).toFinset := fun j => by
          obtain ⟨l₁, hl₁, hset⟩ := hpullF _ (List.getElem_mem j.2)
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl₁; exact ⟨⟨i, hi⟩, hset⟩
        let eF : Fin F1.length ≃ Fin F2.length :=
          { toFun := fun i => Classical.choose (hf1 i)
            invFun := fun j => Classical.choose (hf2 j)
            left_inv := fun i => hinj1 (Finset.map_injective ePt.toEmbedding
              ((Classical.choose_spec (hf2 (Classical.choose (hf1 i)))).trans (Classical.choose_spec (hf1 i)).symm))
            right_inv := fun j => hinj2 ((Classical.choose_spec (hf1 (Classical.choose (hf2 j)))).symm.trans
              (Classical.choose_spec (hf2 j))) }
        exact ⟨by simpa using Fintype.card_congr eF, hpushF⟩
      have hlineOf_match : ∀ x y : Fin M₁,
          (lineOf1 x y = none ∧ lineOf2 (ePt x) (ePt y) = none) ∨
          (∃ l₁ l₂, lineOf1 x y = some l₁ ∧ lineOf2 (ePt x) (ePt y) = some l₂ ∧
            l₁.toFinset.map ePt.toEmbedding = l₂.toFinset) := fun x y => by
        obtain ⟨hlen, hpush⟩ := hfilt_eq x y
        dsimp only [lineOf1, lineOf2]
        cases h1 : lines₁.filter (fun l => x ∈ l && y ∈ l) with
        | nil =>
          cases h2 : lines₂.filter (fun l => ePt x ∈ l && ePt y ∈ l) with
          | nil => exact Or.inl ⟨rfl, rfl⟩
          | cons _ _ => rw [h1, h2] at hlen; simp at hlen
        | cons l₁ r1 =>
          cases r1 with
          | nil =>
            cases h2 : lines₂.filter (fun l => ePt x ∈ l && ePt y ∈ l) with
            | nil => rw [h1, h2] at hlen; simp at hlen
            | cons l₂ r2 =>
              cases r2 with
              | nil =>
                obtain ⟨l₂', hl₂', hset⟩ := hpush l₁ (h1 ▸ List.mem_cons_self)
                rw [h2, List.mem_singleton] at hl₂'; subst hl₂'
                exact Or.inr ⟨l₁, l₂', rfl, rfl, hset⟩
              | cons _ _ => rw [h1, h2] at hlen; simp at hlen
          | cons _ _ =>
            cases h2 : lines₂.filter (fun l => ePt x ∈ l && ePt y ∈ l) with
            | nil => rw [h1, h2] at hlen; simp at hlen
            | cons _ r2 =>
              cases r2 with
              | nil => rw [h1, h2] at hlen; simp at hlen
              | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
      have huniq_eq : ((List.finRange M₁).all fun x => (List.finRange M₁).all fun y => x == y || (lineOf2 x y).isSome) =
          ((List.finRange M₁).all fun x => (List.finRange M₁).all fun y => x == y || (lineOf1 x y).isSome) := by
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq]
        constructor
        · intro h x y
          rcases h (ePt x) (ePt y) with heq | hsome
          · exact Or.inl (ePt.injective heq)
          · right; rcases hlineOf_match x y with ⟨_, hn2⟩ | ⟨_, _, h1, _, _⟩
            · rw [hn2] at hsome; simp at hsome
            · simp [h1]
        · intro h x y
          obtain ⟨x0, rfl⟩ := ePt.surjective x; obtain ⟨y0, rfl⟩ := ePt.surjective y
          rcases h x0 y0 with rfl | hsome
          · exact Or.inl rfl
          · right; rcases hlineOf_match x0 y0 with ⟨hn1, _⟩ | ⟨_, _, _, h2, _⟩
            · rw [hn1] at hsome; simp at hsome
            · simp [h2]
      set lb1 : Fin M₁ → Fin M₁ → Fin M₁ → Bool := fun x y z =>
        if x == y then false else match lineOf1 x y with | some l => decide (z ∈ l) | none => false
      set lb2 : Fin M₁ → Fin M₁ → Fin M₁ → Bool := fun x y z =>
        if x == y then false else match lineOf2 x y with | some l => decide (z ∈ l) | none => false
      have hlb_iso : ∀ x y z : Fin M₁, lb2 (ePt x) (ePt y) (ePt z) = lb1 x y z := fun x y z => by
        dsimp only [lb1, lb2]
        by_cases hxy : x = y
        · subst hxy; simp
        · have hxy2 : ePt x ≠ ePt y := ePt.injective.ne hxy
          rw [ite_eq_right (by simp [hxy2]), ite_eq_right (by simp [hxy])]
          rcases hlineOf_match x y with ⟨hn1, hn2⟩ | ⟨l₁, l₂, h1, h2, hset⟩
          · rw [hn1, hn2]
          · rw [h1, h2, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
            have := congrArg (ePt z ∈ ·) hset
            constructor
            · intro hz2; obtain ⟨z', hz', hzz⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hz2))
              exact (ePt.injective hzz) ▸ List.mem_toFinset.1 hz'
            · intro hz1; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨z, List.mem_toFinset.2 hz1, rfl⟩))
      have hvy_eq : vyB lb2 = vyB lb1 := by
        rw [Bool.eq_iff_iff, vyB_iff, vyB_iff]
        have hisoL : IsLineIso (LR lb1) (LR lb2) ePt := fun x y z _ => by
          simp only [LR, hlb_iso]
        exact hisoL.vy_iff.symm
      change (if !((List.finRange M₁).all fun x => (List.finRange M₁).all fun y => x == y || (lineOf2 x y).isSome) || !vyB lb2 then none else _) =
        (if !((List.finRange M₁).all fun x => (List.finRange M₁).all fun y => x == y || (lineOf1 x y).isSome) || !vyB lb1 then none else _)
      rw [huniq_eq, hvy_eq]
      split_ifs with hvy
      · rfl
      · cases ((List.range (M₁ + 1)).filter fun d => 4 ≤ d && qBinom q d 1 == M₁) with
        | nil => rfl
        | cons d rest =>
          cases rest with
          | cons _ _ => rfl
          | nil =>
            dsimp only
            have hpsiS : ∀ u : Fin N, (canonFinList (psi₁ u)).toFinset.map ePt.toEmbedding =
                (canonFinList (psi₂ (φ u))).toFinset := fun u => by
              rw [canonFinList_toFinset, canonFinList_toFinset]; exact hpsi u
            have hpsi_mem : ∀ (u : Fin N) (x : Fin M₁),
                ePt x ∈ canonFinList (psi₂ (φ u)) ↔ x ∈ canonFinList (psi₁ u) := fun u x => by
              have := congrArg (ePt x ∈ ·) (hpsiS u)
              constructor
              · intro hx; obtain ⟨x', hx', hxx⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hx))
                exact (ePt.injective hxx) ▸ List.mem_toFinset.1 hx'
              · intro hx; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩))
            have hpsi_len : ∀ u : Fin N, (canonFinList (psi₂ (φ u))).length = (canonFinList (psi₁ u)).length := fun u => by
              rw [← List.toFinset_card_of_nodup (canonFinList_nodup _),
                  ← List.toFinset_card_of_nodup (canonFinList_nodup _), ← hpsiS u, Finset.card_map]
            have hclosed_eq :
                ((List.finRange N).all fun v =>
                  let pv := canonFinList (psi₂ v)
                  !pv.isEmpty && pv.all fun x => pv.all fun y =>
                    x == y || match lineOf2 x y with | some l => l.all fun z => decide (z ∈ pv) | none => false) =
                ((List.finRange N).all fun v =>
                  let pv := canonFinList (psi₁ v)
                  !pv.isEmpty && pv.all fun x => pv.all fun y =>
                    x == y || match lineOf1 x y with | some l => l.all fun z => decide (z ∈ pv) | none => false) := by
              rw [Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_finRange, true_implies,
                Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                g3_ne_nil_iff_exists_mem, Bool.or_eq_true, beq_iff_eq]
              constructor
              · intro h u
                obtain ⟨⟨y0, hy0⟩, hcl⟩ := h (φ u)
                refine ⟨⟨ePt.symm y0, (hpsi_mem u _).1 (by simpa using hy0)⟩, fun x hx y hy => ?_⟩
                rcases hcl (ePt x) ((hpsi_mem u x).2 hx) (ePt y) ((hpsi_mem u y).2 hy) with heq | hlo
                · exact Or.inl (ePt.injective heq)
                · right; rcases hlineOf_match x y with ⟨_, hn2⟩ | ⟨l₁, l₂, h1, h2, hset⟩
                  · rw [hn2] at hlo; cases hlo
                  · rw [h1]; rw [h2] at hlo
                    simp only [List.all_eq_true, decide_eq_true_eq] at hlo ⊢
                    intro z hz
                    exact (hpsi_mem u z).1 (hlo (ePt z) (List.mem_toFinset.1 (hset ▸ Finset.mem_map.2 ⟨z, List.mem_toFinset.2 hz, rfl⟩)))
              · intro h v
                obtain ⟨u, rfl⟩ := φ.surjective v
                obtain ⟨⟨x0, hx0⟩, hcl⟩ := h u
                refine ⟨⟨ePt x0, (hpsi_mem u x0).2 hx0⟩, fun x hx y hy => ?_⟩
                obtain ⟨x1, rfl⟩ := ePt.surjective x; obtain ⟨y1, rfl⟩ := ePt.surjective y
                rcases hcl x1 ((hpsi_mem u x1).1 hx) y1 ((hpsi_mem u y1).1 hy) with rfl | hlo
                · exact Or.inl rfl
                · right; rcases hlineOf_match x1 y1 with ⟨hn1, _⟩ | ⟨l₁, l₂, h1, h2, hset⟩
                  · rw [hn1] at hlo; cases hlo
                  · rw [h2]; rw [h1] at hlo
                    simp only [List.all_eq_true, decide_eq_true_eq] at hlo ⊢
                    intro z hz
                    obtain ⟨z1, rfl⟩ := ePt.surjective z
                    obtain ⟨z', hz', hzz⟩ := Finset.mem_map.1 (hset.symm ▸ List.mem_toFinset.2 hz)
                    exact (hpsi_mem u z1).2 (hlo z1 ((ePt.injective hzz) ▸ List.mem_toFinset.1 hz'))
            have hinj_eq :
                ((List.finRange N).all fun u => (List.finRange N).all fun w =>
                  u == w || !(canonFinList (psi₂ u) == canonFinList (psi₂ w))) =
                ((List.finRange N).all fun u => (List.finRange N).all fun w =>
                  u == w || !(canonFinList (psi₁ u) == canonFinList (psi₁ w))) := by
              rw [Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_finRange, true_implies,
                Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff]
              have heq_iff : ∀ u w : Fin N,
                  canonFinList (psi₂ (φ u)) = canonFinList (psi₂ (φ w)) ↔
                  canonFinList (psi₁ u) = canonFinList (psi₁ w) := fun u w => by
                rw [canonFinList_eq_iff_toFinset, canonFinList_eq_iff_toFinset,
                  ← cheb_canonFinList_toFinset (psi₂ (φ u)), ← cheb_canonFinList_toFinset (psi₂ (φ w)),
                  ← cheb_canonFinList_toFinset (psi₁ u), ← cheb_canonFinList_toFinset (psi₁ w),
                  ← hpsiS u, ← hpsiS w]
                exact ⟨fun h => Finset.map_injective ePt.toEmbedding h, fun h => congrArg (Finset.map ePt.toEmbedding) h⟩
              constructor
              · intro h u w; rcases h (φ u) (φ w) with heq | hne
                · exact Or.inl (φ.injective heq)
                · exact Or.inr fun heq => hne (beq_iff_eq.2 ((heq_iff u w).2 (beq_iff_eq.1 heq)))
              · intro h u w; obtain ⟨u0, rfl⟩ := φ.surjective u; obtain ⟨w0, rfl⟩ := φ.surjective w
                rcases h u0 w0 with rfl | hne
                · exact Or.inl rfl
                · exact Or.inr fun heq => hne (beq_iff_eq.2 ((heq_iff u0 w0).1 (beq_iff_eq.1 heq)))
            have hmatchK_eq :
                (((List.range (d - 1)).filter fun k => 2 ≤ k).find? fun k =>
                  qBinom q d k == N &&
                  (List.finRange N).all (fun v => (canonFinList (psi₂ v)).length == qBinom q k 1) &&
                  (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                    G₂.adj u w == (u != w && (interFinList (canonFinList (psi₂ u)) (canonFinList (psi₂ w))).length == qBinom q (k - 1) 1))) =
                (((List.range (d - 1)).filter fun k => 2 ≤ k).find? fun k =>
                  qBinom q d k == N &&
                  (List.finRange N).all (fun v => (canonFinList (psi₁ v)).length == qBinom q k 1) &&
                  (List.finRange N).all (fun u => (List.finRange N).all fun w =>
                    G₁.adj u w == (u != w && (interFinList (canonFinList (psi₁ u)) (canonFinList (psi₁ w))).length == qBinom q (k - 1) 1))) := by
              congr 1; funext k
              have hall1 : ((List.finRange N).all fun v => (canonFinList (psi₂ v)).length == qBinom q k 1) =
                  ((List.finRange N).all fun v => (canonFinList (psi₁ v)).length == qBinom q k 1) := by
                rw [Bool.eq_iff_iff]
                simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
                exact ⟨fun h u => by rw [← hpsi_len u]; exact h (φ u),
                  fun h v => by obtain ⟨u, rfl⟩ := φ.surjective v; rw [hpsi_len u]; exact h u⟩
              have hinter_len : ∀ u w : Fin N,
                  (interFinList (canonFinList (psi₂ (φ u))) (canonFinList (psi₂ (φ w)))).length =
                  (interFinList (canonFinList (psi₁ u)) (canonFinList (psi₁ w))).length := fun u w => by
                have hcard : ∀ (L₁ L₂ : List (Fin M₁)), L₁.Nodup → (interFinList L₁ L₂).length = (L₁.toFinset ∩ L₂.toFinset).card :=
                  fun L₁ L₂ hnd => by
                    unfold interFinList
                    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
                    congr 1; ext x; simp
                rw [hcard _ _ (canonFinList_nodup _), hcard _ _ (canonFinList_nodup _),
                  ← hpsiS u, ← hpsiS w, ← Finset.map_inter, Finset.card_map]
              have hall2 : ((List.finRange N).all fun u => (List.finRange N).all fun w =>
                    G₂.adj u w == (u != w && (interFinList (canonFinList (psi₂ u)) (canonFinList (psi₂ w))).length == qBinom q (k - 1) 1)) =
                  ((List.finRange N).all fun u => (List.finRange N).all fun w =>
                    G₁.adj u w == (u != w && (interFinList (canonFinList (psi₁ u)) (canonFinList (psi₁ w))).length == qBinom q (k - 1) 1)) := by
                rw [Bool.eq_iff_iff]
                simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
                constructor
                · intro h u w
                  have h1 := h (φ u) (φ w)
                  have hne_eq : (φ u != φ w) = (u != w) := by rw [Bool.eq_iff_iff]; simp [bne_iff_ne]
                  rw [hiso, hinter_len, hne_eq] at h1
                  exact h1
                · intro h u w
                  obtain ⟨u0, rfl⟩ := φ.surjective u; obtain ⟨w0, rfl⟩ := φ.surjective w
                  have hne_eq : (φ u0 != φ w0) = (u0 != w0) := by rw [Bool.eq_iff_iff]; simp [bne_iff_ne]
                  rw [hiso, hinter_len, hne_eq]
                  exact h u0 w0
              rw [hall1, hall2]
            rw [hinj_eq, hmatchK_eq]
            generalize hb2 : ((List.finRange N).all fun v =>
              !(canonFinList (psi₂ v)).isEmpty && _) = b2
            generalize hb1 : ((List.finRange N).all fun v =>
              !(canonFinList (psi₁ v)).isEmpty && _) = b1
            suffices b2 = b1 by subst this; rfl
            have h2' : b2 = ((List.finRange N).all fun v =>
                let pv := canonFinList (psi₂ v)
                !pv.isEmpty && pv.all fun x => pv.all fun y =>
                  x == y || match lineOf2 x y with | some l => l.all fun z => decide (z ∈ pv) | none => false) := by
              rw [← hb2, Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
                Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true, beq_iff_eq]
              refine forall_congr' fun v => and_congr_right fun _ => forall₂_congr fun x _ => forall₂_congr fun y _ => or_congr_right ?_
              have hfeq : ∀ (p q : List (Fin M₁) → Bool), (∀ l, p l = q l) → lines₂.filter p = lines₂.filter q :=
                fun p q h => by congr 1; funext l; exact h l
              rw [hfeq _ (fun l => decide (x ∈ l) && decide (y ∈ l)) (fun l => by rw [Bool.eq_iff_iff])]
              dsimp only [lineOf2]
              cases lines₂.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) with
              | nil => rfl
              | cons a t => cases t with
                | nil => simp only [List.all_eq_true, decide_eq_true_eq]
                | cons _ _ => rfl
            have h1' : b1 = ((List.finRange N).all fun v =>
                let pv := canonFinList (psi₁ v)
                !pv.isEmpty && pv.all fun x => pv.all fun y =>
                  x == y || match lineOf1 x y with | some l => l.all fun z => decide (z ∈ pv) | none => false) := by
              rw [← hb1, Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
                Bool.not_eq_true', List.isEmpty_eq_false_iff, Bool.or_eq_true, beq_iff_eq]
              refine forall_congr' fun v => and_congr_right fun _ => forall₂_congr fun x _ => forall₂_congr fun y _ => or_congr_right ?_
              have hfeq : ∀ (p q : List (Fin M₁) → Bool), (∀ l, p l = q l) → lines₁.filter p = lines₁.filter q :=
                fun p q h => by congr 1; funext l; exact h l
              rw [hfeq _ (fun l => decide (x ∈ l) && decide (y ∈ l)) (fun l => by rw [Bool.eq_iff_iff])]
              dsimp only [lineOf1]
              cases lines₁.filter (fun l => decide (x ∈ l) && decide (y ∈ l)) with
              | nil => rfl
              | cons a t => cases t with
                | nil => simp only [List.all_eq_true, decide_eq_true_eq]
                | cons _ _ => rfl
            exact h2'.trans (hclosed_eq.trans h1'.symm)

end ChebIso

end GaloisGroups.E2E.Primitive

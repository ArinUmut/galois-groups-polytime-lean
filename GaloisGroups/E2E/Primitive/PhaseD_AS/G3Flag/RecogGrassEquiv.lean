import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs

/-!
# Family `G3` Recognition Soundness (`GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSound`)

Proves:
1. `graphIso_components`, `strictGrassStep_equivariant`, `strictGrassDescent_equivariant`,
   `flagKExtractPure_equivariant`, and `flagKExtractPure_invariant`: graph-isomorphism equivariance
   of `FlagK_Reduce`, yielding `IsSubsetFamily (GalLab f ℓ) D.B_all` (and later residue transport).
2. `liftPGTo2M?_spec`, `dualSwap2M_spec`, `liftPermViaInc?_sound_B`: exact lifting of `PG`
   generators (`transvList`, `diagList`, `frobList`) and `dualSwap2M` to `Fin n`.
3. `tryG3GraphP_sound` and `g3RecogP_sound`: unconditional QRH-free soundness of `g3RecogP`,
   discharging `PreservesC3FieldExt` via `not_isPreprimitive_of_preservesC3FieldExt` and
   `H ≤ PGammaSp` via `not_trans_dotInc_of_le_PGammaSp` (ZERO `SymplecticTransvectionsGenerate`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso FrameC gFrame baseList addP mulP
  zeroP oneP cvec projEqV sv PData permV opDiag opPow charT i0 transvList diagList frobList gensA
  labelOf permOfFun permOfFun_apply)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section RecogSound

/-! ## 1. Graph-Isomorphism Equivariance of `FlagK_Reduce` -/

/-- `l ≠ [] ↔ ∃ x, x ∈ l` helper. -/
theorem g3_ne_nil_iff_exists_mem {α : Type*} {l : List α} : l ≠ [] ↔ ∃ x, x ∈ l :=
  ⟨fun h => List.exists_mem_of_ne_nil l h, fun ⟨_, hx⟩ h => by rw [h] at hx; cases hx⟩

/-- `List.eraseDups` produces a `Nodup` list. -/
theorem g3_nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => by simp
  | _ + 1, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, g3_nodup_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter] at ha
    simp at ha

/-- Any graph isomorphism preserves connected components as `Finset`s. -/
theorem graphIso_components {N : ℕ} {G₁ G₂ : GraphData} (h1 : G₁.N = N) (h2 : G₂.N = N)
    (φ : Perm (Fin N))
    (hiso : ∀ u v : Fin N, G₂.adj (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) =
      G₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v)) :
    ∀ C₁ ∈ graphComponents G₁, ∃ C₂ ∈ graphComponents G₂,
      (C₁.map fun x => φ (Fin.cast h1 x)).toFinset = (C₂.map fun y => Fin.cast h2 y).toFinset := by
  classical
  have hreach : ∀ u v : Fin N,
      G₁.toGraph.Reachable (Fin.cast h1.symm u) (Fin.cast h1.symm v) ↔
        G₂.toGraph.Reachable (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) := by
    let eG : G₁.toGraph ≃g G₂.toGraph :=
      { toEquiv := (finCongr h1).trans (φ.trans (finCongr h2).symm)
        map_rel_iff' := by
          intro a b
          simp only [GraphData.toGraph, Equiv.trans_apply,
            finCongr_apply, finCongr_symm, ne_eq]
          have h1a := hiso (Fin.cast h1 a) (Fin.cast h1 b)
          have h1b := hiso (Fin.cast h1 b) (Fin.cast h1 a)
          simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at h1a h1b
          rw [h1a, h1b]
          simp [Fin.cast_inj] }
    intro u v
    exact ⟨fun hr => by simpa [eG] using hr.map eG.toHom,
      fun hr => by simpa [eG] using hr.map eG.symm.toHom⟩
  have hcomp_uniq : ∀ (G : GraphData) (u : Fin G.N) {C₁ C₂ : List (Fin G.N)},
      C₁ ∈ graphComponents G → C₂ ∈ graphComponents G → u ∈ C₁ → u ∈ C₂ → C₁ = C₂ :=
    fun G u C₁ C₂ hC₁ hC₂ hu1 hu2 => graphComponents_disjoint G C₁ hC₁ C₂ hC₂ u hu1 hu2
  intro C₁ hC₁
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil C₁ (graphComponents_nonempty G₁ C₁ hC₁)
  obtain ⟨C₂, hC₂, hv₀⟩ := graphComponents_cover G₂ (Fin.cast h2.symm (φ (Fin.cast h1 u₀)))
  refine ⟨C₂, hC₂, ?_⟩
  ext w; simp only [List.mem_toFinset, List.mem_map]; constructor
  · rintro ⟨x, hx, rfl⟩
    have hr1 : G₁.toGraph.Reachable u₀ x := (graphComponents_same_iff G₁ u₀ x).1 ⟨C₁, hC₁, hu₀, hx⟩
    have hr2 : G₂.toGraph.Reachable (Fin.cast h2.symm (φ (Fin.cast h1 u₀)))
        (Fin.cast h2.symm (φ (Fin.cast h1 x))) := by
      simpa using (hreach (Fin.cast h1 u₀) (Fin.cast h1 x)).1 (by simpa using hr1)
    obtain ⟨C', hC', hm1, hm2⟩ := (graphComponents_same_iff G₂ _ _).2 hr2
    exact ⟨Fin.cast h2.symm (φ (Fin.cast h1 x)), (hcomp_uniq G₂ _ hC' hC₂ hm1 hv₀) ▸ hm2, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    have hr2 : G₂.toGraph.Reachable (Fin.cast h2.symm (φ (Fin.cast h1 u₀))) y :=
      (graphComponents_same_iff G₂ _ _).1 ⟨C₂, hC₂, hv₀, hy⟩
    have hr1 : G₁.toGraph.Reachable u₀ (Fin.cast h1.symm (φ.symm (Fin.cast h2 y))) := by
      simpa using (hreach (Fin.cast h1 u₀) (φ.symm (Fin.cast h2 y))).2 (by simpa using hr2)
    obtain ⟨C', hC', hm1, hm2⟩ := (graphComponents_same_iff G₁ _ _).2 hr1
    exact ⟨Fin.cast h1.symm (φ.symm (Fin.cast h2 y)), (hcomp_uniq G₁ _ hC' hC₁ hm1 hu₀) ▸ hm2, by simp⟩

set_option maxHeartbeats 800000 in
/-- Intrinsic characterization of the `calC` cliques produced by a strict `grassStep` on a symmetric graph. -/
private theorem strictGrassStep_intrinsic {m : ℕ} {G : CompGraph m}
    (hsym : ∀ u v : Fin m, G.adj u v = G.adj v u)
    (hstr : isStrictGrassStepB G = true) {q' m' : ℕ} {S : Fin m' → List (Fin m)} {G' : CompGraph m'}
    (hst : grassStep G = some (q', ⟨m', S, G'⟩)) :
    0 < m' ∧ ∃ (s₁ s₂ : ℕ), s₁ ≠ s₂ ∧
      let big := max s₁ s₂
      (∀ T : Finset (Fin m),
        (∃ u w : Fin m, u ≠ w ∧ G.adj u w = true ∧
          ∃ (L' K₁ K₂ : Finset (Fin m)),
            (∀ x, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧
              ∀ y, y ≠ u → y ≠ w → G.adj u y = true → G.adj w y = true → x = y ∨ G.adj x y = true) ∧
            K₁.Nonempty ∧ K₂.Nonempty ∧ Disjoint K₁ K₂ ∧
            (∀ x, x ∈ K₁ ∪ K₂ ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧ x ∉ L') ∧
            (∀ x ∈ K₁, ∀ y ∈ K₁, x = y ∨ G.adj x y = true) ∧
            (∀ x ∈ K₂, ∀ y ∈ K₂, x = y ∨ G.adj x y = true) ∧
            (∀ x ∈ K₁, ∀ y ∈ K₂, G.adj x y = false) ∧
            (T = {u, w} ∪ L' ∪ K₁ ∨ T = {u, w} ∪ L' ∪ K₂)) →
        T.card = s₁ ∨ T.card = s₂) ∧
      (∀ i : Fin m', (S i).toFinset.card = big) ∧
      (Function.Injective fun i : Fin m' => (S i).toFinset) ∧
      (∀ T : Finset (Fin m), (∃ i : Fin m', (S i).toFinset = T) ↔
        T.card = big ∧ ∃ u w : Fin m, u ≠ w ∧ G.adj u w = true ∧
          ∃ (L' K₁ K₂ : Finset (Fin m)),
            (∀ x, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧
              ∀ y, y ≠ u → y ≠ w → G.adj u y = true → G.adj w y = true → x = y ∨ G.adj x y = true) ∧
            K₁.Nonempty ∧ K₂.Nonempty ∧ Disjoint K₁ K₂ ∧
            (∀ x, x ∈ K₁ ∪ K₂ ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧ x ∉ L') ∧
            (∀ x ∈ K₁, ∀ y ∈ K₁, x = y ∨ G.adj x y = true) ∧
            (∀ x ∈ K₂, ∀ y ∈ K₂, x = y ∨ G.adj x y = true) ∧
            (∀ x ∈ K₁, ∀ y ∈ K₂, G.adj x y = false) ∧
            (T = {u, w} ∪ L' ∪ K₁ ∨ T = {u, w} ∪ L' ∪ K₂)) ∧
      (∀ i j : Fin m', G'.adj i j = decide (i ≠ j ∧ ((S i).toFinset ∩ (S j).toFinset).Nonempty)) := by
  classical
  unfold grassStep at hst; unfold isStrictGrassStepB at hstr; dsimp only at hst hstr
  cases hedges : ((List.finRange m).flatMap fun u => (List.finRange m).filterMap fun w =>
      if u.1 < w.1 && G.adj u w then some (u, w) else none) with
  | nil => rw [hedges] at hstr; simp at hstr
  | cons e₀ es =>
    rw [hedges] at hst hstr; dsimp only at hst hstr
    set edgeResults : List (Option (ℕ × List (Fin m) × List (Fin m))) :=
      (e₀ :: es).map fun p =>
        let C := (List.finRange m).filter fun x => x != p.1 && x != p.2 && G.adj p.1 x && G.adj p.2 x
        let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
        let R := C.filter fun x => !(x ∈ L')
        match splitTwoCliquesB G R with
        | none => none
        | some (K₁, K₂) =>
          some (L'.length + 1, canonFinList ([p.1, p.2] ++ L' ++ K₁), canonFinList ([p.1, p.2] ++ L' ++ K₂))
    change (if edgeResults.any Option.isNone then false else
      (((edgeResults.filterMap id).flatMap fun p => [p.2.1, p.2.2]).eraseDups.map List.length).eraseDups.length == 2) = true at hstr
    split_ifs at hstr with hany
    split_ifs at hst with hany'
    rcases hqs : ((edgeResults.filterMap id).map (·.1)).eraseDups with _ | ⟨q₀, qs'⟩
    · change (match ((edgeResults.filterMap id).map (·.1)).eraseDups with | [q] => _ | _ => none) = _ at hst
      rw [hqs] at hst; cases hst
    · cases qs' with
      | cons _ _ =>
        change (match ((edgeResults.filterMap id).map (·.1)).eraseDups with | [q] => _ | _ => none) = _ at hst
        rw [hqs] at hst; cases hst
      | nil =>
        change (match ((edgeResults.filterMap id).map (·.1)).eraseDups with
          | [q] => if !isPrimePowerB q then none else _
          | _ => none) = _ at hst
        rw [hqs] at hst; dsimp only at hst
        split_ifs at hst with hpp
        set calC := ((edgeResults.filterMap id).flatMap fun p => [p.2.1, p.2.2]).eraseDups
        have hlen2 : (calC.map List.length).eraseDups.length = 2 := by simpa [calC] using hstr
        rcases hsz : (calC.map List.length).eraseDups with _ | ⟨s₁, rest⟩
        · rw [hsz] at hlen2; simp at hlen2
        · rcases rest with _ | ⟨s₂, rest'⟩
          · rw [hsz] at hlen2; simp at hlen2
          · cases rest' with
            | cons _ _ => rw [hsz] at hlen2; simp at hlen2
            | nil =>
              have hs12_ne : s₁ ≠ s₂ := by
                have hnd := g3_nodup_eraseDups _ (calC.map List.length) le_rfl
                rw [hsz, List.nodup_cons] at hnd
                exact fun h => hnd.1 (h ▸ List.mem_singleton_self _)
              change (match match (calC.map List.length).eraseDups with
                | [s₁, s₂] => some (calC.filter fun (s : List (Fin m)) => s.length == max s₁ s₂)
                | [_] => _
                | _ => none with
                | none => none
                | some S => _) = _ at hst
              rw [hsz] at hst; dsimp only at hst
              set big := max s₁ s₂
              set Slist := calC.filter fun s => s.length == big
              split_ifs at hst with hlt hok
              obtain ⟨rfl, hsig⟩ := Prod.mk.inj (Option.some.inj hst); cases hsig
              -- Every `T` satisfying the intrinsic clique condition has `canonFinList T ∈ calC`!
              have hT_mem_calC : ∀ T : Finset (Fin m),
                  (∃ u w : Fin m, u ≠ w ∧ G.adj u w = true ∧
                    ∃ (L' K₁ K₂ : Finset (Fin m)),
                      (∀ x, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧
                        ∀ y, y ≠ u → y ≠ w → G.adj u y = true → G.adj w y = true → x = y ∨ G.adj x y = true) ∧
                      K₁.Nonempty ∧ K₂.Nonempty ∧ Disjoint K₁ K₂ ∧
                      (∀ x, x ∈ K₁ ∪ K₂ ↔ x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true ∧ x ∉ L') ∧
                      (∀ x ∈ K₁, ∀ y ∈ K₁, x = y ∨ G.adj x y = true) ∧
                      (∀ x ∈ K₂, ∀ y ∈ K₂, x = y ∨ G.adj x y = true) ∧
                      (∀ x ∈ K₁, ∀ y ∈ K₂, G.adj x y = false) ∧
                      (T = {u, w} ∪ L' ∪ K₁ ∨ T = {u, w} ∪ L' ∪ K₂)) →
                  ∃ s ∈ calC, s.Nodup ∧ s.toFinset = T := by
                rintro T ⟨u, w, huw_ne, huw_adj, L', K₁, K₂, hL', hK1ne, hK2ne, hdisj, hK12, hcl1, hcl2, hno, hT⟩
                -- Normalize `(u, w)` so `u.1 < w.1` using `hsym`
                have hnorm : ∃ u₀ w₀ : Fin m, u₀.1 < w₀.1 ∧ G.adj u₀ w₀ = true ∧
                    ({u₀, w₀} : Finset (Fin m)) = {u, w} ∧
                    (∀ x, (x ≠ u₀ ∧ x ≠ w₀ ∧ G.adj u₀ x = true ∧ G.adj w₀ x = true) ↔
                      (x ≠ u ∧ x ≠ w ∧ G.adj u x = true ∧ G.adj w x = true)) := by
                  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huw_ne) with hlt' | hgt'
                  · exact ⟨u, w, hlt', huw_adj, rfl, fun _ => Iff.rfl⟩
                  · exact ⟨w, u, hgt', by rwa [hsym], Finset.pair_comm _ _, fun _ => by tauto⟩
                obtain ⟨u₀, w₀, hlt0, hadj0, hpair0, hC0⟩ := hnorm
                have hedge_mem : (u₀, w₀) ∈ e₀ :: es := by
                  rw [← hedges, List.mem_flatMap]
                  refine ⟨u₀, List.mem_finRange u₀, List.mem_filterMap.2 ⟨w₀, List.mem_finRange w₀, ?_⟩⟩
                  simp [hlt0, hadj0]
                -- Since `hany = false`, `splitTwoCliquesB` returned `some (K1L, K2L)` on `(u₀, w₀)`
                set Clist := (List.finRange m).filter fun x => x != u₀ && x != w₀ && G.adj u₀ x && G.adj w₀ x
                set Llist := Clist.filter fun x => Clist.all fun y => x == y || G.adj x y
                set Rlist := Clist.filter fun x => !(x ∈ Llist)
                have hL_eq : ∀ x, x ∈ Llist ↔ x ∈ L' := fun x => by
                  simp only [Llist, Clist, List.mem_filter, List.mem_finRange, true_and,
                    Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
                  rw [hL' x]; constructor
                  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
                    obtain ⟨hu, hw, hux, hwx⟩ := (hC0 x).1 ⟨h1, h2, h3, h4⟩
                    refine ⟨hu, hw, hux, hwx, fun y hy1 hy2 hy3 hy4 => ?_⟩
                    obtain ⟨hy1', hy2', hy3', hy4'⟩ := (hC0 y).2 ⟨hy1, hy2, hy3, hy4⟩
                    exact hall y ⟨⟨⟨hy1', hy2'⟩, hy3'⟩, hy4'⟩
                  · rintro ⟨hu, hw, hux, hwx, hall⟩
                    obtain ⟨h1, h2, h3, h4⟩ := (hC0 x).2 ⟨hu, hw, hux, hwx⟩
                    refine ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ => ?_⟩
                    obtain ⟨hy1', hy2', hy3', hy4'⟩ := (hC0 y).1 ⟨hy1, hy2, hy3, hy4⟩
                    exact hall y hy1' hy2' hy3' hy4'
                have hR_eq : ∀ x, x ∈ Rlist ↔ x ∈ K₁ ∪ K₂ := fun x => by
                  simp only [Rlist, Clist, List.mem_filter, List.mem_finRange, true_and,
                    Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not]
                  rw [hK12 x, hL_eq x]
                  constructor
                  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hnl⟩
                    obtain ⟨hu, hw, hux, hwx⟩ := (hC0 x).1 ⟨h1, h2, h3, h4⟩
                    exact ⟨hu, hw, hux, hwx, hnl⟩
                  · rintro ⟨hu, hw, hux, hwx, hnl⟩
                    obtain ⟨h1, h2, h3, h4⟩ := (hC0 x).2 ⟨hu, hw, hux, hwx⟩
                    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hnl⟩
                cases hsp : splitTwoCliquesB G Rlist with
                | none =>
                  exfalso; apply hany; rw [List.any_eq_true]
                  refine ⟨none, List.mem_map.2 ⟨(u₀, w₀), hedge_mem, ?_⟩, rfl⟩
                  dsimp only
                  exact Eq.trans (congrArg (fun o => match o with
                    | none => none
                    | some (K₁, K₂) => some (Llist.length + 1, canonFinList ([u₀, w₀] ++ Llist ++ K₁),
                        canonFinList ([u₀, w₀] ++ Llist ++ K₂))) hsp) rfl
                | some K12 =>
                  rcases K12 with ⟨K1L, K2L⟩
                  have hsp_mem : (Llist.length + 1, canonFinList ([u₀, w₀] ++ Llist ++ K1L),
                      canonFinList ([u₀, w₀] ++ Llist ++ K2L)) ∈ List.filterMap id edgeResults := by
                    rw [List.mem_filterMap]
                    refine ⟨some _, List.mem_map.2 ⟨(u₀, w₀), hedge_mem, ?_⟩, rfl⟩
                    dsimp only
                    exact Eq.trans (congrArg (fun o => match o with
                      | none => none
                      | some (K₁, K₂) => some (Llist.length + 1, canonFinList ([u₀, w₀] ++ Llist ++ K₁),
                          canonFinList ([u₀, w₀] ++ Llist ++ K₂))) hsp) rfl
                  -- Show `{K1L.toFinset, K2L.toFinset} = {K₁, K₂}`!
                  unfold splitTwoCliquesB at hsp
                  cases hRc : Rlist with
                  | nil => rw [hRc] at hsp; cases hsp
                  | cons a₀ rs =>
                    rw [hRc] at hsp; dsimp only at hsp
                    split_ifs at hsp with hoksp
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
                    have ha0_mem : a₀ ∈ K₁ ∪ K₂ := (hR_eq a₀).1 (hRc ▸ List.mem_cons_self)
                    have hsplit_eq : ((((a₀ :: rs).filter fun x => x == a₀ || G.adj a₀ x).toFinset = K₁ ∧
                        ((a₀ :: rs).filter fun x => !(x == a₀ || G.adj a₀ x)).toFinset = K₂) ∨
                        (((a₀ :: rs).filter fun x => x == a₀ || G.adj a₀ x).toFinset = K₂ ∧
                        ((a₀ :: rs).filter fun x => !(x == a₀ || G.adj a₀ x)).toFinset = K₁)) := by
                      rcases Finset.mem_union.1 ha0_mem with ha1 | ha2
                      · left; constructor <;> ext x <;>
                          simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
                            beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                        · rw [← hRc, hR_eq]; constructor
                          · rintro ⟨hx12, hxa⟩
                            rcases Finset.mem_union.1 hx12 with h1 | h2
                            · exact h1
                            · exfalso; rcases hxa with rfl | hadj
                              · exact Finset.disjoint_left.1 hdisj ha1 h2
                              · have := hno a₀ ha1 x h2; rw [hadj] at this; cases this
                          · intro hx1; exact ⟨Finset.mem_union_left _ hx1, by
                              rcases hcl1 a₀ ha1 x hx1 with rfl | h
                              · exact Or.inl rfl
                              · exact Or.inr h⟩
                        · rw [← hRc, hR_eq]; constructor
                          · rintro ⟨hx12, hne, hna⟩
                            rcases Finset.mem_union.1 hx12 with h1 | h2
                            · exfalso; rcases hcl1 a₀ ha1 x h1 with rfl | h
                              · exact hne rfl
                              · rw [h] at hna; cases hna
                            · exact h2
                          · intro hx2
                            refine ⟨Finset.mem_union_right _ hx2,
                              fun h => Finset.disjoint_left.1 hdisj ha1 (h ▸ hx2), hno a₀ ha1 x hx2⟩
                      · right; constructor <;> ext x <;>
                          simp only [List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
                            beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                        · rw [← hRc, hR_eq]; constructor
                          · rintro ⟨hx12, hxa⟩
                            rcases Finset.mem_union.1 hx12 with h1 | h2
                            · exfalso; rcases hxa with rfl | hadj
                              · exact Finset.disjoint_left.1 hdisj h1 ha2
                              · have := hno x h1 a₀ ha2; rw [hsym, hadj] at this; cases this
                            · exact h2
                          · intro hx2; exact ⟨Finset.mem_union_right _ hx2, by
                              rcases hcl2 a₀ ha2 x hx2 with rfl | h
                              · exact Or.inl rfl
                              · exact Or.inr h⟩
                        · rw [← hRc, hR_eq]; constructor
                          · rintro ⟨hx12, hne, hna⟩
                            rcases Finset.mem_union.1 hx12 with h1 | h2
                            · exact h1
                            · exfalso; rcases hcl2 a₀ ha2 x h2 with rfl | h
                              · exact hne rfl
                              · rw [h] at hna; cases hna
                          · intro hx1
                            refine ⟨Finset.mem_union_left _ hx1,
                              fun h => Finset.disjoint_left.1 hdisj (h ▸ hx1) ha2, by rw [hsym]; exact hno x hx1 a₀ ha2⟩
                    have hmk_set : ∀ (KL : List (Fin m)),
                        (canonFinList ([u₀, w₀] ++ Llist ++ KL)).toFinset = {u, w} ∪ L' ∪ KL.toFinset := fun KL => by
                      rw [← hpair0]; ext x
                      simp only [canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                        true_and, decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
                        or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hL_eq]
                    have hmem1 : canonFinList ([u₀, w₀] ++ Llist ++ ((a₀ :: rs).filter fun x => x == a₀ || G.adj a₀ x)) ∈ calC := by
                      rw [List.mem_eraseDups, List.mem_flatMap]; exact ⟨_, hsp_mem, List.mem_cons_self⟩
                    have hmem2 : canonFinList ([u₀, w₀] ++ Llist ++ ((a₀ :: rs).filter fun x => !(x == a₀ || G.adj a₀ x))) ∈ calC := by
                      rw [List.mem_eraseDups, List.mem_flatMap]; exact ⟨_, hsp_mem, List.mem_cons_of_mem _ List.mem_cons_self⟩
                    rcases hsplit_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                    · rcases hT with rfl | rfl
                      · exact ⟨_, hmem1, (List.nodup_finRange m).filter _, by rw [hmk_set, h1]⟩
                      · exact ⟨_, hmem2, (List.nodup_finRange m).filter _, by rw [hmk_set, h2]⟩
                    · rcases hT with rfl | rfl
                      · exact ⟨_, hmem2, (List.nodup_finRange m).filter _, by rw [hmk_set, h2]⟩
                      · exact ⟨_, hmem1, (List.nodup_finRange m).filter _, by rw [hmk_set, h1]⟩
              have hcal_nd : ∀ s ∈ calC, s.Nodup ∧ canonFinList s = s := fun s hs => by
                rw [List.mem_eraseDups] at hs
                obtain ⟨p, hp, hpm⟩ := List.mem_flatMap.1 hs
                obtain ⟨x, hx, rfl⟩ := List.mem_filterMap.1 hp
                obtain ⟨⟨u, w⟩, -, hxw⟩ := List.mem_map.1 hx
                dsimp only at hxw
                split at hxw
                · cases hxw
                · obtain ⟨rfl⟩ := Option.some.inj hxw
                  rcases List.mem_cons.1 hpm with rfl | hpm'
                  · exact ⟨(List.nodup_finRange m).filter _, by simp [canonFinList]⟩
                  · rw [List.mem_singleton.1 hpm']; exact ⟨(List.nodup_finRange m).filter _, by simp [canonFinList]⟩
              have hm'_pos : 0 < Slist.length := by
                have hbig_mem : big ∈ [s₁, s₂] := by
                  rcases le_total s₁ s₂ with h | h
                  · simp [big, max_eq_right h]
                  · simp [big, max_eq_left h]
                rw [← hsz, List.mem_eraseDups, List.mem_map] at hbig_mem
                obtain ⟨s, hs, hsl⟩ := hbig_mem
                exact List.length_pos_of_mem (List.mem_filter.2 ⟨hs, beq_iff_eq.2 hsl⟩)
              refine ⟨hm'_pos, s₁, s₂, hs12_ne, ?_, ?_, ?_, ?_, ?_⟩
              · intro T hT
                obtain ⟨s, hs, hnd, hset⟩ := hT_mem_calC T hT
                have hml : s.length ∈ [s₁, s₂] := by
                  rw [← hsz, List.mem_eraseDups]; exact List.mem_map_of_mem hs
                rw [← hset, List.toFinset_card_of_nodup hnd]
                simpa using hml
              · intro i
                have hf := List.mem_filter.1 (List.getElem_mem i.2)
                rw [List.toFinset_card_of_nodup (hcal_nd _ hf.1).1, beq_iff_eq.1 hf.2]
              · intro i j hij
                have hndS : Slist.Nodup := (g3_nodup_eraseDups _ _ le_rfl).filter _
                have heqL : Slist[i.1]'i.2 = Slist[j.1]'j.2 := by
                  rw [← (hcal_nd _ (List.mem_filter.1 (List.getElem_mem i.2)).1).2,
                    ← (hcal_nd _ (List.mem_filter.1 (List.getElem_mem j.2)).1).2]
                  simp only [canonFinList]; congr 1; funext x
                  have := congrArg (x ∈ ·) hij; simpa [List.mem_toFinset] using this
                exact Fin.ext ((List.Nodup.getElem_inj_iff hndS).1 heqL)
              · intro T; constructor
                · rintro ⟨i, rfl⟩
                  have hf := List.mem_filter.1 (List.getElem_mem i.2)
                  have hcal : Slist[i.1]'i.2 ∈ calC := hf.1
                  rw [List.mem_eraseDups] at hcal
                  obtain ⟨p, hp, hpm⟩ := List.mem_flatMap.1 hcal
                  obtain ⟨x, hx, rfl⟩ := List.mem_filterMap.1 hp
                  obtain ⟨⟨u, w⟩, huw, hxw⟩ := List.mem_map.1 hx
                  have huw_adj : u ≠ w ∧ G.adj u w = true := by
                    rw [← hedges, List.mem_flatMap] at huw
                    obtain ⟨u', -, hw'⟩ := huw
                    obtain ⟨w', -, hif⟩ := List.mem_filterMap.1 hw'
                    split_ifs at hif with hcond
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                    exact ⟨Fin.ne_of_lt hcond.1, hcond.2⟩
                  set C' := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
                  set L'' := C'.filter fun x => C'.all fun y => x == y || G.adj x y
                  set R' := C'.filter fun x => !(x ∈ L'')
                  dsimp only at hxw
                  change (match splitTwoCliquesB G R' with
                    | none => none
                    | some (K₁, K₂) => some (L''.length + 1, canonFinList ([u, w] ++ L'' ++ K₁),
                        canonFinList ([u, w] ++ L'' ++ K₂))) = some p at hxw
                  cases hsp : splitTwoCliquesB G R' with
                  | none => rw [hsp] at hxw; cases hxw
                  | some K12 =>
                    rw [hsp] at hxw; obtain ⟨rfl⟩ := Option.some.inj hxw
                    unfold splitTwoCliquesB at hsp
                    cases hR : R' with
                    | nil => rw [hR] at hsp; cases hsp
                    | cons a₀ rs =>
                      rw [hR] at hsp; dsimp only at hsp
                      split_ifs at hsp with hcond
                      obtain ⟨rfl⟩ := Option.some.inj hsp
                      simp only [Bool.and_eq_true, Bool.not_eq_true',
                        isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
                        Bool.eq_false_iff] at hcond
                      refine ⟨by rw [List.toFinset_card_of_nodup (hcal_nd _ hf.1).1, beq_iff_eq.1 hf.2],
                        u, w, huw_adj.1, huw_adj.2, L''.toFinset,
                        ((a₀ :: rs).filter fun x => x == a₀ || G.adj a₀ x).toFinset,
                        ((a₀ :: rs).filter fun x => !(x == a₀ || G.adj a₀ x)).toFinset,
                        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro z
                        simp only [L'', C', List.mem_toFinset, List.mem_filter, List.mem_finRange,
                          true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true,
                          Bool.or_eq_true, beq_iff_eq]
                        constructor
                        · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hall⟩
                          exact ⟨h1, h2, h3, h4, fun y hy1 hy2 hy3 hy4 => hall y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩⟩
                        · rintro ⟨h1, h2, h3, h4, hall⟩
                          exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, fun y ⟨⟨⟨hy1, hy2⟩, hy3⟩, hy4⟩ => hall y hy1 hy2 hy3 hy4⟩
                      · exact (List.toFinset_nonempty_iff _).2 (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hcond.1.1.1.1))
                      · exact (List.toFinset_nonempty_iff _).2 (List.isEmpty_eq_false_iff.1 (Bool.eq_false_iff.2 hcond.1.1.1.2))
                      · rw [Finset.disjoint_left]; intro z hz1 hz2
                        simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at hz1 hz2
                        exact absurd hz1.2 (Bool.eq_false_iff.1 hz2.2)
                      · intro z; simp only [Finset.mem_union, List.mem_toFinset, List.mem_filter]
                        have hRz : z ∈ a₀ :: rs ↔ z ≠ u ∧ z ≠ w ∧ G.adj u z = true ∧ G.adj w z = true ∧ z ∉ L'' := by
                          rw [← hR]
                          simp only [R', C', List.mem_filter, List.mem_finRange, true_and,
                            Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
                            decide_eq_false_iff_not]
                          tauto
                        constructor
                        · rintro (h | h) <;> exact hRz.1 h.1
                        · intro h; have hzR : z ∈ a₀ :: rs := hRz.2 h
                          by_cases hc : (z == a₀ || G.adj a₀ z) = true
                          · exact Or.inl ⟨hzR, hc⟩
                          · exact Or.inr ⟨hzR, by simp [hc]⟩
                      · intro x hx y hy; exact hcond.1.1.2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)
                      · intro x hx y hy; exact hcond.1.2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy)
                      · intro x hx y hy
                        exact Bool.eq_false_iff.2 (hcond.2 x (List.mem_toFinset.1 hx) y (List.mem_toFinset.1 hy))
                      · rcases List.mem_cons.1 hpm with h1 | hpm'
                        · left; change (Slist[i.1]'i.2).toFinset = _; rw [h1]; ext z
                          simp only [canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                            true_and, decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
                            or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                        · right; change (Slist[i.1]'i.2).toFinset = _; rw [List.mem_singleton.1 hpm']; ext z
                          simp only [canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                            true_and, decide_eq_true_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
                            or_false, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
                · rintro ⟨hTcard, hTint⟩
                  obtain ⟨s, hs, hnd, hset⟩ := hT_mem_calC T hTint
                  have hs_S : s ∈ Slist := List.mem_filter.2 ⟨hs, beq_iff_eq.2 (by
                    rw [← List.toFinset_card_of_nodup hnd, hset, hTcard])⟩
                  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hs_S
                  exact ⟨⟨idx, hidx⟩, hset⟩
              · intro i j
                rw [Bool.eq_iff_iff]
                simp only [interFinList, Bool.and_eq_true, bne_iff_ne, ne_eq,
                  Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem,
                  List.mem_filter, decide_eq_true_eq, Finset.Nonempty, Finset.mem_inter,
                  List.mem_toFinset]

/-- Equivariance of a strict (`sizes.length == 2`) `grassStep` under any graph isomorphism `φ`. -/
theorem strictGrassStep_equivariant {m : ℕ} {G₁ G₂ : CompGraph m} (φ : Perm (Fin m))
    (hsym : ∀ u v : Fin m, G₁.adj u v = G₁.adj v u)
    (hiso : ∀ u v : Fin m, G₂.adj (φ u) (φ v) = G₁.adj u v)
    (hs1 : isStrictGrassStepB G₁ = true) (hs2 : isStrictGrassStepB G₂ = true)
    {q₁ q₂ m₁ m₂ : ℕ} {S₁ : Fin m₁ → List (Fin m)} {S₂ : Fin m₂ → List (Fin m)}
    {G₁' : CompGraph m₁} {G₂' : CompGraph m₂}
    (h1 : grassStep G₁ = some (q₁, ⟨m₁, S₁, G₁'⟩))
    (h2 : grassStep G₂ = some (q₂, ⟨m₂, S₂, G₂'⟩)) :
    ∃ (e : Fin m₁ ≃ Fin m₂),
      (∀ i : Fin m₁, (S₁ i).toFinset.map φ.toEmbedding = (S₂ (e i)).toFinset) ∧
      (∀ i j : Fin m₁, G₂'.adj (e i) (e j) = G₁'.adj i j) := by
  classical
  have hsym2 : ∀ u v : Fin m, G₂.adj u v = G₂.adj v u := fun u v => by
    have h1 := hiso (φ.symm u) (φ.symm v); have h2 := hiso (φ.symm v) (φ.symm u)
    simp only [Equiv.apply_symm_apply] at h1 h2; rw [h1, h2, hsym]
  obtain ⟨hm1, a₁, b₁, hab₁, hsz1, hcard1, hinj1, hiff1, hadj1⟩ := strictGrassStep_intrinsic hsym hs1 h1
  obtain ⟨hm2, a₂, b₂, hab₂, hsz2, hcard2, hinj2, hiff2, hadj2⟩ := strictGrassStep_intrinsic hsym2 hs2 h2
  have hpush : ∀ {G_a G_b : CompGraph m} (ψ : Perm (Fin m)),
      (∀ u v : Fin m, G_b.adj (ψ u) (ψ v) = G_a.adj u v) →
      ∀ T : Finset (Fin m),
      (∃ u w : Fin m, u ≠ w ∧ G_a.adj u w = true ∧
        ∃ L' K₁ K₂ : Finset (Fin m),
          (∀ x, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ G_a.adj u x = true ∧ G_a.adj w x = true ∧
            ∀ y, y ≠ u → y ≠ w → G_a.adj u y = true → G_a.adj w y = true → x = y ∨ G_a.adj x y = true) ∧
          K₁.Nonempty ∧ K₂.Nonempty ∧ Disjoint K₁ K₂ ∧
          (∀ x, x ∈ K₁ ∪ K₂ ↔ x ≠ u ∧ x ≠ w ∧ G_a.adj u x = true ∧ G_a.adj w x = true ∧ x ∉ L') ∧
          (∀ x ∈ K₁, ∀ y ∈ K₁, x = y ∨ G_a.adj x y = true) ∧
          (∀ x ∈ K₂, ∀ y ∈ K₂, x = y ∨ G_a.adj x y = true) ∧
          (∀ x ∈ K₁, ∀ y ∈ K₂, G_a.adj x y = false) ∧
          (T = {u, w} ∪ L' ∪ K₁ ∨ T = {u, w} ∪ L' ∪ K₂)) →
      (∃ u w : Fin m, u ≠ w ∧ G_b.adj u w = true ∧
        ∃ L' K₁ K₂ : Finset (Fin m),
          (∀ x, x ∈ L' ↔ x ≠ u ∧ x ≠ w ∧ G_b.adj u x = true ∧ G_b.adj w x = true ∧
            ∀ y, y ≠ u → y ≠ w → G_b.adj u y = true → G_b.adj w y = true → x = y ∨ G_b.adj x y = true) ∧
          K₁.Nonempty ∧ K₂.Nonempty ∧ Disjoint K₁ K₂ ∧
          (∀ x, x ∈ K₁ ∪ K₂ ↔ x ≠ u ∧ x ≠ w ∧ G_b.adj u x = true ∧ G_b.adj w x = true ∧ x ∉ L') ∧
          (∀ x ∈ K₁, ∀ y ∈ K₁, x = y ∨ G_b.adj x y = true) ∧
          (∀ x ∈ K₂, ∀ y ∈ K₂, x = y ∨ G_b.adj x y = true) ∧
          (∀ x ∈ K₁, ∀ y ∈ K₂, G_b.adj x y = false) ∧
          (T.map ψ.toEmbedding = {u, w} ∪ L' ∪ K₁ ∨ T.map ψ.toEmbedding = {u, w} ∪ L' ∪ K₂)) := by
    intro G_a G_b ψ hψ T ⟨u, w, huw, hadj, L', K₁, K₂, hL', hK1, hK2, hdisj, hK12, hcl1, hcl2, hno, hT⟩
    refine ⟨ψ u, ψ w, ψ.injective.ne huw, by rwa [hψ], L'.map ψ.toEmbedding, K₁.map ψ.toEmbedding,
      K₂.map ψ.toEmbedding, ?_, hK1.map, hK2.map,
      (Finset.disjoint_map ψ.toEmbedding).2 hdisj, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; obtain ⟨x₀, rfl⟩ := ψ.surjective x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right, hψ, hL',
        ψ.injective.ne_iff]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
      exact ⟨fun hall y hy1 hy2 hy3 hy4 => by
          obtain ⟨y₀, rfl⟩ := ψ.surjective y
          rw [hψ] at hy3 hy4; rcases hall y₀ (ψ.injective.ne_iff.1 hy1) (ψ.injective.ne_iff.1 hy2) hy3 hy4 with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (by rwa [hψ]),
        fun hall y₀ hy1 hy2 hy3 hy4 => by
          rcases hall (ψ y₀) (ψ.injective.ne hy1) (ψ.injective.ne hy2) (by rwa [hψ]) (by rwa [hψ]) with h | h
          · exact Or.inl (ψ.injective h)
          · exact Or.inr (by rwa [hψ] at h)⟩
    · intro x; obtain ⟨x₀, rfl⟩ := ψ.surjective x
      simp only [Finset.mem_union, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
        exists_eq_right, hψ]; simpa [Finset.mem_union] using hK12 x₀
    · intro x hx y hy; obtain ⟨x₀, hx0, rfl⟩ := Finset.mem_map.1 hx; obtain ⟨y₀, hy0, rfl⟩ := Finset.mem_map.1 hy
      simp only [Equiv.coe_toEmbedding]; rw [hψ]; exact (hcl1 x₀ hx0 y₀ hy0).imp (congrArg ψ) id
    · intro x hx y hy; obtain ⟨x₀, hx0, rfl⟩ := Finset.mem_map.1 hx; obtain ⟨y₀, hy0, rfl⟩ := Finset.mem_map.1 hy
      simp only [Equiv.coe_toEmbedding]; rw [hψ]; exact (hcl2 x₀ hx0 y₀ hy0).imp (congrArg ψ) id
    · intro x hx y hy; obtain ⟨x₀, hx0, rfl⟩ := Finset.mem_map.1 hx; obtain ⟨y₀, hy0, rfl⟩ := Finset.mem_map.1 hy
      simp only [Equiv.coe_toEmbedding]; rw [hψ]; exact hno x₀ hx0 y₀ hy0
    · rcases hT with rfl | rfl <;> [left; right] <;>
        (ext z; obtain ⟨z₀, rfl⟩ := ψ.surjective z; simp [Finset.mem_union, Finset.mem_insert])
  have hiso_inv : ∀ u v : Fin m, G₁.adj (φ.symm u) (φ.symm v) = G₂.adj u v := fun u v => by
    simpa using (hiso (φ.symm u) (φ.symm v)).symm
  have hbig_eq : max a₁ b₁ = max a₂ b₂ := by
    apply le_antisymm
    · have h0 := (hiff1 (S₁ ⟨0, hm1⟩).toFinset).1 ⟨⟨0, hm1⟩, rfl⟩
      have hsz := hsz2 _ (hpush φ hiso _ h0.2)
      rw [Finset.card_map, h0.1] at hsz
      rcases hsz with h | h <;> [exact h ▸ le_max_left _ _; exact h ▸ le_max_right _ _]
    · have h0 := (hiff2 (S₂ ⟨0, hm2⟩).toFinset).1 ⟨⟨0, hm2⟩, rfl⟩
      have hsz := hsz1 _ (hpush φ.symm hiso_inv _ h0.2)
      rw [Finset.card_map, h0.1] at hsz
      rcases hsz with h | h <;> [exact h ▸ le_max_left _ _; exact h ▸ le_max_right _ _]
  have hf_ex : ∀ i : Fin m₁, ∃ j : Fin m₂, (S₁ i).toFinset.map φ.toEmbedding = (S₂ j).toFinset := fun i => by
    have h0 := (hiff1 (S₁ i).toFinset).1 ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := (hiff2 ((S₁ i).toFinset.map φ.toEmbedding)).2
      ⟨by rw [Finset.card_map, h0.1, hbig_eq], hpush φ hiso _ h0.2⟩
    exact ⟨j, hj.symm⟩
  have hg_ex : ∀ j : Fin m₂, ∃ i : Fin m₁, (S₂ j).toFinset.map φ.symm.toEmbedding = (S₁ i).toFinset := fun j => by
    have h0 := (hiff2 (S₂ j).toFinset).1 ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (hiff1 ((S₂ j).toFinset.map φ.symm.toEmbedding)).2
      ⟨by rw [Finset.card_map, h0.1, hbig_eq], hpush φ.symm hiso_inv _ h0.2⟩
    exact ⟨i, hi.symm⟩
  let toF : Fin m₁ → Fin m₂ := fun i => Classical.choose (hf_ex i)
  let invF : Fin m₂ → Fin m₁ := fun j => Classical.choose (hg_ex j)
  have htoF : ∀ i, (S₁ i).toFinset.map φ.toEmbedding = (S₂ (toF i)).toFinset := fun i => Classical.choose_spec (hf_ex i)
  have hinvF : ∀ j, (S₂ j).toFinset.map φ.symm.toEmbedding = (S₁ (invF j)).toFinset := fun j => Classical.choose_spec (hg_ex j)
  have hmap_cancel : ∀ (T : Finset (Fin m)), (T.map φ.toEmbedding).map φ.symm.toEmbedding = T := fun T => by
    ext x; simp
  have hmap_cancel' : ∀ (T : Finset (Fin m)), (T.map φ.symm.toEmbedding).map φ.toEmbedding = T := fun T => by
    ext x; simp
  let e : Fin m₁ ≃ Fin m₂ :=
    { toFun := toF, invFun := invF
      left_inv := fun i => hinj1 (by dsimp only; rw [← hinvF (toF i), ← htoF i, hmap_cancel])
      right_inv := fun j => hinj2 (by dsimp only; rw [← htoF (invF j), ← hinvF j, hmap_cancel']) }
  refine ⟨e, htoF, fun i j => ?_⟩
  rw [hadj1, hadj2, decide_eq_decide]
  refine and_congr e.injective.ne_iff ?_
  change ((S₂ (toF i)).toFinset ∩ (S₂ (toF j)).toFinset).Nonempty ↔ _
  rw [← htoF i, ← htoF j, ← Finset.map_inter]
  exact ⟨fun ⟨y, hy⟩ => by obtain ⟨x, hx, _⟩ := Finset.mem_map.1 hy; exact ⟨x, hx⟩,
    fun ⟨x, hx⟩ => ⟨φ x, Finset.mem_map.2 ⟨x, hx, rfl⟩⟩⟩

/-- Equivariance of full strict `grassDescent` under any graph isomorphism `φ`. -/
theorem strictGrassDescent_equivariant : ∀ (m : ℕ) (G₁ G₂ : CompGraph m) (φ : Perm (Fin m)),
    (∀ u v : Fin m, G₁.adj u v = G₁.adj v u) →
    (∀ u v : Fin m, G₂.adj (φ u) (φ v) = G₁.adj u v) →
    isStrictGrassB G₁ = true → isStrictGrassB G₂ = true →
    ∀ {q₁ q₂ M₁ M₂ : ℕ} {l₁ : List (List (Fin M₁))} {l₂ : List (List (Fin M₂))}
      {psi₁ : Fin m → List (Fin M₁)} {psi₂ : Fin m → List (Fin M₂)},
      grassDescent G₁ = some ⟨q₁, M₁, l₁, psi₁⟩ →
      grassDescent G₂ = some ⟨q₂, M₂, l₂, psi₂⟩ →
      ∃ e : Fin M₁ ≃ Fin M₂, ∀ u : Fin m, (psi₁ u).toFinset.map e.toEmbedding = (psi₂ (φ u)).toFinset := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G₁ G₂ φ hsym hiso hs1 hs2 q₁ q₂ M₁ M₂ l₁ l₂ psi₁ psi₂ hd1 hd2
    have hcomp_eq : isCompleteGraphB G₁ = isCompleteGraphB G₂ := by
      rw [Bool.eq_iff_iff]
      simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, beq_iff_eq]
      constructor
      · intro h u v; obtain ⟨u₀, rfl⟩ := φ.surjective u; obtain ⟨v₀, rfl⟩ := φ.surjective v
        rw [hiso]; exact (h u₀ v₀).imp (congrArg φ) id
      · intro h u v; rcases h (φ u) (φ v) with he | ha
        · exact Or.inl (φ.injective he)
        · exact Or.inr (by rwa [hiso] at ha)
    rw [isStrictGrassB] at hs1 hs2
    rw [grassDescent] at hd1 hd2
    split_ifs at hs1 with hc1 hst1
    rw [ite_eq_right hc1] at hd1
    have hc2 : isCompleteGraphB G₂ = false := by rw [← hcomp_eq]; exact Bool.eq_false_iff.2 hc1
    rw [ite_eq_right (by simp [hc2])] at hs2 hd2
    split_ifs at hs2 with hst2
    rcases hgs1 : grassStep G₁ with _ | ⟨qa₁, ⟨m₁, S₁, G₁'⟩⟩
    · rw [hgs1] at hd1; cases hd1
    · rcases hgs2 : grassStep G₂ with _ | ⟨qa₂, ⟨m₂, S₂, G₂'⟩⟩
      · rw [hgs2] at hd2; cases hd2
      · rw [hgs1] at hs1 hd1; rw [hgs2] at hs2 hd2; dsimp only at hs1 hs2 hd1 hd2
        split_ifs at hd1 with hm1 hc1'
        · split_ifs at hd2 with hm2 hc2'
          · obtain ⟨rfl⟩ := Option.some.inj hd1; obtain ⟨rfl⟩ := Option.some.inj hd2
            have hst1' : isStrictGrassStepB G₁ = true := by simpa using hst1
            have hst2' : isStrictGrassStepB G₂ = true := by simpa using hst2
            obtain ⟨e, heS, -⟩ := strictGrassStep_equivariant φ hsym hiso hst1' hst2' hgs1 hgs2
            refine ⟨e, fun u => ?_⟩
            ext p2; obtain ⟨p1, rfl⟩ := e.surjective p2
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
              List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
            have hset := heS p1
            have hmem := congrArg (φ u ∈ ·) hset
            simpa [Finset.mem_map, List.mem_toFinset] using hmem
          · exfalso
            have hst1' : isStrictGrassStepB G₁ = true := by simpa using hst1
            have hst2' : isStrictGrassStepB G₂ = true := by simpa using hst2
            obtain ⟨e, -, heG⟩ := strictGrassStep_equivariant φ hsym hiso hst1' hst2' hgs1 hgs2
            apply hc2'; simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange, true_implies,
              Bool.or_eq_true, beq_iff_eq] at hc1' ⊢
            intro u v; obtain ⟨u0, rfl⟩ := e.surjective u; obtain ⟨v0, rfl⟩ := e.surjective v
            rw [heG]; exact (hc1' u0 v0).imp (congrArg e) id
        · split_ifs at hd2 with hm2 hc2'
          · exfalso
            have hst1' : isStrictGrassStepB G₁ = true := by simpa using hst1
            have hst2' : isStrictGrassStepB G₂ = true := by simpa using hst2
            obtain ⟨e, -, heG⟩ := strictGrassStep_equivariant φ hsym hiso hst1' hst2' hgs1 hgs2
            apply hc1'; simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange, true_implies,
              Bool.or_eq_true, beq_iff_eq] at hc2' ⊢
            intro u v; rcases hc2' (e u) (e v) with h | h
            · exact Or.inl (e.injective h)
            · exact Or.inr (by rwa [heG] at h)
          · rw [dite_eq_left hm1, ite_eq_right hc1'] at hs1
            rw [dite_eq_left hm2, ite_eq_right hc2'] at hs2
            rcases hrec1 : grassDescent G₁' with _ | ⟨qb₁, N₁, lb₁, psb₁⟩
            · rw [hrec1] at hd1; cases hd1
            · rcases hrec2 : grassDescent G₂' with _ | ⟨qb₂, N₂, lb₂, psb₂⟩
              · rw [hrec2] at hd2; cases hd2
              · rw [hrec1] at hd1; rw [hrec2] at hd2; dsimp only at hd1 hd2
                split_ifs at hd1 with hq1
                split_ifs at hd2 with hq2
                obtain ⟨rfl⟩ := Option.some.inj hd1; obtain ⟨rfl⟩ := Option.some.inj hd2
                have hst1' : isStrictGrassStepB G₁ = true := by simpa using hst1
                have hst2' : isStrictGrassStepB G₂ = true := by simpa using hst2
                obtain ⟨e, heS, heG⟩ := strictGrassStep_equivariant φ hsym hiso hst1' hst2' hgs1 hgs2
                have hm12 : m₁ = m₂ := by simpa using Fintype.card_congr e
                subst hm12
                have hsym1' : ∀ i j : Fin m₁, G₁'.adj i j = G₁'.adj j i := by
                  obtain ⟨-, -, -, -, -, -, -, -, hadj1⟩ := strictGrassStep_intrinsic hsym hst1' hgs1
                  intro i j; rw [hadj1, hadj1, decide_eq_decide, Finset.inter_comm]; exact and_congr ne_comm Iff.rfl
                obtain ⟨ePt, hePt⟩ := ih m₁ hm1 G₁' G₂' e hsym1' heG hs1 hs2 hrec1 hrec2
                refine ⟨ePt, fun u => ?_⟩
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


end RecogSound

end GaloisGroups.E2E.Primitive

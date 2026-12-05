import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.ChebIso

/-!
# Family `G3` `extractFibersPure` & `flagKExtractPure` Isomorphism Existence (`PhaseD_AS.G3Flag.ChebIsoMain`)

Proves `extractFibersPure_isSome_of_iso` and `flagKExtractPure_isSome_of_iso`, completing the
unconditional graph-isomorphism transfer for `FlagK_Reduce`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E

private def mkFibGraphAux (n : ℕ) (adj : Fin n → Fin n → Bool) : GraphData :=
  ⟨2 * n, fun a b =>
    decide (⟨b.1 / 2, by omega⟩ ∈
      match splitNbrTwoB adj ⟨a.1 / 2, by omega⟩ with
      | some (c0, c1) => if (a.1 % 2 == 1) then c1 else c0
      | none => []) &&
    decide (⟨a.1 / 2, by omega⟩ ∈
      match splitNbrTwoB adj ⟨b.1 / 2, by omega⟩ with
      | some (c0, c1) => if (b.1 % 2 == 1) then c1 else c0
      | none => [])⟩

private def mkFibsAux (n : ℕ) (adj : Fin n → Fin n → Bool) : List (List (Fin n)) :=
  ((graphComponents (mkFibGraphAux n adj)).map fun K =>
    canonFinList (K.map fun idx => ⟨idx.1 / 2, by have hlt : idx.1 < 2 * n := idx.2; omega⟩)).eraseDups

private def mkBAdjAux (n : ℕ) (adj : Fin n → Fin n → Bool) : CompGraph (mkFibsAux n adj).length :=
  ⟨fun i j => i != j && !(interFinList ((mkFibsAux n adj)[i.1]'i.2) ((mkFibsAux n adj)[j.1]'j.2)).isEmpty⟩

private def extractFibersFromBAdjAux {n : ℕ} (adj : Fin n → Fin n → Bool)
    (fibs : List (List (Fin n))) (bAdj : CompGraph fibs.length) :
    Option (Σ NK : ℕ, (Fin NK → List (Fin n)) × (Fin NK → List (Fin n)) ×
      CompGraph NK × CompGraph NK) :=
  match isConnectedBipartiteB bAdj with
  | none => none
  | some (s1, s2) =>
    if hsEq : s1.length = s2.length then
      let NK := s1.length
      if _hNK : 0 < NK then
        let F1 : Fin NK → List (Fin n) := fun i => fibs[(s1[i.1]'i.2).1]'(s1[i.1]'i.2).2
        let F2 : Fin NK → List (Fin n) := fun i => fibs[(s2[i.1]'(hsEq ▸ i.2)).1]'(s2[i.1]'(hsEq ▸ i.2)).2
        some ⟨NK, F1, F2,
          ⟨fun i j => i != j && (F1 i).any fun v => (F1 j).any fun w => adj v w⟩,
          ⟨fun i j => i != j && (F2 i).any fun v => (F2 j).any fun w => adj v w⟩⟩
      else none
    else none

private theorem extractFibersPure_eq_fromBAdjAux {n : ℕ} {Γ : GraphData} (hN : Γ.N = n) (hn : 0 < n)
    (hsp : ((List.finRange n).map (splitNbrTwoB (fun u v => u != v &&
      (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
        Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))))).any Option.isNone = false) :
    let adj : Fin n → Fin n → Bool := fun u v => u != v &&
      (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
        Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))
    extractFibersPure n Γ = extractFibersFromBAdjAux adj (mkFibsAux n adj) (mkBAdjAux n adj) := by
  dsimp only
  unfold extractFibersPure; rw [dite_eq_left hN, dite_eq_left hn]; dsimp only
  rw [ite_eq_right (by intro h; rw [h] at hsp; cases hsp)]
  cases h : isConnectedBipartiteB _ with
  | none =>
    unfold extractFibersFromBAdjAux
    rw [show isConnectedBipartiteB (mkBAdjAux n _) = none from h]
  | some p =>
    rcases p with ⟨s1, s2⟩
    unfold extractFibersFromBAdjAux
    rw [show isConnectedBipartiteB (mkBAdjAux n _) = some (s1, s2) from h]
    rfl

private theorem extractFibersFromBAdjAux_some {n : ℕ} (adj : Fin n → Fin n → Bool)
    (fibs : List (List (Fin n))) (bAdj : CompGraph fibs.length)
    (s1 s2 : List (Fin fibs.length))
    (h : isConnectedBipartiteB bAdj = some (s1, s2)) :
    extractFibersFromBAdjAux adj fibs bAdj =
      (if hsEq : s1.length = s2.length then
        let NK := s1.length
        if hNK : 0 < NK then
          let F1 : Fin NK → List (Fin n) := fun i => fibs[(s1[i.1]'i.2).1]'(s1[i.1]'i.2).2
          let F2 : Fin NK → List (Fin n) := fun i => fibs[(s2[i.1]'(hsEq ▸ i.2)).1]'(s2[i.1]'(hsEq ▸ i.2)).2
          some ⟨NK, F1, F2,
            ⟨fun i j => i != j && (F1 i).any fun v => (F1 j).any fun w => adj v w⟩,
            ⟨fun i j => i != j && (F2 i).any fun v => (F2 j).any fun w => adj v w⟩⟩
        else none
      else none) := by
  unfold extractFibersFromBAdjAux
  rw [h]

noncomputable section ChebIsoMain

private theorem graphComponents_list_nodup (G : GraphData) : (graphComponents G).Nodup := by
  rw [graphComponents_eq]
  refine List.Nodup.map_on ?_ ((List.nodup_finRange G.N).filter _)
  intro r₁ hr1 r₂ hr2 heq
  have h1 : r₁ ∈ compBlock G r₂ := by
    rw [← heq]; exact (mem_compBlock_iff G r₁ r₁).2 (SimpleGraph.Reachable.refl r₁)
  have hreach : G.toGraph.Reachable r₂ r₁ := (mem_compBlock_iff G r₂ r₁).1 h1
  exact Fin.ext (le_antisymm
    ((mem_compReps_iff G r₁).1 hr1 r₂ hreach.symm)
    ((mem_compReps_iff G r₂).1 hr2 r₁ hreach))

private theorem isConnectedBipartiteB_sound {N : ℕ} {G : CompGraph N} {s1 s2 : List (Fin N)}
    (hbp : isConnectedBipartiteB G = some (s1, s2)) :
    s1.Nodup ∧ s2.Nodup ∧ (∀ x : Fin N, x ∈ s1 ↔ x ∉ s2) ∧
    (∀ x y : Fin N, G.adj x y = true → x ≠ y → ((x ∈ s1 ∧ y ∈ s2) ∨ (x ∈ s2 ∧ y ∈ s1))) ∧
    (⟨N, G.adj⟩ : GraphData).toGraph.Connected := by
  unfold isConnectedBipartiteB at hbp
  split_ifs at hbp with hN
  dsimp only at hbp
  let v₀ : Fin N := ⟨0, hN⟩
  have hloop_inv : ∀ (r : ℕ) (c0 c1 : List (Fin N)),
      (∀ x ∈ c0, (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ x) →
      (∀ x ∈ c1, (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ x) →
      c0.Nodup → c1.Nodup →
      let res := isConnectedBipartiteB.loop G r c0 c1
      res.1.Nodup ∧ res.2.Nodup ∧
      (∀ x ∈ res.1, (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ x) ∧
      (∀ x ∈ res.2, (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ x) := by
    intro r; induction r with
    | zero => intro c0 c1 h0 h1 nd0 nd1; exact ⟨nd0, nd1, h0, h1⟩
    | succ r ih =>
      intro c0 c1 h0 h1 _ _
      have hc1' : ∀ y ∈ (List.finRange N).filter (fun y => decide (y ∈ c1) || c0.any fun x => x != y && G.adj x y),
          (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ y := by
        intro y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
          decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
        rcases hy with hy1 | ⟨x, hx0, hxy, hadj⟩
        · exact h1 y hy1
        · exact (h0 x hx0).trans (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hadj⟩)
      have hc0' : ∀ y ∈ (List.finRange N).filter (fun y => decide (y ∈ c0) ||
            ((List.finRange N).filter fun y => decide (y ∈ c1) || c0.any fun x => x != y && G.adj x y).any
              fun x => x != y && G.adj x y),
          (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ y := by
        intro y hy
        simp only [List.mem_filter, List.mem_finRange, true_and, Bool.or_eq_true,
          decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hy
        rcases hy with hy0 | ⟨x, hx1, hxy, hadj⟩
        · exact h0 y hy0
        · rcases hx1 with hx1' | ⟨w, hw0, hwx, hadj'⟩
          · exact (h1 x hx1').trans (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hadj⟩)
          · exact ((h0 w hw0).trans (SimpleGraph.Adj.reachable ⟨hwx, Or.inl hadj'⟩)).trans
              (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hadj⟩)
      exact ih _ _ hc0' hc1' ((List.nodup_finRange N).filter _) ((List.nodup_finRange N).filter _)
  rcases hres : isConnectedBipartiteB.loop G N [v₀] [] with ⟨c0, c1⟩
  rw [hres] at hbp; dsimp only at hbp
  split_ifs at hbp with hok
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbp).symm
  have hinv := hloop_inv N [v₀] [] (fun x hx => by rw [List.mem_singleton.1 hx])
    (fun _ hx => by cases hx) (List.nodup_singleton v₀) List.nodup_nil
  rw [hres] at hinv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.eq_false_iff] at hok
  obtain ⟨⟨⟨⟨hdisj, hcov⟩, _⟩, hind0⟩, hind1⟩ := hok
  have hpart : ∀ x : Fin N, x ∈ s1 ↔ x ∉ s2 := fun x =>
    ⟨fun hx1 hx2 => hdisj x hx1 (decide_eq_true hx2), fun hx2 => (hcov x).resolve_right hx2⟩
  have : Nonempty (Fin N) := ⟨v₀⟩
  refine ⟨hinv.1, hinv.2.1, hpart, fun x y hxy hne => ?_, ⟨fun a b => ?_⟩⟩
  · by_cases hx1 : x ∈ s1
    · by_cases hy1 : y ∈ s1
      · exfalso; rcases hind0 x hx1 y hy1 with rfl | hno
        · exact hne rfl
        · exact hno hxy
      · exact Or.inl ⟨hx1, by by_contra hy2; exact hy1 ((hpart y).2 hy2)⟩
    · have hx2 : x ∈ s2 := by by_contra h; exact hx1 ((hpart x).2 h)
      by_cases hy2 : y ∈ s2
      · exfalso; rcases hind1 x hx2 y hy2 with rfl | hno
        · exact hne rfl
        · exact hno hxy
      · exact Or.inr ⟨hx2, (hpart y).2 hy2⟩
  · have ha : (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ a :=
      (hcov a).elim (hinv.2.2.1 a) (hinv.2.2.2 a)
    have hb : (⟨N, G.adj⟩ : GraphData).toGraph.Reachable v₀ b :=
      (hcov b).elim (hinv.2.2.1 b) (hinv.2.2.2 b)
    exact ha.symm.trans hb

set_option maxHeartbeats 600000 in
/-- Graph-isomorphism existence of `extractFibersPure`: if `Γ₁ ≃g Γ₂` and `extractFibersPure n Γ₁`
returns `some`, then `extractFibersPure n Γ₂` also returns `some`. -/
theorem extractFibersPure_isSome_of_iso {n : ℕ} {Γ₁ Γ₂ : GraphData} (h1 : Γ₁.N = n) (h2 : Γ₂.N = n)
    (φ : Perm (Fin n))
    (hiso : ∀ u v : Fin n, Γ₂.adj (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) =
      Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v))
    {NK₁ : ℕ} {F1₁ F2₁ : Fin NK₁ → List (Fin n)} {G1₁ G2₁ : CompGraph NK₁}
    (he1 : extractFibersPure n Γ₁ = some ⟨NK₁, F1₁, F2₁, G1₁, G2₁⟩) :
    ∃ (NK₂ : ℕ) (F1₂ F2₂ : Fin NK₂ → List (Fin n)) (G1₂ G2₂ : CompGraph NK₂),
      extractFibersPure n Γ₂ = some ⟨NK₂, F1₂, F2₂, G1₂, G2₂⟩ := by
  classical
  unfold extractFibersPure at he1
  rw [dite_eq_left h1] at he1
  have hn1 : 0 < n := by by_contra h; rw [dite_eq_right h] at he1; cases he1
  rw [dite_eq_left hn1] at he1; dsimp only at he1
  split at he1
  · cases he1
  · rename_i hsp1
    set adj1 : Fin n → Fin n → Bool := fun u v =>
      u != v && (Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v) ||
        Γ₁.adj (Fin.cast h1.symm v) (Fin.cast h1.symm u))
    set adj2 : Fin n → Fin n → Bool := fun u v =>
      u != v && (Γ₂.adj (Fin.cast (extractFibersPure._proof_1 n Γ₂ h2) u)
        (Fin.cast (extractFibersPure._proof_1 n Γ₂ h2) v) ||
        Γ₂.adj (Fin.cast (extractFibersPure._proof_1 n Γ₂ h2) v)
          (Fin.cast (extractFibersPure._proof_1 n Γ₂ h2) u))
    have hadj_iso : ∀ u v : Fin n, adj2 (φ u) (φ v) = adj1 u v := fun u v => by
      rw [Bool.eq_iff_iff]
      simp only [adj1, adj2, hiso, bne_iff_ne, ne_eq, Bool.and_eq_true,
        Equiv.apply_eq_iff_eq]
    have hsplit1_some : ∀ v : Fin n, ∃ c0 c1, splitNbrTwoB adj1 v = some (c0, c1) := fun v => by
      cases hs : splitNbrTwoB adj1 v with
      | none =>
        exfalso; apply hsp1
        exact List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨v, List.mem_finRange v, hs⟩, rfl⟩
      | some p => exact ⟨p.1, p.2, rfl⟩
    -- For every `v`, `splitNbrTwoB adj2 (φ v)` succeeds AND matches `splitNbrTwoB adj1 v` up to swap!
    have hside_iso : ∀ v : Fin n, ∃ (d0 d1 : List (Fin n)) (flip : Bool),
        splitNbrTwoB adj2 (φ v) = some (d0, d1) ∧
        ∀ s : Bool,
          ((match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []).toFinset).map φ.toEmbedding =
          (if xor s flip then d1 else d0).toFinset := by
      intro v
      obtain ⟨c0, c1, hc⟩ := hsplit1_some v
      set nbrs1 := (List.finRange n).filter (adj1 v)
      set nbrs2 := (List.finRange n).filter (adj2 (φ v))
      have hlen_eq : nbrs1.length = nbrs2.length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
            ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        have hmap : nbrs1.toFinset.map φ.toEmbedding = nbrs2.toFinset := by
          ext w; obtain ⟨u, rfl⟩ := φ.surjective w; simp [nbrs1, nbrs2, hadj_iso]
        rw [← hmap, Finset.card_map]
      have hmem2 : ∀ i : Fin nbrs1.length, φ (nbrs1[i.1]'i.2) ∈ nbrs2 := fun i =>
        List.mem_filter.2 ⟨List.mem_finRange _, by rw [hadj_iso]; exact (List.mem_filter.1 (List.getElem_mem i.2)).2⟩
      let fIdx : Fin nbrs1.length → Fin nbrs2.length := fun i =>
        let h := List.mem_iff_getElem.1 (hmem2 i)
        ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      have hfIdx_val : ∀ i, nbrs2[(fIdx i).1]'(fIdx i).2 = φ (nbrs1[i.1]'i.2) := fun i =>
        (Classical.choose_spec (List.mem_iff_getElem.1 (hmem2 i))).2
      have hfIdx_inj : Function.Injective fIdx := fun i j hij => by
        have h1 := hfIdx_val i; have h2 := hfIdx_val j; rw [hij] at h1
        exact Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_finRange n).filter _)).1 (φ.injective (h1.symm.trans h2)))
      let eN : Perm (Fin nbrs1.length) :=
        Equiv.ofBijective (fun i => Fin.cast hlen_eq.symm (fIdx i))
          ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => hfIdx_inj (Fin.cast_injective _ h), rfl⟩)
      set Gv1 : GraphData := ⟨nbrs1.length, fun i j => adj1 (nbrs1[i.1]'i.2) (nbrs1[j.1]'j.2)⟩
      set Gv2 : GraphData := ⟨nbrs2.length, fun i j => adj2 (nbrs2[i.1]'i.2) (nbrs2[j.1]'j.2)⟩
      have hGv_iso : ∀ u w : Fin nbrs1.length,
          Gv2.adj (Fin.cast hlen_eq (eN u)) (Fin.cast hlen_eq (eN w)) = Gv1.adj u w := fun u w => by
        change adj2 (nbrs2[(fIdx u).1]'(fIdx u).2) (nbrs2[(fIdx w).1]'(fIdx w).2) = _
        rw [hfIdx_val u, hfIdx_val w, hadj_iso]
      have hGv_inv : ∀ u w : Fin nbrs1.length,
          Gv1.adj (eN.symm u) (eN.symm w) = Gv2.adj (Fin.cast hlen_eq u) (Fin.cast hlen_eq w) := fun u w => by
        simpa using (hGv_iso (eN.symm u) (eN.symm w)).symm
      have hsp1_eq : splitNbrTwoB adj1 v = some (c0, c1) := hc
      unfold splitNbrTwoB at hc; dsimp only at hc
      split at hc
      · rename_i a0 a1 hgc1'
        have hgc1 : graphComponents Gv1 = [a0, a1] := hgc1'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc)
        ·
            -- Bijection between `graphComponents Gv1` and `graphComponents Gv2` → length 2!
            have hcomp_inj : ∀ (G : GraphData) (C C' : List (Fin G.N)),
                C ∈ graphComponents G → C' ∈ graphComponents G → C.toFinset = C'.toFinset → C = C' := fun G C C' hC hC' hset => by
              obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil C (graphComponents_nonempty G C hC)
              have hx' : x ∈ C' := List.mem_toFinset.1 (hset ▸ List.mem_toFinset.2 hx)
              exact graphComponents_disjoint G C hC C' hC' x hx hx'
            have ha01_ne : a0 ≠ a1 := by
              have hnd := graphComponents_list_nodup Gv1; rw [hgc1, List.nodup_cons] at hnd
              exact fun h => hnd.1 (h ▸ List.mem_singleton_self _)
            obtain ⟨b0, hb0, hset0⟩ := graphIso_components (rfl : Gv1.N = nbrs1.length) hlen_eq.symm eN hGv_iso a0 (hgc1 ▸ List.mem_cons_self)
            obtain ⟨b1, hb1, hset1⟩ := graphIso_components (rfl : Gv1.N = nbrs1.length) hlen_eq.symm eN hGv_iso a1 (hgc1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            have hb01_ne : b0 ≠ b1 := fun heq => by
              subst heq
              have hfin : a0.toFinset = a1.toFinset := by
                ext x; have h1 := congrArg (eN x ∈ ·) (hset0.trans hset1.symm)
                simpa [List.mem_toFinset, List.mem_map] using h1
              exact ha01_ne (hcomp_inj Gv1 a0 a1 (hgc1 ▸ List.mem_cons_self) (hgc1 ▸ List.mem_cons_of_mem _ List.mem_cons_self) hfin)
            have hgc2_all : ∀ C ∈ graphComponents Gv2, C = b0 ∨ C = b1 := fun C hC => by
              obtain ⟨A, hA, hsetA⟩ := graphIso_components hlen_eq.symm (rfl : Gv1.N = nbrs1.length) eN.symm hGv_inv C hC
              rw [hgc1] at hA
              rcases List.mem_cons.1 hA with hAa0 | hA'
              · rw [hAa0] at hsetA
                left; refine hcomp_inj Gv2 C b0 hC hb0 ?_
                ext y
                constructor
                · intro hy
                  have ha : eN.symm (Fin.cast hlen_eq.symm y) ∈ a0 := by
                    have : eN.symm (Fin.cast hlen_eq.symm y) ∈ (C.map fun x => eN.symm (Fin.cast hlen_eq.symm x)).toFinset :=
                      List.mem_toFinset.2 (List.mem_map.2 ⟨y, List.mem_toFinset.1 hy, rfl⟩)
                    rw [hsetA] at this; simpa using this
                  have : Fin.cast hlen_eq.symm y ∈ (b0.map fun z => Fin.cast hlen_eq.symm z).toFinset := by
                    rw [← hset0, List.mem_toFinset, List.mem_map]
                    exact ⟨eN.symm (Fin.cast hlen_eq.symm y), ha, by simp⟩
                  simp only [List.mem_toFinset, List.mem_map] at this
                  obtain ⟨z, hz, hzy⟩ := this
                  exact List.mem_toFinset.2 ((Fin.cast_injective _ hzy) ▸ hz)
                · intro hy
                  have ha : eN.symm (Fin.cast hlen_eq.symm y) ∈ a0 := by
                    have : Fin.cast hlen_eq.symm y ∈ (a0.map fun x => eN (Fin.cast rfl x)).toFinset := by
                      rw [hset0, List.mem_toFinset, List.mem_map]; exact ⟨y, List.mem_toFinset.1 hy, rfl⟩
                    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
                    have hx' : eN.symm (eN (Fin.cast rfl x)) ∈ a0 := by simpa using hx
                    rwa [hxy] at hx'
                  have : eN.symm (Fin.cast hlen_eq.symm y) ∈ (C.map fun x => eN.symm (Fin.cast hlen_eq.symm x)).toFinset := by
                    rw [hsetA]; simpa using ha
                  obtain ⟨z, hz, hzy⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
                  exact List.mem_toFinset.2 ((Fin.cast_injective _ (eN.symm.injective hzy)) ▸ hz)
              · rw [List.mem_singleton.1 hA'] at hsetA
                right; refine hcomp_inj Gv2 C b1 hC hb1 ?_
                ext y
                constructor
                · intro hy
                  have ha : eN.symm (Fin.cast hlen_eq.symm y) ∈ a1 := by
                    have : eN.symm (Fin.cast hlen_eq.symm y) ∈ (C.map fun x => eN.symm (Fin.cast hlen_eq.symm x)).toFinset :=
                      List.mem_toFinset.2 (List.mem_map.2 ⟨y, List.mem_toFinset.1 hy, rfl⟩)
                    rw [hsetA] at this; simpa using this
                  have : Fin.cast hlen_eq.symm y ∈ (b1.map fun z => Fin.cast hlen_eq.symm z).toFinset := by
                    rw [← hset1, List.mem_toFinset, List.mem_map]
                    exact ⟨eN.symm (Fin.cast hlen_eq.symm y), ha, by simp⟩
                  obtain ⟨z, hz, hzy⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
                  exact List.mem_toFinset.2 ((Fin.cast_injective _ hzy) ▸ hz)
                · intro hy
                  have ha : eN.symm (Fin.cast hlen_eq.symm y) ∈ a1 := by
                    have : Fin.cast hlen_eq.symm y ∈ (a1.map fun x => eN (Fin.cast rfl x)).toFinset := by
                      rw [hset1, List.mem_toFinset, List.mem_map]; exact ⟨y, List.mem_toFinset.1 hy, rfl⟩
                    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
                    have hx' : eN.symm (eN (Fin.cast rfl x)) ∈ a1 := by simpa using hx
                    rwa [hxy] at hx'
                  have : eN.symm (Fin.cast hlen_eq.symm y) ∈ (C.map fun x => eN.symm (Fin.cast hlen_eq.symm x)).toFinset := by
                    rw [hsetA]; simpa using ha
                  obtain ⟨z, hz, hzy⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
                  exact List.mem_toFinset.2 ((Fin.cast_injective _ (eN.symm.injective hzy)) ▸ hz)
            have hgc2_pair : graphComponents Gv2 = [b0, b1] ∨ graphComponents Gv2 = [b1, b0] := by
              have hnd2 := graphComponents_list_nodup Gv2
              cases hg2 : graphComponents Gv2 with
              | nil => rw [hg2] at hb0; cases hb0
              | cons c rest =>
                rcases hgc2_all c (hg2 ▸ List.mem_cons_self) with rfl | rfl
                · cases rest with
                  | nil => rw [hg2] at hb1; simp [hb01_ne.symm] at hb1
                  | cons d rest' =>
                    rcases hgc2_all d (hg2 ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                    · rw [hg2, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
                    · cases rest' with
                      | nil => exact Or.inl rfl
                      | cons e _ =>
                        rw [hg2, List.nodup_cons, List.nodup_cons] at hnd2
                        rcases hgc2_all e (hg2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                        · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                        · exact absurd List.mem_cons_self hnd2.2.1
                · cases rest with
                  | nil => rw [hg2] at hb0; simp [hb01_ne] at hb0
                  | cons d rest' =>
                    rcases hgc2_all d (hg2 ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                    · cases rest' with
                      | nil => exact Or.inr rfl
                      | cons e _ =>
                        rw [hg2, List.nodup_cons, List.nodup_cons] at hnd2
                        rcases hgc2_all e (hg2 ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                        · exact absurd List.mem_cons_self hnd2.2.1
                        · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                    · rw [hg2, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
            have hmap_side : ∀ (A : List (Fin Gv1.N)) (B : List (Fin Gv2.N)),
                (A.map fun x => eN x).toFinset = (B.map fun y => Fin.cast hlen_eq.symm y).toFinset →
                (canonFinList (A.map fun i => nbrs1[i.1]'i.2)).toFinset.map φ.toEmbedding =
                (canonFinList (B.map fun j => nbrs2[j.1]'j.2)).toFinset := fun A B hAB => by
              rw [canonFinList_toFinset, canonFinList_toFinset]
              ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map]
              constructor
              · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
                have hmem : eN i ∈ (B.map fun y => Fin.cast hlen_eq.symm y).toFinset := by
                  rw [← hAB, List.mem_toFinset, List.mem_map]; exact ⟨i, hi, rfl⟩
                obtain ⟨j, hj, hjeq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
                refine ⟨j, hj, ?_⟩
                have hfj : j = fIdx i := Fin.ext (by simpa [eN] using congrArg Fin.val hjeq)
                rw [hfj, hfIdx_val]
              · rintro ⟨j, hj, rfl⟩
                have hmem : Fin.cast hlen_eq.symm j ∈ (A.map fun x => eN x).toFinset := by
                  rw [hAB, List.mem_toFinset, List.mem_map]; exact ⟨j, hj, rfl⟩
                obtain ⟨i, hi, hieq⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
                have hfj : j = fIdx i := Fin.ext (by simpa [eN] using congrArg Fin.val hieq.symm)
                exact ⟨nbrs1[i.1]'i.2, ⟨i, hi, rfl⟩, by rw [← hfIdx_val, ← hfj]⟩
            rcases hgc2_pair with hgc2 | hgc2
            · refine ⟨canonFinList (b0.map fun j => nbrs2[j.1]'j.2),
                canonFinList (b1.map fun j => nbrs2[j.1]'j.2), false, ?_, fun s => ?_⟩
              · unfold splitNbrTwoB; dsimp only
                split
                · rename_i c0 c1 hgc2'
                  have heq : [c0, c1] = [b0, b1] := hgc2'.symm.trans hgc2
                  have h12 := List.cons.inj heq
                  have h2 := (List.cons.inj h12.2).1
                  rw [h12.1, h2]
                · rename_i hne; exact absurd hgc2 (hne b0 b1)
              · rw [hsp1_eq]; cases s
                · exact hmap_side a0 b0 hset0
                · exact hmap_side a1 b1 hset1
            · refine ⟨canonFinList (b1.map fun j => nbrs2[j.1]'j.2),
                canonFinList (b0.map fun j => nbrs2[j.1]'j.2), true, ?_, fun s => ?_⟩
              · unfold splitNbrTwoB; dsimp only
                split
                · rename_i c0 c1 hgc2'
                  have heq : [c0, c1] = [b1, b0] := hgc2'.symm.trans hgc2
                  have h12 := List.cons.inj heq
                  have h2 := (List.cons.inj h12.2).1
                  rw [h12.1, h2]
                · rename_i hne; exact absurd hgc2 (hne b1 b0)
              · rw [hsp1_eq]; cases s
                · exact hmap_side a0 b0 hset0
                · exact hmap_side a1 b1 hset1
      · cases hc
    have hsp2 : ((List.finRange n).map (splitNbrTwoB adj2)).any Option.isNone = false := by
      rw [Bool.eq_false_iff]; intro ht
      obtain ⟨o, ho, his⟩ := List.any_eq_true.1 ht
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 ho
      obtain ⟨d0, d1, -, hd, -⟩ := hside_iso (φ.symm w)
      simp only [Equiv.apply_symm_apply] at hd; rw [hd] at his; simp at his
    -- Build `φ2 : Perm (Fin (2 * n))` between `hFib1` and `hFib2`
    let flip (v : Fin n) : Bool := Classical.choose (Classical.choose_spec (Classical.choose_spec (hside_iso v)))
    have hflip : ∀ (v : Fin n) (s : Bool),
        ((match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []).toFinset).map φ.toEmbedding =
        (match splitNbrTwoB adj2 (φ v) with | some (d0, d1) => if xor s (flip v) then d1 else d0 | none => []).toFinset := fun v s => by
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hside_iso v)))
      rw [hspec.1]; exact hspec.2 s
    let φ2Fun : Fin (2 * n) → Fin (2 * n) := fun a =>
      let v : Fin n := ⟨a.1 / 2, by omega⟩
      let s : Bool := a.1 % 2 == 1
      ⟨2 * (φ v).1 + if xor s (flip v) then 1 else 0, by have := (φ v).2; split_ifs <;> omega⟩
    have hφ2_inj : Function.Injective φ2Fun := fun a b hab => by
      have hval := congrArg Fin.val hab; dsimp only [φ2Fun] at hval
      have hv : φ ⟨a.1 / 2, by omega⟩ = φ ⟨b.1 / 2, by omega⟩ := Fin.ext (by split_ifs at hval <;> omega)
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val (φ.injective hv)
      have hv_eq : (⟨a.1 / 2, by omega⟩ : Fin n) = ⟨b.1 / 2, by omega⟩ := Fin.ext hdiv
      have hmod : (a.1 % 2 == 1) = (b.1 % 2 == 1) := by
        have hif : (if xor (a.1 % 2 == 1) (flip ⟨a.1 / 2, by omega⟩) then (1 : ℕ) else 0) =
            (if xor (b.1 % 2 == 1) (flip ⟨b.1 / 2, by omega⟩) then 1 else 0) := by omega
        rw [hv_eq] at hif
        cases ha : (a.1 % 2 == 1) <;> cases hb : (b.1 % 2 == 1) <;>
          cases hf : flip ⟨b.1 / 2, by omega⟩ <;> simp_all
      have hrem : a.1 % 2 = b.1 % 2 := by
        have ha2 := Nat.mod_lt a.1 (by norm_num : 0 < 2)
        have hb2 := Nat.mod_lt b.1 (by norm_num : 0 < 2)
        by_cases ha1 : a.1 % 2 = 1 <;> by_cases hb1 : b.1 % 2 = 1 <;> simp_all <;> omega
      exact Fin.ext (by omega)
    let φ2 : Perm (Fin (2 * n)) :=
      Equiv.ofBijective φ2Fun ((Fintype.bijective_iff_injective_and_card _).2 ⟨hφ2_inj, rfl⟩)
    letI : DecidableEq (Fin n) := instDecidableEqFin n
    set getSide1 := fun (v : Fin n) (s : Bool) => match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []
    set getSide2 := fun (v : Fin n) (s : Bool) =>
      extractFibersPure.match_1 n (fun _ => List (Fin n)) (splitNbrTwoB adj2 v)
        (fun (c0 c1 : List (Fin n)) => if s = true then c1 else c0) (fun _ => [])
    set hFib1 : GraphData := ⟨2 * n, fun a b =>
      decide (⟨b.1 / 2, by omega⟩ ∈ getSide1 ⟨a.1 / 2, by omega⟩ (a.1 % 2 == 1)) &&
      decide (⟨a.1 / 2, by omega⟩ ∈ getSide1 ⟨b.1 / 2, by omega⟩ (b.1 % 2 == 1))⟩
    set hFib2 : GraphData := ⟨2 * n, fun a b =>
      decide (⟨b.1 / 2, extractFibersPure._proof_2 n Γ₂ b⟩ ∈ getSide2 ⟨a.1 / 2, extractFibersPure._proof_2 n Γ₂ a⟩ (a.1 % 2 == 1)) &&
      decide (⟨a.1 / 2, extractFibersPure._proof_2 n Γ₂ a⟩ ∈ getSide2 ⟨b.1 / 2, extractFibersPure._proof_2 n Γ₂ b⟩ (b.1 % 2 == 1))⟩
    have hFib_iso : ∀ a b : Fin (2 * n), hFib2.adj (φ2 a) (φ2 b) = hFib1.adj a b := fun a b => by
      have hdiv : ∀ x : Fin (2 * n), (⟨(φ2 x).1 / 2, by omega⟩ : Fin n) = φ ⟨x.1 / 2, by omega⟩ := fun x => by
        apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]; split_ifs <;> omega
      have hmod : ∀ x : Fin (2 * n), ((φ2 x).1 % 2 == 1) = xor (x.1 % 2 == 1) (flip ⟨x.1 / 2, by omega⟩) := fun x => by
        dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]
        cases xor (x.1 % 2 == 1) (flip ⟨x.1 / 2, by omega⟩) <;> simp
      have hmem_iff : ∀ (u w : Fin n) (s : Bool),
          (φ w ∈ getSide2 (φ u) (xor s (flip u))) ↔ (w ∈ getSide1 u s) := fun u w s => by
        have := congrArg (φ w ∈ ·) (hflip u s)
        constructor
        · intro h; obtain ⟨w', hw', hww⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 h))
          exact (φ.injective hww) ▸ List.mem_toFinset.1 hw'
        · intro h; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨w, List.mem_toFinset.2 h, rfl⟩))
      rw [Bool.eq_iff_iff]
      simp only [hFib1, hFib2, hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq, hmem_iff]
    set fibs1 := ((graphComponents hFib1).map fun K => canonFinList (K.map fun idx => (⟨idx.1 / 2, by have := idx.2; dsimp [hFib1] at this; omega⟩ : Fin n))).eraseDups
    set fibs2 := ((graphComponents hFib2).map fun K => canonFinList (K.map fun idx => (⟨idx.1 / 2, extractFibersPure._proof_5 n Γ₂ h2 idx⟩ : Fin n))).eraseDups
    have hfib_push : ∀ s1 ∈ fibs1, ∃ s2 ∈ fibs2, s1.toFinset.map φ.toEmbedding = s2.toFinset := fun s1 hs1 => by
      rw [List.mem_eraseDups, List.mem_map] at hs1; obtain ⟨K1, hK1, rfl⟩ := hs1
      obtain ⟨K2, hK2, hKeq⟩ := graphIso_components (rfl : hFib1.N = 2 * n) (rfl : hFib2.N = 2 * n) φ2 hFib_iso K1 hK1
      simp only [Fin.cast_eq_self] at hKeq
      refine ⟨canonFinList (K2.map fun idx => (⟨idx.1 / 2, by have := idx.2; dsimp [hFib2] at this; omega⟩ : Fin n)), List.mem_eraseDups.2 (List.mem_map_of_mem hK2), ?_⟩
      ext w; obtain ⟨u, rfl⟩ := φ.surjective w
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
        canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨a, ha, hau⟩
        have ha2 : φ2 a ∈ K2.toFinset := by
          have : φ2 a ∈ (K2.map fun y => y).toFinset := by rw [← hKeq, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩
          simpa using this
        refine ⟨φ2 a, List.mem_toFinset.1 ha2, ?_⟩
        apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]
        have : (⟨a.1 / 2, by have := a.2; dsimp [hFib1] at this; omega⟩ : Fin n) = u := hau; rw [this]; split_ifs <;> omega
      · rintro ⟨b, hb, hbu⟩
        have hb1 : b ∈ (K1.map φ2).toFinset := by rw [hKeq, List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb1)
        refine ⟨a, ha, φ.injective ?_⟩
        rw [← hbu]; apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]; split_ifs <;> omega
    have hfib_pull : ∀ s2 ∈ fibs2, ∃ s1 ∈ fibs1, s1.toFinset.map φ.toEmbedding = s2.toFinset := fun s2 hs2 => by
      rw [List.mem_eraseDups, List.mem_map] at hs2; obtain ⟨K2, hK2, rfl⟩ := hs2
      have hFib_inv : ∀ a b : Fin (2 * n), hFib1.adj (φ2.symm a) (φ2.symm b) = hFib2.adj a b := fun a b => by
        simpa using (hFib_iso (φ2.symm a) (φ2.symm b)).symm
      obtain ⟨K1, hK1, hKeq⟩ := graphIso_components (rfl : hFib2.N = 2 * n) (rfl : hFib1.N = 2 * n) φ2.symm hFib_inv K2 hK2
      simp only [Fin.cast_eq_self] at hKeq
      refine ⟨canonFinList (K1.map fun idx => (⟨idx.1 / 2, by have := idx.2; dsimp [hFib1] at this; omega⟩ : Fin n)), List.mem_eraseDups.2 (List.mem_map_of_mem hK1), ?_⟩
      ext w; obtain ⟨u, rfl⟩ := φ.surjective w
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
        canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
      constructor
      · rintro ⟨a, ha, hau⟩
        have ha2 : a ∈ (K2.map φ2.symm).toFinset := by rw [hKeq, List.mem_toFinset, List.mem_map]; exact ⟨a, ha, rfl⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha2)
        refine ⟨b, hb, ?_⟩
        have hba : φ2 (φ2.symm b) = b := φ2.apply_symm_apply b
        rw [← hba]; apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]; rw [hau]; split_ifs <;> omega
      · rintro ⟨b, hb, hbu⟩
        have hb1 : φ2.symm b ∈ K1.toFinset := by
          have : φ2.symm b ∈ (K1.map fun y => y).toFinset := by rw [← hKeq, List.mem_toFinset, List.mem_map]; exact ⟨b, hb, rfl⟩
          simpa using this
        refine ⟨φ2.symm b, List.mem_toFinset.1 hb1, φ.injective ?_⟩
        rw [← hbu]; have hba : φ2 (φ2.symm b) = b := φ2.apply_symm_apply b
        conv_rhs => rw [← hba]
        apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]; split_ifs <;> omega
    have hfib_inj : ∀ (L : List (List (Fin n))), L.Nodup → (∀ s ∈ L, canonFinList s = s) →
        Function.Injective fun i : Fin L.length => (L[i.1]'i.2).toFinset := fun L hnd hcan i j hij => by
      have heq : L[i.1]'i.2 = L[j.1]'j.2 := by
        rw [← hcan _ (List.getElem_mem i.2), ← hcan _ (List.getElem_mem j.2)]
        unfold canonFinList; congr 1; funext x; have := congrArg (x ∈ ·) hij; simpa [List.mem_toFinset] using this
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 heq)
    have hcan_fibs : ∀ (G : GraphData) (hG : G.N = 2 * n) (s : List (Fin n)),
        s ∈ ((graphComponents G).map fun K => canonFinList (K.map fun idx => (⟨idx.1 / 2, by have := idx.2; omega⟩ : Fin n))).eraseDups →
        canonFinList s = s := fun G hG s hs => by
      rw [List.mem_eraseDups, List.mem_map] at hs; obtain ⟨K, -, rfl⟩ := hs; simp [canonFinList]
    have hf1_inj := hfib_inj fibs1 (g3_nodup_eraseDups _ _ le_rfl) fun s hs => hcan_fibs hFib1 rfl s hs
    have hf2_inj := hfib_inj fibs2 (g3_nodup_eraseDups _ _ le_rfl) fun s hs => hcan_fibs hFib2 rfl s hs
    have heF_ex : ∀ i : Fin fibs1.length, ∃ j : Fin fibs2.length,
        (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[j.1]'j.2).toFinset := fun i => by
      obtain ⟨s2, hs2, hset⟩ := hfib_push _ (List.getElem_mem i.2)
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs2; exact ⟨⟨j, hj⟩, hset⟩
    have heF_inv : ∀ j : Fin fibs2.length, ∃ i : Fin fibs1.length,
        (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[j.1]'j.2).toFinset := fun j => by
      obtain ⟨s1, hs1, hset⟩ := hfib_pull _ (List.getElem_mem j.2)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs1; exact ⟨⟨i, hi⟩, hset⟩
    let eF : Fin fibs1.length ≃ Fin fibs2.length :=
      { toFun := fun i => Classical.choose (heF_ex i)
        invFun := fun j => Classical.choose (heF_inv j)
        left_inv := fun i => hf1_inj (Finset.map_injective φ.toEmbedding
          ((Classical.choose_spec (heF_inv (Classical.choose (heF_ex i)))).trans (Classical.choose_spec (heF_ex i)).symm))
        right_inv := fun j => hf2_inj ((Classical.choose_spec (heF_ex (Classical.choose (heF_inv j)))).symm.trans
          (Classical.choose_spec (heF_inv j))) }
    have heF_set : ∀ i, (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[(eF i).1]'(eF i).2).toFinset :=
      fun i => Classical.choose_spec (heF_ex i)
    set bAdj1 : CompGraph fibs1.length := ⟨fun i j => i != j && !(interFinList (fibs1[i.1]'i.2) (fibs1[j.1]'j.2)).isEmpty⟩
    set bAdj2 : CompGraph fibs2.length := ⟨fun i j => i != j && !(interFinList (fibs2[i.1]'i.2) (fibs2[j.1]'j.2)).isEmpty⟩
    set bAdj2' : CompGraph fibs2.length := ⟨fun i j => i != j && !(interFinList
      (((graphComponents hFib2).map fun K =>
        canonFinList (K.map fun idx => (⟨idx.1 / 2, extractFibersPure._proof_5 n Γ₂ h2 idx⟩ : Fin n))).eraseDups[i.1]'i.2)
      (((graphComponents hFib2).map fun K =>
        canonFinList (K.map fun idx => (⟨idx.1 / 2, extractFibersPure._proof_5 n Γ₂ h2 idx⟩ : Fin n))).eraseDups[j.1]'j.2)).isEmpty⟩
    have hbAdj_iso : ∀ i j : Fin fibs1.length, bAdj2.adj (eF i) (eF j) = bAdj1.adj i j := fun i j => by
      rw [Bool.eq_iff_iff]
      simp only [bAdj1, bAdj2, interFinList, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem, List.mem_filter,
        decide_eq_true_eq, eF.injective.ne_iff]
      refine and_congr_right fun _ => ⟨fun ⟨w, hw1, hw2⟩ => ?_, fun ⟨x, hx1, hx2⟩ => ?_⟩
      · obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.1 (heF_set i ▸ List.mem_toFinset.2 hw1)
        obtain ⟨y, hy2, hxy⟩ := Finset.mem_map.1 (heF_set j ▸ List.mem_toFinset.2 hw2)
        exact ⟨x, List.mem_toFinset.1 hx1, List.mem_toFinset.1 (φ.injective hxy ▸ hy2)⟩
      · exact ⟨φ x, List.mem_toFinset.1 (heF_set i ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx1, rfl⟩),
          List.mem_toFinset.1 (heF_set j ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx2, rfl⟩)⟩
    split at he1
    · cases he1
    · rename_i s1₁ s2₁ hbp1'
      have hbp1 : isConnectedBipartiteB bAdj1 = some (s1₁, s2₁) := hbp1'
      split_ifs at he1 with hseq1 hnk1 <;> try cases he1
      · obtain ⟨hnd11, hnd21, hpart1, hcol1, hconn1⟩ := isConnectedBipartiteB_sound hbp1
        have hNF2_pos : 0 < fibs2.length := by
          have hcard : fibs1.length = fibs2.length := by simpa using Fintype.card_congr eF
          have h1pos : 0 < fibs1.length := by
            obtain ⟨x, -⟩ := List.exists_mem_of_ne_nil s1₁ (List.ne_nil_of_length_pos hnk1)
            exact Nat.lt_of_le_of_lt (Nat.zero_le x.1) x.2
          omega
        have hb2_sym : ∀ i j : Fin fibs2.length, bAdj2.adj i j = bAdj2.adj j i := fun i j => by
          rw [Bool.eq_iff_iff]
          simp only [bAdj2, interFinList, Bool.and_eq_true, bne_iff_ne, ne_eq,
            Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem, List.mem_filter,
            decide_eq_true_eq]
          exact and_congr ne_comm ⟨fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩, fun ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩⟩
        let S1 := s1₁.toFinset.map eF.toEmbedding
        let S2 := s2₁.toFinset.map eF.toEmbedding
        have hS1_ne : S1.Nonempty := by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s1₁ (List.ne_nil_of_length_pos hnk1)
          exact ⟨eF x, Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩⟩
        have hS2_ne : S2.Nonempty := by
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s2₁ (List.ne_nil_of_length_pos (hseq1 ▸ hnk1))
          exact ⟨eF x, Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩⟩
        have hS_disj : Disjoint S1 S2 := Finset.disjoint_left.2 fun y hy1 hy2 => by
          obtain ⟨x1, hx1, rfl⟩ := Finset.mem_map.1 hy1
          obtain ⟨x2, hx2, hx12⟩ := Finset.mem_map.1 hy2
          exact (hpart1 x1).1 (List.mem_toFinset.1 hx1) ((eF.injective hx12) ▸ List.mem_toFinset.1 hx2)
        have hS_cov : S1 ∪ S2 = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro y
          obtain ⟨x, rfl⟩ := eF.surjective y
          by_cases hx : x ∈ s2₁
          · exact Finset.mem_union_right S1 (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩)
          · exact Finset.mem_union_left S2
              (Finset.mem_map.2 ⟨x, List.mem_toFinset.2 ((hpart1 x).2 hx), rfl⟩)
        have hS_edge : ∀ u v : Fin fibs2.length, bAdj2.adj u v = true → u ≠ v →
            (u ∈ S1 ∧ v ∈ S2) ∨ (u ∈ S2 ∧ v ∈ S1) := fun u v hadj hne => by
          obtain ⟨i, rfl⟩ := eF.surjective u; obtain ⟨j, rfl⟩ := eF.surjective v
          rw [hbAdj_iso] at hadj
          rcases hcol1 i j hadj (fun h => hne (congrArg eF h)) with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · exact Or.inl ⟨Finset.mem_map.2 ⟨i, List.mem_toFinset.2 hi, rfl⟩,
              Finset.mem_map.2 ⟨j, List.mem_toFinset.2 hj, rfl⟩⟩
          · exact Or.inr ⟨Finset.mem_map.2 ⟨i, List.mem_toFinset.2 hi, rfl⟩,
              Finset.mem_map.2 ⟨j, List.mem_toFinset.2 hj, rfl⟩⟩
        have hconn2 : (⟨fibs2.length, bAdj2.adj⟩ : GraphData).toGraph.Connected := by
          let eG : (⟨fibs1.length, bAdj1.adj⟩ : GraphData).toGraph ≃g (⟨fibs2.length, bAdj2.adj⟩ : GraphData).toGraph :=
            { toEquiv := eF
              map_rel_iff' := fun {a b} => by simp [GraphData.toGraph, hbAdj_iso] }
          have : Nonempty (Fin fibs2.length) := ⟨⟨0, hNF2_pos⟩⟩
          exact ⟨fun u v => by
            obtain ⟨a, rfl⟩ := eF.surjective u; obtain ⟨b, rfl⟩ := eF.surjective v
            exact (hconn1.preconnected a b).map eG.toHom⟩
        obtain ⟨c0, c1, hbp2, hsets⟩ :=
          isConnectedBipartiteB_complete hNF2_pos hb2_sym S1 S2 hS1_ne hS2_ne hS_disj hS_cov hS_edge hconn2
        obtain ⟨hndc0, hndc1, -, -, -⟩ := isConnectedBipartiteB_sound hbp2
        have hc0_eq : c0.length = s1₁.length := by
          have hc0card : c0.toFinset.card = c0.length := List.toFinset_card_of_nodup hndc0
          have hS1card : S1.card = s1₁.length := by
            calc S1.card = (s1₁.toFinset.map eF.toEmbedding).card := rfl
              _ = s1₁.toFinset.card := Finset.card_map _
              _ = s1₁.length := List.toFinset_card_of_nodup hnd11
          have hS2card : S2.card = s2₁.length := by
            calc S2.card = (s2₁.toFinset.map eF.toEmbedding).card := rfl
              _ = s2₁.toFinset.card := Finset.card_map _
              _ = s2₁.length := List.toFinset_card_of_nodup hnd21
          rcases hsets with ⟨h0, _⟩ | ⟨h0, _⟩
          · rw [← hc0card, h0, hS1card]
          · rw [← hc0card, h0, hS2card]; exact hseq1.symm
        have hc1_eq : c1.length = s1₁.length := by
          have hc1card : c1.toFinset.card = c1.length := List.toFinset_card_of_nodup hndc1
          have hS1card : S1.card = s1₁.length := by
            calc S1.card = (s1₁.toFinset.map eF.toEmbedding).card := rfl
              _ = s1₁.toFinset.card := Finset.card_map _
              _ = s1₁.length := List.toFinset_card_of_nodup hnd11
          have hS2card : S2.card = s2₁.length := by
            calc S2.card = (s2₁.toFinset.map eF.toEmbedding).card := rfl
              _ = s2₁.toFinset.card := Finset.card_map _
              _ = s2₁.length := List.toFinset_card_of_nodup hnd21
          rcases hsets with ⟨_, h1⟩ | ⟨_, h1⟩
          · rw [← hc1card, h1, hS2card]; exact hseq1.symm
          · rw [← hc1card, h1, hS1card]
        have hseq2 : c0.length = c1.length := hc0_eq.trans hc1_eq.symm
        have hnk2 : 0 < c0.length := hc0_eq.symm ▸ hnk1
        suffices h : (extractFibersPure n Γ₂).isSome by
          cases h2' : extractFibersPure n Γ₂ with
          | none => simp [h2'] at h
          | some v => exact ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2, rfl⟩
        let L : Fin n → Fin n → Bool := fun u v => u != v &&
          (Γ₂.adj (Fin.cast h2.symm u) (Fin.cast h2.symm v) ||
            Γ₂.adj (Fin.cast h2.symm v) (Fin.cast h2.symm u))
        have hEq := extractFibersPure_eq_fromBAdjAux (n := n) (Γ := Γ₂) h2 hn1 (by simpa [adj2, L] using hsp2)
        rw [hEq]
        change (extractFibersFromBAdjAux L fibs2 bAdj2).isSome = true
        have hsome := extractFibersFromBAdjAux_some L fibs2 bAdj2 c0 c1 hbp2
        rw [hsome]
        rw [dite_eq_left hseq2]
        rw [dite_eq_left hnk2]
        rfl

set_option maxHeartbeats 800000 in
/-- **Main Graph-Isomorphism Existence Theorem for `FlagK_Reduce`**:
if `Γ₁ ≃g Γ₂` via `φ : Perm (Fin n)` and `flagKExtractPure n Γ₁ = some D₁`, then
`∃ D₂, flagKExtractPure n Γ₂ = some D₂`. -/
theorem flagKExtractPure_isSome_of_iso {n : ℕ} {Γ₁ Γ₂ : GraphData} (h1 : Γ₁.N = n) (h2 : Γ₂.N = n)
    (φ : Perm (Fin n))
    (hiso : ∀ u v : Fin n, Γ₂.adj (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) =
      Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v))
    {D₁ : FlagKData n} (hD1 : flagKExtractPure n Γ₁ = some D₁) :
    ∃ D₂ : FlagKData n, flagKExtractPure n Γ₂ = some D₂ := by
  classical
  unfold flagKExtractPure at hD1
  rcases hef1 : extractFibersPure n Γ₁ with _ | ⟨NK₁, F1₁, F2₁, G1₁, G2₁⟩
  · rw [hef1] at hD1; cases hD1
  · rw [hef1] at hD1; dsimp only at hD1
    obtain ⟨NK₂, F1₂, F2₂, G1₂, G2₂, hef2⟩ := extractFibersPure_isSome_of_iso h1 h2 φ hiso hef1
    obtain ⟨sw, ef1, ef2, hfibs⟩ := extractFibersPure_equivariant h1 h2 φ hiso hef1 hef2
    have hNK_eq : NK₁ = NK₂ := by simpa using Fintype.card_congr ef1
    subst hNK_eq
    have hsym_of : ∀ {NK : ℕ} {F1 F2 : Fin NK → List (Fin n)} {G1 G2 : CompGraph NK},
        extractFibersPure n Γ₁ = some ⟨NK, F1, F2, G1, G2⟩ →
        (∀ i j, G1.adj i j = G1.adj j i) ∧ (∀ i j, G2.adj i j = G2.adj j i) := by
      intro NK F1 F2 G1 G2 hef
      unfold extractFibersPure at hef; rw [dite_eq_left h1] at hef
      split at hef
      · dsimp only at hef; split at hef
        · cases hef
        · cases hbp : isConnectedBipartiteB _ with
          | none => rw [hbp] at hef; cases hef
          | some p =>
            rw [hbp] at hef; dsimp only at hef
            split_ifs at hef with hseq hnk
            have h := Option.some.inj hef; cases h
            have hsymF : ∀ (F : Fin p.1.length → List (Fin n)) (adj : Fin n → Fin n → Bool),
                (∀ u v, adj u v = adj v u) → ∀ i j : Fin p.1.length,
                  (i != j && (F i).any fun v => (F j).any fun w => adj v w) =
                  (j != i && (F j).any fun v => (F i).any fun w => adj v w) := fun F adj ha i j => by
              rw [Bool.eq_iff_iff]
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
              exact and_congr ne_comm ⟨fun ⟨v, hv, w, hw, h⟩ => ⟨w, hw, v, hv, by rwa [ha]⟩,
                fun ⟨w, hw, v, hv, h⟩ => ⟨v, hv, w, hw, by rwa [ha]⟩⟩
            have hadj_sym : ∀ u v : Fin n,
                (u != v && (Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v) || Γ₁.adj (Fin.cast h1.symm v) (Fin.cast h1.symm u))) =
                (v != u && (Γ₁.adj (Fin.cast h1.symm v) (Fin.cast h1.symm u) || Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v))) :=
              fun u v => by rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true]; tauto
            exact ⟨hsymF _ _ hadj_sym, hsymF _ _ hadj_sym⟩
      · cases hef
    obtain ⟨hG11_sym, hG21_sym⟩ := hsym_of hef1
    have hnd_of : ∀ {Γ : GraphData} (hΓ : Γ.N = n) {NK : ℕ} {F1 F2 : Fin NK → List (Fin n)} {G1 G2 : CompGraph NK},
        extractFibersPure n Γ = some ⟨NK, F1, F2, G1, G2⟩ → (∀ i, (F1 i).Nodup) := by
      intro Γ hΓ NK F1 F2 G1 G2 hef
      unfold extractFibersPure at hef; rw [dite_eq_left hΓ] at hef
      split at hef
      · dsimp only at hef; split at hef
        · cases hef
        · cases hbp : isConnectedBipartiteB _ with
          | none => rw [hbp] at hef; cases hef
          | some p =>
            rw [hbp] at hef; dsimp only at hef
            split_ifs at hef with hseq hnk
            have h := Option.some.inj hef; cases h
            intro i
            have hmem := List.getElem_mem (p.1[i.1]'i.2).2
            rw [List.mem_eraseDups, List.mem_map] at hmem
            obtain ⟨K, -, hK⟩ := hmem
            dsimp only
            rw [← hK]; exact (List.nodup_finRange n).filter _
      · cases hef
    have hndF11 : ∀ i, (F1₁ i).Nodup := hnd_of h1 hef1
    have hndF12 : ∀ i, (F1₂ i).Nodup := hnd_of h2 hef2
    have hcomp_iso : ∀ {G_a G_b : CompGraph NK₁} (e : Perm (Fin NK₁)),
        (∀ i j, G_b.adj (e i) (e j) = G_a.adj i j) → isCompleteGraphB G_a = isCompleteGraphB G_b := by
      intro G_a G_b e he; rw [Bool.eq_iff_iff]; simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange,
        true_implies, Bool.or_eq_true, beq_iff_eq]
      exact ⟨fun h u v => by obtain ⟨u0, rfl⟩ := e.surjective u; obtain ⟨v0, rfl⟩ := e.surjective v; rw [he]; exact (h u0 v0).imp (congrArg e) id,
        fun h u v => (h (e u) (e v)).imp (fun hx => e.injective hx) (fun ha => by rwa [he] at ha)⟩
    set pts1? : Option (Σ M : ℕ, ℕ × (Fin M → List (Fin n)) × (Fin M → List (Fin n))) :=
      if isCompleteGraphB G1₁ && isCompleteGraphB G2₁ then some ⟨NK₁, 1, F1₁, F2₁⟩
      else if isStrictGrassB G1₁ && isStrictGrassB G2₁ then
        match grassDescent G1₁, grassDescent G2₁ with
        | some ⟨q1, M1, lines1, psi1⟩, some ⟨q2, M2, lines2, psi2⟩ =>
          match verifyGrassB G1₁ q1 M1 lines1 psi1, verifyGrassB G2₁ q2 M2 lines2 psi2 with
          | some (d1, k1), some (d2, k2) =>
            if hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2 then
              some ⟨M1, k1,
                fun P => canonFinList ((List.finRange NK₁).flatMap fun u => if P ∈ psi1 u then F1₁ u else []),
                fun Q => canonFinList ((List.finRange NK₁).flatMap fun w => if Fin.cast hEq.2.2.2 Q ∈ psi2 w then F2₁ w else [])⟩
            else none
          | _, _ => none
        | _, _ => none
      else none
    set pts2? : Option (Σ M : ℕ, ℕ × (Fin M → List (Fin n)) × (Fin M → List (Fin n))) :=
      if isCompleteGraphB G1₂ && isCompleteGraphB G2₂ then some ⟨NK₁, 1, F1₂, F2₂⟩
      else if isStrictGrassB G1₂ && isStrictGrassB G2₂ then
        match grassDescent G1₂, grassDescent G2₂ with
        | some ⟨q1, M1, lines1, psi1⟩, some ⟨q2, M2, lines2, psi2⟩ =>
          match verifyGrassB G1₂ q1 M1 lines1 psi1, verifyGrassB G2₂ q2 M2 lines2 psi2 with
          | some (d1, k1), some (d2, k2) =>
            if hEq : q1 = q2 ∧ d1 = d2 ∧ k1 = k2 ∧ M1 = M2 then
              some ⟨M1, k1,
                fun P => canonFinList ((List.finRange NK₁).flatMap fun u => if P ∈ psi1 u then F1₂ u else []),
                fun Q => canonFinList ((List.finRange NK₁).flatMap fun w => if Fin.cast hEq.2.2.2 Q ∈ psi2 w then F2₂ w else [])⟩
            else none
          | _, _ => none
        | _, _ => none
      else none
    split at hD1
    · cases hD1
    · rename_i M₁ k₁ B1₁ B2₁ hp1'
      have hp1 : pts1? = some ⟨M₁, k₁, B1₁, B2₁⟩ := hp1'
      -- Show `pts2? = some ⟨M₂, k₂, B1₂, B2₂⟩` with matching `(e1, e2)` and `Nodup`!
      have hpts2 : ∃ (M₂ k₂ : ℕ) (B1₂ B2₂ : Fin M₂ → List (Fin n)) (e1 e2 : Fin M₁ ≃ Fin M₂),
          pts2? = some ⟨M₂, k₂, B1₂, B2₂⟩ ∧
          (∀ P, (B1₁ P).Nodup) ∧ (∀ P, (B1₂ P).Nodup) ∧
          if sw then
            (∀ P, (B1₁ P).toFinset.map φ.toEmbedding = (B2₂ (e1 P)).toFinset) ∧
            (∀ Q, (B2₁ Q).toFinset.map φ.toEmbedding = (B1₂ (e2 Q)).toFinset)
          else
            (∀ P, (B1₁ P).toFinset.map φ.toEmbedding = (B1₂ (e1 P)).toFinset) ∧
            (∀ Q, (B2₁ Q).toFinset.map φ.toEmbedding = (B2₂ (e2 Q)).toFinset) := by
        have hcomp_both : (isCompleteGraphB G1₁ && isCompleteGraphB G2₁) = (isCompleteGraphB G1₂ && isCompleteGraphB G2₂) := by
          cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfibs
          · rw [hcomp_iso ef1 hfibs.2.2.1, hcomp_iso ef2 hfibs.2.2.2]
          · rw [hcomp_iso ef1 hfibs.2.2.1, hcomp_iso ef2 hfibs.2.2.2, Bool.and_comm]
        dsimp only [pts1?] at hp1; dsimp only [pts2?]
        by_cases hc : (isCompleteGraphB G1₁ && isCompleteGraphB G2₁) = true
        · rw [ite_eq_left hc] at hp1; rw [ite_eq_left (hcomp_both ▸ hc)]
          obtain ⟨rfl⟩ := Option.some.inj hp1
          exact ⟨NK₁, 1, F1₂, F2₂, ef1, ef2, rfl, hndF11, hndF12, by
            cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfibs ⊢ <;> exact ⟨hfibs.1, hfibs.2.1⟩⟩
        · rw [ite_eq_right hc] at hp1; rw [ite_eq_right (hcomp_both ▸ hc)]
          split_ifs at hp1 with hsg1
          · simp only [Bool.and_eq_true] at hsg1
            rcases hg11 : grassDescent G1₁ with _ | ⟨q11, M11, l11, p11⟩
            · rw [hg11] at hp1; cases hp1
            · rcases hg21 : grassDescent G2₁ with _ | ⟨q21, M21, l21, p21⟩
              · rw [hg11, hg21] at hp1; cases hp1
              · rw [hg11, hg21] at hp1; dsimp only at hp1
                rcases hv11 : verifyGrassB G1₁ q11 M11 l11 p11 with _ | ⟨d11, k11⟩
                · rw [hv11] at hp1; cases hp1
                · rcases hv21 : verifyGrassB G2₁ q21 M21 l21 p21 with _ | ⟨d21, k21⟩
                  · rw [hv11, hv21] at hp1; cases hp1
                  · rw [hv11, hv21] at hp1; dsimp only at hp1
                    split_ifs at hp1 with heq1
                    obtain ⟨rfl⟩ := (Option.some.inj hp1).symm
                    have hlift : ∀ {Fa Fb : Fin NK₁ → List (Fin n)} {Ma Mb : ℕ}
                        {pa : Fin NK₁ → List (Fin Ma)} {pb : Fin NK₁ → List (Fin Mb)}
                        (ef : Perm (Fin NK₁)) (eP : Fin Ma ≃ Fin Mb),
                        (∀ u, (Fa u).toFinset.map φ.toEmbedding = (Fb (ef u)).toFinset) →
                        (∀ u, (pa u).toFinset.map eP.toEmbedding = (pb (ef u)).toFinset) →
                        ∀ P : Fin Ma,
                          (canonFinList ((List.finRange NK₁).flatMap fun u => if P ∈ pa u then Fa u else [])).toFinset.map φ.toEmbedding =
                          (canonFinList ((List.finRange NK₁).flatMap fun w => if eP P ∈ pb w then Fb w else [])).toFinset := by
                      intro Fa Fb Ma Mb pa pb ef eP hF hP P
                      ext y; obtain ⟨x, rfl⟩ := φ.surjective y
                      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
                        canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                        decide_eq_true_eq, List.mem_flatMap]
                      constructor
                      · rintro ⟨u, hu⟩
                        by_cases hPu : P ∈ pa u
                        · rw [ite_eq_left hPu] at hu
                          refine ⟨ef u, ?_⟩
                          have hPu' : eP P ∈ pb (ef u) := by
                            have := congrArg (eP P ∈ ·) (hP u)
                            exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨P, List.mem_toFinset.2 hPu, rfl⟩))
                          rw [ite_eq_left hPu']
                          exact List.mem_toFinset.1 (hF u ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hu, rfl⟩)
                        · simp [hPu] at hu
                      · rintro ⟨w, hw⟩; obtain ⟨u, rfl⟩ := ef.surjective w
                        by_cases hPw : eP P ∈ pb (ef u)
                        · rw [ite_eq_left hPw] at hw
                          refine ⟨u, ?_⟩
                          have hPu : P ∈ pa u := by
                            have := congrArg (eP P ∈ ·) (hP u)
                            obtain ⟨P', hP', hPP⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hPw))
                            exact (eP.injective hPP) ▸ List.mem_toFinset.1 hP'
                          rw [ite_eq_left hPu]
                          have := congrArg (φ x ∈ ·) (hF u)
                          obtain ⟨x', hx', hxx⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hw))
                          exact (φ.injective hxx) ▸ List.mem_toFinset.1 hx'
                        · simp [hPw] at hw
                    cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfibs ⊢
                    · obtain ⟨hsg12, M12, l12, p12, e1, hg12, he1p, hl1p, hl1q, hnd11, hnd12, hcan11, hcan12⟩ :=
                        strictGrassDescent_isSome_of_iso NK₁ G1₁ G1₂ ef1 hG11_sym hfibs.2.2.1 hsg1.1 hg11
                      obtain ⟨hsg22, M22, l22, p22, e2', hg22, he2p, hl2p, hl2q, hnd21, hnd22, hcan21, hcan22⟩ :=
                        strictGrassDescent_isSome_of_iso NK₁ G2₁ G2₂ ef2 hG21_sym hfibs.2.2.2 hsg1.2 hg21
                      have hv12 : verifyGrassB G1₂ q11 M12 l12 p12 = some (d11, k₁) :=
                        (verifyGrassB_eq_of_iso ef1 hfibs.2.2.1 e1 he1p hl1p hl1q hnd11 hnd12 hcan11 hcan12).trans hv11
                      have hv22 : verifyGrassB G2₂ q21 M22 l22 p22 = some (d21, k21) :=
                        (verifyGrassB_eq_of_iso ef2 hfibs.2.2.2 e2' he2p hl2p hl2q hnd21 hnd22 hcan21 hcan22).trans hv21
                      have hM12 : M₁ = M12 := by simpa using Fintype.card_congr e1
                      have hM22 : M21 = M22 := by simpa using Fintype.card_congr e2'
                      have heq2 : q11 = q21 ∧ d11 = d21 ∧ k₁ = k21 ∧ M12 = M22 :=
                        ⟨heq1.1, heq1.2.1, heq1.2.2.1, by omega⟩
                      rw [ite_eq_left (by simp [hsg12, hsg22]), hg12, hg22]; dsimp only
                      rw [hv12, hv22]; dsimp only; rw [dite_eq_left heq2]
                      let e2 : Fin M₁ ≃ Fin M12 := (finCongr heq1.2.2.2).trans (e2'.trans (finCongr heq2.2.2.2).symm)
                      refine ⟨M12, k₁, _, _, e1, e2, rfl,
                        fun _ => (List.nodup_finRange n).filter _,
                        fun _ => (List.nodup_finRange n).filter _,
                        hlift ef1 e1 hfibs.1 he1p, fun Q => ?_⟩
                      simpa [e2] using hlift ef2 e2' hfibs.2.1 he2p (Fin.cast heq1.2.2.2 Q)
                    · obtain ⟨hsg22, M22, l22, p22, e1', hg22, he1p, hl1p, hl1q, hnd11, hnd22, hcan11, hcan22⟩ :=
                        strictGrassDescent_isSome_of_iso NK₁ G1₁ G2₂ ef1 hG11_sym hfibs.2.2.1 hsg1.1 hg11
                      obtain ⟨hsg12, M12, l12, p12, e2', hg12, he2p, hl2p, hl2q, hnd21, hnd12, hcan21, hcan12⟩ :=
                        strictGrassDescent_isSome_of_iso NK₁ G2₁ G1₂ ef2 hG21_sym hfibs.2.2.2 hsg1.2 hg21
                      have hv22 : verifyGrassB G2₂ q11 M22 l22 p22 = some (d11, k₁) :=
                        (verifyGrassB_eq_of_iso ef1 hfibs.2.2.1 e1' he1p hl1p hl1q hnd11 hnd22 hcan11 hcan22).trans hv11
                      have hv12 : verifyGrassB G1₂ q21 M12 l12 p12 = some (d21, k21) :=
                        (verifyGrassB_eq_of_iso ef2 hfibs.2.2.2 e2' he2p hl2p hl2q hnd21 hnd12 hcan21 hcan12).trans hv21
                      have hM12 : M21 = M12 := by simpa using Fintype.card_congr e2'
                      have hM22 : M₁ = M22 := by simpa using Fintype.card_congr e1'
                      have heq2 : q21 = q11 ∧ d21 = d11 ∧ k21 = k₁ ∧ M12 = M22 :=
                        ⟨heq1.1.symm, heq1.2.1.symm, heq1.2.2.1.symm, by omega⟩
                      rw [ite_eq_left (by simp [hsg12, hsg22]), hg12, hg22]; dsimp only
                      rw [hv12, hv22]; dsimp only; rw [dite_eq_left heq2]
                      let e1 : Fin M₁ ≃ Fin M12 := e1'.trans (finCongr heq2.2.2.2).symm
                      let e2 : Fin M₁ ≃ Fin M12 := (finCongr heq1.2.2.2).trans e2'
                      refine ⟨M12, k21, _, _, e1, e2, rfl,
                        fun _ => (List.nodup_finRange n).filter _,
                        fun _ => (List.nodup_finRange n).filter _,
                        fun P => ?_, fun Q => ?_⟩
                      · simpa [e1] using hlift ef1 e1' hfibs.1 he1p P
                      · simpa [e2] using hlift ef2 e2' hfibs.2.1 he2p (Fin.cast heq1.2.2.2 Q)
      obtain ⟨M₂, k₂, B1₂, B2₂, e1, e2, hp2, hndB11, hndB12, heB⟩ := hpts2
      have hM_eq : M₁ = M₂ := by simpa using Fintype.card_congr e1
      split_ifs at hD1 with hM1 h3M1 <;> try cases hD1
      set av1 := (List.finRange M₁).flatMap fun P => (List.finRange M₁).map fun Q => (interFinList (B1₁ P) (B2₁ Q)).length
      set av2 := (List.finRange M₂).flatMap fun P => (List.finRange M₂).map fun Q => (interFinList (B1₂ P) (B2₂ Q)).length
      split at hD1
      · rename_i v1a v2a hv1'
        have hv1 : av1.eraseDups = [v1a, v2a] := hv1'
        have hite_opt : ∀ {α : Type _} (b : Bool) (o : Option α) (y : α),
            (if b = true then o else none) = some y → b = true ∧ o = some y := fun b o y h => by
          cases b with | false => cases h | true => exact ⟨rfl, h⟩
        have hite_some : ∀ {α : Type _} (b : Bool) (x y : α),
            (if b = true then some x else none) = some y → b = true ∧ x = y := fun b x y h => by
          cases b with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
        obtain ⟨hcnt1, hD1⟩ := hite_opt _ _ _ hD1
        obtain ⟨hok1, hEqD1⟩ := hite_some _ _ _ hD1
        subst hEqD1
        ·
                -- Match `cnt` and `av2` counts via `pairE`
                have hinter_card : ∀ (L1 L2 : List (Fin n)), L1.Nodup →
                    (interFinList L1 L2).length = (L1.toFinset ∩ L2.toFinset).card := fun L1 L2 hnd => by
                  unfold interFinList
                  rw [← List.toFinset_card_of_nodup (hnd.filter _)]; congr 1; ext x; simp
                let pairE : (Fin M₁ × Fin M₁) ≃ (Fin M₂ × Fin M₂) :=
                  if sw then (Equiv.prodComm _ _).trans (Equiv.prodCongr e2 e1) else Equiv.prodCongr e1 e2
                have hpair_cnt : ∀ pq : Fin M₁ × Fin M₁,
                    (interFinList (B1₂ (pairE pq).1) (B2₂ (pairE pq).2)).length =
                    (interFinList (B1₁ pq.1) (B2₁ pq.2)).length := fun ⟨P, Q⟩ => by
                  cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte, pairE,
                    Equiv.prodCongr_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.map_apply] at heB ⊢
                  · rw [hinter_card _ _ (hndB12 _), hinter_card _ _ (hndB11 _),
                      ← heB.1 P, ← heB.2 Q, ← Finset.map_inter, Finset.card_map]
                  · rw [hinter_card _ _ (hndB12 _), hinter_card _ _ (hndB11 _),
                      ← heB.2 Q, ← heB.1 P, Finset.inter_comm, ← Finset.map_inter, Finset.card_map]
                have hfilt_eq : ∀ v : ℕ, (av1.filter (· == v)).length = (av2.filter (· == v)).length := fun v => by
                  have hlen_flat : ∀ {M : ℕ} (f : Fin M → Fin M → ℕ),
                      (((List.finRange M).flatMap fun P => (List.finRange M).map fun Q => f P Q).filter (· == v)).length =
                      Fintype.card { pq : Fin M × Fin M // f pq.1 pq.2 = v } := fun {M} f => by
                    have hL : ∀ (L : List (Fin M)),
                        ((L.flatMap fun P => (List.finRange M).map fun Q => f P Q).filter (· == v)).length =
                        (L.map fun P => ((List.finRange M).filter fun Q => f P Q == v).length).sum := by
                      intro L; induction L with
                      | nil => simp
                      | cons P L ih =>
                        rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
                          List.map_cons, List.sum_cons, List.filter_map, List.length_map]; rfl
                    rw [hL, ← Fin.sum_univ_def]
                    have hc : ∀ P : Fin M, ((List.finRange M).filter fun Q => f P Q == v).length =
                        (Finset.univ.filter fun Q : Fin M => f P Q = v).card := fun P => by
                      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]; congr 1; ext Q; simp
                    simp_rw [hc]; rw [Fintype.card_subtype, ← Finset.card_sigma]
                    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => by simpa using hp)
                      (fun p _ q _ h => by cases p; cases q; simpa using h)
                      (fun pq hpq => ⟨⟨pq.1, pq.2⟩, by simpa using hpq, rfl⟩)
                  rw [hlen_flat, hlen_flat]
                  exact Fintype.card_congr
                    { toFun := fun ⟨pq, hpq⟩ => ⟨pairE pq, (hpair_cnt pq).trans hpq⟩
                      invFun := fun ⟨pq, hpq⟩ => ⟨pairE.symm pq, by
                        have := hpair_cnt (pairE.symm pq); simp only [Equiv.apply_symm_apply] at this; exact this.symm.trans hpq⟩
                      left_inv := fun ⟨pq, _⟩ => Subtype.ext (pairE.symm_apply_apply pq)
                      right_inv := fun ⟨pq, _⟩ => Subtype.ext (pairE.apply_symm_apply pq) }
                have hv_iff : ∀ v : ℕ, v ∈ av2.eraseDups ↔ v = v1a ∨ v = v2a := fun v => by
                  have hne : ∀ (L : List ℕ), v ∈ L ↔ 0 < (L.filter (· == v)).length := fun L => by
                    rw [List.length_pos_iff_exists_mem]; simp
                  rw [List.mem_eraseDups, hne av2, ← hfilt_eq v, ← hne av1, ← List.mem_eraseDups, hv1]
                  simp
                have hne_v : v1a ≠ v2a := by
                  have hnd := g3_nodup_eraseDups _ av1 le_rfl; rw [hv1, List.nodup_cons] at hnd
                  exact fun h => hnd.1 (h ▸ List.mem_singleton_self _)
                have hv2_pair : av2.eraseDups = [v1a, v2a] ∨ av2.eraseDups = [v2a, v1a] := by
                  have hnd2 := g3_nodup_eraseDups _ av2 le_rfl
                  have h1m : v1a ∈ av2.eraseDups := (hv_iff v1a).2 (Or.inl rfl)
                  have h2m : v2a ∈ av2.eraseDups := (hv_iff v2a).2 (Or.inr rfl)
                  cases h2e : av2.eraseDups with
                  | nil => rw [h2e] at h1m; cases h1m
                  | cons a rest =>
                    rcases (hv_iff a).1 (h2e ▸ List.mem_cons_self) with rfl | rfl
                    · cases rest with
                      | nil => rw [h2e] at h2m; simp [hne_v.symm] at h2m
                      | cons b rest' =>
                        rcases (hv_iff b).1 (h2e ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                        · rw [h2e, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
                        · cases rest' with
                          | nil => exact Or.inl rfl
                          | cons c _ =>
                            rw [h2e, List.nodup_cons, List.nodup_cons] at hnd2
                            rcases (hv_iff c).1 (h2e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                            · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                            · exact absurd List.mem_cons_self hnd2.2.1
                    · cases rest with
                      | nil => rw [h2e] at h1m; simp [hne_v] at h1m
                      | cons b rest' =>
                        rcases (hv_iff b).1 (h2e ▸ List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
                        · cases rest' with
                          | nil => exact Or.inr rfl
                          | cons c _ =>
                            rw [h2e, List.nodup_cons, List.nodup_cons] at hnd2
                            rcases (hv_iff c).1 (h2e ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl
                            · exact absurd List.mem_cons_self hnd2.2.1
                            · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hnd2.1
                        · rw [h2e, List.nodup_cons] at hnd2; exact absurd List.mem_cons_self hnd2.1
                -- Construct `σ2M : Fin (2 * M₁) ≃ Fin (2 * M₂)` matching `D₁.B_all` and `B_all₂`
                let σ2M_fun : Fin (2 * M₁) → Fin (2 * M₂) := fun j =>
                  if h : j.1 < M₁ then
                    if sw then inr2M M₂ (e1 ⟨j.1, h⟩) else inl2M M₂ (e1 ⟨j.1, h⟩)
                  else
                    if sw then inl2M M₂ (e2 ⟨j.1 - M₁, by omega⟩) else inr2M M₂ (e2 ⟨j.1 - M₁, by omega⟩)
                have hσ_inj : Function.Injective σ2M_fun := fun a b hab => by
                  dsimp only [σ2M_fun] at hab
                  by_cases ha : a.1 < M₁ <;> by_cases hb : b.1 < M₁ <;>
                    simp only [ha, hb, ↓reduceDIte] at hab
                  · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M] at h1
                      have h2 := congrArg Fin.val (e1.injective (Fin.ext h1)); dsimp only at h2; exact Fin.ext h2
                    · have h1 := congrArg Fin.val hab; dsimp [inr2M] at h1
                      have h1' : (e1 ⟨a.1, ha⟩).1 = (e1 ⟨b.1, hb⟩).1 := by omega
                      have h2 := congrArg Fin.val (e1.injective (Fin.ext h1')); dsimp only at h2; exact Fin.ext h2
                  · exfalso; cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M, inr2M] at h1; have := (e1 ⟨a.1, ha⟩).2; omega
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M, inr2M] at h1; have := (e2 ⟨b.1 - M₁, by omega⟩).2; omega
                  · exfalso; cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M, inr2M] at h1; have := (e1 ⟨b.1, hb⟩).2; omega
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M, inr2M] at h1; have := (e2 ⟨a.1 - M₁, by omega⟩).2; omega
                  · cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hab
                    · have h1 := congrArg Fin.val hab; dsimp [inr2M] at h1
                      have h1' : (e2 ⟨a.1 - M₁, by omega⟩).1 = (e2 ⟨b.1 - M₁, by omega⟩).1 := by omega
                      have h2 := congrArg Fin.val (e2.injective (Fin.ext h1')); dsimp only at h2; exact Fin.ext (by omega)
                    · have h1 := congrArg Fin.val hab; dsimp [inl2M] at h1
                      have h2 := congrArg Fin.val (e2.injective (Fin.ext h1)); dsimp only at h2; exact Fin.ext (by omega)
                let σ2M : Fin (2 * M₁) ≃ Fin (2 * M₂) :=
                  Equiv.ofBijective σ2M_fun ((Fintype.bijective_iff_injective_and_card _).2 ⟨hσ_inj, by simp [hM_eq]⟩)
                let B1₂_all_aux : Fin (2 * M₂) → List (Fin n) := fun idx =>
                  if h : idx.1 < M₂ then B1₂ ⟨idx.1, h⟩ else B2₂ ⟨idx.1 - M₂, by omega⟩
                have hBall_match : ∀ j : Fin (2 * M₁),
                    (FlagKData.B_all ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ j).toFinset.map φ.toEmbedding =
                      (B1₂_all_aux (σ2M j)).toFinset := by
                  intro j; dsimp only [FlagKData.B_all, B1₂_all_aux, σ2M, Equiv.ofBijective_apply, σ2M_fun]
                  by_cases hj : j.1 < M₁
                  · simp only [hj, ↓reduceDIte]
                    cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at heB ⊢
                    · have hlt : (inl2M M₂ (e1 ⟨j.1, hj⟩)).1 < M₂ := (e1 ⟨j.1, hj⟩).2
                      simp only [hlt, ↓reduceDIte]; exact heB.1 ⟨j.1, hj⟩
                    · have hge : ¬ (inr2M M₂ (e1 ⟨j.1, hj⟩)).1 < M₂ := by dsimp [inr2M]; omega
                      simp only [hge, ↓reduceDIte]
                      have hsub : (⟨(inr2M M₂ (e1 ⟨j.1, hj⟩)).1 - M₂, by omega⟩ : Fin M₂) = e1 ⟨j.1, hj⟩ := by
                        apply Fin.ext; dsimp [inr2M]; omega
                      rw [hsub]; exact heB.1 ⟨j.1, hj⟩
                  · simp only [hj, ↓reduceDIte]
                    cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at heB ⊢
                    · have hge : ¬ (inr2M M₂ (e2 ⟨j.1 - M₁, by omega⟩)).1 < M₂ := by dsimp [inr2M]; omega
                      simp only [hge, ↓reduceDIte]
                      have hsub : (⟨(inr2M M₂ (e2 ⟨j.1 - M₁, by omega⟩)).1 - M₂, by omega⟩ : Fin M₂) = e2 ⟨j.1 - M₁, by omega⟩ := by
                        apply Fin.ext; dsimp [inr2M]; omega
                      rw [hsub]; exact heB.2 ⟨j.1 - M₁, by omega⟩
                    · have hlt : (inl2M M₂ (e2 ⟨j.1 - M₁, by omega⟩)).1 < M₂ := (e2 ⟨j.1 - M₁, by omega⟩).2
                      simp only [hlt, ↓reduceDIte]; exact heB.2 ⟨j.1 - M₁, by omega⟩
                -- Verify `hok2` for ANY `cMin2` (doesn't affect `B_all` or `inc`!)
                have hB_all2_eq : ∀ (cMin2 : ℕ) (inc2 : Fin M₂ → Fin M₂ → Bool) (line2 : Fin M₂ → Fin M₂ → Fin M₂ → Bool),
                    let D₂ : FlagKData n := ⟨M₂, hM_eq ▸ hM1, k₂, B1₂, B2₂, inc2, line2, cMin2⟩
                    (isInjectiveSubsetsB D₂.B_all && ((List.finRange n).map fun r => canonFinList (D₂.inc r)).Nodup) = true := by
                  intro cMin2 inc2 line2
                  set D₂ : FlagKData n := ⟨M₂, hM_eq ▸ hM1, k₂, B1₂, B2₂, inc2, line2, cMin2⟩
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok1 ⊢
                  have hinj1 : Function.Injective fun j : Fin (2 * M₁) =>
                      (FlagKData.B_all ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ j).toFinset :=
                    (isInjectiveSubsetsB_iff _).1 hok1.1
                  have hmatch : ∀ j : Fin (2 * M₁),
                      (FlagKData.B_all ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ j).toFinset.map φ.toEmbedding =
                      (D₂.B_all (σ2M j)).toFinset := hBall_match
                  constructor
                  · rw [isInjectiveSubsetsB_iff]; intro j1 j2 hjeq
                    obtain ⟨i1, rfl⟩ := σ2M.surjective j1; obtain ⟨i2, rfl⟩ := σ2M.surjective j2
                    dsimp only at hjeq
                    rw [← hmatch i1, ← hmatch i2] at hjeq
                    exact congrArg σ2M (hinj1 (Finset.map_injective φ.toEmbedding hjeq))
                  · rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
                    intro r1 _ r2 _ hreq
                    obtain ⟨u1, rfl⟩ := φ.surjective r1; obtain ⟨u2, rfl⟩ := φ.surjective r2
                    have hnd1 := (List.nodup_map_iff_inj_on (List.nodup_finRange n)).1 hok1.2
                    have hinc_eq : ∀ u : Fin n,
                        (FlagKData.inc ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ u).toFinset.map σ2M.toEmbedding =
                        (D₂.inc (φ u)).toFinset := fun u => by
                      ext j2; obtain ⟨j1, rfl⟩ := σ2M.surjective j2
                      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
                        FlagKData.inc, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                      have := congrArg (φ u ∈ ·) (hmatch j1)
                      constructor
                      · intro hu; exact List.mem_toFinset.1 (this.mp (Finset.mem_map.2 ⟨u, List.mem_toFinset.2 hu, rfl⟩))
                      · intro hu; obtain ⟨u', hu', huu⟩ := Finset.mem_map.1 (this.mpr (List.mem_toFinset.2 hu))
                        exact (φ.injective huu) ▸ List.mem_toFinset.1 hu'
                    have hfin2 : (D₂.inc (φ u1)).toFinset = (D₂.inc (φ u2)).toFinset := by
                      have := congrArg List.toFinset hreq
                      simpa [canonFinList_toFinset] using this
                    have hfin1 : (FlagKData.inc ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ u1).toFinset =
                        (FlagKData.inc ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ u2).toFinset :=
                      Finset.map_injective σ2M.toEmbedding ((hinc_eq u1).trans (hfin2.trans (hinc_eq u2).symm))
                    have hcan_eq : canonFinList (FlagKData.inc ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ u1) =
                        canonFinList (FlagKData.inc ⟨M₁, hM1, k₁, B1₁, B2₁, (fun _ _ => false), (fun _ _ _ => false), 0⟩ u2) := by
                      unfold canonFinList; congr 1; funext j; have := congrArg (j ∈ ·) hfin1; simpa [List.mem_toFinset] using this
                    exact congrArg φ (hnd1 u1 (List.mem_finRange _) u2 (List.mem_finRange _) hcan_eq)
                -- Close `flagKExtractPure n Γ₂`
                simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcnt1
                suffices h : (flagKExtractPure n Γ₂).isSome by
                  cases h6 : flagKExtractPure n Γ₂ with
                  | none => rw [h6] at h; cases h
                  | some v => exact ⟨v, rfl⟩
                unfold flagKExtractPure; rw [hef2]; try simp only []
                split
                · rename_i hnone; exact absurd (hp2.symm.trans hnone) (by simp)
                · rename_i M2' k2' B12' B22' hsome
                  obtain ⟨rfl⟩ := Option.some.inj (hp2.symm.trans hsome)
                  try simp only []
                  rw [dite_eq_left (hM_eq ▸ hM1), ite_eq_left (hM_eq ▸ h3M1)]
                  split
                  · rename_i w1 w2 hw12
                    rcases hv2_pair with hv2 | hv2
                    · have heq : [w1, w2] = [v1a, v2a] := hw12.symm.trans hv2
                      simp only [List.cons.injEq, and_true] at heq
                      obtain ⟨h1, h2⟩ := heq
                      subst w1
                      subst w2
                      have hcnt2 : (0 < (av2.filter (· == v1a)).length && 0 < (av2.filter (· == v2a)).length &&
                          (av2.filter (· == v1a)).length != (av2.filter (· == v2a)).length) = true := by
                        rw [← hfilt_eq v1a, ← hfilt_eq v2a]
                        simp [hcnt1.1.1, hcnt1.1.2, hcnt1.2]
                      rw [ite_eq_left hcnt2, ite_eq_left (hB_all2_eq _ _ _)] <;> rfl
                    · have heq : [w1, w2] = [v2a, v1a] := hw12.symm.trans hv2
                      simp only [List.cons.injEq, and_true] at heq
                      obtain ⟨h1, h2⟩ := heq
                      subst w1
                      subst w2
                      have hcnt2 : (0 < (av2.filter (· == v2a)).length && 0 < (av2.filter (· == v1a)).length &&
                          (av2.filter (· == v2a)).length != (av2.filter (· == v1a)).length) = true := by
                        rw [← hfilt_eq v1a, ← hfilt_eq v2a]
                        simp [hcnt1.1.1, hcnt1.1.2, Ne.symm hcnt1.2]
                      rw [ite_eq_left hcnt2, ite_eq_left (hB_all2_eq _ _ _)] <;> rfl
                  · rename_i hne
                    rcases hv2_pair with hv2 | hv2
                    · exact absurd hv2 (hne v1a v2a)
                    · exact absurd hv2 (hne v2a v1a)
      · cases hD1

end ChebIsoMain

end GaloisGroups.E2E.Primitive

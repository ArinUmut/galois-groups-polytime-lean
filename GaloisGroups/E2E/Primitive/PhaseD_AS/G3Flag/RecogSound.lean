import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogGrassEquiv

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open scoped LinearAlgebra.Projectivization Matrix

private def mkFibGraph (n : ℕ) (adj : Fin n → Fin n → Bool) : GraphData :=
  ⟨2 * n, fun a b =>
    decide (⟨b.1 / 2, by omega⟩ ∈
      match splitNbrTwoB adj ⟨a.1 / 2, by omega⟩ with
      | some (c0, c1) => if (a.1 % 2 == 1) then c1 else c0
      | none => []) &&
    decide (⟨a.1 / 2, by omega⟩ ∈
      match splitNbrTwoB adj ⟨b.1 / 2, by omega⟩ with
      | some (c0, c1) => if (b.1 % 2 == 1) then c1 else c0
      | none => [])⟩

private def mkFibs (n : ℕ) (adj : Fin n → Fin n → Bool) : List (List (Fin n)) :=
  ((graphComponents (mkFibGraph n adj)).map fun K =>
    canonFinList (K.map fun idx => ⟨idx.1 / 2, by have hlt : idx.1 < 2 * n := idx.2; omega⟩)).eraseDups

private def mkBAdj (n : ℕ) (adj : Fin n → Fin n → Bool) : CompGraph (mkFibs n adj).length :=
  ⟨fun i j => i != j && !(interFinList ((mkFibs n adj)[i.1]'i.2) ((mkFibs n adj)[j.1]'j.2)).isEmpty⟩

private def extractFibersFromBAdj {n : ℕ} (adj : Fin n → Fin n → Bool)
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

private theorem extractFibersPure_eq_fromBAdj {n : ℕ} {Γ : GraphData} (hN : Γ.N = n) (hn : 0 < n)
    (hsp : ((List.finRange n).map (splitNbrTwoB (fun u v => u != v &&
      (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
        Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))))).any Option.isNone = false) :
    let adj : Fin n → Fin n → Bool := fun u v => u != v &&
      (Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v) ||
        Γ.adj (Fin.cast hN.symm v) (Fin.cast hN.symm u))
    extractFibersPure n Γ = extractFibersFromBAdj adj (mkFibs n adj) (mkBAdj n adj) := by
  dsimp only
  unfold extractFibersPure; rw [dite_eq_left hN, dite_eq_left hn]; dsimp only
  rw [ite_eq_right (by intro h; rw [h] at hsp; cases hsp)]
  cases h : isConnectedBipartiteB _ with
  | none =>
    unfold extractFibersFromBAdj
    rw [show isConnectedBipartiteB (mkBAdj n _) = none from h]
  | some p =>
    rcases p with ⟨s1, s2⟩
    unfold extractFibersFromBAdj
    rw [show isConnectedBipartiteB (mkBAdj n _) = some (s1, s2) from h]
    rfl

noncomputable section RecogSound

set_option maxHeartbeats 600000 in
/-- Graph-isomorphism equivariance of `extractFibersPure`: a graph isomorphism `φ : Perm (Fin n)`
between `Γ₁` and `Γ₂` maps the extracted fiber families `(F1₁, F2₁)` onto `(F1₂, F2₂)` (up to a
possible swap of sides) with matching induced graphs `(G1, G2)`. -/
theorem extractFibersPure_equivariant {n : ℕ} {Γ₁ Γ₂ : GraphData} (h1 : Γ₁.N = n) (h2 : Γ₂.N = n)
    (φ : Perm (Fin n))
    (hiso : ∀ u v : Fin n, Γ₂.adj (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) =
      Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v))
    {NK₁ NK₂ : ℕ} {F1₁ F2₁ : Fin NK₁ → List (Fin n)} {F1₂ F2₂ : Fin NK₂ → List (Fin n)}
    {G1₁ G2₁ : CompGraph NK₁} {G1₂ G2₂ : CompGraph NK₂}
    (he1 : extractFibersPure n Γ₁ = some ⟨NK₁, F1₁, F2₁, G1₁, G2₁⟩)
    (he2 : extractFibersPure n Γ₂ = some ⟨NK₂, F1₂, F2₂, G1₂, G2₂⟩) :
    ∃ (sw : Bool) (e1 e2 : Fin NK₁ ≃ Fin NK₂),
      if sw then
        (∀ i, (F1₁ i).toFinset.map φ.toEmbedding = (F2₂ (e1 i)).toFinset) ∧
        (∀ i, (F2₁ i).toFinset.map φ.toEmbedding = (F1₂ (e2 i)).toFinset) ∧
        (∀ i j, G2₂.adj (e1 i) (e1 j) = G1₁.adj i j) ∧
        (∀ i j, G1₂.adj (e2 i) (e2 j) = G2₁.adj i j)
      else
        (∀ i, (F1₁ i).toFinset.map φ.toEmbedding = (F1₂ (e1 i)).toFinset) ∧
        (∀ i, (F2₁ i).toFinset.map φ.toEmbedding = (F2₂ (e2 i)).toFinset) ∧
        (∀ i j, G1₂.adj (e1 i) (e1 j) = G1₁.adj i j) ∧
        (∀ i j, G2₂.adj (e2 i) (e2 j) = G2₁.adj i j) := by
  classical
  -- Unpack both calls to `extractFibersPure`
  have hn1 : 0 < n := by
    by_contra h; unfold extractFibersPure at he1; rw [dite_eq_left h1, dite_eq_right h] at he1; cases he1
  set adj1 : Fin n → Fin n → Bool := fun u v =>
    u != v && (Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v) ||
      Γ₁.adj (Fin.cast h1.symm v) (Fin.cast h1.symm u))
  set adj2 : Fin n → Fin n → Bool := fun u v =>
    u != v && (Γ₂.adj (Fin.cast h2.symm u) (Fin.cast h2.symm v) ||
      Γ₂.adj (Fin.cast h2.symm v) (Fin.cast h2.symm u))
  have hsp1_f : ((List.finRange n).map (splitNbrTwoB adj1)).any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro h; unfold extractFibersPure at he1
    rw [dite_eq_left h1, dite_eq_left hn1] at he1; dsimp only at he1
    rw [ite_eq_left h] at he1; cases he1
  have hsp2_f : ((List.finRange n).map (splitNbrTwoB adj2)).any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro h; unfold extractFibersPure at he2
    rw [dite_eq_left h2, dite_eq_left hn1] at he2; dsimp only at he2
    rw [ite_eq_left h] at he2; cases he2
  rw [extractFibersPure_eq_fromBAdj h1 hn1 hsp1_f] at he1
  rw [extractFibersPure_eq_fromBAdj h2 hn1 hsp2_f] at he2
  have hsp1 : ¬ ((List.finRange n).map (splitNbrTwoB adj1)).any Option.isNone = true := by
    intro h; rw [h] at hsp1_f; cases hsp1_f
  have hsp2 : ¬ ((List.finRange n).map (splitNbrTwoB adj2)).any Option.isNone = true := by
    intro h; rw [h] at hsp2_f; cases hsp2_f
  ·
      have hadj_iso : ∀ u v : Fin n, adj2 (φ u) (φ v) = adj1 u v := fun u v => by
        rw [Bool.eq_iff_iff]
        simp only [adj1, adj2, hiso, bne_iff_ne, ne_eq, Bool.and_eq_true,
          Equiv.apply_eq_iff_eq]
      -- `splitNbrTwoB adj1 v = some (c0, c1)` and `splitNbrTwoB adj2 (φ v) = some (d0, d1)` match up to swap!
      have hsplit_some : ∀ (adj : Fin n → Fin n → Bool) (h : ((List.finRange n).map (splitNbrTwoB adj)).any Option.isNone = false)
          (v : Fin n), ∃ c0 c1, splitNbrTwoB adj v = some (c0, c1) := fun adj h v => by
        cases hs : splitNbrTwoB adj v with
        | none =>
          exfalso
          have hfalse : ((List.finRange n).map (splitNbrTwoB adj)).any Option.isNone = true :=
            List.any_eq_true.2 ⟨none, List.mem_map.2 ⟨v, List.mem_finRange v, hs⟩, rfl⟩
          rw [h] at hfalse; cases hfalse
        | some p => exact ⟨p.1, p.2, rfl⟩
      have hside_iso : ∀ v : Fin n, ∃ flip : Bool, ∀ s : Bool,
          ((match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []).toFinset).map φ.toEmbedding =
          (match splitNbrTwoB adj2 (φ v) with | some (d0, d1) => if (xor s flip) then d1 else d0 | none => []).toFinset := by
        intro v
        obtain ⟨c0, c1, hc⟩ := hsplit_some adj1 (Bool.eq_false_iff.2 hsp1) v
        obtain ⟨d0, d1, hd⟩ := hsplit_some adj2 (Bool.eq_false_iff.2 hsp2) (φ v)
        -- Neighborhood graphs at `v` and `φ v` are isomorphic via `φ`!
        set nbrs1 := (List.finRange n).filter (adj1 v)
        set nbrs2 := (List.finRange n).filter (adj2 (φ v))
        have hlen_eq : nbrs1.length = nbrs2.length := by
          have h1nd : nbrs1.Nodup := (List.nodup_finRange n).filter _
          have h2nd : nbrs2.Nodup := (List.nodup_finRange n).filter _
          rw [← List.toFinset_card_of_nodup h1nd, ← List.toFinset_card_of_nodup h2nd]
          have hmap : nbrs1.toFinset.map φ.toEmbedding = nbrs2.toFinset := by
            ext w; obtain ⟨u, rfl⟩ := φ.surjective w
            simp [nbrs1, nbrs2, hadj_iso]
          rw [← hmap, Finset.card_map]
        have hmem2 : ∀ i : Fin nbrs1.length, φ (nbrs1[i.1]'i.2) ∈ nbrs2 := fun i => by
          have := (List.mem_filter.1 (List.getElem_mem i.2)).2
          exact List.mem_filter.2 ⟨List.mem_finRange _, by rwa [hadj_iso]⟩
        let fIdx : Fin nbrs1.length → Fin nbrs2.length := fun i =>
          let h := List.mem_iff_getElem.1 (hmem2 i)
          ⟨Classical.choose h, (Classical.choose_spec h).1⟩
        have hfIdx_val : ∀ i, nbrs2[(fIdx i).1]'(fIdx i).2 = φ (nbrs1[i.1]'i.2) := fun i =>
          (Classical.choose_spec (List.mem_iff_getElem.1 (hmem2 i))).2
        have hfIdx_inj : Function.Injective fIdx := fun i j hij => by
          have h1 := hfIdx_val i; have h2 := hfIdx_val j; rw [hij] at h1
          have h3 := φ.injective (h1.symm.trans h2)
          exact Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_finRange n).filter _)).1 h3)
        let eN : Perm (Fin nbrs1.length) :=
          Equiv.ofBijective (fun i => Fin.cast hlen_eq.symm (fIdx i))
            ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => hfIdx_inj (Fin.cast_injective _ h), rfl⟩)
        set Gv1 : GraphData := ⟨nbrs1.length, fun i j => adj1 (nbrs1[i.1]'i.2) (nbrs1[j.1]'j.2)⟩
        set Gv2 : GraphData := ⟨nbrs2.length, fun i j => adj2 (nbrs2[i.1]'i.2) (nbrs2[j.1]'j.2)⟩
        have hGv_iso : ∀ u w : Fin nbrs1.length,
            Gv2.adj (Fin.cast hlen_eq (eN u)) (Fin.cast hlen_eq (eN w)) = Gv1.adj u w := fun u w => by
          change adj2 (nbrs2[(fIdx u).1]'(fIdx u).2) (nbrs2[(fIdx w).1]'(fIdx w).2) = _
          rw [hfIdx_val u, hfIdx_val w, hadj_iso]
        have hc' := hc; have hd' := hd
        unfold splitNbrTwoB at hc' hd'; dsimp only at hc' hd'
        rcases hgc1 : graphComponents Gv1 with _ | ⟨a0, r1⟩
        · rw [hgc1] at hc'; cases hc'
        · rcases r1 with _ | ⟨a1, r1'⟩
          · rw [hgc1] at hc'; cases hc'
          · cases r1' with
            | cons _ _ => rw [hgc1] at hc'; cases hc'
            | nil =>
              rw [hgc1] at hc'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hc')
              rcases hgc2 : graphComponents Gv2 with _ | ⟨b0, r2⟩
              · rw [hgc2] at hd'; cases hd'
              · rcases r2 with _ | ⟨b1, r2'⟩
                · rw [hgc2] at hd'; cases hd'
                · cases r2' with
                  | cons _ _ => rw [hgc2] at hd'; cases hd'
                  | nil =>
                    rw [hgc2] at hd'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hd')
                    have hcomp_lift : ∀ C₁ ∈ graphComponents Gv1, ∃ C₂ ∈ graphComponents Gv2,
                        ((C₁.map fun i => nbrs1[i.1]'i.2).toFinset).map φ.toEmbedding =
                        (C₂.map fun j => nbrs2[j.1]'j.2).toFinset := fun C₁ hC₁ => by
                      obtain ⟨C₂, hC₂, hset⟩ := graphIso_components rfl hlen_eq.symm eN hGv_iso C₁ hC₁
                      simp only [Fin.cast_eq_self] at hset
                      refine ⟨C₂, hC₂, ?_⟩
                      ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map]
                      constructor
                      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
                        have hmem : eN i ∈ (C₂.map fun y => Fin.cast hlen_eq.symm y).toFinset := by
                          rw [← hset, List.mem_toFinset, List.mem_map]; exact ⟨i, hi, rfl⟩
                        simp only [List.mem_toFinset, List.mem_map] at hmem
                        obtain ⟨j, hj, hj_eq⟩ := hmem
                        refine ⟨j, hj, ?_⟩
                        have hfj : j = fIdx i := by apply Fin.ext; simpa [eN] using congrArg Fin.val hj_eq
                        rw [hfj, hfIdx_val]
                      · rintro ⟨j, hj, rfl⟩
                        have hmem : Fin.cast hlen_eq.symm j ∈ (C₁.map fun x => eN x).toFinset := by
                          rw [hset, List.mem_toFinset, List.mem_map]; exact ⟨j, hj, rfl⟩
                        simp only [List.mem_toFinset, List.mem_map] at hmem
                        obtain ⟨i, hi, hi_eq⟩ := hmem
                        have hfj : j = fIdx i := by apply Fin.ext; simpa [eN] using congrArg Fin.val hi_eq.symm
                        exact ⟨nbrs1[i.1]'i.2, ⟨i, hi, rfl⟩, by rw [← hfIdx_val, ← hfj]⟩
                    have hc01_disj : (a0.map fun i => nbrs1[i.1]'i.2).toFinset ≠ (a1.map fun i => nbrs1[i.1]'i.2).toFinset := by
                      intro heq
                      obtain ⟨i0, hi0⟩ := List.exists_mem_of_ne_nil a0 (graphComponents_nonempty Gv1 a0 (hgc1 ▸ List.mem_cons_self))
                      have hmem : nbrs1[i0.1]'i0.2 ∈ (a1.map fun i => nbrs1[i.1]'i.2).toFinset := by
                        rw [← heq, List.mem_toFinset, List.mem_map]; exact ⟨i0, hi0, rfl⟩
                      obtain ⟨i1, hi1, hi01⟩ := List.mem_map.1 (List.mem_toFinset.1 hmem)
                      have hidx : i1 = i0 := Fin.ext ((List.Nodup.getElem_inj_iff ((List.nodup_finRange n).filter _)).1 hi01)
                      -- Use disjointness of distinct `compReps`
                      have hsame : a0 = a1 := by
                        have h1m : a0 ∈ graphComponents Gv1 := hgc1 ▸ List.mem_cons_self
                        have h2m : a1 ∈ graphComponents Gv1 := hgc1 ▸ List.mem_cons_of_mem _ List.mem_cons_self
                        rw [graphComponents_eq] at h1m h2m
                        obtain ⟨r₁, hr₁, h1eq⟩ := List.mem_map.1 h1m
                        obtain ⟨r₂, hr₂, h2eq⟩ := List.mem_map.1 h2m
                        have hrr : Gv1.toGraph.Reachable r₁ r₂ :=
                          ((mem_compBlock_iff Gv1 r₁ i0).1 (h1eq.symm ▸ hi0)).trans
                            ((mem_compBlock_iff Gv1 r₂ i0).1 (h2eq.symm ▸ hidx ▸ hi1)).symm
                        have hr12 : r₁ = r₂ := Fin.ext (le_antisymm ((mem_compReps_iff Gv1 r₁).1 hr₁ r₂ hrr)
                          ((mem_compReps_iff Gv1 r₂).1 hr₂ r₁ hrr.symm))
                        rw [← h1eq, ← h2eq, hr12]
                      have hreps_nd : (compReps Gv1).Nodup := (List.nodup_finRange _).filter _
                      rw [graphComponents_eq] at hgc1
                      rcases hcr : compReps Gv1 with _ | ⟨r₁, cr'⟩
                      · rw [hcr] at hgc1; cases hgc1
                      · rcases cr' with _ | ⟨r₂, cr''⟩
                        · rw [hcr] at hgc1; cases hgc1
                        · cases cr'' with
                          | cons _ _ => rw [hcr] at hgc1; cases hgc1
                          | nil =>
                            rw [hcr] at hgc1 hreps_nd; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hgc1
                            have hr12_ne : r₁ ≠ r₂ := by rw [List.nodup_cons] at hreps_nd; exact fun h => hreps_nd.1 (h ▸ List.mem_singleton_self _)
                            have hr1_in : r₁ ∈ a0 := by rw [← hgc1.1]; exact (mem_compBlock_iff Gv1 r₁ r₁).2 (SimpleGraph.Reachable.refl _)
                            have hr1_in2 : r₁ ∈ a1 := hsame ▸ hr1_in
                            rw [← hgc1.2.1] at hr1_in2
                            have hreach : Gv1.toGraph.Reachable r₂ r₁ := (mem_compBlock_iff Gv1 r₂ r₁).1 hr1_in2
                            exact hr12_ne (Fin.ext (le_antisymm ((mem_compReps_iff Gv1 r₁).1 (hcr ▸ List.mem_cons_self) r₂ hreach.symm)
                              ((mem_compReps_iff Gv1 r₂).1 (hcr ▸ List.mem_cons_of_mem _ List.mem_cons_self) r₁ hreach)))
                    obtain ⟨C0, hC0, he0⟩ := hcomp_lift a0 (hgc1 ▸ List.mem_cons_self)
                    obtain ⟨C1, hC1, he1'⟩ := hcomp_lift a1 (hgc1 ▸ List.mem_cons_of_mem _ List.mem_cons_self)
                    rw [hgc2] at hC0 hC1
                    have hcan : ∀ (L : List (Fin n)), (canonFinList L).toFinset = L.toFinset := fun L => by
                      ext x; simp [canonFinList]
                    rcases List.mem_cons.1 hC0 with rfl | hC0'
                    · rcases List.mem_cons.1 hC1 with rfl | hC1'
                      · exact absurd (Finset.map_injective φ.toEmbedding (he0.trans he1'.symm)) hc01_disj
                      · rw [List.mem_singleton.1 hC1'] at he1'
                        refine ⟨false, fun s => ?_⟩
                        rw [hc, hd]; cases s <;> simpa [hcan] using (by first | exact he0 | exact he1')
                    · rw [List.mem_singleton.1 hC0'] at he0
                      rcases List.mem_cons.1 hC1 with rfl | hC1'
                      · refine ⟨true, fun s => ?_⟩
                        rw [hc, hd]; cases s <;> simpa [hcan] using (by first | exact he0 | exact he1')
                      · rw [List.mem_singleton.1 hC1'] at he1'
                        exact absurd (Finset.map_injective φ.toEmbedding (he0.trans he1'.symm)) hc01_disj
      -- Build the isomorphism `φ2 : Perm (Fin (2 * n))` between `hFib₁` and `hFib₂`!
      let flip (v : Fin n) : Bool := Classical.choose (hside_iso v)
      have hflip : ∀ (v : Fin n) (s : Bool),
          ((match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []).toFinset).map φ.toEmbedding =
          (match splitNbrTwoB adj2 (φ v) with | some (d0, d1) => if (xor s (flip v)) then d1 else d0 | none => []).toFinset :=
        fun v => Classical.choose_spec (hside_iso v)
      let φ2Fun : Fin (2 * n) → Fin (2 * n) := fun a =>
        let v : Fin n := ⟨a.1 / 2, by omega⟩
        let s : Bool := a.1 % 2 == 1
        ⟨2 * (φ v).1 + if xor s (flip v) then 1 else 0, by
          have := (φ v).2; split_ifs <;> omega⟩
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
          by_cases ha1 : a.1 % 2 = 1 <;> by_cases hb1 : b.1 % 2 = 1 <;> simp_all
        exact Fin.ext (by omega)
      let φ2 : Perm (Fin (2 * n)) :=
        Equiv.ofBijective φ2Fun ((Fintype.bijective_iff_injective_and_card _).2 ⟨hφ2_inj, rfl⟩)
      -- `φ2` is a graph isomorphism from `hFib₁` to `hFib₂`!
      let getSide1 := fun (v : Fin n) (s : Bool) => match splitNbrTwoB adj1 v with | some (c0, c1) => if s then c1 else c0 | none => []
      let getSide2 := fun (v : Fin n) (s : Bool) => match splitNbrTwoB adj2 v with | some (d0, d1) => if s then d1 else d0 | none => []
      let hFib1 : GraphData := mkFibGraph n adj1
      let hFib2 : GraphData := mkFibGraph n adj2
      have hFib_iso : ∀ a b : Fin (2 * n), hFib2.adj (φ2 a) (φ2 b) = hFib1.adj a b := fun a b => by
        have hdiv : ∀ x : Fin (2 * n), (⟨(φ2 x).1 / 2, by omega⟩ : Fin n) = φ ⟨x.1 / 2, by omega⟩ := fun x => by
          apply Fin.ext; dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]; split_ifs <;> omega
        have hmod : ∀ x : Fin (2 * n), ((φ2 x).1 % 2 == 1) = xor (x.1 % 2 == 1) (flip ⟨x.1 / 2, by omega⟩) := fun x => by
          dsimp only [φ2, Equiv.ofBijective_apply, φ2Fun]
          cases h : xor (x.1 % 2 == 1) (flip ⟨x.1 / 2, by omega⟩) <;> simp
        have hmem_iff : ∀ (u w : Fin n) (s : Bool),
            (φ w ∈ getSide2 (φ u) (xor s (flip u))) ↔ (w ∈ getSide1 u s) := fun u w s => by
          have := congrArg (φ w ∈ ·) (hflip u s)
          simpa [getSide1, getSide2, Finset.mem_map, List.mem_toFinset] using this.symm
        rw [Bool.eq_iff_iff]
        dsimp only [hFib1, hFib2, mkFibGraph]
        simp only [hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq]
        exact and_congr (hmem_iff _ _ _) (hmem_iff _ _ _)
      -- Therefore `fibs1` maps bijectively onto `fibs2` via `T ↦ T.map φ`!
      set fibs1 := mkFibs n adj1
      set fibs2 := mkFibs n adj2
      have hfib_push : ∀ s1 ∈ fibs1, ∃ s2 ∈ fibs2, s1.toFinset.map φ.toEmbedding = s2.toFinset := by
        intro s1 hs1; dsimp only [fibs1, mkFibs] at hs1; rw [List.mem_eraseDups, List.mem_map] at hs1
        obtain ⟨K1, hK1, rfl⟩ := hs1
        obtain ⟨K2, hK2, hKeq⟩ := graphIso_components (G₁ := hFib1) (G₂ := hFib2) rfl rfl φ2 hFib_iso K1 hK1
        have hKeq_fwd : ∀ a ∈ K1, φ2 a ∈ K2 := by
          intro a ha
          obtain ⟨b, hb, hba⟩ := List.mem_map.1 (List.mem_toFinset.1
            ((Finset.ext_iff.1 hKeq (φ2 a)).1 (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩))))
          exact (Fin.ext (by simpa using congrArg Fin.val hba)) ▸ hb
        have hKeq_bwd : ∀ b ∈ K2, ∃ a ∈ K1, φ2 a = b := by
          intro b hb
          obtain ⟨a, ha, hab⟩ := List.mem_map.1 (List.mem_toFinset.1
            ((Finset.ext_iff.1 hKeq b).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩))))
          exact ⟨a, ha, by dsimp only [hFib1, hFib2, mkFibGraph] at hab ⊢; exact hab⟩
        refine ⟨canonFinList (K2.map fun idx => ⟨idx.1 / 2, by have := idx.2; dsimp only [hFib2, mkFibGraph] at this; omega⟩),
          by dsimp only [fibs2, mkFibs]; exact List.mem_eraseDups.2 (List.mem_map_of_mem hK2), ?_⟩
        ext w; obtain ⟨u, rfl⟩ := φ.surjective w
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
          canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, hau⟩
          have ha2 : φ2 a ∈ K2 := hKeq_fwd a ha
          refine ⟨φ2 a, ha2, ?_⟩
          apply Fin.ext
          change (2 * (φ ⟨a.1 / 2, _⟩).1 + if xor (a.1 % 2 == 1) (flip ⟨a.1 / 2, _⟩) then 1 else 0) / 2 = (φ u).1
          rw [hau]; split_ifs <;> omega
        · rintro ⟨b, hb, hbu⟩
          obtain ⟨a, ha, rfl⟩ := hKeq_bwd b hb
          refine ⟨a, ha, φ.injective ?_⟩
          rw [← hbu]; apply Fin.ext
          change (φ ⟨a.1 / 2, _⟩).1 = (2 * (φ ⟨a.1 / 2, _⟩).1 + if xor (a.1 % 2 == 1) (flip ⟨a.1 / 2, _⟩) then 1 else 0) / 2
          split_ifs <;> omega
      have hfib_pull : ∀ s2 ∈ fibs2, ∃ s1 ∈ fibs1, s1.toFinset.map φ.toEmbedding = s2.toFinset := by
        intro s2 hs2; dsimp only [fibs2, mkFibs] at hs2; rw [List.mem_eraseDups, List.mem_map] at hs2
        obtain ⟨K2, hK2, rfl⟩ := hs2
        have hFib_inv : ∀ a b : Fin (2 * n), hFib1.adj (φ2.symm a) (φ2.symm b) = hFib2.adj a b := fun a b => by
          simpa using (hFib_iso (φ2.symm a) (φ2.symm b)).symm
        obtain ⟨K1, hK1, hKeq⟩ := graphIso_components (G₁ := hFib2) (G₂ := hFib1) rfl rfl φ2.symm hFib_inv K2 hK2
        have hKeq_fwd : ∀ b ∈ K2, φ2.symm b ∈ K1 := by
          intro b hb
          obtain ⟨a, ha, hab⟩ := List.mem_map.1 (List.mem_toFinset.1
            ((Finset.ext_iff.1 hKeq (φ2.symm b)).1 (List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb, rfl⟩))))
          exact (Fin.ext (by simpa using congrArg Fin.val hab)) ▸ ha
        have hKeq_bwd : ∀ a ∈ K1, ∃ b ∈ K2, φ2.symm b = a := by
          intro a ha
          obtain ⟨b, hb, hba⟩ := List.mem_map.1 (List.mem_toFinset.1
            ((Finset.ext_iff.1 hKeq a).2 (List.mem_toFinset.2 (List.mem_map.2 ⟨a, ha, rfl⟩))))
          exact ⟨b, hb, by dsimp only [hFib1, hFib2, mkFibGraph] at hba ⊢; exact hba⟩
        refine ⟨canonFinList (K1.map fun idx => ⟨idx.1 / 2, by have := idx.2; dsimp only [hFib1, mkFibGraph] at this; omega⟩),
          by dsimp only [fibs1, mkFibs]; exact List.mem_eraseDups.2 (List.mem_map_of_mem hK1), ?_⟩
        ext w; obtain ⟨u, rfl⟩ := φ.surjective w
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq, exists_eq_right,
          canonFinList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, List.mem_map]
        constructor
        · rintro ⟨a, ha, hau⟩
          obtain ⟨b, hb, rfl⟩ := hKeq_bwd a ha
          refine ⟨b, hb, ?_⟩
          have hba : φ2 (φ2.symm b) = b := φ2.apply_symm_apply b
          rw [← hba]; apply Fin.ext
          change (2 * (φ ⟨(φ2.symm b).1 / 2, _⟩).1 + if xor ((φ2.symm b).1 % 2 == 1) (flip ⟨(φ2.symm b).1 / 2, _⟩) then 1 else 0) / 2 = (φ u).1
          rw [hau]; split_ifs <;> omega
        · rintro ⟨b, hb, hbu⟩
          have hb1 : φ2.symm b ∈ K1 := hKeq_fwd b hb
          refine ⟨φ2.symm b, hb1, φ.injective ?_⟩
          rw [← hbu]
          have hba : φ2 (φ2.symm b) = b := φ2.apply_symm_apply b
          conv_rhs => rw [← hba]
          apply Fin.ext
          change (φ ⟨(φ2.symm b).1 / 2, _⟩).1 = (2 * (φ ⟨(φ2.symm b).1 / 2, _⟩).1 + if xor ((φ2.symm b).1 % 2 == 1) (flip ⟨(φ2.symm b).1 / 2, _⟩) then 1 else 0) / 2
          split_ifs <;> omega
      -- Deduce bijection `eF : Fin fibs1.length ≃ Fin fibs2.length` preserving `bAdj`, hence the unique bipartition!
      have hfib_inj : ∀ (L : List (List (Fin n))), L.Nodup → (∀ s ∈ L, canonFinList s = s) →
          Function.Injective fun i : Fin L.length => (L[i.1]'i.2).toFinset := fun L hnd hcan i j hij => by
        have heq : L[i.1]'i.2 = L[j.1]'j.2 := by
          rw [← hcan _ (List.getElem_mem i.2), ← hcan _ (List.getElem_mem j.2)]
          simp only [canonFinList]; congr 1; funext x
          have := congrArg (x ∈ ·) hij; simpa [List.mem_toFinset] using this
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 heq)
      have hcan_fibs : ∀ (fibs : List (List (Fin n))) (G : GraphData) (hG : G.N = 2 * n),
          fibs = ((graphComponents G).map fun K => canonFinList (K.map fun idx => (⟨idx.1 / 2, by have := idx.2; omega⟩ : Fin n))).eraseDups →
          ∀ s ∈ fibs, canonFinList s = s := fun fibs G _ hf s hs => by
        rw [hf, List.mem_eraseDups, List.mem_map] at hs
        obtain ⟨K, -, rfl⟩ := hs; simp [canonFinList]
      have hf1_inj := hfib_inj fibs1 (g3_nodup_eraseDups _ _ le_rfl) (hcan_fibs fibs1 hFib1 rfl rfl)
      have hf2_inj := hfib_inj fibs2 (g3_nodup_eraseDups _ _ le_rfl) (hcan_fibs fibs2 hFib2 rfl rfl)
      have heF_ex : ∀ i : Fin fibs1.length, ∃ j : Fin fibs2.length,
          (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[j.1]'j.2).toFinset := fun i => by
        obtain ⟨s2, hs2, hset⟩ := hfib_push _ (List.getElem_mem i.2)
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs2
        exact ⟨⟨j, hj⟩, hset⟩
      have heF_inv_ex : ∀ j : Fin fibs2.length, ∃ i : Fin fibs1.length,
          (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[j.1]'j.2).toFinset := fun j => by
        obtain ⟨s1, hs1, hset⟩ := hfib_pull _ (List.getElem_mem j.2)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs1
        exact ⟨⟨i, hi⟩, hset⟩
      let eF : Fin fibs1.length ≃ Fin fibs2.length :=
        { toFun := fun i => Classical.choose (heF_ex i)
          invFun := fun j => Classical.choose (heF_inv_ex j)
          left_inv := fun i => hf1_inj (Finset.map_injective φ.toEmbedding
            ((Classical.choose_spec (heF_inv_ex (Classical.choose (heF_ex i)))).trans
              (Classical.choose_spec (heF_ex i)).symm))
          right_inv := fun j => hf2_inj ((Classical.choose_spec (heF_ex (Classical.choose (heF_inv_ex j)))).symm.trans
            (Classical.choose_spec (heF_inv_ex j))) }
      have heF_set : ∀ i, (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding = (fibs2[(eF i).1]'(eF i).2).toFinset :=
        fun i => Classical.choose_spec (heF_ex i)
      -- Unpack `isConnectedBipartiteB` on both sides
      set bAdj1 : CompGraph fibs1.length := mkBAdj n adj1
      set bAdj2 : CompGraph fibs2.length := mkBAdj n adj2
      have hbAdj_iso : ∀ i j : Fin fibs1.length, bAdj2.adj (eF i) (eF j) = bAdj1.adj i j := fun i j => by
        rw [Bool.eq_iff_iff]
        simp only [bAdj1, bAdj2, mkBAdj, interFinList, Bool.and_eq_true, bne_iff_ne, ne_eq,
          Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem, List.mem_filter,
          decide_eq_true_eq, eF.injective.ne_iff]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨w, hw1, hw2⟩
          have hw1' : w ∈ (fibs1[i.1]'i.2).toFinset.map φ.toEmbedding := by rw [heF_set i]; exact List.mem_toFinset.2 hw1
          have hw2' : w ∈ (fibs1[j.1]'j.2).toFinset.map φ.toEmbedding := by rw [heF_set j]; exact List.mem_toFinset.2 hw2
          obtain ⟨x, hx1, rfl⟩ := Finset.mem_map.1 hw1'
          obtain ⟨y, hy2, hxy⟩ := Finset.mem_map.1 hw2'
          exact ⟨x, List.mem_toFinset.1 hx1, List.mem_toFinset.1 (φ.injective hxy ▸ hy2)⟩
        · rintro ⟨x, hx1, hx2⟩
          refine ⟨φ x, ?_, ?_⟩
          · exact List.mem_toFinset.1 (heF_set i ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx1, rfl⟩)
          · exact List.mem_toFinset.1 (heF_set j ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hx2, rfl⟩)
      unfold extractFibersFromBAdj at he1 he2
      rcases hbp1 : isConnectedBipartiteB bAdj1 with _ | ⟨s1₁, s2₁⟩
      · rw [hbp1] at he1; cases he1
      · rcases hbp2 : isConnectedBipartiteB bAdj2 with _ | ⟨s1₂, s2₂⟩
        · rw [hbp2] at he2; cases he2
        · rw [hbp1] at he1; rw [hbp2] at he2; dsimp only at he1 he2
          have hseq1 : s1₁.length = s2₁.length := by by_contra h; rw [dite_eq_right h] at he1; cases he1
          rw [dite_eq_left hseq1] at he1
          have hnk1 : 0 < s1₁.length := by by_contra h; rw [dite_eq_right h] at he1; cases he1
          rw [dite_eq_left hnk1] at he1
          have hseq2 : s1₂.length = s2₂.length := by by_contra h; rw [dite_eq_right h] at he2; cases he2
          rw [dite_eq_left hseq2] at he2
          have hnk2 : 0 < s1₂.length := by by_contra h; rw [dite_eq_right h] at he2; cases he2
          rw [dite_eq_left hnk2] at he2
          obtain ⟨rfl⟩ := Option.some.inj he1; obtain ⟨rfl⟩ := Option.some.inj he2
          -- Connected bipartite graphs have a UNIQUE 2-coloring up to swap!
          have hbip_prop : ∀ {N : ℕ} {G : CompGraph N} {s1 s2 : List (Fin N)},
              isConnectedBipartiteB G = some (s1, s2) →
              s1.Nodup ∧ s2.Nodup ∧ (∀ x : Fin N, x ∈ s1 ↔ x ∉ s2) ∧
              (∀ x y : Fin N, G.adj x y = true → x ≠ y → ((x ∈ s1 ∧ y ∈ s2) ∨ (x ∈ s2 ∧ y ∈ s1))) ∧
              (⟨N, G.adj⟩ : GraphData).toGraph.Connected := by
            intro N G s1 s2 hbp
            unfold isConnectedBipartiteB at hbp
            have hN : 0 < N := by by_contra h; rw [dite_eq_right h] at hbp; cases hbp
            rw [dite_eq_left hN] at hbp; dsimp only at hbp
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
                  · rcases hx1 with hx1 | ⟨x1, hx10, hx1x, hadj1⟩
                    · exact (h1 x hx1).trans (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hadj⟩)
                    · exact ((h0 x1 hx10).trans (SimpleGraph.Adj.reachable ⟨hx1x, Or.inl hadj1⟩)).trans
                        (SimpleGraph.Adj.reachable ⟨hxy, Or.inl hadj⟩)
                exact ih _ _ hc0' hc1' ((List.nodup_finRange N).filter _) ((List.nodup_finRange N).filter _)
            rcases hres : isConnectedBipartiteB.loop G N [v₀] [] with ⟨c0, c1⟩
            rw [hres] at hbp; dsimp only at hbp
            have hsome_b : ∀ {α : Type} {b : Bool} {x y : α}, (if b = true then some x else none) = some y → b = true ∧ x = y := by
              intro _ b _ _ h; cases b <;> [cases h; exact ⟨rfl, Option.some.inj h⟩]
            obtain ⟨hok, hpair⟩ := hsome_b hbp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair.symm
            have hinv := hloop_inv N [v₀] [] (fun x hx => by rw [List.mem_singleton.1 hx])
              (fun _ hx => by cases hx) (List.nodup_singleton v₀) List.nodup_nil
            rw [hres] at hinv
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_finRange,
              true_implies, Bool.or_eq_true, decide_eq_true_eq,
              beq_iff_eq, Bool.eq_false_iff] at hok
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
          obtain ⟨hnd11, hnd21, hpart1, hcol1, hconn1⟩ := hbip_prop hbp1
          obtain ⟨hnd12, hnd22, hpart2, hcol2, _⟩ := hbip_prop hbp2
          let x0 : Fin fibs1.length := s1₁[0]'hnk1
          have hx0_mem : x0 ∈ s1₁ := List.getElem_mem hnk1
          let sw : Bool := decide (eF x0 ∈ s2₂)
          have hcolor_match : ∀ x : Fin fibs1.length,
              (x ∈ s1₁ ↔ if sw then eF x ∈ s2₂ else eF x ∈ s1₂) := by
            intro x
            have hreach := hconn1.preconnected x0 x
            obtain ⟨w⟩ := hreach
            have hwalk : ∀ {a b : Fin fibs1.length}, (⟨fibs1.length, bAdj1.adj⟩ : GraphData).toGraph.Walk a b →
                (a ∈ s1₁ ↔ if sw then eF a ∈ s2₂ else eF a ∈ s1₂) →
                (b ∈ s1₁ ↔ if sw then eF b ∈ s2₂ else eF b ∈ s1₂) := by
              intro a b p; induction p with
              | nil => exact id
              | cons hadj p ih =>
                rename_i u v w'
                intro hu; apply ih
                have huv1 : bAdj1.adj u v = true := by
                  simp only [GraphData.toGraph] at hadj
                  rcases hadj.2 with h | h
                  · exact h
                  · have : bAdj1.adj v u = bAdj1.adj u v := by
                      rw [Bool.eq_iff_iff]
                      simp only [bAdj1, mkBAdj, interFinList, Bool.and_eq_true, bne_iff_ne,
                        ne_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, g3_ne_nil_iff_exists_mem,
                        List.mem_filter, decide_eq_true_eq]
                      exact and_congr ne_comm (exists_congr fun _ => and_comm)
                    rwa [← this]
                have huv2 : bAdj2.adj (eF u) (eF v) = true := by rw [hbAdj_iso]; exact huv1
                have h1 := hcol1 u v huv1 hadj.1; have h2 := hcol2 (eF u) (eF v) huv2 (eF.injective.ne hadj.1)
                have hp1u := hpart1 u; have hp1v := hpart1 v
                have hp2u := hpart2 (eF u); have hp2v := hpart2 (eF v)
                cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hu ⊢
                · constructor
                  · intro hv1
                    rcases h1 with ⟨hu1, hv2⟩ | ⟨hu2, _⟩
                    · exact absurd hv2 ((hp1v).1 hv1)
                    · have hu_not1 : u ∉ s1₁ := fun h => (hp1u.1 h) hu2
                      have heu_not1 : eF u ∉ s1₂ := fun h => hu_not1 (hu.2 h)
                      rcases h2 with ⟨heu1, _⟩ | ⟨_, hev1⟩
                      · exact absurd heu1 heu_not1
                      · exact hev1
                  · intro hev1
                    rcases h2 with ⟨_, hev2⟩ | ⟨heu2, _⟩
                    · exact absurd hev2 (hp2v.1 hev1)
                    · have heu_not1 : eF u ∉ s1₂ := fun h => (hp2u.1 h) heu2
                      have hu_not1 : u ∉ s1₁ := fun h => heu_not1 (hu.1 h)
                      rcases h1 with ⟨hu1, _⟩ | ⟨_, hv1⟩
                      · exact absurd hu1 hu_not1
                      · exact hv1
                · constructor
                  · intro hv1
                    rcases h1 with ⟨hu1, hv2⟩ | ⟨hu2, _⟩
                    · exact absurd hv2 (hp1v.1 hv1)
                    · have hu_not1 : u ∉ s1₁ := fun h => (hp1u.1 h) hu2
                      have heu_not2 : eF u ∉ s2₂ := fun h => hu_not1 (hu.2 h)
                      rcases h2 with ⟨_, hev2⟩ | ⟨heu2, _⟩
                      · exact hev2
                      · exact absurd heu2 heu_not2
                  · intro hev2
                    rcases h2 with ⟨heu1, _⟩ | ⟨_, hev1⟩
                    · have heu_not2 : eF u ∉ s2₂ := hp2u.1 heu1
                      have hu_not1 : u ∉ s1₁ := fun h => heu_not2 (hu.1 h)
                      rcases h1 with ⟨hu1, _⟩ | ⟨_, hv1⟩
                      · exact absurd hu1 hu_not1
                      · exact hv1
                    · exact absurd hev2 (hp2v.1 hev1)
            refine hwalk w ?_
            simp only [sw, hx0_mem, true_iff]
            by_cases h0 : eF x0 ∈ s2₂
            · simp [h0]
            · simp [h0, (hpart2 (eF x0)).2 h0]
          have hcolor_match2 : ∀ x : Fin fibs1.length,
              (x ∈ s2₁ ↔ if sw then eF x ∈ s1₂ else eF x ∈ s2₂) := fun x => by
            have hm := hcolor_match x; have hp1 := hpart1 x; have hp2 := hpart2 (eF x)
            cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hm ⊢
            · exact ⟨fun h2 => by by_contra h; exact hp1.1 (hm.2 (hp2.2 h)) h2,
                fun h2 => by by_contra h; exact hp2.1 (hm.1 (hp1.2 h)) h2⟩
            · exact ⟨fun h2 => hp2.2 (fun h => hp1.1 (hm.2 h) h2),
                fun h1 => by by_contra h; exact hp2.1 h1 (hm.1 (hp1.2 h))⟩
          have hbuild : ∀ (la : List (Fin fibs1.length)) (lb : List (Fin fibs2.length)),
              la.Nodup → lb.Nodup → (∀ x, x ∈ la ↔ eF x ∈ lb) →
              ∃ e : Fin la.length ≃ Fin lb.length, ∀ i : Fin la.length,
                (fibs1[(la[i.1]'i.2).1]'(la[i.1]'i.2).2).toFinset.map φ.toEmbedding =
                  (fibs2[(lb[(e i).1]'(e i).2).1]'(lb[(e i).1]'(e i).2).2).toFinset := by
            intro la lb hnda hndb hiff
            have hf : ∀ i : Fin la.length, ∃ j : Fin lb.length, lb[j.1]'j.2 = eF (la[i.1]'i.2) := fun i => by
              obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.1 ((hiff _).1 (List.getElem_mem i.2))
              exact ⟨⟨j, hj⟩, heq⟩
            have hg : ∀ j : Fin lb.length, ∃ i : Fin la.length, eF (la[i.1]'i.2) = lb[j.1]'j.2 := fun j => by
              obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 ((hiff (eF.symm (lb[j.1]'j.2))).2 (by simp))
              exact ⟨⟨i, hi⟩, by rw [heq, eF.apply_symm_apply]⟩
            let e : Fin la.length ≃ Fin lb.length :=
              { toFun := fun i => Classical.choose (hf i)
                invFun := fun j => Classical.choose (hg j)
                left_inv := fun i => Fin.ext ((List.Nodup.getElem_inj_iff hnda).1 (eF.injective
                  ((Classical.choose_spec (hg (Classical.choose (hf i)))).trans (Classical.choose_spec (hf i)))))
                right_inv := fun j => Fin.ext ((List.Nodup.getElem_inj_iff hndb).1
                  ((Classical.choose_spec (hf (Classical.choose (hg j)))).trans (Classical.choose_spec (hg j)))) }
            refine ⟨e, fun i => ?_⟩
            have hget : lb[(e i).1]'(e i).2 = eF (la[i.1]'i.2) := Classical.choose_spec (hf i)
            rw [hget]; exact heF_set _
          have hadj_of_sets : ∀ {N1 N2 : ℕ} {A1 : Fin N1 → List (Fin n)} {A2 : Fin N2 → List (Fin n)}
              (e : Fin N1 ≃ Fin N2),
              (∀ i, (A1 i).toFinset.map φ.toEmbedding = (A2 (e i)).toFinset) →
              ∀ i j, ((e i != e j) && (A2 (e i)).any fun v => (A2 (e j)).any fun w => adj2 v w) =
                ((i != j) && (A1 i).any fun v => (A1 j).any fun w => adj1 v w) := by
            intro N1 N2 A1 A2 e hA i j
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
              e.injective.ne_iff]
            refine and_congr_right fun _ => ⟨?_, ?_⟩
            · rintro ⟨v2, hv2, w2, hw2, hadj⟩
              obtain ⟨v1, hv1, rfl⟩ := Finset.mem_map.1 (hA i ▸ List.mem_toFinset.2 hv2)
              obtain ⟨w1, hw1, rfl⟩ := Finset.mem_map.1 (hA j ▸ List.mem_toFinset.2 hw2)
              dsimp only [Equiv.coe_toEmbedding] at hadj; rw [hadj_iso] at hadj
              exact ⟨v1, List.mem_toFinset.1 hv1, w1, List.mem_toFinset.1 hw1, hadj⟩
            · rintro ⟨v1, hv1, w1, hw1, hadj⟩
              exact ⟨φ v1, List.mem_toFinset.1 (hA i ▸ Finset.mem_map.2 ⟨v1, List.mem_toFinset.2 hv1, rfl⟩),
                φ w1, List.mem_toFinset.1 (hA j ▸ Finset.mem_map.2 ⟨w1, List.mem_toFinset.2 hw1, rfl⟩),
                by rwa [hadj_iso]⟩
          cases hsw : sw
          · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hcolor_match hcolor_match2
            obtain ⟨e1, he1s⟩ := hbuild s1₁ s1₂ hnd11 hnd12 hcolor_match
            obtain ⟨e2', he2s'⟩ := hbuild s2₁ s2₂ hnd21 hnd22 hcolor_match2
            let e2 : Fin s1₁.length ≃ Fin s1₂.length := (finCongr hseq1).trans (e2'.trans (finCongr hseq2).symm)
            have he2s : ∀ i, (fibs1[(s2₁[i.1]'(hseq1 ▸ i.2)).1]'(s2₁[i.1]'(hseq1 ▸ i.2)).2).toFinset.map φ.toEmbedding =
                (fibs2[(s2₂[(e2 i).1]'(hseq2 ▸ (e2 i).2)).1]'(s2₂[(e2 i).1]'(hseq2 ▸ (e2 i).2)).2).toFinset := fun i => by
              have h := he2s' (Fin.cast hseq1 i); simpa [e2] using h
            exact ⟨false, e1, e2, he1s, he2s,
              hadj_of_sets (A1 := fun i : Fin s1₁.length => fibs1[(s1₁[i.1]'i.2).1]'(s1₁[i.1]'i.2).2)
                (A2 := fun i : Fin s1₂.length => fibs2[(s1₂[i.1]'i.2).1]'(s1₂[i.1]'i.2).2) e1 he1s,
              hadj_of_sets (A1 := fun i : Fin s1₁.length => fibs1[(s2₁[i.1]'(hseq1 ▸ i.2)).1]'(s2₁[i.1]'(hseq1 ▸ i.2)).2)
                (A2 := fun i : Fin s1₂.length => fibs2[(s2₂[i.1]'(hseq2 ▸ i.2)).1]'(s2₂[i.1]'(hseq2 ▸ i.2)).2) e2 he2s⟩
          · simp only [hsw, ↓reduceIte] at hcolor_match hcolor_match2
            obtain ⟨e1', he1s'⟩ := hbuild s1₁ s2₂ hnd11 hnd22 hcolor_match
            obtain ⟨e2', he2s'⟩ := hbuild s2₁ s1₂ hnd21 hnd12 hcolor_match2
            let e1 : Fin s1₁.length ≃ Fin s1₂.length := e1'.trans (finCongr hseq2).symm
            let e2 : Fin s1₁.length ≃ Fin s1₂.length := (finCongr hseq1).trans e2'
            have h1s : ∀ i, (fibs1[(s1₁[i.1]'i.2).1]'(s1₁[i.1]'i.2).2).toFinset.map φ.toEmbedding =
                (fibs2[(s2₂[(e1 i).1]'(hseq2 ▸ (e1 i).2)).1]'(s2₂[(e1 i).1]'(hseq2 ▸ (e1 i).2)).2).toFinset := fun i => by
              simpa [e1] using he1s' i
            have h2s : ∀ i, (fibs1[(s2₁[i.1]'(hseq1 ▸ i.2)).1]'(s2₁[i.1]'(hseq1 ▸ i.2)).2).toFinset.map φ.toEmbedding =
                (fibs2[(s1₂[(e2 i).1]'(e2 i).2).1]'(s1₂[(e2 i).1]'(e2 i).2).2).toFinset := fun i => by
              simpa [e2] using he2s' (Fin.cast hseq1 i)
            exact ⟨true, e1, e2, h1s, h2s,
              hadj_of_sets (A1 := fun i : Fin s1₁.length => fibs1[(s1₁[i.1]'i.2).1]'(s1₁[i.1]'i.2).2)
                (A2 := fun i : Fin s1₂.length => fibs2[(s2₂[i.1]'(hseq2 ▸ i.2)).1]'(s2₂[i.1]'(hseq2 ▸ i.2)).2) e1 h1s,
              hadj_of_sets (A1 := fun i : Fin s1₁.length => fibs1[(s2₁[i.1]'(hseq1 ▸ i.2)).1]'(s2₁[i.1]'(hseq1 ▸ i.2)).2)
                (A2 := fun i : Fin s1₂.length => fibs2[(s1₂[i.1]'i.2).1]'(s1₂[i.1]'i.2).2) e2 h2s⟩

set_option maxHeartbeats 600000 in
/-- Full graph-isomorphism equivariance of `flagKExtractPure`: any graph isomorphism `φ : Perm (Fin n)`
between `Γ₁` and `Γ₂` induces an equality `D₁.M = D₂.M` and a permutation `σ : Fin (2 * D₁.M) ≃ Fin (2 * D₂.M)`
mapping `D₁.B_all` via `φ` onto `D₂.B_all` (preserving `{PG, PG^*}` and `incPG`). -/
theorem flagKExtractPure_equivariant {n : ℕ} {Γ₁ Γ₂ : GraphData} (h1 : Γ₁.N = n) (h2 : Γ₂.N = n)
    (φ : Perm (Fin n))
    (hiso : ∀ u v : Fin n, Γ₂.adj (Fin.cast h2.symm (φ u)) (Fin.cast h2.symm (φ v)) =
      Γ₁.adj (Fin.cast h1.symm u) (Fin.cast h1.symm v))
    {D₁ D₂ : FlagKData n}
    (hD1 : flagKExtractPure n Γ₁ = some D₁) (hD2 : flagKExtractPure n Γ₂ = some D₂) :
    ∃ (_hM : D₁.M = D₂.M) (sw : Bool) (e1 e2 : Fin D₁.M ≃ Fin D₂.M),
      (∀ P : Fin D₁.M, (D₁.B_all (inl2M D₁.M P)).toFinset.map φ.toEmbedding =
        (D₂.B_all (if sw then inr2M D₂.M (e1 P) else inl2M D₂.M (e1 P))).toFinset) ∧
      (∀ Q : Fin D₁.M, (D₁.B_all (inr2M D₁.M Q)).toFinset.map φ.toEmbedding =
        (D₂.B_all (if sw then inl2M D₂.M (e2 Q) else inr2M D₂.M (e2 Q))).toFinset) ∧
      (∀ P Q : Fin D₁.M,
        (if sw then D₂.incPG (e2 Q) (e1 P) else D₂.incPG (e1 P) (e2 Q)) = D₁.incPG P Q) := by
  classical
  unfold flagKExtractPure at hD1 hD2
  rcases hef1 : extractFibersPure n Γ₁ with _ | ⟨NK₁, F1₁, F2₁, G1₁, G2₁⟩
  · rw [hef1] at hD1; cases hD1
  · rcases hef2 : extractFibersPure n Γ₂ with _ | ⟨NK₂, F1₂, F2₂, G1₂, G2₂⟩
    · rw [hef2] at hD2; cases hD2
    · rw [hef1] at hD1; rw [hef2] at hD2; dsimp only at hD1 hD2
      obtain ⟨sw, ef1, ef2, hfibs⟩ := extractFibersPure_equivariant h1 h2 φ hiso hef1 hef2
      have hNK_eq : NK₁ = NK₂ := by simpa using Fintype.card_congr ef1
      subst hNK_eq
      -- Extract `pts?` matching `(e1, e2)` for both `k = 1` (complete) and `k ≥ 2` (strict grassDescent)
      have hsym_G : ∀ {NK : ℕ} (F : Fin NK → List (Fin n)) (adj : Fin n → Fin n → Bool),
          (∀ u v, adj u v = adj v u) →
          ∀ i j : Fin NK, (i != j && (F i).any fun v => (F j).any fun w => adj v w) =
            (j != i && (F j).any fun v => (F i).any fun w => adj v w) := fun F adj ha i j => by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true]
        exact and_congr ne_comm ⟨fun ⟨v, hv, w, hw, h⟩ => ⟨w, hw, v, hv, by rwa [ha]⟩,
          fun ⟨w, hw, v, hv, h⟩ => ⟨v, hv, w, hw, by rwa [ha]⟩⟩
      have hG11_sym : ∀ i j, G1₁.adj i j = G1₁.adj j i := by
        unfold extractFibersPure at hef1; rw [dite_eq_left h1] at hef1
        split at hef1
        · dsimp only at hef1; split at hef1
          · cases hef1
          · cases hbp : isConnectedBipartiteB _ with
            | none => rw [hbp] at hef1; cases hef1
            | some p =>
              rw [hbp] at hef1; dsimp only at hef1
              split_ifs at hef1 with hseq hnk
              have h := Option.some.inj hef1; cases h
              exact hsym_G _ _ fun u v => by rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true]; tauto
        · cases hef1
      have hG21_sym : ∀ i j, G2₁.adj i j = G2₁.adj j i := by
        unfold extractFibersPure at hef1; rw [dite_eq_left h1] at hef1
        split at hef1
        · dsimp only at hef1; split at hef1
          · cases hef1
          · cases hbp : isConnectedBipartiteB _ with
            | none => rw [hbp] at hef1; cases hef1
            | some p =>
              rw [hbp] at hef1; dsimp only at hef1
              split_ifs at hef1 with hseq hnk
              have h := Option.some.inj hef1; cases h
              exact hsym_G _ _ fun u v => by rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true]; tauto
        · cases hef1
      -- Helper: complete graph preserved under graph iso
      have hcomp_iso : ∀ {G_a G_b : CompGraph NK₁} (e : Perm (Fin NK₁)),
          (∀ i j, G_b.adj (e i) (e j) = G_a.adj i j) → isCompleteGraphB G_a = isCompleteGraphB G_b := by
        intro G_a G_b e he; rw [Bool.eq_iff_iff]; simp only [isCompleteGraphB, List.all_eq_true, List.mem_finRange,
          true_implies, Bool.or_eq_true, beq_iff_eq]
        exact ⟨fun h u v => by obtain ⟨u0, rfl⟩ := e.surjective u; obtain ⟨v0, rfl⟩ := e.surjective v; rw [he]; exact (h u0 v0).imp (congrArg e) id,
          fun h u v => (h (e u) (e v)).imp (fun hx => e.injective hx) (fun ha => by rwa [he] at ha)⟩
      -- Extract `pts?` directly from `hD1` and `hD2`!
      split at hD1
      · cases hD1
      · rename_i M₁ k₁ B1₁ B2₁ hp1
        split at hD2
        · cases hD2
        · rename_i M₂ k₂ B1₂ B2₂ hp2
          -- Step A: match `B1₁, B2₁` with `B1₂, B2₂` up to `sw` (and record `Nodup` of `B1₁, B1₂`)
          have hF_nd : ∀ {Γ : GraphData} {NK : ℕ} {F1 F2 : Fin NK → List (Fin n)} {G1 G2 : CompGraph NK},
              extractFibersPure n Γ = some ⟨NK, F1, F2, G1, G2⟩ → (∀ i, (F1 i).Nodup) := by
            intro Γ NK F1 F2 G1 G2 hef
            unfold extractFibersPure at hef; split at hef
            · split at hef
              · dsimp only at hef; split at hef
                · cases hef
                · cases hbp : isConnectedBipartiteB _ with
                  | none => rw [hbp] at hef; cases hef
                  | some p =>
                    rw [hbp] at hef; dsimp only at hef; split_ifs at hef
                    obtain ⟨rfl⟩ := Option.some.inj hef
                    intro i
                    have hmem := List.getElem_mem ((p.1[i.1]'i.2).2)
                    rw [List.mem_eraseDups, List.mem_map] at hmem
                    obtain ⟨_, _, hEq⟩ := hmem
                    dsimp only; rw [← hEq]; exact (List.nodup_finRange n).filter _
              · cases hef
            · cases hef
          have hpts_match : ∃ (e1 e2 : Fin M₁ ≃ Fin M₂),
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
            by_cases hc : (isCompleteGraphB G1₁ && isCompleteGraphB G2₁) = true
            · rw [ite_eq_left hc] at hp1; rw [ite_eq_left (hcomp_both ▸ hc)] at hp2
              obtain ⟨rfl⟩ := Option.some.inj hp1; obtain ⟨rfl⟩ := Option.some.inj hp2
              exact ⟨ef1, ef2, hF_nd hef1, hF_nd hef2,
                by cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfibs ⊢ <;> exact ⟨hfibs.1, hfibs.2.1⟩⟩
            · rw [ite_eq_right hc] at hp1; rw [ite_eq_right (hcomp_both ▸ hc)] at hp2
              split_ifs at hp1 with hsg1
              split_ifs at hp2 with hsg2
              simp only [Bool.and_eq_true] at hsg1 hsg2
              rcases hg11 : grassDescent G1₁ with _ | ⟨q11, M11, l11, p11⟩
              · rw [hg11] at hp1; cases hp1
              · rcases hg21 : grassDescent G2₁ with _ | ⟨q21, M21, l21, p21⟩
                · rw [hg11, hg21] at hp1; cases hp1
                · rcases hg12 : grassDescent G1₂ with _ | ⟨q12, M12, l12, p12⟩
                  · rw [hg12] at hp2; cases hp2
                  · rcases hg22 : grassDescent G2₂ with _ | ⟨q22, M22, l22, p22⟩
                    · rw [hg12, hg22] at hp2; cases hp2
                    · rw [hg11, hg21] at hp1; rw [hg12, hg22] at hp2; dsimp only at hp1 hp2
                      rcases hv11 : verifyGrassB G1₁ q11 M11 l11 p11 with _ | ⟨d11, k11⟩
                      · rw [hv11] at hp1; cases hp1
                      · rcases hv21 : verifyGrassB G2₁ q21 M21 l21 p21 with _ | ⟨d21, k21⟩
                        · rw [hv11, hv21] at hp1; cases hp1
                        · rcases hv12 : verifyGrassB G1₂ q12 M12 l12 p12 with _ | ⟨d12, k12⟩
                          · rw [hv12] at hp2; cases hp2
                          · rcases hv22 : verifyGrassB G2₂ q22 M22 l22 p22 with _ | ⟨d22, k22⟩
                            · rw [hv12, hv22] at hp2; cases hp2
                            · rw [hv11, hv21] at hp1; rw [hv12, hv22] at hp2; dsimp only at hp1 hp2
                              split_ifs at hp1 with heq1
                              split_ifs at hp2 with heq2
                              obtain ⟨rfl⟩ := Option.some.inj hp1; obtain ⟨rfl⟩ := Option.some.inj hp2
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
                                      have h := congrArg (eP P ∈ ·) (hP u)
                                      exact List.mem_toFinset.1 (h.mp (Finset.mem_map.2 ⟨P, List.mem_toFinset.2 hPu, rfl⟩))
                                    rw [ite_eq_left hPu']
                                    exact List.mem_toFinset.1 (hF u ▸ Finset.mem_map.2 ⟨x, List.mem_toFinset.2 hu, rfl⟩)
                                  · rw [ite_eq_right hPu] at hu; cases hu
                                · rintro ⟨w, hw⟩; obtain ⟨u, rfl⟩ := ef.surjective w
                                  by_cases hPw : eP P ∈ pb (ef u)
                                  · rw [ite_eq_left hPw] at hw
                                    refine ⟨u, ?_⟩
                                    have hPu : P ∈ pa u := by
                                      have h := congrArg (eP P ∈ ·) (hP u)
                                      obtain ⟨P', hP', hEq⟩ := Finset.mem_map.1 (h.mpr (List.mem_toFinset.2 hPw))
                                      exact eP.injective hEq ▸ List.mem_toFinset.1 hP'
                                    rw [ite_eq_left hPu]
                                    have h := congrArg (φ x ∈ ·) (hF u)
                                    obtain ⟨x', hx', hEq⟩ := Finset.mem_map.1 (h.mpr (List.mem_toFinset.2 hw))
                                    exact φ.injective hEq ▸ List.mem_toFinset.1 hx'
                                  · rw [ite_eq_right hPw] at hw; cases hw
                              cases sw <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfibs ⊢
                              · obtain ⟨e1, he1p⟩ := strictGrassDescent_equivariant NK₁ G1₁ G1₂ ef1 hG11_sym hfibs.2.2.1 hsg1.1 hsg2.1 hg11 hg12
                                obtain ⟨e2', he2p⟩ := strictGrassDescent_equivariant NK₁ G2₁ G2₂ ef2 hG21_sym hfibs.2.2.2 hsg1.2 hsg2.2 hg21 hg22
                                let e2 : Fin M₁ ≃ Fin M₂ := (finCongr heq1.2.2.2).trans (e2'.trans (finCongr heq2.2.2.2).symm)
                                refine ⟨e1, e2, fun _ => (List.nodup_finRange n).filter _, fun _ => (List.nodup_finRange n).filter _,
                                  hlift ef1 e1 hfibs.1 he1p, fun Q => ?_⟩
                                have h := hlift ef2 e2' hfibs.2.1 he2p (Fin.cast heq1.2.2.2 Q)
                                simpa [e2] using h
                              · obtain ⟨e1', he1p⟩ := strictGrassDescent_equivariant NK₁ G1₁ G2₂ ef1 hG11_sym hfibs.2.2.1 hsg1.1 hsg2.2 hg11 hg22
                                obtain ⟨e2', he2p⟩ := strictGrassDescent_equivariant NK₁ G2₁ G1₂ ef2 hG21_sym hfibs.2.2.2 hsg1.2 hsg2.1 hg21 hg12
                                let e1 : Fin M₁ ≃ Fin M₂ := e1'.trans (finCongr heq2.2.2.2).symm
                                let e2 : Fin M₁ ≃ Fin M₂ := (finCongr heq1.2.2.2).trans e2'
                                refine ⟨e1, e2, fun _ => (List.nodup_finRange n).filter _, fun _ => (List.nodup_finRange n).filter _,
                                  fun P => ?_, fun Q => ?_⟩
                                · simpa [e1] using hlift ef1 e1' hfibs.1 he1p P
                                · simpa [e2] using hlift ef2 e2' hfibs.2.1 he2p (Fin.cast heq1.2.2.2 Q)
          obtain ⟨e1, e2, hB11_nd, hB12_nd, heB⟩ := hpts_match
          have hM_eq : M₁ = M₂ := by simpa using Fintype.card_congr e1
          have hM1 : 0 < M₁ := by by_contra h; rw [dite_eq_right h] at hD1; cases hD1
          rw [dite_eq_left hM1] at hD1
          have h3M1 : 3 * M₁ ≤ n := by by_contra h; rw [ite_eq_right h] at hD1; cases hD1
          rw [ite_eq_left h3M1] at hD1
          have hM2 : 0 < M₂ := by by_contra h; rw [dite_eq_right h] at hD2; cases hD2
          rw [dite_eq_left hM2] at hD2
          have h3M2 : 3 * M₂ ≤ n := by by_contra h; rw [ite_eq_right h] at hD2; cases hD2
          rw [ite_eq_left h3M2] at hD2
          set av1 := (List.finRange M₁).flatMap fun P => (List.finRange M₁).map fun Q => (interFinList (B1₁ P) (B2₁ Q)).length
          set av2 := (List.finRange M₂).flatMap fun P => (List.finRange M₂).map fun Q => (interFinList (B1₂ P) (B2₂ Q)).length
          rcases hv1 : av1.eraseDups with _ | ⟨v1a, rv1⟩
          · rw [hv1] at hD1; cases hD1
          · rcases rv1 with _ | ⟨v2a, rv1'⟩
            · rw [hv1] at hD1; cases hD1
            · cases rv1' with
              | cons _ _ => rw [hv1] at hD1; cases hD1
              | nil =>
                rw [hv1] at hD1; dsimp only at hD1
                rcases hv2 : av2.eraseDups with _ | ⟨v1b, rv2⟩
                · rw [hv2] at hD2; cases hD2
                · rcases rv2 with _ | ⟨v2b, rv2'⟩
                  · rw [hv2] at hD2; cases hD2
                  · cases rv2' with
                    | cons _ _ => rw [hv2] at hD2; cases hD2
                    | nil =>
                      rw [hv2] at hD2; dsimp only at hD2
                      have hopt_ok : ∀ {α : Type} {b : Bool} {x : Option α} {y : α},
                          (if b = true then x else none) = some y → b = true ∧ x = some y := by
                        intro _ b _ _ h; cases b <;> [cases h; exact ⟨rfl, h⟩]
                      obtain ⟨hcnt1, hD1'⟩ := hopt_ok hD1
                      obtain ⟨hcnt2, hD2'⟩ := hopt_ok hD2
                      obtain ⟨hok1, hD1''⟩ := hopt_ok hD1'
                      obtain ⟨hok2, hD2''⟩ := hopt_ok hD2'
                      obtain ⟨rfl⟩ := Option.some.inj hD1''; obtain ⟨rfl⟩ := Option.some.inj hD2''
                      have hinter_card : ∀ (L1 L2 : List (Fin n)), L1.Nodup →
                          (interFinList L1 L2).length = (L1.toFinset ∩ L2.toFinset).card := fun L1 L2 hnd => by
                        unfold interFinList
                        rw [← List.toFinset_card_of_nodup (hnd.filter _)]
                        congr 1; ext x; simp
                      have hcnt_eq : ∀ P Q : Fin M₁,
                          (if sw then (interFinList (B1₂ (e2 Q)) (B2₂ (e1 P))).length
                           else (interFinList (B1₂ (e1 P)) (B2₂ (e2 Q))).length) =
                          (interFinList (B1₁ P) (B2₁ Q)).length := fun P Q => by
                        cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at heB ⊢
                        · rw [hinter_card _ _ (hB12_nd _), hinter_card _ _ (hB11_nd _), ← heB.1 P, ← heB.2 Q, ← Finset.map_inter, Finset.card_map]
                        · rw [hinter_card _ _ (hB12_nd _), hinter_card _ _ (hB11_nd _), ← heB.2 Q, ← heB.1 P, Finset.inter_comm,
                            ← Finset.map_inter, Finset.card_map]
                      let pairE : (Fin M₁ × Fin M₁) ≃ (Fin M₂ × Fin M₂) :=
                        if sw then (Equiv.prodComm _ _).trans (Equiv.prodCongr e2 e1)
                        else Equiv.prodCongr e1 e2
                      have hpair_cnt : ∀ pq : Fin M₁ × Fin M₁,
                          (interFinList (B1₂ (pairE pq).1) (B2₂ (pairE pq).2)).length =
                          (interFinList (B1₁ pq.1) (B2₁ pq.2)).length := fun ⟨P, Q⟩ => by
                        cases hsw : sw <;> simpa [pairE, hsw] using hcnt_eq P Q
                      have hfilt_eq : ∀ v : ℕ, (av1.filter (· == v)).length = (av2.filter (· == v)).length := fun v => by
                        have hlen_flat : ∀ {M : ℕ} (f : Fin M → Fin M → ℕ),
                            (((List.finRange M).flatMap fun P => (List.finRange M).map fun Q => f P Q).filter (· == v)).length =
                            Fintype.card { pq : Fin M × Fin M // f pq.1 pq.2 = v } := fun {M} f => by
                          have h1 : ∀ (L : List (Fin M)),
                              ((L.flatMap fun P => (List.finRange M).map fun Q => f P Q).filter (· == v)).length =
                              (L.map fun P => ((List.finRange M).filter fun Q => f P Q == v).length).sum := by
                            intro L; induction L with
                            | nil => simp
                            | cons P L ih =>
                              rw [List.flatMap_cons, List.filter_append, List.length_append, ih,
                                List.map_cons, List.sum_cons, List.filter_map, List.length_map]
                              rfl
                          rw [h1, ← Fin.sum_univ_def]
                          have hcard : ∀ P : Fin M,
                              ((List.finRange M).filter fun Q => f P Q == v).length =
                              (Finset.univ.filter fun Q : Fin M => f P Q = v).card := fun P => by
                            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
                            congr 1; ext Q; simp
                          simp_rw [hcard]
                          rw [Fintype.card_subtype, ← Finset.card_sigma]
                          refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) (fun p hp => ?_)
                            (fun p _ q _ h => by cases p; cases q; simpa using h)
                            (fun pq hpq => ⟨⟨pq.1, pq.2⟩, by simpa using hpq, rfl⟩)
                          simpa using hp
                        rw [hlen_flat, hlen_flat]
                        exact Fintype.card_congr
                          { toFun := fun ⟨pq, hpq⟩ => ⟨pairE pq, (hpair_cnt pq).trans hpq⟩
                            invFun := fun ⟨pq, hpq⟩ => ⟨pairE.symm pq, by
                              have := hpair_cnt (pairE.symm pq); simp only [Equiv.apply_symm_apply] at this; exact this.symm.trans hpq⟩
                            left_inv := fun ⟨pq, _⟩ => Subtype.ext (pairE.symm_apply_apply pq)
                            right_inv := fun ⟨pq, _⟩ => Subtype.ext (pairE.apply_symm_apply pq) }
                      have hv_mem : ∀ v : ℕ, v ∈ [v1a, v2a] ↔ v ∈ [v1b, v2b] := fun v => by
                        rw [← hv1, ← hv2, List.mem_eraseDups, List.mem_eraseDups]
                        have hne : ∀ (L : List ℕ), v ∈ L ↔ 0 < (L.filter (· == v)).length := fun L => by
                          rw [List.length_pos_iff_exists_mem]; simp
                        rw [hne av1, hne av2, hfilt_eq v]
                      have hcMin_eq : (if (av1.filter (· == v1a)).length < (av1.filter (· == v2a)).length then v1a else v2a) =
                          (if (av2.filter (· == v1b)).length < (av2.filter (· == v2b)).length then v1b else v2b) := by
                        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcnt1 hcnt2
                        have h1ab : v1a ∈ [v1b, v2b] := (hv_mem v1a).1 List.mem_cons_self
                        have h2ab : v2a ∈ [v1b, v2b] := (hv_mem v2a).1 (List.mem_cons_of_mem _ List.mem_cons_self)
                        have hne_a : v1a ≠ v2a := by
                          have hnd := g3_nodup_eraseDups _ av1 le_rfl; rw [hv1, List.nodup_cons] at hnd
                          exact fun h => hnd.1 (h ▸ List.mem_singleton_self _)
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1ab h2ab
                        rcases h1ab with rfl | rfl <;> rcases h2ab with h2 | h2
                        · exact absurd h2.symm hne_a
                        · subst h2; rw [hfilt_eq v1a, hfilt_eq v2a]
                        · subst h2; rw [hfilt_eq v1a, hfilt_eq v2a]
                          split_ifs <;> omega
                        · exact absurd h2.symm hne_a
                      refine ⟨hM_eq, sw, e1, e2, ?_, ?_, fun P Q => ?_⟩
                      · intro P; cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at heB ⊢
                        · simpa [FlagKData.B_all, inl2M] using heB.1 P
                        · simpa [FlagKData.B_all, inl2M, inr2M] using heB.1 P
                      · intro Q; cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at heB ⊢
                        · simpa [FlagKData.B_all, inr2M] using heB.2 Q
                        · simpa [FlagKData.B_all, inl2M, inr2M] using heB.2 Q
                      · cases hsw : sw <;> simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hcnt_eq ⊢
                        · change ((interFinList (B1₂ (e1 P)) (B2₂ (e2 Q))).length == _) = ((interFinList (B1₁ P) (B2₁ Q)).length == _)
                          rw [hcnt_eq P Q, ← hcMin_eq]
                        · change ((interFinList (B1₂ (e2 Q)) (B2₂ (e1 P))).length == _) = ((interFinList (B1₁ P) (B2₁ Q)).length == _)
                          rw [hcnt_eq P Q, ← hcMin_eq]

/-- Corollary: for any `G`-invariant graph `Γ` (`Γ.N = n`), `flagKExtractPure n Γ = some D`
guarantees `IsSubsetFamily G D.B_all`. -/
theorem flagKExtractPure_invariant {n : ℕ} {G : Subgroup (Perm (Fin n))} {Γ : GraphData} (hN : Γ.N = n)
    (hinv : ∀ g ∈ G, ∀ u v : Fin n,
      Γ.adj (Fin.cast hN.symm (g u)) (Fin.cast hN.symm (g v)) = Γ.adj (Fin.cast hN.symm u) (Fin.cast hN.symm v))
    {D : FlagKData n} (hD : flagKExtractPure n Γ = some D) :
    IsSubsetFamily G D.B_all := by
  have hinj : Function.Injective (fun j : Fin (2 * D.M) => (D.B_all j).toFinset) := by
    unfold flagKExtractPure at hD
    cases hef : extractFibersPure n Γ with
    | none => rw [hef] at hD; cases hD
    | some v =>
      rw [hef] at hD; dsimp only at hD
      split at hD
      · cases hD
      · split_ifs at hD with hM h3M
        split at hD
        · split at hD
          · have hsome_ok : ∀ {α : Type} {b : Bool} {x y : α},
                (if b = true then some x else none) = some y → b = true ∧ x = y := by
              intro _ b _ _ h; cases b <;> [cases h; exact ⟨rfl, Option.some.inj h⟩]
            obtain ⟨hok, hDeq⟩ := hsome_ok hD
            subst hDeq
            exact (isInjectiveSubsetsB_iff _).1 ((Bool.and_eq_true _ _).mp hok).1
          · cases hD
        · cases hD
  refine ⟨hinj, fun g hg j => ?_⟩
  obtain ⟨-, sw, e1, e2, h1, h2, -⟩ := flagKExtractPure_equivariant hN hN g (hinv g hg) hD hD
  by_cases hj : j.1 < D.M
  · have heq : j = inl2M D.M ⟨j.1, hj⟩ := Fin.ext rfl
    rw [heq]; exact ⟨_, h1 ⟨j.1, hj⟩⟩
  · have heq : j = inr2M D.M ⟨j.1 - D.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
    rw [heq]; exact ⟨_, h2 ⟨j.1 - D.M, by omega⟩⟩

end RecogSound

end GaloisGroups.E2E.Primitive


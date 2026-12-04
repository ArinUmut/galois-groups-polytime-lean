import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom

/-!
# Family `G5` Action Invariance, Field Automorphisms, & Generators (`PhaseD_AS.G5.Action`)

Proves:
1. `isPreprimitive_of_connected_pairOrbs` (Higman's criterion) and `domClasses_invariant`.
2. `frob2Equiv`, `powFin_spec`, `findFieldAuts_spec`.
3. `sympTransvG5`, `frobPermG5`, `char2_gammaSp_eq_frob_mul_sp_of`.
4. `sympTransvOnM_spec`, `sympTransvOnM_gen_PSp` (via `Sp_eq_closure_symplecticTransvections_proved`,
   without `SymplecticTransvectionsGenerate`), and `frobOnM_spec`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

/-! ## 1. Higman preprimitivity and domain-class invariance -/

section Higman
open scoped Pointwise

/-- Higman's criterion: a transitive permutation group of degree `M ≥ 2` is preprimitive iff
every off-diagonal 2-tuple orbital graph is connected. -/
theorem isPreprimitive_of_connected_pairOrbs {M : ℕ} (_hM : 2 ≤ M)
    (G : Subgroup (Perm (Fin M))) (hTrans : IsPretransitive G (Fin M))
    (hconn : ∀ (u v : Fin M), u ≠ v →
      ∀ w : Fin M, Relation.ReflTransGen
        (fun a b => ∃ π ∈ G, (π u = a ∧ π v = b) ∨ (π u = b ∧ π v = a)) u w) :
    IsPreprimitive G (Fin M) := by
  classical
  constructor
  intro B hB
  rcases Set.eq_empty_or_nonempty B with rfl | ⟨u, hu⟩
  · exact Or.inl Set.subsingleton_empty
  · by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · right
      obtain ⟨u', hu', v', hv', huv⟩ := Set.not_subsingleton_iff.1 hsub
      obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq G u' u
      let v := g₀.1 v'
      have hv_ne : u ≠ v := fun h => huv (g₀.1.injective (hg₀.trans (h ▸ rfl)))
      have hB_eq : g₀.1 '' B = B := by
        by_cases heq : g₀ • B = B
        · exact heq
        · exfalso
          exact Set.disjoint_left.1 (hB (show g₀ • B ≠ (1 : G) • B by simpa using heq))
            (Set.mem_smul_set.2 ⟨u', hu', hg₀⟩) (by simpa using hu)
      have hvB : v ∈ B := hB_eq ▸ ⟨v', hv', rfl⟩
      have hreach : ∀ w : Fin M, Relation.ReflTransGen
          (fun a b => ∃ π ∈ G, (π u = a ∧ π v = b) ∨ (π u = b ∧ π v = a)) u w → w ∈ B := by
        intro w hw
        induction hw with
        | refl => exact hu
        | tail _ hstep ih =>
          obtain ⟨π, hπG, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hstep
          · have himg : π '' B = B := by
              by_cases heq : (⟨π, hπG⟩ : G) • B = B
              · exact heq
              · exfalso
                exact Set.disjoint_left.1 (hB (show (⟨π, hπG⟩ : G) • B ≠ (1 : G) • B by simpa using heq))
                  (Set.mem_smul_set.2 ⟨u, hu, rfl⟩) (by simpa using ih)
            exact himg ▸ ⟨v, hvB, rfl⟩
          · have himg : π '' B = B := by
              by_cases heq : (⟨π, hπG⟩ : G) • B = B
              · exact heq
              · exfalso
                exact Set.disjoint_left.1 (hB (show (⟨π, hπG⟩ : G) • B ≠ (1 : G) • B by simpa using heq))
                  (Set.mem_smul_set.2 ⟨v, hvB, rfl⟩) (by simpa using ih)
            exact himg ▸ ⟨u, hu, rfl⟩
      exact Set.eq_univ_iff_forall.2 fun w => hreach w (hconn u v hv_ne w)

end Higman

/-- If `E₀` and `O₄` are `G`-invariant and `E₀` is `Nodup`, then `buildDomClasses` yields a
`G`-invariant subset family `B` together with `G`-invariant `buildPerpRel` and `buildLineRel`. -/
theorem domClasses_invariant {n : ℕ} (G : Subgroup (Perm (Fin n)))
    {E₀ : List (Fin n × Fin n)} (hE₀_nd : E₀.Nodup)
    (hE₀_inv : ∀ π ∈ G, ∀ p ∈ E₀, (π p.1, π p.2) ∈ E₀)
    {O₄ : List (Fin 4 ↪ Fin n)}
    (hO₄_inv : ∀ π ∈ G, ∀ ω ∈ O₄, ω.trans π.toEmbedding ∈ O₄)
    {M : ℕ} {B : Fin M → List (Fin n)} {rep : Fin M → List (Fin n × Fin n)}
    (hdom : buildDomClasses E₀ (graphComponents (edgeParaGraph E₀ O₄)) = some ⟨M, B, rep⟩) :
    IsSubsetFamily G B ∧
    (∀ π ∈ G, ∀ u v : Fin M,
      buildPerpRel B rep (permOnSubsetFamily B π u) (permOnSubsetFamily B π v) =
        buildPerpRel B rep u v) ∧
    (∀ π ∈ G, ∀ x y z : Fin M,
      buildLineRel (buildPerpRel B rep) (permOnSubsetFamily B π x)
        (permOnSubsetFamily B π y) (permOnSubsetFamily B π z) =
        buildLineRel (buildPerpRel B rep) x y z) := by
  classical
  set Γ := edgeParaGraph E₀ O₄
  set comps := graphComponents Γ
  set rawComps := comps.map fun blk => blk.map fun idx => E₀.get idx
  set withDom := rawComps.map fun C => (canonFinList (C.map Prod.fst), C)
  set uniqueDoms := (withDom.map Prod.fst).eraseDups
  set grouped := uniqueDoms.map fun d =>
    (d, (withDom.filter (fun p => p.1 == d)).flatMap Prod.snd)
  have hdom' : (if !(rawComps.all fun C => !C.isEmpty && (C.map Prod.fst).Nodup) then none
      else (some ⟨grouped.length, (fun i => (grouped.get i).1), (fun i => (grouped.get i).2)⟩ :
        Option (Σ M' : ℕ, (Fin M' → List (Fin n)) × (Fin M' → List (Fin n × Fin n))))) =
      some ⟨M, B, rep⟩ := hdom
  by_cases hfunc : rawComps.all (fun C => !C.isEmpty && (C.map Prod.fst).Nodup) = false
  · simp only [hfunc, Bool.not_false, ↓reduceIte] at hdom'
    cases hdom'
  · have hfunc_t : rawComps.all (fun C => !C.isEmpty && (C.map Prod.fst).Nodup) = true :=
      Bool.eq_true_of_not_eq_false hfunc
    simp only [hfunc_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'
    obtain ⟨hM_eq, hpair_eq⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hdom')
    have hM_val : grouped.length = M := hM_eq
    subst hM_val
    have hB_eq : B = fun i : Fin grouped.length => (grouped.get i).1 :=
      congrArg Prod.fst (eq_of_heq hpair_eq).symm
    have hrep_eq : rep = fun i : Fin grouped.length => (grouped.get i).2 :=
      congrArg Prod.snd (eq_of_heq hpair_eq).symm
    have hex_idx : ∀ π ∈ G, ∀ i : Fin E₀.length,
        ∃ j : Fin E₀.length, E₀.get j = (π (E₀.get i).1, π (E₀.get i).2) := fun π hπ i => by
      have hm : (π (E₀.get i).1, π (E₀.get i).2) ∈ E₀ := hE₀_inv π hπ (E₀.get i) (List.get_mem E₀ i)
      obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hm
      exact ⟨⟨k, hk⟩, heq⟩
    let actE (π : Perm (Fin n)) (hπ : π ∈ G) : Perm (Fin E₀.length) :=
      Equiv.ofBijective (fun i => (hex_idx π hπ i).choose)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i₁ i₂ h => by
          have h1 := (hex_idx π hπ i₁).choose_spec
          have h2 := (hex_idx π hπ i₂).choose_spec
          dsimp only at h
          rw [h] at h1
          have hp := h1.symm.trans h2
          exact (List.nodup_iff_injective_get.1 hE₀_nd)
            (Prod.ext (π.injective (congrArg Prod.fst hp)) (π.injective (congrArg Prod.snd hp))), rfl⟩)
    have hactE_spec : ∀ π (hπ : π ∈ G) (i : Fin E₀.length),
        E₀.get (actE π hπ i) = (π (E₀.get i).1, π (E₀.get i).2) := fun π hπ i =>
      (hex_idx π hπ i).choose_spec
    have hactE_adj : ∀ π (hπ : π ∈ G) (u v : Fin E₀.length),
        Γ.toGraph.Adj (actE π hπ u) (actE π hπ v) ↔ Γ.toGraph.Adj u v := by
      intro π hπ u v
      have hraw : ∀ i j : Fin E₀.length,
          Γ.adj (actE π hπ i) (actE π hπ j) = Γ.adj i j := by
        intro i j
        simp only [Γ, edgeParaGraph, hactE_spec π hπ i, hactE_spec π hπ j]
        have hne : (actE π hπ i != actE π hπ j) = (i != j) :=
          Bool.eq_iff_iff.2 (by simp only [bne_iff_ne, ne_eq, (actE π hπ).injective.eq_iff])
        rw [hne]
        congr 1
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨ω, hω, hmatch⟩
          refine ⟨ω.trans π⁻¹.toEmbedding, hO₄_inv π⁻¹ (G.inv_mem hπ) ω hω, ?_⟩
          rcases hmatch with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          · left; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, h3]
          · right; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, h3]
        · rintro ⟨ω, hω, hmatch⟩
          refine ⟨ω.trans π.toEmbedding, hO₄_inv π hπ ω hω, ?_⟩
          rcases hmatch with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
          · left; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, h3]
          · right; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> simp [h0, h1, h2, h3]
      simp only [GraphData.toGraph, ne_eq, hraw]
      exact and_congr (not_congr ((actE π hπ).injective.eq_iff)) Iff.rfl
    have hcomp_perm : ∀ π (hπ : π ∈ G) (blk : List (Fin Γ.N)), blk ∈ comps →
        ∃ blk' ∈ comps, ∀ i : Fin Γ.N, i ∈ blk' ↔ (actE π hπ)⁻¹ i ∈ blk := by
      intro π hπ blk hblk
      let H_E : Subgroup (Perm (Fin Γ.N)) := Subgroup.closure {actE π hπ}
      have hH_inv : ∀ g ∈ H_E, ∀ u v : Fin Γ.N, Γ.toGraph.Adj (g u) (g v) ↔ Γ.toGraph.Adj u v := by
        intro g hg
        induction hg using Subgroup.closure_induction with
        | mem g₀ hg₀ => rw [Set.mem_singleton_iff.1 hg₀]; exact hactE_adj π hπ
        | one => intro u v; rfl
        | mul a b _ _ iha ihb => intro u v; exact (iha (b u) (b v)).trans (ihb u v)
        | inv a _ iha =>
          intro u v
          have := iha (a⁻¹ u) (a⁻¹ v)
          simpa using this.symm
      exact graphComponents_invariant hH_inv (actE π hπ) (Subgroup.subset_closure rfl) blk hblk
    have hraw_map : ∀ π (hπ : π ∈ G) (C : List (Fin n × Fin n)), C ∈ rawComps →
        ∃ C' ∈ rawComps, ∀ p : Fin n × Fin n, p ∈ C' ↔ (π⁻¹ p.1, π⁻¹ p.2) ∈ C := by
      intro π hπ C hC
      obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hC
      obtain ⟨blk', hblk', hmem⟩ := hcomp_perm π hπ blk hblk
      refine ⟨blk'.map (fun idx : Fin Γ.N => E₀.get idx), List.mem_map.2 ⟨blk', hblk', rfl⟩, fun p => ?_⟩
      constructor
      · intro hp
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
        let i' : Fin E₀.length := i
        refine List.mem_map.2 ⟨(actE π hπ)⁻¹ i', (hmem i).1 hi, ?_⟩
        have hspec := hactE_spec π hπ ((actE π hπ)⁻¹ i')
        simp only [perm_apply_inv_self] at hspec
        exact Prod.ext
          (π.injective (by rw [perm_apply_inv_self]; exact (congrArg Prod.fst hspec).symm))
          (π.injective (by rw [perm_apply_inv_self]; exact (congrArg Prod.snd hspec).symm))
      · intro hp
        obtain ⟨j, hj, hjp⟩ := List.mem_map.1 hp
        let j' : Fin E₀.length := j
        have hj_mem : (actE π hπ)⁻¹ (actE π hπ j') ∈ blk := by
          rw [perm_inv_apply_self]; exact hj
        refine List.mem_map.2 ⟨actE π hπ j', (hmem (actE π hπ j')).2 hj_mem, ?_⟩
        rw [hactE_spec π hπ j', hjp]
        exact Prod.ext (by simp) (by simp)
    have hB_inj : Function.Injective (fun k : Fin grouped.length => (B k).toFinset) := by
      intro k₁ k₂ hk
      rw [hB_eq] at hk
      dsimp only at hk
      have hnd_u : uniqueDoms.Nodup := nodup_eraseDups_g5 _
      have hlen_u : uniqueDoms.length = grouped.length := by simp [grouped]
      have hget : ∀ k : Fin grouped.length, (grouped.get k).1 = uniqueDoms.get (k.cast hlen_u.symm) := fun k => by
        simp [grouped]
      rw [hget k₁, hget k₂] at hk
      have hcanon : ∀ d ∈ uniqueDoms, canonFinList d = d := by
        intro d hd
        rw [List.mem_eraseDups] at hd
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
        obtain ⟨C, _, rfl⟩ := List.mem_map.1 hp
        exact (canonFinList_eq_iff _ _).2 (canonFinList_toFinset _)
      have hd1 := hcanon _ (List.get_mem uniqueDoms (k₁.cast hlen_u.symm))
      have hd2 := hcanon _ (List.get_mem uniqueDoms (k₂.cast hlen_u.symm))
      have heq_d : uniqueDoms.get (k₁.cast hlen_u.symm) = uniqueDoms.get (k₂.cast hlen_u.symm) := by
        rw [← hd1, ← hd2]; exact (canonFinList_eq_iff _ _).2 hk
      have hcast := (List.nodup_iff_injective_get.1 hnd_u) heq_d
      have hval : (k₁.cast hlen_u.symm).1 = (k₂.cast hlen_u.symm).1 := congrArg Fin.val hcast
      exact Fin.ext hval
    have hB_sub : IsSubsetFamily G B := by
      refine ⟨hB_inj, fun π hπ k => ?_⟩
      have hk_mem : (grouped.get k).1 ∈ uniqueDoms := by
        simp only [grouped, List.get_eq_getElem, List.getElem_map]
        exact List.getElem_mem _
      rw [List.mem_eraseDups] at hk_mem
      obtain ⟨⟨d, C⟩, hp, hd_eq⟩ := List.mem_map.1 hk_mem
      obtain ⟨C₀, hC₀, hpair⟩ := List.mem_map.1 hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      dsimp only at hd_eq
      obtain ⟨C', hC', hC'_mem⟩ := hraw_map π hπ C₀ hC₀
      have hd'_mem : canonFinList (C'.map Prod.fst) ∈ uniqueDoms :=
        List.mem_eraseDups.2 (List.mem_map.2 ⟨(canonFinList (C'.map Prod.fst), C'),
          List.mem_map.2 ⟨C', hC', rfl⟩, rfl⟩)
      obtain ⟨idx', hidx', hget'⟩ := List.getElem_of_mem hd'_mem
      let k' : Fin grouped.length := ⟨idx', by simp [grouped, hidx']⟩
      refine ⟨k', ?_⟩
      rw [hB_eq]
      have hk_d : (grouped.get k).1 = canonFinList (C₀.map Prod.fst) := hd_eq.symm
      have hk'_d : (grouped.get k').1 = canonFinList (C'.map Prod.fst) := by
        simp [grouped, k', hget']
      dsimp only
      rw [hk_d, hk'_d, canonFinList_toFinset, canonFinList_toFinset]
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨a, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨(π p.1, π p.2), (hC'_mem _).2 (by simpa using hp), rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨π⁻¹ p.1, ⟨(π⁻¹ p.1, π⁻¹ p.2), (hC'_mem p).1 hp, rfl⟩, by simp⟩
    have hperp_inv : ∀ π ∈ G, ∀ u v : Fin grouped.length,
        buildPerpRel B rep (permOnSubsetFamily B π u) (permOnSubsetFamily B π v) =
          buildPerpRel B rep u v := by
      intro π hπ u v
      set u' := permOnSubsetFamily B π u
      set v' := permOnSubsetFamily B π v
      have hu_set : (B u).toFinset.map π.toEmbedding = (B u').toFinset :=
        permOnSubsetFamily_apply hB_sub hπ u
      have hv_set : (B v).toFinset.map π.toEmbedding = (B v').toFinset :=
        permOnSubsetFamily_apply hB_sub hπ v
      have hBv : ∀ x : Fin n, π x ∈ B v' ↔ x ∈ B v := fun x => by
        have h := congrArg (π x ∈ ·) hv_set
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset] at h
        rw [← h]
        exact ⟨fun ⟨y, hy, hyx⟩ => (π.injective hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hrep_mem : ∀ (k : Fin grouped.length) (p : Fin n × Fin n),
          p ∈ rep k ↔ ∃ C ∈ rawComps, canonFinList (C.map Prod.fst) = B k ∧ p ∈ C := fun k p => by
        rw [hrep_eq, hB_eq]
        simp only [grouped, List.get_eq_getElem, List.getElem_map, List.mem_flatMap,
          List.mem_filter, beq_iff_eq]
        constructor
        · rintro ⟨⟨d, C⟩, ⟨hwd, rfl⟩, hpC⟩
          obtain ⟨C₀, hC₀, hpair⟩ := List.mem_map.1 hwd
          obtain ⟨h1, rfl⟩ := Prod.mk.inj hpair
          exact ⟨C₀, hC₀, h1, hpC⟩
        · rintro ⟨C, hC, hd, hpC⟩
          exact ⟨(canonFinList (C.map Prod.fst), C),
            ⟨List.mem_map.2 ⟨C, hC, rfl⟩, hd⟩, hpC⟩
      have hrep_iff : ∀ p : Fin n × Fin n, p ∈ rep u' ↔ (π⁻¹ p.1, π⁻¹ p.2) ∈ rep u := fun p => by
        rw [hrep_mem u' p, hrep_mem u]
        constructor
        · rintro ⟨C', hC', hdom_c, hp'⟩
          obtain ⟨C, hC, hC_mem⟩ := hraw_map π⁻¹ (G.inv_mem hπ) C' hC'
          refine ⟨C, hC, ?_, (hC_mem _).2 (by simpa using hp')⟩
          have hC_dom : (C.map Prod.fst).toFinset = (B u).toFinset := by
            have h1 : (C'.map Prod.fst).toFinset = (B u').toFinset := by
              rw [← canonFinList_toFinset, hdom_c]
            ext x
            have hx := congrArg (π x ∈ ·) (hu_set.trans h1.symm)
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map] at hx
            simp only [List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨q, hq, rfl⟩
              have hq' : (π q.1, π q.2) ∈ C' := by
                have := (hC_mem q).1 hq; simpa using this
              obtain ⟨y, hy, hyx⟩ := (iff_of_eq hx).2 ⟨(π q.1, π q.2), hq', rfl⟩
              exact (π.injective hyx) ▸ hy
            · intro hxB
              obtain ⟨q, hq, hqx⟩ := (iff_of_eq hx).1 ⟨x, hxB, rfl⟩
              refine ⟨(π⁻¹ q.1, π⁻¹ q.2), (hC_mem _).2 (by simpa using hq), by simp [hqx]⟩
          have hcanon_u : canonFinList (B u) = B u := by
            rw [hB_eq]; simp only [grouped, List.get_eq_getElem, List.getElem_map]
            have hu_lt : u.1 < uniqueDoms.length := by simpa [grouped] using u.2
            have hm : uniqueDoms[u.1]'hu_lt ∈ uniqueDoms := List.getElem_mem _
            rw [List.mem_eraseDups] at hm
            obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
            obtain ⟨C₁, _, rfl⟩ := List.mem_map.1 hq
            rw [← hqe]; exact (canonFinList_eq_iff _ _).2 (canonFinList_toFinset _)
          rw [← hcanon_u]
          exact (canonFinList_eq_iff _ _).2 hC_dom
        · rintro ⟨C, hC, hdom_u, hpC⟩
          obtain ⟨C', hC', hC'_mem⟩ := hraw_map π hπ C hC
          refine ⟨C', hC', ?_, (hC'_mem p).2 hpC⟩
          have hC'_dom : (C'.map Prod.fst).toFinset = (B u').toFinset := by
            rw [← hu_set]
            have h1 : (C.map Prod.fst).toFinset = (B u).toFinset := by
              rw [← canonFinList_toFinset, hdom_u]
            rw [← h1]
            ext x
            simp only [Finset.mem_map, Equiv.coe_toEmbedding, List.mem_toFinset, List.mem_map]
            constructor
            · rintro ⟨q, hq, rfl⟩
              exact ⟨π⁻¹ q.1, ⟨(π⁻¹ q.1, π⁻¹ q.2), (hC'_mem q).1 hq, rfl⟩, by simp⟩
            · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
              exact ⟨(π q.1, π q.2), (hC'_mem _).2 (by simpa using hq), rfl⟩
          have hcanon_u' : canonFinList (B u') = B u' := by
            rw [hB_eq]; simp only [grouped, List.get_eq_getElem, List.getElem_map]
            have hu'_lt : u'.1 < uniqueDoms.length := by simpa [grouped] using u'.2
            have hm : uniqueDoms[u'.1]'hu'_lt ∈ uniqueDoms := List.getElem_mem _
            rw [List.mem_eraseDups] at hm
            obtain ⟨q, hq, hqe⟩ := List.mem_map.1 hm
            obtain ⟨C₁, _, rfl⟩ := List.mem_map.1 hq
            rw [← hqe]; exact (canonFinList_eq_iff _ _).2 (canonFinList_toFinset _)
          rw [← hcanon_u']
          exact (canonFinList_eq_iff _ _).2 hC'_dom
      apply Bool.eq_iff_iff.2
      simp only [buildPerpRel, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq]
      constructor
      · intro h p hp
        have hp' := h (π p.1, π p.2) ((hrep_iff _).2 (by simpa using hp))
        rcases hp' with hnot | hin
        · left; intro hm; exact hnot ((hBv p.2).2 hm)
        · right; exact (hBv p.1).1 hin
      · intro h p hp
        have hp' := h (π⁻¹ p.1, π⁻¹ p.2) ((hrep_iff p).1 hp)
        rcases hp' with hnot | hin
        · left; intro hm; apply hnot
          exact (hBv (π⁻¹ p.2)).1 (by simpa [perm_apply_inv_self] using hm)
        · right; rw [← hBv (π⁻¹ p.1), perm_apply_inv_self] at hin; exact hin
    refine ⟨hB_sub, hperp_inv, fun π hπ x y z => ?_⟩
    let σ := permOnSubsetFamily B π
    have hσ_perp : ∀ a b, buildPerpRel B rep (σ a) (σ b) = buildPerpRel B rep a b := hperp_inv π hπ
    apply Bool.eq_iff_iff.2
    simp only [buildLineRel, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.not_eq_true', Bool.and_eq_false_iff]
    have hzx : (σ z = σ x) ↔ z = x := σ.injective.eq_iff
    have hzy : (σ z = σ y) ↔ z = y := σ.injective.eq_iff
    rw [hzx, hzy]
    constructor
    · rintro ((h | h) | hall)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · right; intro w
        have hw := hall (σ w)
        rwa [hσ_perp, hσ_perp, hσ_perp] at hw
    · rintro ((h | h) | hall)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · right; intro w
        have hw := hall (σ⁻¹ w)
        have h1 : buildPerpRel B rep (σ x) w = buildPerpRel B rep x (σ⁻¹ w) := by
          conv_lhs => rw [← σ.apply_symm_apply w]; exact hσ_perp x (σ⁻¹ w)
        have h2 : buildPerpRel B rep (σ y) w = buildPerpRel B rep y (σ⁻¹ w) := by
          conv_lhs => rw [← σ.apply_symm_apply w]; exact hσ_perp y (σ⁻¹ w)
        have h3 : buildPerpRel B rep (σ z) w = buildPerpRel B rep z (σ⁻¹ w) := by
          conv_lhs => rw [← σ.apply_symm_apply w]; exact hσ_perp z (σ⁻¹ w)
        rwa [h1, h2, h3]

/-! ## 2. Field automorphisms, symplectic transvections, Frobenius, and `PΓSp = PSp ⋊ Aut` -/

/-- Characteristic-2 Frobenius `x ↦ x^2` as a `RingEquiv` on a finite field `K` with `CharP K 2`. -/
def frob2Equiv (K : Type*) [Field K] [Finite K] [CharP K 2] : K ≃+* K :=
  RingEquiv.ofBijective (frobenius K 2)
    ((Finite.injective_iff_bijective).1 (RingHom.injective (frobenius K 2)))

@[simp] theorem frob2Equiv_apply {K : Type*} [Field K] [Finite K] [CharP K 2] (x : K) :
    frob2Equiv K x = x ^ 2 := rfl

/-- `powFin` computes powers in `(FinF q, mulT, oneQ)`. -/
theorem powFin_spec {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) (c : Fin S.q) (k : ℕ) :
    (G.eF ⟨powFin S.mulT S.oneQ c k⟩ : GaloisField 2 G.f_S) = (G.eF ⟨c⟩) ^ k := by
  induction k with
  | zero => simpa [powFin] using G.honeQ
  | succ k ih => simp only [powFin, G.hmulT, ih, pow_succ']

/-- Specification of `findFieldAuts S`: returns a multiplicative generator `g₀ ≠ 0, 1` of
`(Fin S.q)ˣ` and a list of tables realizing every ring automorphism of `GaloisField 2 G.f_S`. -/
theorem findFieldAuts_spec {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) :
    let K₀ := GaloisField 2 G.f_S
    let res := findFieldAuts S
    res.1 ≠ S.zeroQ ∧ res.1 ≠ S.oneQ ∧
    (∀ σ ∈ res.2, isFieldAutTableB S.q S.addT S.mulT S.zeroQ S.oneQ σ = true) ∧
    (∀ τ₁ τ₂ : K₀ ≃+* K₀, τ₁ (G.eF ⟨res.1⟩) = τ₂ (G.eF ⟨res.1⟩) → τ₁ = τ₂) ∧
    (∀ τ : K₀ ≃+* K₀, ∃ σ ∈ res.2, ∀ a : Fin S.q, (G.eF ⟨σ a⟩ : K₀) = τ (G.eF ⟨a⟩)) := by
  classical
  let _ := G.instField
  let _ := G.instCharP
  let K₀ := GaloisField 2 G.f_S
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  have hq4 : 4 ≤ S.q := by
    have : 2 ^ 2 ≤ 2 ^ G.f_S := Nat.pow_le_pow_right (by norm_num) G.hf_S
    rw [G.hq_S]; omega
  let isPrim : Fin S.q → Bool := fun c =>
    (c != S.zeroQ) && ((List.range (S.q - 1)).map (powFin S.mulT S.oneQ c)).Nodup
  have hex_prim : ∃ c : Fin S.q, isPrim c = true := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := K₀ˣ)
    let c : Fin S.q := (G.eF.symm (u : K₀)).1
    have hc_val : (G.eF ⟨c⟩ : K₀) = (u : K₀) := G.eF.apply_symm_apply _
    have hc0 : c ≠ S.zeroQ := fun h0 => u.ne_zero (by rw [← hc_val, h0, G.hzeroQ])
    have hcardK0 : Fintype.card K₀ = S.q :=
      (Fintype.card_congr G.eF.toEquiv).symm.trans (card_finF S.q)
    have hord : orderOf u = S.q - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units, hcardK0]
    refine ⟨c, ?_⟩
    simp only [isPrim, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    refine ⟨hc0, (List.nodup_map_iff_inj_on List.nodup_range).2 fun k₁ hk₁ k₂ hk₂ heq => ?_⟩
    rw [List.mem_range] at hk₁ hk₂
    have hpow_eq : (u : K₀) ^ k₁ = (u : K₀) ^ k₂ := by
      rw [← hc_val, ← powFin_spec G c k₁, ← powFin_spec G c k₂, heq]
    have hu_eq : u ^ k₁ = u ^ k₂ := Units.ext (by simpa using hpow_eq)
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this k₂ hk₂ k₁ hk₁ heq.symm hpow_eq.symm hu_eq.symm (by omega)).symm
    have hsub : u ^ (k₂ - k₁) = 1 := by
      have hmul : u ^ k₁ * u ^ (k₂ - k₁) = u ^ k₁ * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, hu_eq, mul_one]
      exact mul_left_cancel hmul
    have hdvd : orderOf u ∣ k₂ - k₁ := orderOf_dvd_of_pow_eq_one hsub
    rw [hord] at hdvd
    rcases Nat.eq_zero_or_pos (k₂ - k₁) with hz | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd; omega
  have hfind_prim : ∃ g0 : Fin S.q, (List.finRange S.q).find? isPrim = some g0 := by
    rcases hf : (List.finRange S.q).find? isPrim with _ | g0
    · exfalso
      obtain ⟨c, hc⟩ := hex_prim
      exact absurd hc (List.find?_eq_none.1 hf c (List.mem_finRange c))
    · exact ⟨g0, rfl⟩
  obtain ⟨g0, hg0_find⟩ := hfind_prim
  have hg0_prim : isPrim g0 = true := List.find?_some hg0_find
  simp only [isPrim, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hg0_prim
  obtain ⟨hg0_0, hg0_nd⟩ := hg0_prim
  have hg0_eq : (findFieldAuts S).1 = g0 := by
    show ((List.finRange S.q).find? isPrim).getD S.oneQ = g0
    rw [hg0_find]; rfl
  have hg0_1 : g0 ≠ S.oneQ := by
    intro h1
    have h01_eq : powFin S.mulT S.oneQ g0 0 = powFin S.mulT S.oneQ g0 1 := by
      have he : (G.eF ⟨powFin S.mulT S.oneQ g0 0⟩ : K₀) = G.eF ⟨powFin S.mulT S.oneQ g0 1⟩ := by
        rw [powFin_spec G g0 0, powFin_spec G g0 1, h1, G.honeQ]; simp
      exact congrArg FinF.val (G.eF.injective he)
    have hinj := (List.nodup_map_iff_inj_on List.nodup_range).1 hg0_nd
    have := hinj 0 (List.mem_range.2 (by omega)) 1 (List.mem_range.2 (by omega)) h01_eq
    omega
  have hg0_surj : ∀ a : Fin S.q, a ≠ S.zeroQ →
      ∃ k < S.q - 1, powFin S.mulT S.oneQ g0 k = a := by
    let img := ((List.range (S.q - 1)).map (powFin S.mulT S.oneQ g0)).toFinset
    have hsub : img ⊆ Finset.univ.erase S.zeroQ := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      refine Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_univ _⟩
      have hge0 : (G.eF ⟨g0⟩ : K₀) ≠ 0 := fun hz => hg0_0 (by
        have := G.eF.injective (hz.trans G.hzeroQ.symm); exact congrArg FinF.val this)
      have hpk : (G.eF ⟨g0⟩ : K₀) ^ k = 0 := by rw [← powFin_spec G g0 k, h0, G.hzeroQ]
      exact pow_ne_zero k hge0 hpk
    have hcard_img : img.card = (Finset.univ.erase S.zeroQ : Finset (Fin S.q)).card := by
      rw [List.toFinset_card_of_nodup hg0_nd, List.length_map, List.length_range,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have himg_eq : img = Finset.univ.erase S.zeroQ := Finset.eq_of_subset_of_card_le hsub hcard_img.ge
    intro a ha
    have ha_mem : a ∈ img := himg_eq ▸ Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩
    rw [List.mem_toFinset, List.mem_map] at ha_mem
    obtain ⟨k, hk, hka⟩ := ha_mem
    exact ⟨k, List.mem_range.1 hk, hka⟩
  refine ⟨hg0_eq ▸ hg0_0, hg0_eq ▸ hg0_1, ?_, ?_, ?_⟩
  · intro σ hσ
    simp only [findFieldAuts, List.mem_filterMap, List.mem_finRange, true_and] at hσ
    obtain ⟨img, himg⟩ := hσ
    split_ifs at himg with hok
    exact Option.some.inj himg ▸ hok
  · intro τ₁ τ₂ hτ
    rw [hg0_eq] at hτ
    ext x
    by_cases hx : x = 0
    · subst hx; simp
    · let a : Fin S.q := (G.eF.symm x).1
      have ha : a ≠ S.zeroQ := fun h0 => hx (by
        have := G.eF.apply_symm_apply x
        change (G.eF ⟨a⟩ : K₀) = x at this
        rw [← this, h0, G.hzeroQ])
      obtain ⟨k, _, hka⟩ := hg0_surj a ha
      have hx_eq : x = (G.eF ⟨g0⟩) ^ k := by
        rw [← powFin_spec G g0 k, hka]; exact (G.eF.apply_symm_apply x).symm
      rw [hx_eq, map_pow, map_pow, hτ]
  · intro τ
    let img : Fin S.q := (G.eF.symm (τ (G.eF ⟨g0⟩))).1
    have himg_val : (G.eF ⟨img⟩ : K₀) = τ (G.eF ⟨g0⟩) := G.eF.apply_symm_apply _
    let fn : Fin S.q → Fin S.q := fun a =>
      if a == S.zeroQ then S.zeroQ
      else match (List.range (S.q - 1)).find? fun k => powFin S.mulT S.oneQ g0 k == a with
        | some k => powFin S.mulT S.oneQ img k
        | none => S.zeroQ
    have hfn_spec : ∀ a : Fin S.q, (G.eF ⟨fn a⟩ : K₀) = τ (G.eF ⟨a⟩) := by
      intro a
      dsimp only [fn]
      by_cases ha : a = S.zeroQ
      · subst ha; simp [G.hzeroQ]
      · simp only [beq_iff_eq, ha, ↓reduceIte]
        rcases hf : (List.range (S.q - 1)).find? (fun k => powFin S.mulT S.oneQ g0 k == a) with _ | k
        · exfalso
          obtain ⟨k, hk, hka⟩ := hg0_surj a ha
          have := List.find?_eq_none.1 hf k (List.mem_range.2 hk)
          simp [hka] at this
        · have hka : powFin S.mulT S.oneQ g0 k = a :=
            beq_iff_eq.1 (List.find?_some (p := fun k => powFin S.mulT S.oneQ g0 k == a) hf)
          rw [powFin_spec G img k, himg_val, ← map_pow, ← powFin_spec G g0 k, hka]
    have hfn_aut : isFieldAutTableB S.q S.addT S.mulT S.zeroQ S.oneQ fn = true := by
      simp only [isFieldAutTableB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true, List.mem_finRange, true_implies]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun a b => ⟨?_, ?_⟩⟩
      · exact congrArg FinF.val (G.eF.injective ((hfn_spec S.zeroQ).trans (by rw [G.hzeroQ, map_zero, ← G.hzeroQ])))
      · exact congrArg FinF.val (G.eF.injective ((hfn_spec S.oneQ).trans (by rw [G.honeQ, map_one, ← G.honeQ])))
      · exact (List.nodup_map_iff_inj_on (List.nodup_finRange S.q)).2 fun a _ b _ hab =>
          congrArg FinF.val (G.eF.injective (τ.injective (by rw [← hfn_spec a, ← hfn_spec b, hab])))
      · exact congrArg FinF.val (G.eF.injective (by
          change (G.eF ⟨fn (S.addT a b)⟩ : K₀) = G.eF ⟨S.addT (fn a) (fn b)⟩
          rw [hfn_spec, G.haddT, map_add, G.haddT, hfn_spec, hfn_spec]))
      · exact congrArg FinF.val (G.eF.injective (by
          change (G.eF ⟨fn (S.mulT a b)⟩ : K₀) = G.eF ⟨S.mulT (fn a) (fn b)⟩
          rw [hfn_spec, G.hmulT, map_mul, G.hmulT, hfn_spec, hfn_spec]))
    refine ⟨fn, ?_, hfn_spec⟩
    simp only [findFieldAuts, List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨img, ?_⟩
    set fn0 : Fin S.q → Fin S.q := fun a =>
      if a == S.zeroQ then S.zeroQ
      else match (List.range (S.q - 1)).find? fun k =>
          powFin S.mulT S.oneQ (((List.finRange S.q).find? isPrim).getD S.oneQ) k == a with
        | some k => powFin S.mulT S.oneQ img k
        | none => S.zeroQ
    have hfn_eq : fn0 = fn := by
      funext a; simp only [fn0, fn, hg0_find, Option.getD_some]
    change (if isFieldAutTableB S.q S.addT S.mulT S.zeroQ S.oneQ fn0 = true then some fn0 else none) = some fn
    rw [hfn_eq]; simp only [hfn_aut, ↓reduceIte]

/-- Symplectic transvection `x ↦ x + (c * B v x) • v` on `V`. -/
def sympTransvG5 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (v : V) (c : K) : Perm V where
  toFun x := x + (c * B v x) • v
  invFun x := x + (-c * B v x) • v
  left_inv x := by
    dsimp only
    rw [map_add, map_smul, smul_eq_mul, hBa v, mul_zero, add_zero]
    module
  right_inv x := by
    dsimp only
    rw [map_add, map_smul, smul_eq_mul, hBa v, mul_zero, add_zero]
    module

theorem sympTransvG5_mem_Sp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (hBa : B.IsAlt) (v : V) (c : K) :
    sympTransvG5 B hBa v c ∈ Sp K V B := by
  let L : V ≃ₗ[K] V :=
    { toEquiv := sympTransvG5 B hBa v c
      map_add' := fun x y => by
        change (x + y) + (c * B v (x + y)) • v = (x + (c * B v x) • v) + (y + (c * B v y) • v)
        rw [map_add, mul_add, add_smul]; abel
      map_smul' := fun a x => by
        change a • x + (c * B v (a • x)) • v = a • (x + (c * B v x) • v)
        rw [map_smul, smul_eq_mul, smul_add, smul_smul]; congr 2; ring }
  refine ⟨L, fun x y => ?_, rfl⟩
  change B (x + (c * B v x) • v) (y + (c * B v y) • v) = B x y
  simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, hBa v, mul_zero, add_zero]
  rw [← LinearMap.BilinForm.IsAlt.neg_eq hBa v x]
  ring

/-- Coordinatewise Frobenius permutation `x ↦ τ ∘ x` on `Fin d → K`. -/
def frobPermG5 {K : Type*} [Field K] (d : ℕ) (τ : K ≃+* K) : Perm (Fin d → K) where
  toFun x k := τ (x k)
  invFun x k := τ.symm (x k)
  left_inv x := funext fun k => τ.symm_apply_apply (x k)
  right_inv x := funext fun k => τ.apply_symm_apply (x k)

theorem frobPermG5_mem_gammaSp {K : Type*} [Field K] (m : ℕ) (τ : K ≃+* K) :
    frobPermG5 (2 * m) τ ∈ GammaSp K (Fin (2 * m) → K) (stdSympEven K m) := by
  refine ⟨τ, 1, one_ne_zero, fun x y => funext fun k => map_add τ (x k) (y k),
    fun a x => funext fun k => map_mul τ a (x k), fun x y => ?_⟩
  simp only [stdSympEven, LinearMap.mk₂_apply, frobPermG5, Equiv.coe_fn_mk, one_mul, map_sum,
    map_sub, map_mul]

/-- Canonical `Nontrivial (Fin (2 * m) → K)` witness for `1 ≤ m`. -/
theorem nontrivialVecEven {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m) :
    Nontrivial (Fin (2 * m) → K) :=
  ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩

/-- In characteristic 2, every `g ∈ ΓSp(K, K^{2m}, stdSympEven)` splits projectively as
`(frobPermG5 τ) * s` with `s ∈ Sp(K, K^{2m}, stdSympEven)`. -/
theorem char2_gammaSp_eq_frob_mul_sp_of {f m : ℕ} (hm : 1 ≤ m)
    {g : Perm (Fin (2 * m) → GaloisField 2 f)}
    (hg : g ∈ GammaSp (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f)
      (stdSympEven (GaloisField 2 f) m)) :
    let K₀ := GaloisField 2 f
    let V₀ := Fin (2 * m) → K₀
    let B₀ := stdSympEven K₀ m
    let _ : Nontrivial V₀ := nontrivialVecEven hm
    ∃ (τ : K₀ ≃+* K₀) (s : Perm V₀) (hs : s ∈ Sp K₀ V₀ B₀),
      projHom K₀ V₀ ⟨g, GammaSp_le_GammaL B₀ hg⟩ =
        projHom K₀ V₀ ⟨frobPermG5 (2 * m) τ, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp m τ)⟩ *
        projHom K₀ V₀ ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs)⟩ := by
  classical
  let K₀ := GaloisField 2 f
  let V₀ := Fin (2 * m) → K₀
  let B₀ := stdSympEven K₀ m
  let _ : Nontrivial V₀ := nontrivialVecEven hm
  obtain ⟨τ, c, hc, ha, hs, hB⟩ := hg
  let r : K₀ := (frob2Equiv K₀).symm c
  have hr2 : r ^ 2 = c := (frob2Equiv K₀).apply_symm_apply c
  have hr0 : r ≠ 0 := fun h0 => hc (by rw [← hr2, h0]; norm_num)
  let h_perm : Perm V₀ := (scalarHom K₀ V₀ (Units.mk0 r hr0)⁻¹).1 * g
  let s : Perm V₀ := (frobPermG5 (2 * m) τ)⁻¹ * h_perm
  have hs_add : ∀ x y, s (x + y) = s x + s y := fun x y => funext fun k => by
    change τ.symm (r⁻¹ * g (x + y) k) = τ.symm (r⁻¹ * g x k) + τ.symm (r⁻¹ * g y k)
    rw [ha x y, Pi.add_apply, mul_add, map_add]
  have hs_smul : ∀ (a : K₀) x, s (a • x) = a • s x := fun a x => funext fun k => by
    change τ.symm (r⁻¹ * g (a • x) k) = a * τ.symm (r⁻¹ * g x k)
    rw [hs a x, Pi.smul_apply, smul_eq_mul, mul_left_comm, map_mul, τ.symm_apply_apply]
  have hs_Sp : s ∈ Sp K₀ V₀ B₀ := by
    let L : V₀ ≃ₗ[K₀] V₀ := { toEquiv := s, map_add' := hs_add, map_smul' := hs_smul }
    refine ⟨L, fun x y => ?_, rfl⟩
    have h1 : B₀ (frobPermG5 (2 * m) τ (s x)) (frobPermG5 (2 * m) τ (s y)) = τ (B₀ (s x) (s y)) := by
      simp only [B₀, stdSympEven, LinearMap.mk₂_apply, frobPermG5, Equiv.coe_fn_mk, map_sum,
        map_sub, map_mul]
    have h2 : frobPermG5 (2 * m) τ (s x) = r⁻¹ • g x := by
      ext k; change τ (τ.symm (r⁻¹ * g x k)) = r⁻¹ * g x k; rw [τ.apply_symm_apply]
    have h3 : frobPermG5 (2 * m) τ (s y) = r⁻¹ • g y := by
      ext k; change τ (τ.symm (r⁻¹ * g y k)) = r⁻¹ * g y k; rw [τ.apply_symm_apply]
    rw [h2, h3, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB x y] at h1
    have hcancel : r⁻¹ * (r⁻¹ * (c * τ (B₀ x y))) = τ (B₀ x y) := by
      rw [← hr2]; field_simp [hr0]
    rw [hcancel] at h1
    exact τ.injective h1.symm
  refine ⟨τ, s, hs_Sp, ?_⟩
  rw [← map_mul]
  apply Equiv.ext; intro P
  rw [← Projectivization.mk_rep P]
  let g_lhs : GammaL K₀ V₀ := ⟨g, GammaSp_le_GammaL B₀ ⟨τ, c, hc, ha, hs, hB⟩⟩
  let g_rhs : GammaL K₀ V₀ :=
    ⟨frobPermG5 (2 * m) τ, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp m τ)⟩ *
    ⟨s, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hs_Sp)⟩
  have hL : g_lhs.1 P.rep ≠ 0 := GammaL_apply_ne_zero g_lhs P.rep_ne_zero
  have hR : g_rhs.1 P.rep ≠ 0 := GammaL_apply_ne_zero g_rhs P.rep_ne_zero
  change projPerm g_lhs (Projectivization.mk K₀ P.rep P.rep_ne_zero) =
    projPerm g_rhs (Projectivization.mk K₀ P.rep P.rep_ne_zero)
  rw [projPerm_mk g_lhs P.rep P.rep_ne_zero hL, projPerm_mk g_rhs P.rep P.rep_ne_zero hR]
  refine (Projectivization.mk_eq_mk_iff K₀ _ _ hL hR).2 ⟨Units.mk0 r hr0, ?_⟩
  ext k
  change r * (τ (τ.symm (r⁻¹ * g P.rep k))) = g P.rep k
  rw [τ.apply_symm_apply, mul_inv_cancel_left₀ hr0]

/-- Exact action of `sympTransvOnM S y c` transported along `G.ι`. -/
theorem sympTransvOnM_spec {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) (y : Fin M) (c : Fin S.q) :
    let K₀ := GaloisField 2 G.f_S
    let V₀ := Fin (2 * S.m) → K₀
    let B₀ := stdSympEven K₀ S.m
    let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
    let v : V₀ := fun k => G.eF ⟨S.cvec y k⟩
    Equiv.permCongrHom G.ι (sympTransvOnM S y c) =
      projHom K₀ V₀ ⟨sympTransvG5 B₀ (stdSympEven_isAlt K₀ S.m) v (G.eF ⟨c⟩),
        GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (sympTransvG5_mem_Sp B₀ (stdSympEven_isAlt K₀ S.m) v (G.eF ⟨c⟩)))⟩ := by
  classical
  let _ := G.instField
  let _ := G.instCharP
  let K₀ := GaloisField 2 G.f_S
  let V₀ := Fin (2 * S.m) → K₀
  let B₀ := stdSympEven K₀ S.m
  let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
  let hBa := stdSympEven_isAlt K₀ S.m
  let v : V₀ := fun k => G.eF ⟨S.cvec y k⟩
  let g_tr : GammaL K₀ V₀ := ⟨sympTransvG5 B₀ hBa v (G.eF ⟨c⟩),
    GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (sympTransvG5_mem_Sp B₀ hBa v (G.eF ⟨c⟩)))⟩
  let f : Fin M → Fin M := fun x =>
    let u := S.cvec x
    let coeff := S.mulT c (stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec y) u)
    findPointOfVec S (addVecFin S.addT u (smulVecFin S.mulT coeff (S.cvec y)))
  have hB_fin : ∀ u : Fin (2 * S.m) → Fin S.q,
      (G.eF ⟨stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec y) u⟩ : K₀) =
        B₀ v (fun k => G.eF ⟨u k⟩) := by
    intro u
    unfold stdSympFin B₀ stdSympEven
    simp only [LinearMap.mk₂_apply]
    have hfold : ∀ (l : List (Fin S.m)) (acc : Fin S.q),
        (G.eF ⟨l.foldl (fun a i =>
          S.addT a (S.addT (S.mulT (S.cvec y ⟨2 * i.1, by omega⟩) (u ⟨2 * i.1 + 1, by omega⟩))
            (S.mulT (S.cvec y ⟨2 * i.1 + 1, by omega⟩) (u ⟨2 * i.1, by omega⟩)))) acc⟩ : K₀) =
        G.eF ⟨acc⟩ + (l.map fun i =>
          v ⟨2 * i.1, by omega⟩ * G.eF ⟨u ⟨2 * i.1 + 1, by omega⟩⟩ -
          v ⟨2 * i.1 + 1, by omega⟩ * G.eF ⟨u ⟨2 * i.1, by omega⟩⟩).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons hd tl ih =>
        intro acc
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        have h2 : (2 : K₀) = 0 := CharP.cast_eq_zero K₀ 2
        have hneg : ∀ a : K₀, -a = a := fun a => by
          have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
          exact (eq_neg_of_add_eq_zero_left this).symm
        rw [G.haddT, G.haddT, G.hmulT, G.hmulT, sub_eq_add_neg, hneg]
        change G.eF ⟨acc⟩ + (v ⟨2 * hd.1, by omega⟩ * G.eF ⟨u ⟨2 * hd.1 + 1, by omega⟩⟩ +
          v ⟨2 * hd.1 + 1, by omega⟩ * G.eF ⟨u ⟨2 * hd.1, by omega⟩⟩) + _ = _
        ring
    rw [hfold (List.finRange S.m) S.zeroQ, G.hzeroQ, zero_add, ← Fin.sum_univ_def]
  have hf_ι : ∀ x : Fin M, G.ι (f x) = projHom K₀ V₀ g_tr (G.ι x) := by
    intro x
    obtain ⟨cx, hcx⟩ := G.hcvec x
    let ux : V₀ := fun k => G.eF ⟨S.cvec x k⟩
    have hux_nz : ux ≠ 0 := fun h0 => Projectivization.rep_ne_zero (G.ι x)
      (by rw [← hcx, show (fun k => (G.eF ⟨S.cvec x k⟩ : K₀)) = ux from rfl, h0, smul_zero])
    let coeff := S.mulT c (stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec y) (S.cvec x))
    let wFin := addVecFin S.addT (S.cvec x) (smulVecFin S.mulT coeff (S.cvec y))
    have hw_eq : (fun k => (G.eF ⟨wFin k⟩ : K₀)) = g_tr.1 ux := by
      ext k
      change G.eF ⟨S.addT (S.cvec x k) (S.mulT coeff (S.cvec y k))⟩ =
        ux k + (G.eF ⟨c⟩ * B₀ v ux) * v k
      rw [G.haddT, G.hmulT, show coeff = S.mulT c (stdSympFin S.addT S.mulT S.zeroQ S.m (S.cvec y) (S.cvec x)) from rfl,
        G.hmulT, hB_fin]
    have hw_nz : ∃ k, wFin k ≠ S.zeroQ := by
      by_contra hall; push Not at hall
      have h0 : g_tr.1 ux = 0 := by
        rw [← hw_eq]; ext k; change G.eF ⟨wFin k⟩ = 0; rw [hall k, G.hzeroQ]
      exact GammaL_apply_ne_zero g_tr hux_nz h0
    have hmk_ux : Projectivization.mk K₀ ux hux_nz = G.ι x := by
      rw [← Projectivization.mk_rep (G.ι x)]
      exact (Projectivization.mk_eq_mk_iff K₀ _ _ hux_nz (Projectivization.rep_ne_zero _)).2
        ⟨cx⁻¹, by rw [← hcx, Units.smul_def, Units.val_inv_eq_inv_val, smul_smul,
          inv_mul_cancel₀ cx.ne_zero, one_smul]⟩
    change G.ι (findPointOfVec S wFin) = projPerm g_tr (G.ι x)
    rw [G.hfind wFin hw_nz, ← hmk_ux, projPerm_mk g_tr ux hux_nz (GammaL_apply_ne_zero g_tr hux_nz)]
    exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by simpa using hw_eq.symm⟩
  have hfinj : Function.Injective f := fun x₁ x₂ h =>
    G.ι.injective ((projHom K₀ V₀ g_tr).injective (by rw [← hf_ι x₁, ← hf_ι x₂, h]))
  have hnd : ((List.finRange M).map f).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_finRange M)).2 fun x₁ _ x₂ _ h => hfinj h
  have hsymp_eq : sympTransvOnM S y c = permOfFun f := by
    change (if ((List.finRange M).map f).Nodup then permOfFun f else 1) = permOfFun f
    simp only [hnd, ↓reduceIte]
  rw [hsymp_eq]
  apply Equiv.ext; intro P
  obtain ⟨x, rfl⟩ := G.ι.surjective P
  change G.ι (permOfFun f (G.ι.symm (G.ι x))) = projHom K₀ V₀ g_tr (G.ι x)
  simp only [Equiv.symm_apply_apply, permOfFun_apply hfinj, hf_ι x]

/-- The computed transvections `sympTransvOnM S y c` generate `PSp` (using
`Sp_eq_closure_symplecticTransvections_proved`, without `SymplecticTransvectionsGenerate`). -/
theorem sympTransvOnM_gen_PSp {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) :
    let K₀ := GaloisField 2 G.f_S
    let V₀ := Fin (2 * S.m) → K₀
    let B₀ := stdSympEven K₀ S.m
    let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
    let transvM := (List.finRange M).flatMap fun y =>
      ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
        sympTransvOnM S y c
    (genGroup transvM).map (Equiv.permCongrHom G.ι).toMonoidHom = PSp K₀ V₀ B₀ := by
  classical
  let _ := G.instField
  let _ := G.instCharP
  let K₀ := GaloisField 2 G.f_S
  let V₀ := Fin (2 * S.m) → K₀
  let B₀ := stdSympEven K₀ S.m
  let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
  let hBa := stdSympEven_isAlt K₀ S.m
  let hBnd := stdSympEven_nondeg K₀ S.m
  let transvM := (List.finRange M).flatMap fun y =>
    ((List.finRange S.q).filter fun c => c != S.zeroQ).map fun c =>
      sympTransvOnM S y c
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, genGroup, Subgroup.closure_le]
    intro g hg
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, bne_iff_ne] at hg
    obtain ⟨y, c, _, rfl⟩ := hg
    change Equiv.permCongrHom G.ι (sympTransvOnM S y c) ∈ PSp K₀ V₀ B₀
    rw [sympTransvOnM_spec G y c]
    let g_tr : GammaL K₀ V₀ := ⟨sympTransvG5 B₀ hBa (fun k => G.eF ⟨S.cvec y k⟩) (G.eF ⟨c⟩),
      GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (sympTransvG5_mem_Sp B₀ hBa (fun k => G.eF ⟨S.cvec y k⟩) (G.eF ⟨c⟩)))⟩
    exact ⟨sympTransvG5 B₀ hBa (fun k => G.eF ⟨S.cvec y k⟩) (G.eF ⟨c⟩),
      sympTransvG5_mem_Sp B₀ hBa (fun k => G.eF ⟨S.cvec y k⟩) (G.eF ⟨c⟩),
      fun v hv => ⟨GammaL_apply_ne_zero g_tr hv, projPerm_mk g_tr v hv (GammaL_apply_ne_zero g_tr hv)⟩⟩
  · rintro π ⟨g, hgSp, heq⟩
    have hπ_eq : π = projHom K₀ V₀ ⟨g, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hgSp)⟩ := by
      apply Equiv.ext; intro P
      rw [← Projectivization.mk_rep P]
      obtain ⟨hv', hP⟩ := heq P.rep P.rep_ne_zero
      rw [hP]
      exact (projPerm_mk ⟨g, GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hgSp)⟩ P.rep P.rep_ne_zero hv').symm
    rw [hπ_eq]
    have hcl := Sp_eq_closure_symplecticTransvections_proved B₀ hBa hBnd
    have hg_mem : g ∈ Subgroup.closure
        {t : Perm V₀ | ∃ (v : V₀) (c : K₀), ∀ x, t x = x + (c * B₀ v x) • v} := by
      rw [← hcl]; exact hgSp
    have hsub : ∀ t : Perm V₀, t ∈ Subgroup.closure
        {t : Perm V₀ | ∃ (v : V₀) (c : K₀), ∀ x, t x = x + (c * B₀ v x) • v} →
        (ht : t ∈ GammaL K₀ V₀) →
        projHom K₀ V₀ ⟨t, ht⟩ ∈ (genGroup transvM).map (Equiv.permCongrHom G.ι).toMonoidHom := by
      intro t ht_mem
      induction ht_mem using Subgroup.closure_induction with
      | mem t₀ ht₀ =>
        intro ht0L
        obtain ⟨v, c, hv_eq⟩ := ht₀
        by_cases hc0 : c = 0
        · subst hc0
          have h1 : (⟨t₀, ht0L⟩ : GammaL K₀ V₀) = 1 := Subtype.ext (Equiv.ext fun x => by simp [hv_eq])
          rw [h1, map_one]; exact Subgroup.one_mem _
        · by_cases hv0 : v = 0
          · subst hv0
            have h1 : (⟨t₀, ht0L⟩ : GammaL K₀ V₀) = 1 := Subtype.ext (Equiv.ext fun x => by simp [hv_eq])
            rw [h1, map_one]; exact Subgroup.one_mem _
          · let y := G.ι.symm (Projectivization.mk K₀ v hv0)
            obtain ⟨cy, hcy⟩ := G.hcvec y
            let vy : V₀ := fun k => G.eF ⟨S.cvec y k⟩
            have hvy_nz : vy ≠ 0 := fun h0 => Projectivization.rep_ne_zero (G.ι y)
              (by rw [← hcy, show (fun k => (G.eF ⟨S.cvec y k⟩ : K₀)) = vy from rfl, h0, smul_zero])
            have hmk_vy : Projectivization.mk K₀ vy hvy_nz = G.ι y := by
              rw [← Projectivization.mk_rep (G.ι y)]
              exact (Projectivization.mk_eq_mk_iff K₀ _ _ hvy_nz (Projectivization.rep_ne_zero _)).2
                ⟨cy⁻¹, by rw [← hcy, Units.smul_def, Units.val_inv_eq_inv_val, smul_smul,
                  inv_mul_cancel₀ cy.ne_zero, one_smul]⟩
            obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff K₀ vy v hvy_nz hv0).1
              (hmk_vy.trans (G.ι.apply_symm_apply _))
            -- `hd : d • v = vy`, hence `v = (d⁻¹ : K₀) • vy`.
            have hv_vy : ((d⁻¹ : K₀ˣ) : K₀) • vy = v := by
              rw [← hd, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
            let c' : Fin S.q := (G.eF.symm (c * ((d⁻¹ : K₀ˣ) : K₀) * ((d⁻¹ : K₀ˣ) : K₀))).1
            have hc'_nz : c' ≠ S.zeroQ := fun h0 => by
              have h1 : (G.eF ⟨c'⟩ : K₀) = 0 := by rw [h0, G.hzeroQ]
              have h2 : (G.eF ⟨c'⟩ : K₀) = c * ((d⁻¹ : K₀ˣ) : K₀) * ((d⁻¹ : K₀ˣ) : K₀) := G.eF.apply_symm_apply _
              exact mul_ne_zero (mul_ne_zero hc0 (d⁻¹).ne_zero) (d⁻¹).ne_zero (h2.symm.trans h1)
            have hmem_tM : sympTransvOnM S y c' ∈ transvM := by
              simp only [transvM, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
                true_and, bne_iff_ne]
              exact ⟨y, c', hc'_nz, rfl⟩
            have ht0_sy : sympTransvG5 B₀ hBa vy (G.eF ⟨c'⟩) = t₀ := by
              ext x k
              rw [hv_eq x]
              dsimp only [sympTransvG5, Equiv.coe_fn_mk]
              have hc'v : (G.eF ⟨c'⟩ : K₀) = c * ((d⁻¹ : K₀ˣ) : K₀) * ((d⁻¹ : K₀ˣ) : K₀) :=
                G.eF.apply_symm_apply _
              suffices hvec : x + ((G.eF ⟨c'⟩ : K₀) * B₀ vy x) • vy = x + (c * B₀ v x) • v from
                congrFun hvec k
              rw [hc'v]
              calc x + ((c * ((d⁻¹ : K₀ˣ) : K₀) * ((d⁻¹ : K₀ˣ) : K₀)) * B₀ vy x) • vy
                  = x + (c * (((d⁻¹ : K₀ˣ) : K₀) * B₀ vy x)) • (((d⁻¹ : K₀ˣ) : K₀) • vy) := by
                      rw [smul_smul]; congr 2; ring
                _ = x + (c * B₀ (((d⁻¹ : K₀ˣ) : K₀) • vy) x) • (((d⁻¹ : K₀ˣ) : K₀) • vy) := by
                      rw [LinearMap.BilinForm.smul_left]
                _ = x + (c * B₀ v x) • v := by rw [hv_vy]
            have hproj : projHom K₀ V₀ ⟨t₀, ht0L⟩ = Equiv.permCongrHom G.ι (sympTransvOnM S y c') := by
              rw [sympTransvOnM_spec G y c']; congr 1; apply Subtype.ext; exact ht0_sy.symm
            rw [hproj]
            exact ⟨sympTransvOnM S y c', Subgroup.subset_closure hmem_tM, rfl⟩
      | one => intro h1; rw [show (⟨1, h1⟩ : GammaL K₀ V₀) = 1 from rfl, map_one]; exact Subgroup.one_mem _
      | mul t₁ t₂ ht1 ht2 ih1 ih2 =>
        intro h12
        have ht1L : t₁ ∈ GammaL K₀ V₀ := GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (by rw [hcl]; exact ht1))
        have ht2L : t₂ ∈ GammaL K₀ V₀ := GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (by rw [hcl]; exact ht2))
        rw [show (⟨t₁ * t₂, h12⟩ : GammaL K₀ V₀) = ⟨t₁, ht1L⟩ * ⟨t₂, ht2L⟩ from rfl, map_mul]
        exact Subgroup.mul_mem _ (ih1 ht1L) (ih2 ht2L)
      | inv t₀ ht0 ih =>
        intro ht0iL
        have ht0L : t₀ ∈ GammaL K₀ V₀ := GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ (by rw [hcl]; exact ht0))
        rw [show (⟨t₀⁻¹, ht0iL⟩ : GammaL K₀ V₀) = (⟨t₀, ht0L⟩ : GammaL K₀ V₀)⁻¹ from rfl, map_inv]
        exact Subgroup.inv_mem _ (ih ht0L)
    exact hsub g hg_mem (GLV_le_GammaL K₀ V₀ (Sp_le_GLV K₀ V₀ B₀ hgSp))

/-- Exact action of `frobOnM S σ` transported along `G.ι`. -/
theorem frobOnM_spec {n M : ℕ} {perp : Fin M → Fin M → Bool}
    {line : Fin M → Fin M → Fin M → Bool} {S : SympSpaceData M}
    (G : VerifiedSympGeom n M perp line S) (σ : Fin S.q → Fin S.q)
    (hσ : isFieldAutTableB S.q S.addT S.mulT S.zeroQ S.oneQ σ = true) :
    let K₀ := GaloisField 2 G.f_S
    let V₀ := Fin (2 * S.m) → K₀
    let B₀ := stdSympEven K₀ S.m
    let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
    ∃ τ : K₀ ≃+* K₀,
      (∀ a : Fin S.q, (G.eF ⟨σ a⟩ : K₀) = τ (G.eF ⟨a⟩)) ∧
      Equiv.permCongrHom G.ι (frobOnM S σ) =
        projHom K₀ V₀ ⟨frobPermG5 (2 * S.m) τ, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ)⟩ := by
  classical
  let _ := G.instField
  let _ := G.instCharP
  let K₀ := GaloisField 2 G.f_S
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  let V₀ := Fin (2 * S.m) → K₀
  let B₀ := stdSympEven K₀ S.m
  let _ : Nontrivial V₀ := nontrivialVecEven (by have := G.hm_S; omega)
  simp only [isFieldAutTableB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies] at hσ
  obtain ⟨⟨⟨_, _⟩, hσ_nd⟩, hσ_hom⟩ := hσ
  have hσ_inj : Function.Injective σ := fun a b h =>
    (List.nodup_map_iff_inj_on (List.nodup_finRange S.q)).1 hσ_nd a (List.mem_finRange a) b (List.mem_finRange b) h
  let τFun : K₀ → K₀ := fun x => G.eF ⟨σ (G.eF.symm x).1⟩
  have hτ_inj : Function.Injective τFun := fun x y h =>
    G.eF.symm.injective (congrArg FinF.mk (hσ_inj (congrArg FinF.val (G.eF.injective h))))
  let τ : K₀ ≃+* K₀ :=
    { Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).2 ⟨hτ_inj, rfl⟩) with
      map_mul' := fun x y => by
        let a := (G.eF.symm x).1; let b := (G.eF.symm y).1
        have ha : (G.eF ⟨a⟩ : K₀) = x := G.eF.apply_symm_apply x
        have hb : (G.eF ⟨b⟩ : K₀) = y := G.eF.apply_symm_apply y
        have hxy : (G.eF.symm (x * y)).1 = S.mulT a b := by
          have : (G.eF ⟨S.mulT a b⟩ : K₀) = x * y := by rw [G.hmulT, ha, hb]
          exact congrArg FinF.val (G.eF.injective (by rw [G.eF.apply_symm_apply, this]))
        change (G.eF ⟨σ (G.eF.symm (x * y)).1⟩ : K₀) = G.eF ⟨σ a⟩ * G.eF ⟨σ b⟩
        rw [hxy, (hσ_hom a b).2, G.hmulT]
      map_add' := fun x y => by
        let a := (G.eF.symm x).1; let b := (G.eF.symm y).1
        have ha : (G.eF ⟨a⟩ : K₀) = x := G.eF.apply_symm_apply x
        have hb : (G.eF ⟨b⟩ : K₀) = y := G.eF.apply_symm_apply y
        have hxy : (G.eF.symm (x + y)).1 = S.addT a b := by
          have : (G.eF ⟨S.addT a b⟩ : K₀) = x + y := by rw [G.haddT, ha, hb]
          exact congrArg FinF.val (G.eF.injective (by rw [G.eF.apply_symm_apply, this]))
        change (G.eF ⟨σ (G.eF.symm (x + y)).1⟩ : K₀) = G.eF ⟨σ a⟩ + G.eF ⟨σ b⟩
        rw [hxy, (hσ_hom a b).1, G.haddT] }
  have hτ_spec : ∀ a : Fin S.q, (G.eF ⟨σ a⟩ : K₀) = τ (G.eF ⟨a⟩) := fun a => by
    change G.eF ⟨σ a⟩ = G.eF ⟨σ (G.eF.symm (G.eF ⟨a⟩)).1⟩
    simp
  let g_fr : GammaL K₀ V₀ := ⟨frobPermG5 (2 * S.m) τ, GammaSp_le_GammaL B₀ (frobPermG5_mem_gammaSp S.m τ)⟩
  let f : Fin M → Fin M := fun x => findPointOfVec S (fun k => σ (S.cvec x k))
  have hf_ι : ∀ x : Fin M, G.ι (f x) = projHom K₀ V₀ g_fr (G.ι x) := by
    intro x
    obtain ⟨cx, hcx⟩ := G.hcvec x
    let ux : V₀ := fun k => G.eF ⟨S.cvec x k⟩
    have hux_nz : ux ≠ 0 := fun h0 => Projectivization.rep_ne_zero (G.ι x)
      (by rw [← hcx, show (fun k => (G.eF ⟨S.cvec x k⟩ : K₀)) = ux from rfl, h0, smul_zero])
    have hw_eq : (fun k => (G.eF ⟨σ (S.cvec x k)⟩ : K₀)) = g_fr.1 ux :=
      funext fun k => hτ_spec (S.cvec x k)
    have hw_nz : ∃ k, σ (S.cvec x k) ≠ S.zeroQ := by
      by_contra hall; push Not at hall
      have h0 : g_fr.1 ux = 0 := by rw [← hw_eq]; ext k; change G.eF ⟨σ (S.cvec x k)⟩ = 0; rw [hall k, G.hzeroQ]
      exact GammaL_apply_ne_zero g_fr hux_nz h0
    have hmk_ux : Projectivization.mk K₀ ux hux_nz = G.ι x := by
      rw [← Projectivization.mk_rep (G.ι x)]
      exact (Projectivization.mk_eq_mk_iff K₀ _ _ hux_nz (Projectivization.rep_ne_zero _)).2
        ⟨cx⁻¹, by rw [← hcx, Units.smul_def, Units.val_inv_eq_inv_val, smul_smul,
          inv_mul_cancel₀ cx.ne_zero, one_smul]⟩
    change G.ι (findPointOfVec S _) = projPerm g_fr (G.ι x)
    rw [G.hfind _ hw_nz, ← hmk_ux, projPerm_mk g_fr ux hux_nz (GammaL_apply_ne_zero g_fr hux_nz)]
    exact (Projectivization.mk_eq_mk_iff K₀ _ _ _ _).2 ⟨1, by simpa using hw_eq.symm⟩
  have hfinj : Function.Injective f := fun x₁ x₂ h =>
    G.ι.injective ((projHom K₀ V₀ g_fr).injective (by rw [← hf_ι x₁, ← hf_ι x₂, h]))
  have hnd : ((List.finRange M).map f).Nodup :=
    (List.nodup_map_iff_inj_on (List.nodup_finRange M)).2 fun x₁ _ x₂ _ h => hfinj h
  have hfrob_eq : frobOnM S σ = permOfFun f := by
    change (if ((List.finRange M).map f).Nodup then permOfFun f else 1) = permOfFun f
    simp only [hnd, ↓reduceIte]
  refine ⟨τ, hτ_spec, ?_⟩
  rw [hfrob_eq]
  apply Equiv.ext; intro P
  obtain ⟨x, rfl⟩ := G.ι.surjective P
  change G.ι (permOfFun f (G.ι.symm (G.ι x))) = projHom K₀ V₀ g_fr (G.ι x)
  simp only [Equiv.symm_apply_apply, permOfFun_apply hfinj, hf_ι x]

end GaloisGroups.E2E.Primitive

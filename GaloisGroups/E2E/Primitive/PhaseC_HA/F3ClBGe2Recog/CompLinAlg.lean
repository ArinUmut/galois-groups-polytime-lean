import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound

/-!
# Stage 2 Linear Algebra and `c2FQCheckField` Completeness
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: `ZMod p` rank, determinant, and greedy basis extraction completeness -/

/-- The rank returned by `c2RankZMod` equals the `ZMod p`-dimension of the row span. -/
lemma c2RankZMod_eq_finrank_span {p d : ℕ} [hp : Fact p.Prime] (rows : List (Fin d → ZMod p)) :
    c2RankZMod p d rows = Module.finrank (ZMod p) (Submodule.span (ZMod p) {r | r ∈ rows}) := by
  classical
  set res := c2FieldRref d rows
  have hrref_eq : c2RrefZMod p d rows = res := c2RrefZMod_eq_field rows
  have hinv := c2FieldRref_inv rows
  have hrk_eq : c2RankZMod p d rows = res.1 := by unfold c2RankZMod; rw [hrref_eq]
  set S : Submodule (ZMod p) (Fin d → ZMod p) := Submodule.span (ZMod p) {r | r ∈ rows}
  let K : Submodule (ZMod p) (Fin d → ZMod p) :=
    { carrier := {v | ∀ r ∈ rows, ∑ j : Fin d, r j * v j = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun ha hb r hr => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha r hr, hb r hr, add_zero]
      smul_mem' := fun c v ha r hr => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin d, r j * (c * v j) = c * ∑ j : Fin d, r j * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [ha r hr, mul_zero] }
  -- Step 1: `finrank K = d - res.1` via `c2NullspaceZMod p d rows`
  set ns := c2NullspaceZMod p d rows
  set freeCols := (List.finRange d).filter fun c => !(res.2.1.any (· == c))
  have hns_eq : ns = freeCols.map fun fc c =>
      if c == fc then (1 : ZMod p) else match (List.range res.1).find? fun i =>
        res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
      | none => 0 | some rowIdx => -(res.2.2.getD rowIdx (fun _ => 0) fc) := by
    unfold ns c2NullspaceZMod; rw [hrref_eq]; rfl
  have hns_len : ns.length = freeCols.length := by rw [hns_eq, List.length_map]
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange d).filter _
  have hres_le : res.1 ≤ d := by
    rw [← hinv.hlen, ← List.toFinset_card_of_nodup hinv.hnodup]
    exact (Finset.card_le_univ _).trans (by simp)
  have hfc_len : freeCols.length = d - res.1 := by
    have hto : freeCols.toFinset = Finset.univ \ res.2.1.toFinset := by
      ext c; simp only [freeCols, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
        Bool.not_eq_true', Finset.mem_sdiff, Finset.mem_univ]
      constructor
      · intro h hmem
        have h1 : res.2.1.any (· == c) = true := List.any_eq_true.2 ⟨c, hmem, beq_self_eq_true c⟩
        rw [h1] at h; cases h
      · intro h
        exact Bool.eq_false_iff.2 fun h1 => by
          obtain ⟨x, hx, hxe⟩ := List.any_eq_true.1 h1; exact h (beq_iff_eq.1 hxe ▸ hx)
    have hcard := List.toFinset_card_of_nodup hfc_nd
    rw [hto, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen] at hcard
    exact hcard.symm
  let nsVec : Fin ns.length → K := fun i => ⟨ns[i.1]'i.2, c2NullspaceZMod_mem_orth rows (List.getElem_mem i.2)⟩
  have hns_ind : LinearIndependent (ZMod p) nsVec := by
    rw [Fintype.linearIndependent_iff]
    intro cs hsum
    have h0 : (fun col => ∑ i : Fin ns.length, cs i * (ns[i.1]'i.2) col) = 0 := funext fun col => by
      have h1 := congrFun (congrArg Subtype.val hsum) col
      simpa [nsVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    intro i
    have hi_fc : i.1 < freeCols.length := hns_len ▸ i.2
    set fc := freeCols[i.1]'hi_fc
    have hval := congrFun h0 fc
    have hfc_nmem : fc ∉ res.2.1 := fun h => by
      have hm : (!(res.2.1.any (· == fc))) = true := (List.mem_filter.1 (List.getElem_mem hi_fc)).2
      have h1 : res.2.1.any (· == fc) = true := List.any_eq_true.2 ⟨fc, h, beq_self_eq_true fc⟩
      rw [h1] at hm; simp at hm
    have hfk_none : ((List.range res.1).find? fun t =>
        res.2.1.getD t ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) fc.isLt⟩ == fc) = none := by
      rw [List.find?_eq_none]; intro t ht
      have ht' : t < res.2.1.length := hinv.hlen.symm ▸ (List.mem_range.1 ht)
      rw [List.getD_eq_getElem _ _ ht', beq_iff_eq]; exact fun h => hfc_nmem (h ▸ List.getElem_mem ht')
    have honly : (∑ j : Fin ns.length, cs j * (ns[j.1]'j.2) fc) = cs i := by
      refine (Finset.sum_eq_single i (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ i) h)).trans ?_
      · have hj_fc : j.1 < freeCols.length := hns_len ▸ j.2
        have hne : fc ≠ freeCols[j.1]'hj_fc := fun h => hj (Fin.ext (hfc_nd.getElem_inj_iff.1 h).symm)
        have hget : (ns[j.1]'j.2) fc = 0 := by
          have hge := congrFun (List.getElem_of_eq hns_eq j.2) fc
          rw [hge, List.getElem_map]
          change (if (fc == freeCols[j.1]'hj_fc) = true then (1 : ZMod p) else
            match (List.range res.1).find? _ with | none => 0 | some _ => _) = 0
          rw [beq_eq_false_iff_ne.2 hne, hfk_none]; rfl
        rw [hget, mul_zero]
      · have hget : (ns[i.1]'i.2) fc = 1 := by
          have hge := congrFun (List.getElem_of_eq hns_eq i.2) fc
          rw [hge, List.getElem_map]
          change (if (fc == fc) = true then (1 : ZMod p) else _) = 1
          simp
        rw [hget, mul_one]
    rwa [honly] at hval
  have hns_top : Submodule.span (ZMod p) (Set.range nsVec) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨v, hv⟩ _
    obtain ⟨cs, hcs⟩ := c2NullspaceZMod_span_ker rows v hv
    have heq : (⟨v, hv⟩ : K) = ∑ i : Fin ns.length, cs i • nsVec i := Subtype.ext (funext fun col => by
      change v col = (∑ i : Fin ns.length, cs i • nsVec i : K).1 col
      rw [Submodule.coe_sum, Finset.sum_apply, hcs]
      exact Finset.sum_congr rfl fun i _ => rfl)
    rw [heq]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hK_dim : Module.finrank (ZMod p) K = d - res.1 := by
    have h1 := finrank_span_eq_card hns_ind
    rw [hns_top, finrank_top, Fintype.card_fin, hns_len, hfc_len] at h1
    exact h1
  -- Step 2: `finrank S + finrank K = d` via evaluation `(Fin d → ZMod p) →ₗ[ZMod p] Dual (ZMod p) S`
  let φ : (Fin d → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) S :=
    { toFun := fun v =>
        { toFun := fun u => ∑ j : Fin d, u.1 j * v j
          map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u => by
            simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      map_add' := fun v₁ v₂ => LinearMap.ext fun u => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => LinearMap.ext fun u => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hker_φ : LinearMap.ker φ = K := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
    constructor
    · intro h r hr; exact h ⟨r, Submodule.subset_span hr⟩
    · intro h ⟨u, hu⟩
      refine Submodule.span_induction (p := fun u _ => ∑ j : Fin d, u j * v j = 0)
        (fun r hr => h r hr) (by simp)
        (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
        (fun c a _ ha => by
          simp only [Pi.smul_apply, smul_eq_mul]
          calc ∑ j : Fin d, c * a j * v j = c * ∑ j : Fin d, a j * v j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := by rw [ha, mul_zero]) hu
  have hsurj_φ : Function.Surjective φ := fun ψ => by
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
    let ψ' : Module.Dual (ZMod p) (Fin d → ZMod p) := ψ.comp (Submodule.linearProjOfIsCompl S T hT)
    refine ⟨fun j => ψ' (Pi.single j 1), LinearMap.ext fun u => ?_⟩
    change ∑ j : Fin d, u.1 j * ψ' (Pi.single j 1) = ψ u
    have hu_exp : u.1 = ∑ j : Fin d, u.1 j • Pi.single j (1 : ZMod p) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ j : Fin d, u.1 j * ψ' (Pi.single j 1)
        = ψ' (∑ j : Fin d, u.1 j • Pi.single j (1 : ZMod p)) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
      _ = ψ' u.1 := by rw [← hu_exp]
      _ = ψ u := congrArg ψ (Submodule.linearProjOfIsCompl_apply_left hT u)
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.2 hsurj_φ, finrank_top, Subspace.dual_finrank_eq, hker_φ, hK_dim,
    Module.finrank_fin_fun] at hdim_sum
  rw [hrk_eq]; omega

lemma c2FieldDetStep_ne_zero_of_no_orth {K : Type*} [Field K] [DecidableEq K] {d : ℕ} :
    ∀ (cols : List (Fin d)) (mat0 : List (Fin d → K)) (acc : K),
      cols.Nodup → mat0.length = cols.length → acc ≠ 0 →
      (∀ row ∈ mat0, ∀ j, j ∉ cols → row j = 0) →
      (∀ v : Fin d → K, (∃ j ∈ cols, v j ≠ 0) → ∃ row ∈ mat0, ∑ j : Fin d, row j * v j ≠ 0) →
      c2FieldDetStep d cols mat0 acc ≠ 0
  | [], _, acc, _, _, hacc, _, _ => by simpa [c2FieldDetStep] using hacc
  | col :: cols, mat0, acc, hnd, hlen, hacc, hzero, hno => by
    unfold c2FieldDetStep; dsimp only
    cases hfind : (mat0.mapIdx fun i row => (i, row)).find? fun pr => decide (pr.2 col ≠ 0) with
    | none =>
      exfalso
      obtain ⟨row, hrow, hnz⟩ := hno (Pi.single col 1) ⟨col, List.mem_cons_self, by simp⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
      have h1 := List.find?_eq_none.1 hfind (i, mat0[i]'hi) (List.mem_mapIdx.2 ⟨i, hi, rfl⟩)
      have h0 : (mat0[i]'hi) col = 0 := by simpa using h1
      have hsum : ∑ j : Fin d, (mat0[i]'hi) j * (Pi.single col (1 : K) : Fin d → K) j = 0 := by
        rw [Finset.sum_eq_single col (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          (fun h => absurd (Finset.mem_univ col) h), Pi.single_eq_same, mul_one, h0]
      exact hnz hsum
    | some pr =>
      rcases pr with ⟨pivIdx, pivRow⟩; dsimp only
      have hpiv_nz : pivRow col ≠ 0 := by simpa using List.find?_some hfind
      obtain ⟨hpiv_lt, hpiv_eq⟩ := c2MemMapIdx (List.mem_of_find?_eq_some hfind)
      have hacc1 : (if pivIdx == 0 then acc else -acc) ≠ 0 := by split_ifs <;> simp [hacc]
      have hacc2 : (if pivIdx == 0 then acc else -acc) * pivRow col ≠ 0 := mul_ne_zero hacc1 hpiv_nz
      have hnd_tail := (List.nodup_cons.1 hnd).2
      have hcol_nmem := (List.nodup_cons.1 hnd).1
      set rest := (mat0.mapIdx fun i row => (i, row)).filterMap fun (i, row) =>
        if i == pivIdx then none else some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)
      have hrest_len : rest.length = cols.length := by
        have hlen_sub : ∀ (l : List (ℕ × (Fin d → K))) (k : ℕ),
            (l.map Prod.fst).Nodup → k ∈ l.map Prod.fst →
            (l.filterMap fun (i, row) => if i == k then none else
              some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)).length + 1 = l.length := by
          intro l; induction l with
          | nil => intro _ _ h; cases h
          | cons hd tl ih =>
            intro k hnd_fst hk
            rw [List.map_cons, List.nodup_cons] at hnd_fst
            by_cases hke : hd.1 = k
            · have hnone : (tl.filterMap fun (i, row) => if i == k then none else
                  some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)).length = tl.length := by
                have hfl : ∀ l' : List (ℕ × (Fin d → K)), k ∉ l'.map Prod.fst →
                    (l'.filterMap fun (i, row) => if i == k then none else
                      some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)) =
                    l'.map fun (_, row) c => row c - row col * (pivRow col)⁻¹ * pivRow c := fun l' => by
                  induction l' with
                  | nil => intro _; rfl
                  | cons q qs ihq =>
                    intro hk'
                    have hqne : q.1 ≠ k := fun h => hk' (h ▸ List.mem_cons_self)
                    simp only [List.filterMap_cons, List.map_cons, beq_eq_false_iff_ne.2 hqne, Bool.false_eq_true, ↓reduceIte]
                    exact congrArg _ (ihq fun h => hk' (List.mem_cons_of_mem _ h))
                rw [hfl tl (hke ▸ hnd_fst.1), List.length_map]
              simp only [List.filterMap_cons, hke, beq_self_eq_true, ↓reduceIte, List.length_cons, hnone]
            · have hktl : k ∈ tl.map Prod.fst := (List.mem_cons.1 hk).resolve_left (Ne.symm hke)
              have hih := ih k hnd_fst.2 hktl
              have hcons : ((hd :: tl).filterMap fun (i, row) => if i == k then none else
                  some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)) =
                (fun c => hd.2 c - hd.2 col * (pivRow col)⁻¹ * pivRow c) ::
                  (tl.filterMap fun (i, row) => if i == k then none else
                    some (fun c => row c - row col * (pivRow col)⁻¹ * pivRow c)) := by
                simp only [List.filterMap_cons, beq_eq_false_iff_ne.2 hke, Bool.false_eq_true, ↓reduceIte]
              rw [hcons, List.length_cons, List.length_cons]; omega
        have hfst_eq : ((mat0.mapIdx fun i row => (i, row)).map Prod.fst) = List.range mat0.length := by
          refine List.ext_getElem (by simp) fun i hi _ => by simp
        have h1 := hlen_sub (mat0.mapIdx fun i row => (i, row)) pivIdx
          (by rw [hfst_eq]; exact List.nodup_range) (by rw [hfst_eq]; exact List.mem_range.2 hpiv_lt)
        rw [List.length_mapIdx] at h1
        have hrest_eq : rest.length + 1 = mat0.length := h1
        have hlen' : mat0.length = cols.length + 1 := by simpa using hlen
        omega
      refine c2FieldDetStep_ne_zero_of_no_orth cols rest _ hnd_tail hrest_len hacc2 ?_ ?_
      · intro r hr j hj
        obtain ⟨⟨i, row⟩, hmem, hstep⟩ := List.mem_filterMap.1 hr
        obtain ⟨hi, hrow_eq⟩ := c2MemMapIdx hmem
        dsimp only at hstep
        by_cases hie : i = pivIdx
        · simp [hie] at hstep
        · simp only [beq_eq_false_iff_ne.2 hie, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
          subst hstep
          by_cases hjc : j = col
          · subst hjc; simp [mul_assoc, inv_mul_cancel₀ hpiv_nz]
          · have hjn : j ∉ col :: cols := fun h => (List.mem_cons.1 h).elim hjc hj
            dsimp only
            rw [hzero row (hrow_eq ▸ List.getElem_mem hi) j hjn,
              hzero pivRow (hpiv_eq ▸ List.getElem_mem hpiv_lt) j hjn]; ring
      · intro v ⟨j0, hj0, hvj0⟩
        by_contra hall; push Not at hall
        let c0 : K := -(pivRow col)⁻¹ * ∑ j ∈ Finset.univ.erase col, pivRow j * v j
        let v' : Fin d → K := Function.update v col c0
        have hv'_col : ∑ j : Fin d, pivRow j * v' j = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col)]
          have hrest_sum : ∑ j ∈ Finset.univ.erase col, pivRow j * v' j =
              ∑ j ∈ Finset.univ.erase col, pivRow j * v j :=
            Finset.sum_congr rfl fun j hj => by dsimp only [v']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hrest_sum]; dsimp only [v']; rw [Function.update_self]
          simp only [c0]; field_simp [hpiv_nz]; ring
        have hj0_ne : j0 ≠ col := fun h => hcol_nmem (h ▸ hj0)
        obtain ⟨row, hrow, hnz⟩ := hno v' ⟨j0, List.mem_cons_of_mem _ hj0, by
          dsimp only [v']; rwa [Function.update_of_ne hj0_ne]⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
        by_cases hip : i = pivIdx
        · subst hip; rw [hpiv_eq] at hnz; exact hnz hv'_col
        · let r : Fin d → K := fun c => (mat0[i]'hi) c - (mat0[i]'hi) col * (pivRow col)⁻¹ * pivRow c
          have hr_mem : r ∈ rest := List.mem_filterMap.2
            ⟨(i, mat0[i]'hi), List.mem_mapIdx.2 ⟨i, hi, rfl⟩, by simp [hip, r]⟩
          have hr_col : r col = 0 := by simp [r, mul_assoc, inv_mul_cancel₀ hpiv_nz]
          have hrv' : ∑ j : Fin d, r j * v' j = 0 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col), hr_col, zero_mul, zero_add]
            have heq : ∑ j ∈ Finset.univ.erase col, r j * v' j = ∑ j : Fin d, r j * v j := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ col), hr_col, zero_mul, zero_add]
              exact Finset.sum_congr rfl fun j hj => by dsimp only [v']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [heq]; exact hall r hr_mem
          have hsum0 : ∑ j : Fin d, (mat0[i]'hi) j * v' j = 0 := by
            have hlin : ∑ j : Fin d, (mat0[i]'hi) j * v' j =
                (∑ j : Fin d, r j * v' j) + ((mat0[i]'hi) col * (pivRow col)⁻¹) * ∑ j : Fin d, pivRow j * v' j := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by dsimp only [r]; ring
            rw [hlin, hrv', hv'_col, mul_zero, add_zero]
          exact hnz hsum0

/-- If no nonzero vector is orthogonal to every row of `mat`, then `c2DetZMod p d mat ≠ 0`. -/
lemma c2DetZMod_ne_zero_of_no_orth {p d : ℕ} [Fact p.Prime] {mat : Fin d → Fin d → ZMod p}
    (hno : ∀ v : Fin d → ZMod p, v ≠ 0 → ∃ i : Fin d, ∑ j : Fin d, mat i j * v j ≠ 0) :
    c2DetZMod p d mat ≠ 0 := by
  rw [c2DetZMod, c2DetZModStep_eq_field]
  exact c2FieldDetStep_ne_zero_of_no_orth (List.finRange d) ((List.finRange d).map mat) 1
    (List.nodup_finRange d) (by simp) one_ne_zero
    (fun _ _ j hj => absurd (List.mem_finRange j) hj)
    fun v ⟨j0, _, hvj0⟩ => by
      obtain ⟨i, hi⟩ := hno v fun h0 => hvj0 (congrFun h0 j0)
      exact ⟨mat i, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩

/-- Exact specification of greedy basis extraction `c2ExtractBasisZMod`. -/
lemma c2ExtractBasisZMod_spec {p d : ℕ} [hp : Fact p.Prime] (vecs : List (Fin d → ZMod p)) :
    let B := c2ExtractBasisZMod p d vecs
    (∀ v ∈ B, v ∈ vecs) ∧
    LinearIndependent (ZMod p) (fun i : Fin B.length => B[i.1]'i.2) ∧
    Submodule.span (ZMod p) {v | v ∈ B} = Submodule.span (ZMod p) {v | v ∈ vecs} ∧
    B.length = Module.finrank (ZMod p) (Submodule.span (ZMod p) {v | v ∈ vecs}) ∧
    (∀ v0 rest, vecs = v0 :: rest → v0 ≠ 0 → B.head? = some v0) := by
  classical
  let step : List (Fin d → ZMod p) × ℕ → (Fin d → ZMod p) → List (Fin d → ZMod p) × ℕ :=
    fun st v => let r' := c2RankZMod p d (st.1 ++ [v]); if r' == st.2 + 1 then (st.1 ++ [v], r') else st
  have hinv : ∀ (l : List (Fin d → ZMod p)) (acc : List (Fin d → ZMod p)) (r : ℕ),
      r = acc.length →
      LinearIndependent (ZMod p) (fun i : Fin acc.length => acc[i.1]'i.2) →
      let res := l.foldl step (acc, r)
      res.2 = res.1.length ∧
      (∀ v ∈ res.1, v ∈ acc ∨ v ∈ l) ∧
      LinearIndependent (ZMod p) (fun i : Fin res.1.length => res.1[i.1]'i.2) ∧
      Submodule.span (ZMod p) {v | v ∈ res.1} = Submodule.span (ZMod p) ({v | v ∈ acc} ∪ {v | v ∈ l}) ∧
      (acc ≠ [] → res.1.head? = acc.head?) := by
    intro l; induction l with
    | nil =>
      intro acc r hr hind
      refine ⟨hr, fun v hv => Or.inl hv, hind, by simp, fun _ => rfl⟩
    | cons v rest ih =>
      intro acc r hr hind
      have hacc_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) {w | w ∈ acc}) = acc.length := by
        have h1 := finrank_span_eq_card hind
        have hrng : Set.range (fun i : Fin acc.length => acc[i.1]'i.2) = {w | w ∈ acc} := by
          ext w; constructor
          · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
          · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨i, hi⟩, rfl⟩
        rw [hrng, Fintype.card_fin] at h1; exact h1
      have hset_app : {w | w ∈ acc ++ [v]} = insert v {w | w ∈ acc} := by
        ext w; simp [or_comm]
      by_cases hv_in : v ∈ Submodule.span (ZMod p) {w | w ∈ acc}
      · have hspan_eq : Submodule.span (ZMod p) {w | w ∈ acc ++ [v]} = Submodule.span (ZMod p) {w | w ∈ acc} := by
          rw [hset_app, Submodule.span_insert_eq_span hv_in]
        have hr' : c2RankZMod p d (acc ++ [v]) = acc.length := by
          rw [c2RankZMod_eq_finrank_span, hspan_eq, hacc_dim]
        have hstep : step (acc, r) v = (acc, r) := by
          dsimp only [step]; rw [hr', hr]; simp
        dsimp only; rw [List.foldl_cons, hstep]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih acc r hr hind
        refine ⟨h1, fun w hw => (h2 w hw).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)), h3, ?_, h5⟩
        rw [h4]; refine le_antisymm (Submodule.span_mono fun w hw => hw.elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)))
          (Submodule.span_le.2 fun w hw => ?_)
        rcases hw with h | h
        · exact Submodule.subset_span (Or.inl h)
        · rcases List.mem_cons.1 h with rfl | hrest
          · exact Submodule.span_mono Set.subset_union_left hv_in
          · exact Submodule.subset_span (Or.inr hrest)
      · have hind' : LinearIndependent (ZMod p) (fun i : Fin (acc ++ [v]).length => (acc ++ [v])[i.1]'i.2) := by
          rw [Fintype.linearIndependent_iff]; intro cs hsum
          have hlen_app : (acc ++ [v]).length = acc.length + 1 := by simp
          have hsplit : ∑ i : Fin (acc ++ [v]).length, cs i • (acc ++ [v])[i.1]'i.2 =
              (∑ i : Fin acc.length, cs ⟨i.1, by omega⟩ • acc[i.1]'i.2) +
                cs ⟨acc.length, by omega⟩ • v := by
            let e0 : Fin (acc.length + 1) ≃ Fin (acc ++ [v]).length := finCongr hlen_app.symm
            rw [← Equiv.sum_comp e0, Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              have hidx : e0 i.castSucc = ⟨i.1, by omega⟩ := Fin.ext rfl
              rw [hidx]; simp only [List.getElem_append_left i.2]
            · have hidx : e0 (Fin.last acc.length) = ⟨acc.length, by omega⟩ := Fin.ext rfl
              rw [hidx]; simp only [List.getElem_append_right (le_refl acc.length),
                Nat.sub_self, List.getElem_cons_zero]
          rw [hsplit] at hsum
          have hlast0 : cs ⟨acc.length, by omega⟩ = 0 := by
            by_contra hnz
            apply hv_in
            have h1 : cs ⟨acc.length, by omega⟩ • v =
                -(∑ i : Fin acc.length, cs ⟨i.1, by omega⟩ • acc[i.1]'i.2) :=
              eq_neg_of_add_eq_zero_right hsum
            have h2 := congrArg ((cs ⟨acc.length, by omega⟩)⁻¹ • ·) h1
            rw [inv_smul_smul₀ hnz] at h2; rw [h2]
            exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (List.getElem_mem i.2))))
          rw [hlast0, zero_smul, add_zero] at hsum
          have hprev0 := (Fintype.linearIndependent_iff.1 hind) (fun i => cs ⟨i.1, by omega⟩) hsum
          intro i
          by_cases hi : i.1 < acc.length
          · exact (show i = ⟨i.1, by omega⟩ from Fin.ext rfl) ▸ hprev0 ⟨i.1, hi⟩
          · have hieq : i.1 = acc.length := by have := i.2; omega
            exact (show i = ⟨acc.length, by omega⟩ from Fin.ext hieq) ▸ hlast0
        have hr' : c2RankZMod p d (acc ++ [v]) = acc.length + 1 := by
          rw [c2RankZMod_eq_finrank_span]
          have h1 := finrank_span_eq_card hind'
          have hrng : Set.range (fun i : Fin (acc ++ [v]).length => (acc ++ [v])[i.1]'i.2) = {w | w ∈ acc ++ [v]} := by
            ext w; constructor
            · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
            · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨i, hi⟩, rfl⟩
          rw [hrng, Fintype.card_fin, List.length_append, List.length_singleton] at h1; exact h1
        have hstep : step (acc, r) v = (acc ++ [v], acc.length + 1) := by
          dsimp only [step]; rw [hr', hr]; simp
        dsimp only; rw [List.foldl_cons, hstep]
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (acc ++ [v]) (acc.length + 1) (by simp) hind'
        refine ⟨h1, fun w hw => ?_, h3, ?_, fun hne => ?_⟩
        · rcases h2 w hw with h | h
          · rcases List.mem_append.1 h with ha | hv1
            · exact Or.inl ha
            · exact Or.inr (List.mem_singleton.1 hv1 ▸ List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem _ h)
        · rw [h4]; congr 1; ext w; simp [or_assoc, or_comm, or_left_comm]
        · rw [h5 (by simp), List.head?_append_of_ne_nil _ hne]
  haveI : IsEmpty (Fin ([] : List (Fin d → ZMod p)).length) := ⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := hinv vecs [] 0 rfl linearIndependent_empty_type
  have hB_eq : c2ExtractBasisZMod p d vecs = (vecs.foldl step ([], 0)).1 := rfl
  have hspan_eq : Submodule.span (ZMod p) {v | v ∈ c2ExtractBasisZMod p d vecs} =
      Submodule.span (ZMod p) {v | v ∈ vecs} := by
    rw [hB_eq, h4]; simp
  refine ⟨fun v hv => (h2 v hv).resolve_left (by simp), h3, hspan_eq, ?_, ?_⟩
  · have hrng : Set.range (fun i : Fin (c2ExtractBasisZMod p d vecs).length =>
        (c2ExtractBasisZMod p d vecs)[i.1]'i.2) = {v | v ∈ c2ExtractBasisZMod p d vecs} := by
      ext w; constructor
      · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
      · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨i, hi⟩, rfl⟩
    have hdim : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range fun i : Fin (c2ExtractBasisZMod p d vecs).length =>
        (c2ExtractBasisZMod p d vecs)[i.1]'i.2)) = Fintype.card (Fin (c2ExtractBasisZMod p d vecs).length) :=
      finrank_span_eq_card h3
    rw [hrng, Fintype.card_fin, hspan_eq] at hdim; exact hdim.symm
  · rintro v0 rest rfl hv0
    have hr1 : c2RankZMod p d [v0] = 1 := by
      rw [c2RankZMod_eq_finrank_span]
      have hsp : {w | w ∈ ([v0] : List (Fin d → ZMod p))} = {v0} := by ext; simp
      rw [hsp, finrank_span_singleton hv0]
    have hstep0 : step ([], 0) v0 = ([v0], 1) := by
      dsimp only [step]; simp [hr1]
    change ((v0 :: rest).foldl step ([], 0)).1.head? = some v0
    rw [List.foldl_cons, hstep0]
    have hind1 : LinearIndependent (ZMod p) (fun i : Fin [v0].length => ([v0] : List _)[i.1]'i.2) := by
      rw [Fintype.linearIndependent_iff]; intro cs hsum i
      have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 (show i.1 < 1 from i.2))
      subst hi
      rw [Finset.sum_eq_single (⟨0, by simp⟩ : Fin [v0].length)
        (fun j _ hj => absurd (Fin.ext (Nat.lt_one_iff.1 (show j.1 < 1 from j.2))) hj)
        (fun h => absurd (Finset.mem_univ _) h)] at hsum
      exact (smul_eq_zero.1 hsum).resolve_right hv0
    exact (hinv rest [v0] 1 rfl hind1).2.2.2.2 (by simp)

/-! ### Section 2: Completeness of `c2FQCheckField` -/

/-- Any `C2FQFieldData p dQ` arising from a `ZMod p`-linear ring isomorphism with `GaloisField p dQ`
passes the deterministic Trace–Frobenius test `c2FQCheckField`. -/
lemma c2FQCheckField_complete {p dQ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (htbl : ∀ i j : Fin dQ, eF (F.mulTable i j) = eF (Pi.single i 1) * eF (Pi.single j 1)) :
    c2FQCheckField p dQ hdQ F = true := by
  classical
  let K := GaloisField p dQ
  haveI : Fintype K := Fintype.ofFinite K
  let eBasis : Fin dQ → (Fin dQ → ZMod p) := fun i j => if j == i then 1 else 0
  have heBasis_single : ∀ i : Fin dQ, eBasis i = Pi.single i (1 : ZMod p) := fun i => funext fun j => by
    simp only [eBasis, Pi.single_apply]; by_cases h : j = i <;> simp [h]
  have he0' : eF 0 = 0 := he0
  let heLin : (Fin dQ → ZMod p) ≃ₗ[ZMod p] K :=
    { toFun := eF
      invFun := eF.symm
      left_inv := eF.left_inv
      right_inv := eF.right_inv
      map_add' := heAdd
      map_smul' := fun c x => by
        change eF (fun k => c * x k) = c • eF x
        rw [heSmul, Algebra.smul_def] }
  -- `c2FQPow F x m` corresponds to `(eF x) ^ m`
  have hePow : ∀ x m, eF (c2FQPow F x m) = (eF x) ^ m := fun x m => by
    have hloop : ∀ (fuel n : ℕ) (base acc : Fin dQ → ZMod p), n ≤ fuel →
        eF (c2FQPow.loop F fuel n base acc) = eF acc * (eF base) ^ n := by
      intro fuel; induction fuel with
      | zero =>
        intro n base acc hn; obtain rfl : n = 0 := by omega
        simp [c2FQPow.loop]
      | succ fuel ih =>
        intro n base acc hn; cases n with
        | zero => simp [c2FQPow.loop]
        | succ n' =>
          have hstep : c2FQPow.loop F (fuel + 1) (n' + 1) base acc =
              c2FQPow.loop F fuel ((n' + 1) / 2) (c2FQMul F base base)
                (if (n' + 1) % 2 == 1 then c2FQMul F acc base else acc) := rfl
          rw [hstep, ih _ _ _ (by omega), heMul]
          have hmod := Nat.div_add_mod (n' + 1) 2
          rcases Nat.mod_two_eq_zero_or_one (n' + 1) with h0 | h1
          · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte]
            conv_rhs => rw [← hmod, h0, add_zero, pow_mul, pow_two]
          · simp only [h1, beq_self_eq_true, ↓reduceIte, heMul]
            conv_rhs => rw [← hmod, h1, pow_add, pow_one, pow_mul, pow_two]
            ring
    unfold c2FQPow; rw [hloop (m + 1) m x F.oneVec (Nat.le_succ m), he1, one_mul]
  unfold c2FQCheckField
  dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `okOne`
    intro i k
    have h1 : c2FQMul F F.oneVec (eBasis i) = eBasis i := eF.injective (by rw [heMul, he1, one_mul])
    have h2 : c2FQMul F (eBasis i) F.oneVec = eBasis i := eF.injective (by rw [heMul, he1, mul_one])
    exact ⟨beq_iff_eq.2 (congrFun h1 k), beq_iff_eq.2 (congrFun h2 k)⟩
  · -- `okComm`
    intro i j k; rw [beq_iff_eq]
    have hc : F.mulTable i j = F.mulTable j i := eF.injective (by rw [htbl, htbl, mul_comm])
    exact congrFun hc k
  · -- `okAssoc`
    intro i j m k; rw [beq_iff_eq]
    have ha : c2FQMul F (F.mulTable i j) (eBasis m) = c2FQMul F (eBasis i) (F.mulTable j m) :=
      eF.injective (by rw [heMul, heMul, htbl, htbl, heBasis_single, heBasis_single, mul_assoc])
    exact congrFun ha k
  · -- `okTr`: `c2DetZMod p dQ trMat ≠ 0`
    rw [bne_iff_ne]
    let bas : Module.Basis (Fin dQ) (ZMod p) K := (Pi.basisFun (ZMod p) (Fin dQ)).map heLin
    have hbas_eq : ∀ i : Fin dQ, bas i = eF (eBasis i) := fun i => by
      change heLin ((Pi.basisFun (ZMod p) (Fin dQ)) i) = eF (eBasis i)
      rw [Pi.basisFun_apply, ← heBasis_single]; rfl
    have htr_eq : ∀ x : Fin dQ → ZMod p, c2FQTrace F x = Algebra.trace (ZMod p) K (eF x) := fun x => by
      rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c2FQMul F x (eBasis i) i = (LinearMap.toMatrix bas bas (Algebra.lmul (ZMod p) K (eF x))) i i
      rw [LinearMap.toMatrix_apply]
      have hlm : Algebra.lmul (ZMod p) K (eF x) (bas i) = eF x * eF (eBasis i) := by rw [hbas_eq i]; rfl
      rw [hlm]
      have hrepr : bas.repr (eF x * eF (eBasis i)) = c2FQMul F x (eBasis i) := by
        ext k
        change ((Pi.basisFun (ZMod p) (Fin dQ)).repr (heLin.symm (eF x * eF (eBasis i)))) k = _
        rw [← heMul x (eBasis i)]
        change (eF.symm (eF (c2FQMul F x (eBasis i)))) k = _
        rw [eF.symm_apply_apply]
      rw [hrepr]
    refine c2DetZMod_ne_zero_of_no_orth fun v hv => ?_
    have hvK : eF v ≠ 0 := fun h0 => hv (eF.injective (h0.trans he0.symm))
    have htr_nz : ∃ y : K, Algebra.trace (ZMod p) K y ≠ 0 := by
      have hnd := (traceForm_nondegenerate (ZMod p) K).1 (1 : K)
      by_contra hall; push Not at hall
      exact one_ne_zero (hnd fun y => by change Algebra.trace (ZMod p) K (1 * y) = 0; rw [one_mul]; exact hall y)
    obtain ⟨y, hy⟩ := htr_nz
    let w : Fin dQ → ZMod p := eF.symm (y * (eF v)⁻¹)
    have hw_exp : y * (eF v)⁻¹ = ∑ i : Fin dQ, algebraMap (ZMod p) K (w i) * bas i := by
      have h1 : w = ∑ i : Fin dQ, w i • eBasis i := by
        ext k; simp [Finset.sum_apply, eBasis, Pi.smul_apply]
      calc y * (eF v)⁻¹ = heLin w := (eF.apply_symm_apply _).symm
        _ = heLin (∑ i : Fin dQ, w i • eBasis i) := by rw [← h1]
        _ = ∑ i : Fin dQ, algebraMap (ZMod p) K (w i) * bas i := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Algebra.smul_def, hbas_eq]; rfl
    have hsum_nz : ∑ i : Fin dQ, w i * Algebra.trace (ZMod p) K (bas i * eF v) ≠ 0 := by
      have htr_y : Algebra.trace (ZMod p) K y = ∑ i : Fin dQ, w i * Algebra.trace (ZMod p) K (bas i * eF v) := by
        have hy_eq : y = ∑ i : Fin dQ, w i • (bas i * eF v) := by
          calc y = (y * (eF v)⁻¹) * eF v := by rw [mul_assoc, inv_mul_cancel₀ hvK, mul_one]
            _ = (∑ i : Fin dQ, algebraMap (ZMod p) K (w i) * bas i) * eF v := by rw [hw_exp]
            _ = ∑ i : Fin dQ, w i • (bas i * eF v) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_assoc]
        conv_lhs => rw [hy_eq]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
      rwa [← htr_y]
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, w i * Algebra.trace (ZMod p) K (bas i * eF v) ≠ 0 := by
      by_contra h; push Not at h; exact hsum_nz (Finset.sum_eq_zero h)
    refine ⟨i, fun h0 => right_ne_zero_of_mul hi ?_⟩
    have hv_exp : eF v = ∑ j : Fin dQ, v j • bas j := by
      have h1 : v = ∑ j : Fin dQ, v j • eBasis j := by
        ext k; simp [Finset.sum_apply, eBasis, Pi.smul_apply]
      calc eF v = heLin (∑ j : Fin dQ, v j • eBasis j) := by rw [← h1]; rfl
        _ = ∑ j : Fin dQ, v j • bas j := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hbas_eq]; rfl
    calc Algebra.trace (ZMod p) K (bas i * eF v)
        = Algebra.trace (ZMod p) K (∑ j : Fin dQ, v j • (bas i * bas j)) := by
          rw [hv_exp, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
      _ = ∑ j : Fin dQ, c2FQTrace F (F.mulTable i j) * v j := by
          rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, htr_eq, htbl, hbas_eq, hbas_eq, heBasis_single, heBasis_single, mul_comm]
      _ = 0 := h0
  · -- `okFrob`: `c2RankZMod p dQ frobMinusIdRows = dQ - 1`
    rw [beq_iff_eq]
    set fRows : List (Fin dQ → ZMod p) := (List.finRange dQ).map fun k i => c2FQPow F (eBasis i) p k - eBasis i k
    let φF : (Fin dQ → ZMod p) →ₗ[ZMod p] (Fin dQ → ZMod p) :=
      { toFun := fun v k => ∑ i : Fin dQ, (c2FQPow F (eBasis i) p k - eBasis i k) * v i
        map_add' := fun u v => funext fun k => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => funext fun k => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring }
    have hφF_eq : ∀ v : Fin dQ → ZMod p, eF (φF v) = (eF v) ^ p - eF v := fun v => by
      have heSum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → Fin dQ → ZMod p),
          eF (fun k => ∑ i ∈ s, g i k) = ∑ i ∈ s, eF (g i) := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [he0]
        | insert a s ha ih =>
          rw [show (fun k => ∑ i ∈ insert a s, g i k) = (fun k => g a k + ∑ i ∈ s, g i k) from
            funext fun k => Finset.sum_insert ha, heAdd, ih, Finset.sum_insert ha]
      have hpow_sum : ∀ (s : Finset (Fin dQ)) (g : Fin dQ → K),
          (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [zero_pow hp.out.ne_zero]
        | insert a s ha ih => simp only [Finset.sum_insert ha, add_pow_char, ih]
      have hv_exp : v = fun k => ∑ i : Fin dQ, v i * eBasis i k := funext fun k => by
        simp [eBasis]
      have hve : eF v = ∑ i : Fin dQ, algebraMap (ZMod p) K (v i) * eF (eBasis i) := by
        conv_lhs => rw [hv_exp, heSum Finset.univ]
        exact Finset.sum_congr rfl fun i _ => heSmul (v i) (eBasis i)
      have hφ_sub : φF v = fun k =>
          (∑ i : Fin dQ, v i * c2FQPow F (eBasis i) p k) + (-(v k)) := funext fun k => by
        change ∑ i : Fin dQ, (c2FQPow F (eBasis i) p k - eBasis i k) * v i = _
        calc ∑ i : Fin dQ, (c2FQPow F (eBasis i) p k - eBasis i k) * v i
            = (∑ i : Fin dQ, v i * c2FQPow F (eBasis i) p k) - ∑ i : Fin dQ, v i * eBasis i k := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin dQ, v i * c2FQPow F (eBasis i) p k) + (-(v k)) := by
              rw [sub_eq_add_neg]; congr 2; exact (congrFun hv_exp k).symm
      rw [hφ_sub, heAdd, c2FQ_map_neg he0 heAdd, ← sub_eq_add_neg, heSum Finset.univ, hve, hpow_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [heSmul, hePow, mul_pow, ← map_pow (algebraMap (ZMod p) K), ZMod.pow_card]
    have hker_eq : LinearMap.ker φF = Submodule.span (ZMod p) {F.oneVec} := by
      have hsub : Submodule.span (ZMod p) {F.oneVec} ≤ LinearMap.ker φF :=
        Submodule.span_le.2 (Set.singleton_subset_iff.2 (by
          change φF F.oneVec = 0; apply eF.injective
          rw [hφF_eq, he1, one_pow, sub_self, he0']))
      have hcard_le : Fintype.card (LinearMap.ker φF) ≤ p := by
        let P : Polynomial K := Polynomial.X ^ p - Polynomial.X
        have hP_ne : P ≠ 0 := fun h0 => by
          have hc := congrArg (fun q : Polynomial K => q.coeff 1) h0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
          have h1p : (1 : ℕ) ≠ p := (Nat.Prime.one_lt hp.out).ne
          simp [h1p] at hc
        let emb : LinearMap.ker φF → P.roots.toFinset := fun v =>
          ⟨eF v.1, Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP_ne).2 (by
            have hv0 := congrArg eF (LinearMap.mem_ker.1 v.2)
            rw [hφF_eq, he0'] at hv0
            simpa [P] using hv0))⟩
        have hinj : Function.Injective emb := fun v₁ v₂ h => Subtype.ext (eF.injective (congrArg Subtype.val h))
        calc Fintype.card (LinearMap.ker φF) ≤ P.roots.toFinset.card :=
              (Fintype.card_le_of_injective emb hinj).trans (le_of_eq (Fintype.card_coe _))
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ p := (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (Nat.Prime.one_lt hp.out).le))
      have h1_nz : F.oneVec ≠ 0 := fun h0 => one_ne_zero (by rw [← he1, h0, he0'])
      have hdim_sp : Module.finrank (ZMod p) (Submodule.span (ZMod p) {F.oneVec}) = 1 :=
        finrank_span_singleton h1_nz
      have hcard_sp : Fintype.card (Submodule.span (ZMod p) {F.oneVec}) = p := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod p), hdim_sp, pow_one,
          Nat.card_eq_fintype_card, ZMod.card]
      exact (Submodule.eq_of_le_of_finrank_eq hsub (by
        have hge_p : p ≤ Fintype.card (LinearMap.ker φF) := by
          have h1 := Fintype.card_le_of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)
          rwa [hcard_sp] at h1
        have hcard_eq : Fintype.card (LinearMap.ker φF) = p := le_antisymm hcard_le hge_p
        have hker_card : Nat.card (LinearMap.ker φF) = p ^ Module.finrank (ZMod p) (LinearMap.ker φF) := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_eq_fintype_card, ZMod.card]
        rw [Nat.card_eq_fintype_card, hcard_eq] at hker_card
        have h1 : p ^ 1 = p ^ Module.finrank (ZMod p) (LinearMap.ker φF) := by rw [pow_one]; exact hker_card
        rw [hdim_sp]; exact (Nat.pow_right_injective hp.out.two_le h1))).symm
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φF) = 1 := by
      rw [hker_eq, finrank_span_singleton (fun h0 => one_ne_zero (by rw [← he1, h0, he0']))]
    have hrank_eq : Module.finrank (ZMod p) (Submodule.span (ZMod p) {r | r ∈ fRows}) +
        Module.finrank (ZMod p) (LinearMap.ker φF) = dQ := by
      let ψ : (Fin dQ → ZMod p) →ₗ[ZMod p] Module.Dual (ZMod p) (Submodule.span (ZMod p) {r | r ∈ fRows}) :=
        { toFun := fun v =>
            { toFun := fun u => ∑ j : Fin dQ, u.1 j * v j
              map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
              map_smul' := fun c u => by
                simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring }
          map_add' := fun v₁ v₂ => LinearMap.ext fun u => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => LinearMap.ext fun u => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, LinearMap.smul_apply,
              RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring }
      have hker_ψ : LinearMap.ker ψ = LinearMap.ker φF := by
        ext v; simp only [LinearMap.mem_ker, LinearMap.ext_iff, ψ, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.zero_apply, funext_iff, Pi.zero_apply]
        constructor
        · intro h k; exact h ⟨fun i => c2FQPow F (eBasis i) p k - eBasis i k,
            Submodule.subset_span (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)⟩
        · intro h ⟨u, hu⟩
          refine Submodule.span_induction (p := fun u _ => ∑ j : Fin dQ, u j * v j = 0)
            (fun r hr => by rcases List.mem_map.1 hr with ⟨k, -, rfl⟩; exact h k) (by simp)
            (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
            (fun c a _ ha => by
              simp only [Pi.smul_apply, smul_eq_mul]
              calc ∑ j : Fin dQ, c * a j * v j = c * ∑ j : Fin dQ, a j * v j := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
                _ = 0 := by rw [ha, mul_zero]) hu
      have hsurj_ψ : Function.Surjective ψ := fun f => by
        obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span (ZMod p) {r | r ∈ fRows})
        let f' := f.comp (Submodule.linearProjOfIsCompl _ T hT)
        refine ⟨fun j => f' (Pi.single j 1), LinearMap.ext fun u => ?_⟩
        change ∑ j : Fin dQ, u.1 j * f' (Pi.single j 1) = f u
        have hu_exp : u.1 = ∑ j : Fin dQ, u.1 j • Pi.single j (1 : ZMod p) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        calc ∑ j : Fin dQ, u.1 j * f' (Pi.single j 1)
            = f' (∑ j : Fin dQ, u.1 j • Pi.single j (1 : ZMod p)) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
          _ = f' u.1 := by rw [← hu_exp]
          _ = f u := congrArg f (Submodule.linearProjOfIsCompl_apply_left hT u)
      have h2 := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.2 hsurj_ψ, finrank_top, Subspace.dual_finrank_eq, hker_ψ, Module.finrank_fin_fun] at h2
      exact h2
    change c2RankZMod p dQ fRows = dQ - 1
    rw [c2RankZMod_eq_finrank_span]; omega


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

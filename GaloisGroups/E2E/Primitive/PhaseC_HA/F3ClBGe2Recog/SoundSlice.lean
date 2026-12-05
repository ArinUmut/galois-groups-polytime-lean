import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundTensor

/-!
# Soundness of Slice Bijection, Polar Forms, Projective Blocks, and `G₀`-Primitivity

Proves soundness of:
1. `c2CloseSliceBFS` nodup / membership and full `A ⊗ ⟨e_0⟩` slice bijection for `a0`;
2. `c2RecoverPolarForm` and `c2CheckPolarInN1` (`SL`, `Sp`, `SU`, `Ω` forms and `ΓX` containment);
3. `c2BuildProjBlocksAux` (`IsTupleBlockSystem` and `G₀`-equivariant bijection with `ℙ(A)` / `S_pts`);
4. `c2CheckG0PrimOnProj` (Higman's criterion for `IsPreprimitive` on `ℙ(A)` / `S_pts`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: `c2CloseSliceBFS` nodup and `a0 = A ⊗ ⟨e_0⟩` slice bijection -/

lemma c2CloseSliceBFS_nodup_and_subset (Γ : GraphData) (x : Fin Γ.N) (rx : List (Fin Γ.N))
    (thresh : ℕ) (hnd : rx.Nodup) (hx : x ∉ rx) :
    (c2CloseSliceBFS Γ x rx thresh).Nodup ∧ ∀ u ∈ x :: rx, u ∈ c2CloseSliceBFS Γ x rx thresh := by
  have hInv : ∀ (fuel : ℕ) (vis : Array Bool) (qs : List (Fin Γ.N × Fin Γ.N)) (acc : List (Fin Γ.N)),
      vis.size = Γ.N → acc.Nodup →
      (∀ u : Fin Γ.N, u ∈ acc ↔ vis.getD u.1 false = true) →
      (c2CloseSliceBFS.loop Γ thresh fuel vis qs acc).Nodup ∧
        ∀ u ∈ acc, u ∈ c2CloseSliceBFS.loop Γ thresh fuel vis qs acc := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ hnd' _; exact ⟨hnd', fun _ hu => hu⟩
    | succ fuel ih =>
      intro vis qs acc hsz hnd' hiff
      cases qs with
      | nil => exact ⟨hnd', fun _ hu => hu⟩
      | cons hd tl =>
        rcases hd with ⟨u, par⟩
        unfold c2CloseSliceBFS.loop; dsimp only
        have hstep : ∀ (l : List (Fin Γ.N)) (st : Array Bool × List (Fin Γ.N × Fin Γ.N) × List (Fin Γ.N)),
            st.1.size = Γ.N → st.2.2.Nodup →
            (∀ w : Fin Γ.N, w ∈ st.2.2 ↔ st.1.getD w.1 false = true) →
            let st' := l.foldl (fun (st : Array Bool × List (Fin Γ.N × Fin Γ.N) × List (Fin Γ.N)) z =>
              if st.1.getD z.1 false then st
              else (st.1.set! z.1 true, st.2.1 ++ [(z, u)], z :: st.2.2)) st
            st'.1.size = Γ.N ∧ st'.2.2.Nodup ∧
              (∀ w : Fin Γ.N, w ∈ st'.2.2 ↔ st'.1.getD w.1 false = true) ∧
              (∀ w ∈ st.2.2, w ∈ st'.2.2) := by
          intro l; induction l with
          | nil => intro st h1 h2 h3; exact ⟨h1, h2, h3, fun _ h => h⟩
          | cons z zs ihz =>
            intro st h1 h2 h3
            rw [List.foldl_cons]
            split_ifs with hvis
            · exact ihz st h1 h2 h3
            · have hz_lt : z.1 < st.1.size := h1.symm ▸ z.2
              have hsz' : (st.1.set! z.1 true).size = Γ.N := by simp [h1]
              have hz_nmem : z ∉ st.2.2 := fun hm => by
                have := (h3 z).1 hm; simp [this] at hvis
              have hiff' : ∀ w : Fin Γ.N, w ∈ z :: st.2.2 ↔ (st.1.set! z.1 true).getD w.1 false = true := by
                intro w
                have hw_lt : w.1 < st.1.size := h1.symm ▸ w.2
                simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getD_getElem?_setIfInBounds,
                  List.mem_cons]
                by_cases hwz : w = z
                · subst hwz; simp [hz_lt]
                · have hne : z.1 ≠ w.1 := fun h => hwz (Fin.ext h.symm)
                  have h3w := h3 w
                  rw [Array.getD_eq_getD_getElem?] at h3w
                  simp [hwz, hne, h3w]
              have hrec := ihz (st.1.set! z.1 true, st.2.1 ++ [(z, u)], z :: st.2.2) hsz'
                (List.nodup_cons.2 ⟨hz_nmem, h2⟩) hiff'
              exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun w hw => hrec.2.2.2 w (List.mem_cons_of_mem _ hw)⟩
        let nu := c2Nbrs Γ u
        let sliceU := par :: nu.filter fun z => z != par && thresh < c2CommonIn Γ nu par z
        let st' := sliceU.foldl
          (fun (st : Array Bool × List (Fin Γ.N × Fin Γ.N) × List (Fin Γ.N)) z =>
            if st.1.getD z.1 false then st
            else (st.1.set! z.1 true, st.2.1 ++ [(z, u)], z :: st.2.2))
          (vis, tl, acc)
        have hs := hstep sliceU (vis, tl, acc) hsz hnd' hiff
        have hih := ih st'.1 st'.2.1 st'.2.2 hs.1 hs.2.1 hs.2.2.1
        exact ⟨hih.1, fun w hw => hih.2 w (hs.2.2.2 w hw)⟩
  have hinit_fold : ∀ (l : List (Fin Γ.N)) (arr : Array Bool), arr.size = Γ.N →
      let arr' := l.foldl (fun (a : Array Bool) u => a.set! u.1 true) arr
      arr'.size = Γ.N ∧ ∀ w : Fin Γ.N, arr'.getD w.1 false = true ↔ w ∈ l ∨ arr.getD w.1 false = true := by
    intro l; induction l with
    | nil => intro arr hsz; exact ⟨hsz, fun _ => by simp⟩
    | cons a l ihl =>
      intro arr hsz; rw [List.foldl_cons]
      have ha_lt : a.1 < arr.size := hsz.symm ▸ a.2
      have hrec := ihl (arr.set! a.1 true) (by simp [hsz])
      refine ⟨hrec.1, fun w => ?_⟩
      rw [hrec.2 w, List.mem_cons]
      have hw_lt : w.1 < arr.size := hsz.symm ▸ w.2
      simp only [Array.getD_eq_getD_getElem?, Array.set!, Array.getD_getElem?_setIfInBounds]
      by_cases hwa : w = a
      · subst hwa; simp [ha_lt]
      · have hne : a.1 ≠ w.1 := fun h => hwa (Fin.ext h.symm)
        simp [hwa, hne]
  have hi := hinit_fold (x :: rx) (Array.replicate Γ.N false) (by simp)
  have hiff0 : ∀ w : Fin Γ.N, w ∈ x :: rx ↔
      ((x :: rx).foldl (fun (arr : Array Bool) u => arr.set! u.1 true) (Array.replicate Γ.N false)).getD w.1 false = true := by
    intro w; rw [hi.2 w]
    simp [Array.getD, w.2]
  have hloop := hInv Γ.N _ (rx.map (·, x)) (x :: rx) hi.1 (List.nodup_cons.2 ⟨hx, hnd⟩) hiff0
  unfold c2CloseSliceBFS; dsimp only
  exact ⟨List.nodup_reverse.2 hloop.1, fun u hu => List.mem_reverse.2 (hloop.2 u hu)⟩

lemma c2RootSlicesAt_nodup_not_mem (Γ : GraphData) (x : Fin Γ.N)
    {rs : List (Fin Γ.N)} (hrs : rs ∈ c2RootSlicesAt Γ x) :
    rs.Nodup ∧ x ∉ rs := by
  unfold c2RootSlicesAt at hrs
  have hmem := List.mem_filter.1 hrs
  let Γs := c2SliceGraphAt Γ x (c2Nbrs Γ x).length.sqrt
  have hnd : rs.Nodup := graphComponents_nodup Γs rs hmem.1
  have hgt1 : 1 < rs.length := by simpa using hmem.2
  have hx_nmem : x ∉ rs := by
    intro hx
    -- Every `y ∈ rs` is reachable from `x` in `c2SliceGraphAt Γ x thresh`, where `x` has no edges!
    have hcard : ∀ y ∈ rs, y = x := by
      intro y hy
      have hsame := (graphComponents_same_iff Γs x y).1 ⟨rs, hmem.1, hx, hy⟩
      -- If `y ≠ x`, any path from `x` to `y` starts with an edge from `x`, impossible since `c2Adj Γ x x = false`
      by_contra hne
      rcases hsame with ⟨w⟩
      cases w with
      | nil => exact hne rfl
      | cons hadj _ =>
        rcases hadj with ⟨_, h1 | h2⟩
        · simp [Γs, c2SliceGraphAt, c2Adj] at h1
        · simp [Γs, c2SliceGraphAt, c2Adj] at h2
    -- Since `rs.Nodup` and every element equals `x`, `rs.length ≤ 1`
    cases hrs_eq : rs with
    | nil => simp [hrs_eq] at hgt1
    | cons a tl =>
      cases htl : tl with
      | nil => simp [hrs_eq, htl] at hgt1
      | cons b tl' =>
        have ha : a = x := hcard a (by simp [hrs_eq])
        have hb : b = x := hcard b (by simp [hrs_eq, htl])
        rw [hrs_eq, htl, List.nodup_cons] at hnd
        exact hnd.1 (by simp [ha, hb])
  exact ⟨hnd, hx_nmem⟩

/-- Full-slice characterization of `a0` and `coordsA`: `a0` equals the entire `m = 0` slice
`A ⊗ ⟨e_0⟩` of `toTensor`, and `eF (coordsA x i) = eF (toTensor x i 0)` on `a0`. -/
lemma c2Slice_a0_full {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 ≤ p) (he_eq : e = dQ * a₀ * b) (hb : 2 ≤ b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {orb3 : List (List (Fin 3 ↪ Fin n))} {src0 : Fin n}
    {r0 a0 : List (Fin n)} {bPts0 : List (Fin n)}
    {basisSpaces : List (List (Fin n))} {thresh : ℕ}
    (ha0_head : basisSpaces.getD 0 [] = a0)
    (ha0_nd : a0.Nodup) (ha0_len : a0.length = (p ^ dQ) ^ a₀)
    {basisGroups0 : List (List (Fin n))}
    {coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p}
    (halignA : c2AlignFQSpaceA n p e dQ a₀ F vecIdx idxVec orb3 src0 r0 a0 bPts0 thresh =
      some (basisGroups0, coordsA))
    {flatBasis : List (Fin e → ZMod p)}
    {rawTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (halignS : c2AlignSlicesFQ n p e dQ a₀ b vecIdx idxVec orb3 src0 r0 basisSpaces basisGroups0 thresh =
      some (flatBasis, rawTensor))
    {gam : List (Fin dQ → ZMod p)}
    (hgam : gam ∈ c2TuplesCapped (c2FQCosetReps p dQ f₀ hp2 F) n (b - 1)) :
    letI := alg
    let toTensor := c2ScaleTensor F rawTensor gam
    (∀ x ∈ a0, ∀ (i : Fin a₀), eF (coordsA x i) = eF (toTensor x i ⟨0, by omega⟩)) ∧
    (∀ x : Fin n, x ∈ a0 ↔ ∀ (m : Fin b), m.1 ≠ 0 → ∀ (i : Fin a₀), eF (toTensor x i m) = 0) := by
  classical
  letI := alg
  have halignS_copy := halignS
  obtain ⟨ι, _, hι_mat, _⟩ := c2AlignSlicesFQ_scaleTensor_sound hp2 he_eq F eF he0 he1 heAdd heMul
    alg hvi hiv halignS_copy hgam
  -- Unpack `c2AlignFQSpaceA`
  unfold c2AlignFQSpaceA at halignA; dsimp only at halignA
  split_ifs at halignA with hbadA hokA
  obtain ⟨hbg0_eq, hcoords_eq⟩ := Prod.mk.inj (Option.some.inj halignA)
  rw [hbg0_eq] at hbadA hokA hcoords_eq
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbadA
  rcases hbadA with ⟨⟨_, hflatA_len⟩, _⟩
  have hokA' := List.all_eq_true.1 hokA
  -- Unpack `c2AlignSlicesFQ`: `flatBasis` begins with `flatVecs := (basisGroups0.flatMap id).map vecIdx`
  have hS_unp : ∃ (tailV : List (Fin e → ZMod p)),
      flatBasis = (basisGroups0.flatMap id).map vecIdx ++ tailV ∧
      flatBasis.length = e ∧
      c2RankZMod p e flatBasis = e ∧
      (∀ x : Fin n, (c2CoordsInBasisZMod p e flatBasis (vecIdx x)).isSome = true) ∧
      rawTensor = fun x => match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
        | none => fun _ _ _ => 0
        | some cs => fun i m j => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + j.1) 0 := by
    unfold c2AlignSlicesFQ at halignS; dsimp only at halignS
    by_cases hbne : (basisSpaces.length != b) = true
    · rw [if_pos hbne] at halignS; cases halignS
    · rw [if_neg hbne] at halignS
      have hbas_pos : 0 < basisSpaces.length := by
        have := bne_iff_ne.not.1 hbne; omega
      rcases hbl : basisSpaces with _ | ⟨hd, tl⟩
      · simp [hbl] at hbas_pos
      · rw [hbl, List.mapIdx_cons, List.mapM_cons] at halignS
        dsimp only at halignS
        simp only [beq_self_eq_true, ↓reduceIte, bind, Option.bind, pure] at halignS
        split at halignS
        · cases halignS
        · rename_i groupsAll hgroups
          split at hgroups
          · cases hgroups
          · rename_i restG _
            obtain rfl := Option.some.inj hgroups
            let fb := ((basisGroups0 :: restG).flatMap fun g => g.flatMap id).map vecIdx
            change (if fb.length != a₀ * dQ * b || fb.length != e || c2RankZMod p e fb != e then none
              else if !(((List.finRange n).map fun x => c2CoordsInBasisZMod p e fb (vecIdx x)).all Option.isSome) then none
              else some (fb, _)) = some (flatBasis, rawTensor) at halignS
            by_cases hbadS1 : (fb.length != a₀ * dQ * b || fb.length != e || c2RankZMod p e fb != e) = true
            · rw [if_pos hbadS1] at halignS; cases halignS
            · rw [if_neg hbadS1] at halignS
              by_cases hbadS2 : (!(((List.finRange n).map fun x => c2CoordsInBasisZMod p e fb (vecIdx x)).all Option.isSome)) = true
              · rw [if_pos hbadS2] at halignS; cases halignS
              · rw [if_neg hbadS2] at halignS
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj halignS)
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbadS1
                refine ⟨(restG.flatMap fun g => g.flatMap id).map vecIdx, by simp [fb], hbadS1.1.2, hbadS1.2, ?_, rfl⟩
                cases hallS : ((List.finRange n).map fun x => c2CoordsInBasisZMod p e fb (vecIdx x)).all Option.isSome with
                | false => simp [hallS] at hbadS2
                | true =>
                  intro x
                  exact List.all_eq_true.1 hallS _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
  obtain ⟨tailV, hflat_eq, hflatS_len, hflatS_rk, hbadS2', hraw_def⟩ := hS_unp
  let flatVecs := (basisGroups0.flatMap id).map vecIdx
  change flatBasis = flatVecs ++ tailV at hflat_eq
  change flatVecs.length = a₀ * dQ at hflatA_len
  have hlin_flat : ∀ cs : Fin flatBasis.length → ZMod p,
      (fun col => ∑ i : Fin flatBasis.length, cs i * flatBasis.getD i.1 (fun _ => 0) col) = 0 → cs = 0 := by
    have hinv := c2FieldRref_inv flatBasis
    have hrk : (c2FieldRref e flatBasis).1 = e := by
      have h1 := c2RrefZMod_eq_field flatBasis
      have h2 : (c2RrefZMod p e flatBasis).1 = e := hflatS_rk
      rw [h1] at h2; exact h2
    have hall_piv : ∀ c : Fin e, c ∈ (c2FieldRref e flatBasis).2.1 := fun c => by
      by_contra hnc
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_univ (c2FieldRref e flatBasis).2.1.toFinset,
         fun h => hnc (List.mem_toFinset.1 (by rw [h]; exact Finset.mem_univ c))⟩)
      rw [List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen, hrk, Finset.card_univ, Fintype.card_fin] at hlt
      omega
    let M : Matrix (Fin e) (Fin e) (ZMod p) := fun i j => flatBasis.getD i.1 (fun _ => 0) j
    have hM_inj : Function.Injective M.mulVec := fun w₁ w₂ h => by
      have h0 : M.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
      have horth : ∀ row ∈ flatBasis, ∑ j : Fin e, row j * (w₁ - w₂) j = 0 := by
        intro row hrow; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
        have hi' := congrFun h0 ⟨i, hflatS_len ▸ hi⟩
        simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at hi'
        exact hi'
      exact sub_eq_zero.1 (c2FieldRref_orth_of_free_zero flatBasis (w₁ - w₂) horth
        fun c hc => absurd (hall_piv c) hc)
    have hdet : M.det ≠ 0 := fun hd0 => by
      obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd0
      exact hw0 (hM_inj (hMw.trans (Matrix.mulVec_zero M).symm))
    intro cs h0
    have hMT : M.transpose.mulVec (fun i : Fin e => cs ⟨i.1, hflatS_len.symm ▸ i.2⟩) = 0 := by
      ext col
      have hc : ∑ i : Fin flatBasis.length, cs i * flatBasis.getD i.1 (fun _ => 0) col = 0 := congrFun h0 col
      have hsum : ∑ i : Fin e, cs ⟨i.1, hflatS_len.symm ▸ i.2⟩ * flatBasis.getD i.1 (fun _ => 0) col =
          ∑ i : Fin flatBasis.length, cs i * flatBasis.getD i.1 (fun _ => 0) col :=
        Fintype.sum_equiv (finCongr hflatS_len.symm) _ _ fun _ => rfl
      change ∑ i : Fin e, flatBasis.getD i.1 (fun _ => 0) col * cs ⟨i.1, hflatS_len.symm ▸ i.2⟩ = 0
      calc ∑ i : Fin e, flatBasis.getD i.1 (fun _ => 0) col * cs ⟨i.1, hflatS_len.symm ▸ i.2⟩
          = ∑ i : Fin e, cs ⟨i.1, hflatS_len.symm ▸ i.2⟩ * flatBasis.getD i.1 (fun _ => 0) col :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hsum.trans hc
    have hzero : (fun i : Fin e => cs ⟨i.1, hflatS_len.symm ▸ i.2⟩) = 0 := by
      by_contra hne
      have hd := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hMT⟩
      rw [Matrix.det_transpose] at hd; exact hdet hd
    funext i
    have hi' : i.1 < e := by have := i.2; omega
    exact congrFun hzero ⟨i.1, hi'⟩
  have hlin_flatVecs : ∀ cs : Fin flatVecs.length → ZMod p,
      (fun col => ∑ i : Fin flatVecs.length, cs i * flatVecs.getD i.1 (fun _ => 0) col) = 0 → cs = 0 := by
    intro cs h0
    let csPad : Fin flatBasis.length → ZMod p := fun i =>
      if hi : i.1 < flatVecs.length then cs ⟨i.1, hi⟩ else 0
    have hpad0 : (fun col => ∑ i : Fin flatBasis.length, csPad i * flatBasis.getD i.1 (fun _ => 0) col) = 0 := by
      funext col
      have hle : flatVecs.length ≤ flatBasis.length := by rw [hflat_eq, List.length_append]; omega
      have hsum_eq : ∑ i : Fin flatBasis.length, csPad i * flatBasis.getD i.1 (fun _ => 0) col =
          ∑ i : Fin flatVecs.length, cs i * flatVecs.getD i.1 (fun _ => 0) col := by
        refine (Finset.sum_subset (s₁ := Finset.univ.filter fun i : Fin flatBasis.length => i.1 < flatVecs.length)
          (Finset.subset_univ _) (fun i _ hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [csPad, hi])).symm.trans ?_
        refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin flatVecs.length => z.1) h))
          (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, by simp [j.2], rfl⟩)
          (fun i hi => by
            have hilt : i.1 < flatVecs.length := (Finset.mem_filter.1 hi).2
            have hilt' : i.1 < (flatVecs ++ tailV).length := by rw [List.length_append]; omega
            simp only [csPad, hilt, ↓reduceDIte, hflat_eq,
              List.getD_eq_getElem _ _ hilt',
              List.getD_eq_getElem _ _ hilt, List.getElem_append_left hilt])
      rw [hsum_eq]; exact congrFun h0 col
    have hzero := hlin_flat csPad hpad0
    funext i
    have hilt : i.1 < flatBasis.length := by rw [hflat_eq, List.length_append]; omega
    have hi0 := congrFun hzero ⟨i.1, hilt⟩
    simpa [csPad, i.2] using hi0
  refine ?_
  · let S : (Fin e → ZMod p) → (Fin e → ZMod p) :=
      fun c col => ∑ k : Fin e, c k * flatBasis.getD k.1 (fun _ => 0) col
    have hS_inj : Function.Injective S := by
      refine Finite.injective_iff_surjective.2 fun v => ?_
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 (hbadS2' (idxVec v))
      obtain ⟨_, hlin⟩ := (c2CoordsInBasisZMod_spec flatBasis hlin_flat (vecIdx (idxVec v))).1 cs hcs
      refine ⟨fun k => cs.getD k.1 0, funext fun col => ?_⟩
      change ∑ k : Fin e, cs.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col = v col
      have hsum_eq : ∑ k : Fin e, cs.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col =
          ∑ i : Fin flatBasis.length, cs.getD i.1 0 * flatBasis.getD i.1 (fun _ => 0) col :=
        Fintype.sum_equiv (finCongr hflatS_len.symm) _ _ fun _ => rfl
      rw [hsum_eq]; rw [hiv v] at hlin; exact (congrFun hlin col).symm
    -- Now for any `x ∈ a0`, its coordinates in `flatBasis` equal its coordinates in `flatVecs` padded by `0`
    have ha0_coords : ∀ x ∈ a0,
        (∀ i : Fin a₀, eF (coordsA x i) = eF (c2ScaleTensor F rawTensor gam x i ⟨0, by omega⟩)) ∧
        (∀ (m : Fin b), m.1 ≠ 0 → ∀ i : Fin a₀, eF (c2ScaleTensor F rawTensor gam x i m) = 0) := by
      intro x hx
      have hsomeA : (c2CoordsInBasisZMod p e flatVecs (vecIdx x)).isSome = true := by
        have h := hokA' x hx
        change ((c2CoordsInBasisZMod p e flatVecs (vecIdx x)).map fun cs (i : Fin a₀) (j : Fin dQ) =>
          cs.getD (i.1 * dQ + j.1) 0).isSome = true at h
        cases hc : c2CoordsInBasisZMod p e flatVecs (vecIdx x) <;> simp [hc] at h ⊢
      obtain ⟨csA, hcsA⟩ := Option.isSome_iff_exists.1 hsomeA
      obtain ⟨hcsA_len, hlinA⟩ := (c2CoordsInBasisZMod_spec flatVecs hlin_flatVecs (vecIdx x)).1 csA hcsA
      obtain ⟨csS, hcsS⟩ := Option.isSome_iff_exists.1 (hbadS2' x)
      obtain ⟨hcsS_len, hlinS⟩ := (c2CoordsInBasisZMod_spec flatBasis hlin_flat (vecIdx x)).1 csS hcsS
      let pad : Fin e → ZMod p := fun k => if k.1 < a₀ * dQ then csA.getD k.1 0 else 0
      have hS_pad : S pad = vecIdx x := funext fun col => by
        change ∑ k : Fin e, pad k * flatBasis.getD k.1 (fun _ => 0) col = vecIdx x col
        have hsum_split : ∑ k : Fin e, pad k * flatBasis.getD k.1 (fun _ => 0) col =
            ∑ i : Fin flatVecs.length, csA.getD i.1 0 * flatVecs.getD i.1 (fun _ => 0) col := by
          have hlt_e : flatVecs.length ≤ e := by
            rw [hflat_eq, List.length_append] at hflatS_len; omega
          refine (Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin e => k.1 < a₀ * dQ)
            (Finset.subset_univ _) (fun k _ hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp [pad, hk])).symm.trans ?_
          refine Finset.sum_bij (fun k hk => ⟨k.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ h => Fin.ext (congrArg (fun z : Fin flatVecs.length => z.1) h))
            (fun i _ => ⟨⟨i.1, lt_of_lt_of_le i.2 hlt_e⟩, by
              have hi_lt : i.1 < a₀ * dQ := by have := i.2; omega
              simp [hi_lt], rfl⟩)
            (fun k hk => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              have hkl : k.1 < flatVecs.length := hflatA_len.symm ▸ hk
              have hkl' : k.1 < (flatVecs ++ tailV).length := by rw [List.length_append]; omega
              simp only [pad, hk, ↓reduceIte, hflat_eq,
                List.getD_eq_getElem _ _ hkl',
                List.getD_eq_getElem _ _ hkl, List.getElem_append_left hkl])
        rw [hsum_split]; exact (congrFun hlinA col).symm
      have hS_csS : S (fun k => csS.getD k.1 0) = vecIdx x := funext fun col => by
        change ∑ k : Fin e, csS.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col = vecIdx x col
        have hsum_eq : ∑ k : Fin e, csS.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col =
            ∑ i : Fin flatBasis.length, csS.getD i.1 0 * flatBasis.getD i.1 (fun _ => 0) col :=
          Fintype.sum_equiv (finCongr hflatS_len.symm) _ _ fun _ => rfl
        rw [hsum_eq]; exact (congrFun hlinS col).symm
      have hpad_eq : (fun k => csS.getD k.1 0) = pad := hS_inj (hS_csS.trans hS_pad.symm)
      constructor
      · intro i
        have hraw_eq : rawTensor x i ⟨0, by omega⟩ = coordsA x i := by
          funext j
          have hidx_lt : i.1 * dQ + j.1 < a₀ * dQ := by
            calc i.1 * dQ + j.1 < i.1 * dQ + dQ := Nat.add_lt_add_left j.2 _
              _ = (i.1 + 1) * dQ := by ring
              _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ i.2
          have hidx_e : i.1 * dQ + j.1 < e := by
            rw [hflat_eq, List.length_append] at hflatS_len; omega
          have hk := congrFun hpad_eq ⟨i.1 * dQ + j.1, hidx_e⟩
          simp only [pad, hidx_lt, ↓reduceIte] at hk
          rw [hraw_def, ← hcoords_eq]
          dsimp only
          change (match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
            | none => (fun (_ : Fin a₀) (_ : Fin b) (_ : Fin dQ) => (0 : ZMod p))
            | some cs => fun (i : Fin a₀) (m : Fin b) (j : Fin dQ) => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + j.1) 0)
            i (⟨0, by omega⟩ : Fin b) j =
            ((c2CoordsInBasisZMod p e flatVecs (vecIdx x)).map fun cs (i : Fin a₀) (j : Fin dQ) =>
              cs.getD (i.1 * dQ + j.1) 0).getD (fun _ _ => 0) i j
          rw [hcsS, hcsA]; simpa using hk
        change eF (coordsA x i) = eF (c2FQMul F F.oneVec (rawTensor x i ⟨0, by omega⟩))
        rw [heMul, he1, one_mul, hraw_eq]
      · intro m hm i
        have hraw0 : rawTensor x i m = fun _ => 0 := by
          funext j
          have hge : a₀ * dQ ≤ m.1 * (a₀ * dQ) + i.1 * dQ + j.1 := by
            have : 1 * (a₀ * dQ) ≤ m.1 * (a₀ * dQ) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hidx_e : m.1 * (a₀ * dQ) + i.1 * dQ + j.1 < e := by
            have h1 : i.1 * dQ + j.1 < a₀ * dQ := by
              calc i.1 * dQ + j.1 < i.1 * dQ + dQ := Nat.add_lt_add_left j.2 _
                _ = (i.1 + 1) * dQ := by ring
                _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ i.2
            have h2 : m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) < b * (a₀ * dQ) := by
              calc m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) < m.1 * (a₀ * dQ) + a₀ * dQ := Nat.add_lt_add_left h1 _
                _ = (m.1 + 1) * (a₀ * dQ) := by ring
                _ ≤ b * (a₀ * dQ) := Nat.mul_le_mul_right _ m.2
            rw [he_eq]; calc m.1 * (a₀ * dQ) + i.1 * dQ + j.1 = m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) := by ring
              _ < b * (a₀ * dQ) := h2
              _ = dQ * a₀ * b := by ring
          have hk := congrFun hpad_eq ⟨m.1 * (a₀ * dQ) + i.1 * dQ + j.1, hidx_e⟩
          simp only [pad, not_lt.2 hge, ↓reduceIte] at hk
          rw [hraw_def]
          dsimp only
          rw [hcsS]; exact hk
        change eF (c2FQMul F _ (rawTensor x i m)) = 0
        rw [heMul, hraw0, he0, mul_zero]
    -- Cardinality equality: `a0.toFinset = sliceSet`
    let sliceSet : Finset (Fin n) := Finset.univ.filter fun x =>
      ∀ (m : Fin b), m.1 ≠ 0 → ∀ (i : Fin a₀), eF (c2ScaleTensor F rawTensor gam x i m) = 0
    have hsub : a0.toFinset ⊆ sliceSet := fun x hx => by
      simp only [sliceSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ha0_coords x (List.mem_toFinset.1 hx)).2
    have hcard_slice : sliceSet.card = (p ^ dQ) ^ a₀ := by
      haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite _
      let eSl : {x : Fin n // x ∈ sliceSet} ≃ (Fin a₀ → GaloisField p dQ) :=
        { toFun := fun x i => eF (c2ScaleTensor F rawTensor gam x.1 i ⟨0, by omega⟩)
          invFun := fun u =>
            ⟨idxVec (ι.symm (c2MatTensorEquiv a₀ b (fun i m => if m.1 = 0 then u i else 0))), by
              simp only [sliceSet, Finset.mem_filter, Finset.mem_univ, true_and]
              intro m hm i
              have h := hι_mat (idxVec (ι.symm (c2MatTensorEquiv a₀ b (fun i m => if m.1 = 0 then u i else 0)))) i m
              rw [hiv, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply] at h
              simpa [hm] using h.symm⟩
          left_inv := fun ⟨x, hx⟩ => Subtype.ext (by
            apply (Equiv.mk vecIdx idxVec hvi hiv).injective
            change vecIdx (idxVec _) = vecIdx x
            rw [hiv]
            apply ι.injective; apply (c2MatTensorEquiv a₀ b).symm.injective
            rw [AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
            ext i m
            have hm := hι_mat x i m
            rw [hm]
            by_cases hm0 : m.1 = 0
            · have hm' : m = ⟨0, by omega⟩ := Fin.ext hm0; rw [hm']; simp
            · simp only [hm0, ↓reduceIte]
              exact ((Finset.mem_filter.1 hx).2 m hm0 i).symm)
          right_inv := fun u => by
            ext i
            have h := hι_mat (idxVec (ι.symm (c2MatTensorEquiv a₀ b (fun i m => if m.1 = 0 then u i else 0)))) i ⟨0, by omega⟩
            rw [hiv, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply] at h
            simpa using h.symm }
      have h1 := Fintype.card_congr eSl
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h1
      have hcardK : Fintype.card (GaloisField p dQ) = p ^ dQ := by
        have hdQ_ne : dQ ≠ 0 := fun h0 => zero_ne_one (by
          rw [← he0, ← he1]; exact congrArg eF (funext fun k => Fin.elim0 (h0 ▸ k)))
        rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ hdQ_ne
      rw [hcardK] at h1; exact h1
    have heq_set : a0.toFinset = sliceSet :=
      Finset.eq_of_subset_of_card_le hsub (by rw [List.toFinset_card_of_nodup ha0_nd, ha0_len, hcard_slice])
    refine ⟨fun x hx => (ha0_coords x hx).1, fun x => ?_⟩
    rw [← List.mem_toFinset, heq_set]
    simp [sliceSet]

/-! ### Section 2: Polar form soundness (`c2RecoverPolarForm` and `c2CheckPolarInN1`) -/

/-- Expansion of a quadratic form on a `Finset` linear combination (works in all characteristics). -/
lemma c2Quad_sum_finset {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {a₀ : ℕ} (w : Fin a₀ → V) (u : Fin a₀ → K) :
    ∀ s : Finset (Fin a₀),
      Q (∑ i ∈ s, u i • w i) =
        (∑ i ∈ s, u i * u i * Q (w i)) +
          ∑ i ∈ s, ∑ j ∈ s.filter (fun j => i.1 < j.1),
            u i * u j * QuadraticMap.polarBilin Q (w i) (w j) := by
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply Q,
      ih, Finset.sum_insert ha, Finset.sum_insert ha]
    have hQa : Q (u a • w a) = u a * u a * Q (w a) := by
      rw [QuadraticMap.map_smul, smul_eq_mul]
    have hpol_sum : QuadraticMap.polarBilin Q (u a • w a) (∑ i ∈ s, u i • w i) =
        ∑ i ∈ s, u a * u i * QuadraticMap.polarBilin Q (w a) (w i) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring
    have hfilt_a : (insert a s).filter (fun j => a.1 < j.1) = s.filter (fun j => a.1 < j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨rfl | hj, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact ⟨hj, hlt⟩
      · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
    have hfilt_i : ∀ i ∈ s,
        ∑ j ∈ (insert a s).filter (fun j => i.1 < j.1), u i * u j * QuadraticMap.polarBilin Q (w i) (w j) =
          (∑ j ∈ s.filter (fun j => i.1 < j.1), u i * u j * QuadraticMap.polarBilin Q (w i) (w j)) +
            if i.1 < a.1 then u i * u a * QuadraticMap.polarBilin Q (w i) (w a) else 0 := by
      intro i _
      by_cases hia : i.1 < a.1
      · have hmem_eq : (insert a s).filter (fun j => i.1 < j.1) = insert a (s.filter (fun j => i.1 < j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hj, hlt⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hj, hlt⟩
          · rintro (rfl | ⟨hj, hlt⟩)
            · exact ⟨Or.inl rfl, hia⟩
            · exact ⟨Or.inr hj, hlt⟩
        rw [hmem_eq, Finset.sum_insert (by simp [ha]), if_pos hia, add_comm]
      · have hmem_eq : (insert a s).filter (fun j => i.1 < j.1) = s.filter (fun j => i.1 < j.1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hj, hlt⟩
            · exact absurd hlt hia
            · exact ⟨hj, hlt⟩
          · rintro ⟨hj, hlt⟩; exact ⟨Or.inr hj, hlt⟩
        rw [hmem_eq, if_neg hia, add_zero]
    rw [hQa, hpol_sum, hfilt_a, Finset.sum_congr rfl hfilt_i, Finset.sum_add_distrib]
    have hpart : ∑ i ∈ s, u a * u i * QuadraticMap.polarBilin Q (w a) (w i) =
        (∑ j ∈ s.filter (fun j => a.1 < j.1), u a * u j * QuadraticMap.polarBilin Q (w a) (w j)) +
          ∑ i ∈ s, if i.1 < a.1 then u i * u a * QuadraticMap.polarBilin Q (w i) (w a) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun j => a.1 < j.1)]
      congr 1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext i; simp only [Finset.mem_filter, not_lt]; constructor
        · rintro ⟨hi, hle⟩
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          exact ⟨hi, lt_of_le_of_ne hle (fun h => hne (Fin.ext h))⟩
        · rintro ⟨hi, hlt⟩; exact ⟨hi, le_of_lt hlt⟩) fun i _ => ?_
      simp only [QuadraticMap.polarBilin_apply_apply]; rw [QuadraticMap.polar_comm]; ring
    rw [hpart]; ring

/-- Standalone soundness of the `.su` (unitary Hermitian) branch of `c2RecoverPolarForm` +
`c2CheckPolarInN1`. -/
lemma c2RecoverPolarSU_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) (ha0 : 3 ≤ a₀) (hb : 2 ≤ b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heFrob : ∀ x k, eF (c2FQFrob F x k) = (eF x) ^ (p ^ k))
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    (hSub : letI := alg; ∀ v : Fin dQ → ZMod p,
      (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) v).isSome = true ↔
        eF v ∈ Set.range (algebraMap (GaloisField p f₀) (GaloisField p dQ)))
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {src0 : Fin f.natDegree}
    {r0 a0 : List (Fin f.natDegree)} {saBig : List (List (Fin f.natDegree))}
    (hr0_sub : ∀ x ∈ r0, x ∈ a0 ∧ x ≠ src0)
    (hsaBig_sub : ∀ C ∈ saBig, ∀ v ∈ C, v ∈ r0)
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (ι : letI := alg; (Fin e → ZMod p) ≃+
      TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))
    (hι_mat : letI := alg; ∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
      (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m))
    (hWsplit : letI := alg; ∀ g : GalLab f ℓ,
      let L : Perm (TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) :=
        ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
      ∃ (σ : GaloisField p dQ ≃+* GaloisField p dQ)
        (σB : GaloisField p f₀ ≃+* GaloisField p f₀)
        (gA : Perm (Fin a₀ → GaloisField p dQ)) (gB : Perm (Fin b → GaloisField p f₀)),
        (∀ c, algebraMap (GaloisField p f₀) (GaloisField p dQ) (σB c) =
          σ (algebraMap (GaloisField p f₀) (GaloisField p dQ) c)) ∧
        (∀ u₁ u₂, gA (u₁ + u₂) = gA u₁ + gA u₂) ∧
        (∀ (c : GaloisField p dQ) u, gA (c • u) = σ c • gA u) ∧
        (∀ w₁ w₂, gB (w₁ + w₂) = gB w₁ + gB w₂) ∧
        (∀ (c : GaloisField p f₀) w, gB (c • w) = σB c • gB w) ∧
        ∀ u w, L (u ⊗ₜ[GaloisField p f₀] w) = gA u ⊗ₜ[GaloisField p f₀] gB w)
    (hmod2 : dQ % 2 = 0)
    {solH : Fin (a₀ * a₀ * dQ) → ZMod p}
    (hnsLen : (c2NullspaceZMod p (a₀ * a₀ * dQ)
      (((List.finRange a₀).flatMap fun i =>
        ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
            (if i' == i.1 && j' == j.1 then c2FQFrob F (fun t => if t.1 == k' then 1 else 0) (dQ / 2) m else 0)) ++
      ((saBig.filterMap List.head?).flatMap fun v => (List.finRange dQ).map fun m col =>
        let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
        if hi : i' < a₀ then if hj : j' < a₀ then
          (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨i', hi⟩) (dQ / 2)) (fun t => if t.1 == k' then 1 else 0))
            (coordsA v ⟨j', hj⟩)) m
        else 0 else 0))).length = dQ / 2)
    (hsolH_mem : solH ∈ c2NullspaceZMod p (a₀ * a₀ * dQ)
      (((List.finRange a₀).flatMap fun i =>
        ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
          let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
          (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
            (if i' == i.1 && j' == j.1 then c2FQFrob F (fun t => if t.1 == k' then 1 else 0) (dQ / 2) m else 0)) ++
      ((saBig.filterMap List.head?).flatMap fun v => (List.finRange dQ).map fun m col =>
        let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
        if hi : i' < a₀ then if hj : j' < a₀ then
          (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨i', hi⟩) (dQ / 2)) (fun t => if t.1 == k' then 1 else 0))
            (coordsA v ⟨j', hj⟩)) m
        else 0 else 0)))
    (hdetH_nz : c2IsZeroQ (c2FQDet F a₀ (fun i j k =>
      let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < a₀ * a₀ * dQ then solH ⟨idx, h⟩ else 0)) = false)
    (hokIso : a0.all (fun v => v == src0 ||
      (c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀,
        c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v i) (dQ / 2))
          (fun k => let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < a₀ * a₀ * dQ then solH ⟨idx, h⟩ else 0))
          (coordsA v j)) == r0.any (· == v))) = true)
    (hchk_su : c2CheckPolarInN1 (f₀ := f₀) F vecIdx idxVec orb3 toTensor
      { xType := .su, spB := none,
        suH := some (fun i j k => let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < a₀ * a₀ * dQ then solH ⟨idx, h⟩ else 0),
        omegaQ := none } = true) :
    letI := alg
    let K_q := GaloisField p f₀
    let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    let B := Fin b → K_q
    let Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p :=
      fun i j k => let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < a₀ * a₀ * dQ then solH ⟨idx, h⟩ else 0
    ∃ (f_u : ℕ) (σ₀ : K_Q ≃+* K_Q),
      dQ = 2 * f_u ∧ 1 ≤ f_u ∧ σ₀.symm = σ₀ ∧ σ₀ ≠ RingEquiv.refl _ ∧
      (∀ x, σ₀ x = x ^ (p ^ f_u)) ∧
      let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
      IsHermitianForm σ₀ H ∧
      (∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ H (fun i => eF (coordsA x i)) (fun i => eF (coordsA x i)) = 0) ∧
      ∀ g : GalLab f ℓ,
        let L := ι.toEquiv.permCongr (c2LinPartHom hvi hiv hAGL g)
        ∃ (gA : Perm A) (gB : Perm B), gA ∈ GammaUV K_Q A H ∧
          ∀ u w, L (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w := by
  classical
  letI := alg
  let K_q := GaloisField p f₀
  let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q
  let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q
  haveI : Fintype K_Q := Fintype.ofFinite K_Q
  let f_u := dQ / 2
  have hdQ_eq : dQ = 2 * f_u := by omega
  have hfu1 : 1 ≤ f_u := by omega
  have hcardK : Fintype.card K_Q = p ^ dQ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
  -- Build the involutive Frobenius automorphism `σ₀ : K_Q ≃+* K_Q` (`x ↦ x ^ (p ^ f_u)`)
  have hσ₀_inv : ∀ x : K_Q, (x ^ (p ^ f_u)) ^ (p ^ f_u) = x := fun x => by
    rw [← pow_mul, ← pow_add, show f_u + f_u = dQ by omega, ← hcardK]
    exact FiniteField.pow_card x
  let σ₀ : K_Q ≃+* K_Q :=
    { toFun := fun x => x ^ (p ^ f_u)
      invFun := fun x => x ^ (p ^ f_u)
      left_inv := hσ₀_inv
      right_inv := hσ₀_inv
      map_mul' := fun x y => mul_pow x y _
      map_add' := fun x y => by rw [add_pow_char_pow] }
  have hσ₀_symm : σ₀.symm = σ₀ := rfl
  have hσ₀_ne : σ₀ ≠ RingEquiv.refl K_Q := fun h => by
    let poly : Polynomial K_Q := Polynomial.X ^ (p ^ f_u) - Polynomial.X
    have hq_gt1 : 1 < p ^ f_u := lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)
    have hdeg_poly : poly.natDegree = p ^ f_u := by
      have h1 : (Polynomial.X ^ (p ^ f_u) : Polynomial K_Q).natDegree = p ^ f_u := Polynomial.natDegree_X_pow _
      have h2 : (Polynomial.X : Polynomial K_Q).natDegree = 1 := Polynomial.natDegree_X
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, h2]; exact hq_gt1), h1]
    have hpoly_ne : poly ≠ 0 := fun h0 => by
      have := congrArg Polynomial.natDegree h0; rw [hdeg_poly, Polynomial.natDegree_zero] at this; omega
    have hall_root : ∀ x : K_Q, x ∈ poly.roots := fun x =>
      (Polynomial.mem_roots hpoly_ne).2 (by
        have hx : σ₀ x = x := congrArg (fun e : K_Q ≃+* K_Q => e x) h
        simpa [poly, σ₀, sub_eq_zero] using hx)
    have hcard_le : Fintype.card K_Q ≤ poly.natDegree := by
      calc Fintype.card K_Q = (Finset.univ : Finset K_Q).card := (Finset.card_univ).symm
        _ ≤ poly.roots.toFinset.card := Finset.card_le_card fun x _ => Multiset.mem_toFinset.2 (hall_root x)
        _ ≤ poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ poly.natDegree := Polynomial.card_roots' poly
    rw [hcardK, hdeg_poly, hdQ_eq] at hcard_le
    have hlt : p ^ f_u < p ^ (2 * f_u) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega
  -- Set up matrix `Hmat` and indexing bijection `Fin a₀ × Fin a₀ × Fin dQ ≃ Fin (a₀ * a₀ * dQ)`
  let nHVars := a₀ * a₀ * dQ
  let Hmat : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun i j k =>
    let idx := (i.1 * a₀ + j.1) * dQ + k.1; if h : idx < nHVars then solH ⟨idx, h⟩ else 0
  have hidx_lt : ∀ (i j : Fin a₀) (k : Fin dQ), (i.1 * a₀ + j.1) * dQ + k.1 < nHVars := fun i j k => by
    have h1 : i.1 * a₀ + j.1 < a₀ * a₀ := by
      calc i.1 * a₀ + j.1 < i.1 * a₀ + a₀ := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * a₀ := by ring
        _ ≤ a₀ * a₀ := Nat.mul_le_mul_right a₀ i.2
    calc (i.1 * a₀ + j.1) * dQ + k.1 < (i.1 * a₀ + j.1) * dQ + dQ := Nat.add_lt_add_left k.2 _
      _ = (i.1 * a₀ + j.1 + 1) * dQ := by ring
      _ ≤ (a₀ * a₀) * dQ := Nat.mul_le_mul_right dQ h1
  let packIdx : Fin a₀ × Fin a₀ × Fin dQ → Fin nHVars :=
    fun ⟨i, j, k⟩ => ⟨(i.1 * a₀ + j.1) * dQ + k.1, hidx_lt i j k⟩
  have hpack_div : ∀ (i j : Fin a₀) (k : Fin dQ),
      (packIdx (i, j, k)).1 / (a₀ * dQ) = i.1 ∧
      ((packIdx (i, j, k)).1 % (a₀ * dQ)) / dQ = j.1 ∧
      ((packIdx (i, j, k)).1 % (a₀ * dQ)) % dQ = k.1 := fun i j k => by
    have hrew : (i.1 * a₀ + j.1) * dQ + k.1 = (a₀ * dQ) * i.1 + (j.1 * dQ + k.1) := by ring
    have hrew2 : j.1 * dQ + k.1 = dQ * j.1 + k.1 := by ring
    have hrem_lt : j.1 * dQ + k.1 < a₀ * dQ := by
      calc j.1 * dQ + k.1 < j.1 * dQ + dQ := Nat.add_lt_add_left k.2 _
        _ = (j.1 + 1) * dQ := by ring
        _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ j.2
    have hdiv1 : ((i.1 * a₀ + j.1) * dQ + k.1) / (a₀ * dQ) = i.1 := by
      rw [hrew, Nat.mul_add_div (Nat.mul_pos (by omega) hdQ), Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod1 : ((i.1 * a₀ + j.1) * dQ + k.1) % (a₀ * dQ) = j.1 * dQ + k.1 := by
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    refine ⟨hdiv1, ?_, ?_⟩
    · rw [hmod1, hrew2, Nat.mul_add_div hdQ, Nat.div_eq_of_lt k.2, add_zero]
    · rw [hmod1, hrew2, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
  have hpack_bij : Function.Bijective packIdx := by
    have hinj : Function.Injective packIdx := by
      rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩ h
      have h1 := hpack_div i₁ j₁ k₁; have h2 := hpack_div i₂ j₂ k₂
      have hv := congrArg Fin.val h
      rw [hv] at h1
      exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1))
        (Prod.ext (Fin.ext (h1.2.1.symm.trans h2.2.1)) (Fin.ext (h1.2.2.symm.trans h2.2.2)))
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [nHVars]; ring⟩
  let ePack : (Fin a₀ × Fin a₀ × Fin dQ) ≃ Fin nHVars := Equiv.ofBijective packIdx hpack_bij
  -- Helper: `eF` linearity over `Finset` sums and `ZMod p`-basis expansion
  have hsum_eF : ∀ {α : Type} (s : Finset α) (fn : α → Fin dQ → ZMod p),
      eF (fun m => ∑ x ∈ s, fn x m) = ∑ x ∈ s, eF (fn x) := fun s fn => by
    induction s using Finset.induction_on with
    | empty => simpa using he0
    | insert a s ha ih =>
      rw [show (fun m => ∑ x ∈ insert a s, fn x m) = (fun m => fn a m + ∑ x ∈ s, fn x m) from
        funext fun m => Finset.sum_insert ha, heAdd, ih, Finset.sum_insert ha]
  have heVec : ∀ x : Fin dQ → ZMod p, x = fun m => ∑ k : Fin dQ, x k * (if m == k then (1 : ZMod p) else 0) :=
    fun x => funext fun m => ((Finset.sum_eq_single m (fun k _ hkm => by simp [beq_iff_eq, hkm.symm])
      (fun h => absurd (Finset.mem_univ m) h)).trans (by simp)).symm
  have hfrob_lin : ∀ (x : Fin dQ → ZMod p) (m : Fin dQ),
      ∑ k : Fin dQ, c2FQFrob F (fun t => if t.1 == k.1 then 1 else 0) f_u m * x k =
        c2FQFrob F x f_u m := fun x m => by
    have hfun : (fun m => ∑ k : Fin dQ, x k * c2FQFrob F (fun t => if t.1 == k.1 then 1 else 0) f_u m) =
        c2FQFrob F x f_u := by
      apply eF.injective
      rw [hsum_eF Finset.univ (fun (k : Fin dQ) m => x k * c2FQFrob F (fun t => if t.1 == k.1 then 1 else 0) f_u m), heFrob]
      have hx_eF : eF x = ∑ k : Fin dQ, algebraMap (ZMod p) K_Q (x k) * eF (fun t => if t.1 == k.1 then 1 else 0) := by
        conv_lhs => rw [heVec x]
        rw [hsum_eF Finset.univ (fun k m => x k * (if m == k then (1 : ZMod p) else 0))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [heSmul]; rfl
      rw [hx_eF, show (∑ k : Fin dQ, algebraMap (ZMod p) K_Q (x k) * eF (fun t => if t.1 == k.1 then 1 else 0)) ^ (p ^ f_u) =
          σ₀ (∑ k : Fin dQ, algebraMap (ZMod p) K_Q (x k) * eF (fun t => if t.1 == k.1 then 1 else 0)) from rfl, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [heSmul, heFrob, map_mul]
      congr 1
      change algebraMap (ZMod p) K_Q (x k) = (algebraMap (ZMod p) K_Q (x k)) ^ (p ^ f_u)
      rw [← map_pow, ZMod.pow_card_pow]
    simpa [mul_comm] using congrFun hfun m
  -- Helper: characterize orthogonality of any `w : Fin nHVars → ZMod p` to `symRows ++ evalRows`
  let symRows : List (Fin nHVars → ZMod p) := (List.finRange a₀).flatMap fun i =>
    ((List.finRange a₀).filter (i.1 ≤ ·.1)).flatMap fun j => (List.finRange dQ).map fun m col =>
      let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
      (if i' == j.1 && j' == i.1 && k' == m.1 then (1 : ZMod p) else 0) -
        (if i' == i.1 && j' == j.1 then c2FQFrob F (fun t => if t.1 == k' then 1 else 0) f_u m else 0)
  let evalRows : List (Fin nHVars → ZMod p) := (saBig.filterMap List.head?).flatMap fun v =>
    (List.finRange dQ).map fun m col =>
      let i' := col.1 / (a₀ * dQ); let rem := col.1 % (a₀ * dQ); let j' := rem / dQ; let k' := rem % dQ
      if hi : i' < a₀ then if hj : j' < a₀ then
        (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨i', hi⟩) f_u) (fun t => if t.1 == k' then 1 else 0))
          (coordsA v ⟨j', hj⟩)) m
      else 0 else 0
  have hsym_iff : ∀ w : Fin nHVars → ZMod p,
      let M : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun i j k => w (packIdx (i, j, k))
      (∀ row ∈ symRows, ∑ col : Fin nHVars, row col * w col = 0) ↔
        ∀ i j : Fin a₀, eF (M j i) = σ₀ (eF (M i j)) := by
    intro w M
    have hrow_val : ∀ (i j : Fin a₀) (m : Fin dQ),
        ∑ col : Fin nHVars,
          ((if col.1 / (a₀ * dQ) == j.1 && col.1 % (a₀ * dQ) / dQ == i.1 && col.1 % (a₀ * dQ) % dQ == m.1 then (1 : ZMod p) else 0) -
           (if col.1 / (a₀ * dQ) == i.1 && col.1 % (a₀ * dQ) / dQ == j.1 then
              c2FQFrob F (fun t => if t.1 == col.1 % (a₀ * dQ) % dQ then 1 else 0) f_u m else 0)) * w col =
          M j i m - c2FQFrob F (M i j) f_u m := fun i j m => by
      rw [← Fintype.sum_equiv ePack _ _ (fun _ => rfl)]
      simp_rw [ePack, Equiv.coe_ofBijective, (hpack_div _ _ _).1, (hpack_div _ _ _).2.1, (hpack_div _ _ _).2.2,
        sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (j, i, m) (fun p _ hp => by
          rcases p with ⟨i', j', k'⟩
          have hne : ¬ ((i'.1 = j.1 ∧ j'.1 = i.1) ∧ k'.1 = m.1) := fun ⟨⟨h1, h2⟩, h3⟩ =>
            hp (Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext h3)))
          simp only [Bool.and_eq_true, beq_iff_eq]; rw [if_neg hne, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [M]
      · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k' _ => by
          simp [beq_iff_eq, show i'.1 ≠ i.1 from fun h => hi' (Fin.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single j (fun j' _ hj' => Finset.sum_eq_zero fun k' _ => by
          simp [beq_iff_eq, show j'.1 ≠ j.1 from fun h => hj' (Fin.ext h)]) (fun h => absurd (Finset.mem_univ _) h)]
        simpa [M] using hfrob_lin (M i j) m
    constructor
    · intro h i j
      have hle_case : ∀ a1 a2 : Fin a₀, a1.1 ≤ a2.1 → eF (M a2 a1) = σ₀ (eF (M a1 a2)) := fun a1 a2 hale => by
        change eF (M a2 a1) = (eF (M a1 a2)) ^ (p ^ f_u)
        rw [← heFrob]
        congr 1; funext m
        have hm := h _ (List.mem_flatMap.2 ⟨a1, List.mem_finRange a1,
          List.mem_flatMap.2 ⟨a2, List.mem_filter.2 ⟨List.mem_finRange a2, by simpa using hale⟩,
            List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩⟩⟩)
        rw [hrow_val a1 a2 m] at hm
        exact sub_eq_zero.1 hm
      rcases le_total i.1 j.1 with hij | hji
      · exact hle_case i j hij
      · have h1 := hle_case j i hji
        have h2 := congrArg σ₀ h1
        change σ₀ (eF (M i j)) = σ₀ (σ₀ (eF (M j i))) at h2
        rw [show σ₀ (σ₀ (eF (M j i))) = eF (M j i) from hσ₀_inv _] at h2
        exact h2.symm
    · intro h row hrow
      rcases List.mem_flatMap.1 hrow with ⟨i, -, hrow1⟩
      rcases List.mem_flatMap.1 hrow1 with ⟨j, -, hrow2⟩
      rcases List.mem_map.1 hrow2 with ⟨m, -, rfl⟩
      rw [hrow_val i j m]
      have heq : M j i = c2FQFrob F (M i j) f_u := eF.injective ((h i j).trans (heFrob _ _).symm)
      rw [heq, sub_self]
  have heval_iff : ∀ w : Fin nHVars → ZMod p,
      let M : Fin a₀ → Fin a₀ → Fin dQ → ZMod p := fun i j k => w (packIdx (i, j, k))
      (∀ row ∈ evalRows, ∑ col : Fin nHVars, row col * w col = 0) ↔
        ∀ v ∈ saBig.filterMap List.head?,
          ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (eF (coordsA v i)) * eF (M i j) * eF (coordsA v j) = 0 := by
    intro w M
    have hrow_sum : ∀ (v : Fin f.natDegree),
        eF (fun m => ∑ col : Fin nHVars,
          (if hi : col.1 / (a₀ * dQ) < a₀ then if hj : col.1 % (a₀ * dQ) / dQ < a₀ then
            (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨col.1 / (a₀ * dQ), hi⟩) f_u)
              (fun t => if t.1 == col.1 % (a₀ * dQ) % dQ then 1 else 0))
              (coordsA v ⟨col.1 % (a₀ * dQ) / dQ, hj⟩)) m
          else 0 else 0) * w col) =
          ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (eF (coordsA v i)) * eF (M i j) * eF (coordsA v j) := fun v => by
      rw [hsum_eF Finset.univ (fun (col : Fin nHVars) m =>
          (if hi : col.1 / (a₀ * dQ) < a₀ then if hj : col.1 % (a₀ * dQ) / dQ < a₀ then
            (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨col.1 / (a₀ * dQ), hi⟩) f_u)
              (fun t => if t.1 == col.1 % (a₀ * dQ) % dQ then 1 else 0))
              (coordsA v ⟨col.1 % (a₀ * dQ) / dQ, hj⟩)) m
          else 0 else 0) * w col),
        ← Fintype.sum_equiv ePack _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hinner : ∑ k : Fin dQ, eF (fun m =>
          (if hi : (ePack (i, j, k)).1 / (a₀ * dQ) < a₀ then if hj : (ePack (i, j, k)).1 % (a₀ * dQ) / dQ < a₀ then
            (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨(ePack (i, j, k)).1 / (a₀ * dQ), hi⟩) f_u)
              (fun t => if t.1 == (ePack (i, j, k)).1 % (a₀ * dQ) % dQ then 1 else 0))
              (coordsA v ⟨(ePack (i, j, k)).1 % (a₀ * dQ) / dQ, hj⟩)) m
          else 0 else 0) * w (ePack (i, j, k))) =
          ∑ k : Fin dQ, algebraMap (ZMod p) K_Q (M i j k) *
            (σ₀ (eF (coordsA v i)) * eF (fun t => if t.1 == k.1 then 1 else 0) * eF (coordsA v j)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hd := hpack_div i j k
        simp only [ePack, Equiv.coe_ofBijective, hd.1, hd.2.1, hd.2.2, i.2, j.2, ↓reduceDIte]
        have hmulc : (fun m => (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v i) f_u)
            (fun t => if t.1 == k.1 then 1 else 0)) (coordsA v j)) m * w (packIdx (i, j, k))) =
            fun m => M i j k * (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v i) f_u)
            (fun t => if t.1 == k.1 then 1 else 0)) (coordsA v j)) m := funext fun m => mul_comm _ _
        rw [hmulc, heSmul, heMul, heMul, heFrob]; rfl
      rw [hinner]
      have hM_eF : eF (M i j) = ∑ k : Fin dQ, algebraMap (ZMod p) K_Q (M i j k) * eF (fun t => if t.1 == k.1 then 1 else 0) := by
        conv_lhs => rw [heVec (M i j)]
        rw [hsum_eF Finset.univ (fun k m => M i j k * (if m == k then (1 : ZMod p) else 0))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [heSmul]; rfl
      rw [hM_eF, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    constructor
    · intro h v hv
      rw [← hrow_sum v]
      have hz : (fun m => ∑ col : Fin nHVars,
          (if hi : col.1 / (a₀ * dQ) < a₀ then if hj : col.1 % (a₀ * dQ) / dQ < a₀ then
            (c2FQMul F (c2FQMul F (c2FQFrob F (coordsA v ⟨col.1 / (a₀ * dQ), hi⟩) f_u)
              (fun t => if t.1 == col.1 % (a₀ * dQ) % dQ then 1 else 0))
              (coordsA v ⟨col.1 % (a₀ * dQ) / dQ, hj⟩)) m
          else 0 else 0) * w col) = fun _ => 0 := funext fun m =>
        h _ (List.mem_flatMap.2 ⟨v, hv, List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩⟩)
      rw [hz, he0]
    · intro h row hrow
      rcases List.mem_flatMap.1 hrow with ⟨v, hv, hrow1⟩
      rcases List.mem_map.1 hrow1 with ⟨m, -, rfl⟩
      have he := (hrow_sum v).trans (h v hv)
      have hz := eF.injective (he.trans he0.symm)
      exact congrFun hz m
  -- Apply `hsym_iff` to `solH` (`Hmat`)
  have hsolH_orth := c2NullspaceZMod_mem_orth (symRows ++ evalRows) hsolH_mem
  have hH_sym : ∀ i j : Fin a₀, eF (Hmat j i) = σ₀ (eF (Hmat i j)) := by
    have h1 := (hsym_iff solH).1 fun row hrow => hsolH_orth row (List.mem_append_left _ hrow)
    intro i j
    have hM : ∀ r s, (fun k => solH (packIdx (r, s, k))) = Hmat r s := fun r s => funext fun k => by
      simp [Hmat, packIdx, hidx_lt r s k]
    rw [← hM j i, ← hM i j]; exact h1 i j
  let H : A → A → K_Q := fun u v => ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * eF (Hmat i j) * v j
  have hH_herm : IsHermitianForm σ₀ H := by
    refine ⟨fun x y z => by
        change ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (x i) * eF (Hmat i j) * (y j + z j) = _
        simp only [mul_add, Finset.sum_add_distrib]; rfl,
      fun c x y => by
        change ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (x i) * eF (Hmat i j) * (c * y j) = c * ∑ i : Fin a₀, ∑ j : Fin a₀, _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring,
      fun x y => ?_, fun x hx => ?_⟩
    · simp only [H, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show σ₀ (σ₀ (y i)) = y i from hσ₀_inv _, ← hH_sym i j]; ring
    · by_contra hx0
      have horth : ∀ i : Fin a₀, ∑ j : Fin a₀, eF (Hmat i j) * x j = 0 := fun i => by
        have hi := congrArg σ₀ (hx (Pi.single i 1))
        simp only [H, map_zero, map_sum, map_mul] at hi
        rw [Finset.sum_comm] at hi
        rw [Finset.sum_eq_single i (fun r _ hr => Finset.sum_eq_zero fun j _ => by
          simp [Pi.single_eq_of_ne hr]) (fun h => absurd (Finset.mem_univ _) h)] at hi
        refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hi
        rw [Pi.single_eq_same, map_one, mul_one, show σ₀ (σ₀ (x j)) = x j from hσ₀_inv _, ← hH_sym j i]; ring
      have hdet_t : c2IsZeroQ (c2FQDet F a₀ Hmat) = true :=
        c2FQDet_zero_of_orth he0 he1 heAdd heMul heInv hx0 horth
      exact Bool.false_ne_true (hdetH_nz.symm.trans hdet_t)
  -- Equivalence `x ∈ r0 ↔ x ≠ src0 ∧ H (vecA x) (vecA x) = 0` on `a0`
  have hevalH_eF : ∀ v : Fin a₀ → Fin dQ → ZMod p,
      eF (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (c2FQFrob F (v i) f_u) (Hmat i j)) (v j)) =
        H (fun i => eF (v i)) (fun i => eF (v i)) := fun v => by
    have hsum_fn : ∀ (s : Finset (Fin a₀)) (fn : Fin a₀ → Fin dQ → ZMod p),
        eF (∑ i ∈ s, fn i) = ∑ i ∈ s, eF (fn i) := fun s fn => by
      induction s using Finset.induction_on with
      | empty => exact he0
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        change eF (fun k => fn x k + (∑ i ∈ s, fn i) k) = _
        rw [heAdd, ih]
    rw [hsum_fn]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_fn]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [heMul, heMul, heFrob]; rfl
  have hr0_iso : ∀ x ∈ a0, x ∈ r0 ↔ x ≠ src0 ∧ H (fun i => eF (coordsA x i)) (fun i => eF (coordsA x i)) = 0 := by
    intro x hx
    have h1 := List.all_eq_true.1 hokIso x hx
    by_cases hxs : x = src0
    · rw [hxs]; exact ⟨fun hr => absurd rfl (hr0_sub src0 hr).2, fun h => absurd rfl h.1⟩
    · simp only [Bool.or_eq_true, beq_iff_eq, hxs, false_or] at h1
      have h2 := hevalH_eF (coordsA x)
      constructor
      · intro hr
        have hmem_any : r0.any (· == x) = true := List.any_eq_true.2 ⟨x, hr, beq_self_eq_true x⟩
        rw [hmem_any] at h1
        exact ⟨hxs, h2.symm.trans ((c2IsZeroQ_iff he0 _).1 h1)⟩
      · rintro ⟨_, hHx⟩
        have hzeroH : c2IsZeroQ _ = true := (c2IsZeroQ_iff he0 _).2 (h2.trans hHx)
        rw [hzeroH] at h1
        obtain ⟨y, hy, hyx⟩ := List.any_eq_true.1 h1.symm
        exact (beq_iff_eq.1 hyx) ▸ hy
  -- `Fixed subfield` cardinality `p ^ f_u` and kernel dimension counting ⇒ `ker(symRows ++ evalRows) = {α • H | σ₀ α = α}`
  let FixSet : Finset K_Q := Finset.univ.filter fun α => σ₀ α = α
  have hFix_card : FixSet.card = p ^ f_u := by
    let P1 : Polynomial K_Q := Polynomial.X ^ (p ^ f_u) - Polynomial.X
    let P2 : Polynomial K_Q := Polynomial.X ^ (p ^ dQ) - Polynomial.X
    have hP1_dvd : P1 ∣ P2 := by
      have hdvd_pow : (p ^ f_u - 1) ∣ (p ^ dQ - 1) := by
        rw [hdQ_eq, mul_comm 2 f_u, pow_mul, show (p ^ f_u) ^ 2 - 1 = (p ^ f_u - 1) * (p ^ f_u + 1) by
          have h1 : 1 ≤ p ^ f_u := Nat.one_le_pow _ _ hp.out.pos
          zify [h1, show 1 ≤ (p ^ f_u) ^ 2 by nlinarith]; ring]
        exact dvd_mul_right _ _
      obtain ⟨t, ht⟩ := hdvd_pow
      have hX_dvd : (Polynomial.X ^ (p ^ f_u - 1) - 1 : Polynomial K_Q) ∣ (Polynomial.X ^ (p ^ dQ - 1) - 1) := by
        rw [ht, pow_mul]; exact sub_one_dvd_pow_sub_one _ t
      obtain ⟨q, hq⟩ := hX_dvd
      refine ⟨q, ?_⟩
      have h1 : (p ^ f_u - 1) + 1 = p ^ f_u := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)
      have h2 : (p ^ dQ - 1) + 1 = p ^ dQ := Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)
      calc P2 = Polynomial.X * (Polynomial.X ^ (p ^ dQ - 1) - 1) := by
            simp only [P2, mul_sub, mul_one, ← pow_succ', h2]
        _ = Polynomial.X * ((Polynomial.X ^ (p ^ f_u - 1) - 1) * q) := by rw [hq]
        _ = (Polynomial.X * (Polynomial.X ^ (p ^ f_u - 1) - 1)) * q := by ring
        _ = P1 * q := by simp only [P1, mul_sub, mul_one, ← pow_succ', h1]
    have hP2_deg : P2.natDegree = p ^ dQ := by
      have hq_gt1 : 1 < p ^ dQ := lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hq_gt1),
        Polynomial.natDegree_X_pow]
    have hP2_roots : P2.roots = Finset.univ.val := by
      change (Polynomial.X ^ (p ^ dQ) - Polynomial.X : Polynomial K_Q).roots = _
      rw [← hcardK]
      exact FiniteField.roots_X_pow_card_sub_X K_Q
    have hP2_splits : P2.Splits :=
      Polynomial.splits_iff_card_roots.2 (by rw [hP2_roots, ← Finset.card_def, Finset.card_univ, hcardK, hP2_deg])
    have hP2_sep : P2.Separable := by
      rw [Polynomial.separable_def]
      have hderiv : Polynomial.derivative P2 = -1 := by
        simp only [P2, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
          ← hcardK, Nat.cast_card_eq_zero K_Q, Polynomial.C_0, zero_mul, zero_sub]
      rw [hderiv]; exact isCoprime_one_right.neg_right
    have hP1_splits : P1.Splits := hP2_splits.of_dvd hP2_sep.ne_zero hP1_dvd
    have hP1_sep : P1.Separable := hP2_sep.of_dvd hP1_dvd
    have hP1_deg : P1.natDegree = p ^ f_u := by
      have hq_gt1 : 1 < p ^ f_u := lt_of_lt_of_le hp.out.one_lt (Nat.le_self_pow (by omega) p)
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]; exact hq_gt1),
        Polynomial.natDegree_X_pow]
    have hroots_nd : P1.roots.Nodup := Polynomial.nodup_roots hP1_sep
    have hroots_eq : P1.roots.toFinset = FixSet := by
      ext α; simp only [P1, Multiset.mem_toFinset, Polynomial.mem_roots hP1_sep.ne_zero, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero, FixSet,
        Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [← hroots_eq, Multiset.toFinset_card_of_nodup hroots_nd,
      ← Polynomial.Splits.natDegree_eq_card_roots hP1_splits, hP1_deg]
  -- Define `KerFinset` and `scaleSol : K_Q → (Fin nHVars → ZMod p)`
  let KerFinset : Finset (Fin nHVars → ZMod p) :=
    Finset.univ.filter fun w => ∀ row ∈ symRows ++ evalRows, ∑ col : Fin nHVars, row col * w col = 0
  have hKer_card_le : KerFinset.card ≤ p ^ f_u := by
    let ns := c2NullspaceZMod p nHVars (symRows ++ evalRows)
    let spanMap : (Fin ns.length → ZMod p) → (Fin nHVars → ZMod p) :=
      fun cs col => ∑ i : Fin ns.length, cs i * (ns[i.1]'i.2) col
    have hsub : KerFinset ⊆ Finset.univ.image spanMap := fun w hw => by
      obtain ⟨cs, hcs⟩ := c2NullspaceZMod_span_ker (symRows ++ evalRows) w (Finset.mem_filter.1 hw).2
      exact Finset.mem_image.2 ⟨cs, Finset.mem_univ _, hcs.symm⟩
    calc KerFinset.card ≤ (Finset.univ.image spanMap).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin ns.length → ZMod p)).card := Finset.card_image_le
      _ = p ^ f_u := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, hnsLen]
  let scaleSol : K_Q → (Fin nHVars → ZMod p) := fun α col =>
    let ⟨i, j, k⟩ := ePack.symm col
    eF.symm (α * eF (Hmat i j)) k
  have hscale_in : ∀ α ∈ FixSet, scaleSol α ∈ KerFinset := fun α hα => by
    have hα_fix : σ₀ α = α := (Finset.mem_filter.1 hα).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun row hrow => ?_⟩
    have hM_eq : ∀ i j : Fin a₀, (fun k => scaleSol α (packIdx (i, j, k))) = eF.symm (α * eF (Hmat i j)) :=
      fun i j => funext fun k => by
        change (let p := ePack.symm (ePack (i, j, k)); eF.symm (α * eF (Hmat p.1 p.2.1)) p.2.2) = _
        rw [Equiv.symm_apply_apply]
    rcases List.mem_append.1 hrow with hs | he
    · refine (hsym_iff (scaleSol α)).2 (fun i j => ?_) row hs
      dsimp only
      rw [hM_eq j i, hM_eq i j, Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_mul, hα_fix, hH_sym i j]
    · refine (heval_iff (scaleSol α)).2 (fun v hv => ?_) row he
      simp_rw [hM_eq, Equiv.apply_symm_apply]
      have hfac : (∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (eF (coordsA v i)) * (α * eF (Hmat i j)) * eF (coordsA v j)) =
          α * ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (eF (coordsA v i)) * eF (Hmat i j) * eF (coordsA v j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      have h0 := (heval_iff solH).1 (fun r hr => hsolH_orth r (List.mem_append_right _ hr)) v hv
      have hM0 : ∀ i j, (fun k => solH (packIdx (i, j, k))) = Hmat i j := fun i j => funext fun k => by
        simp [Hmat, packIdx, hidx_lt i j k]
      simp_rw [hM0] at h0
      rw [h0, mul_zero]
  have hscale_inj : Function.Injective scaleSol := fun α₁ α₂ h => by
    -- Since `H` is nondegenerate and `a₀ ≥ 3`, some `eF (Hmat i0 j0) ≠ 0`
    obtain ⟨i0, j0, hHnz⟩ : ∃ i0 j0 : Fin a₀, eF (Hmat i0 j0) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∀ v : A, H (Pi.single ⟨0, by omega⟩ 1) v = 0 := fun v =>
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hall i j, mul_zero, zero_mul]
      have h1 : (Pi.single (M := fun _ => K_Q) ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ = 0 :=
        congrFun (hH_herm.2.2.2 _ h0) ⟨0, by omega⟩
      simp at h1
    have hfun : eF.symm (α₁ * eF (Hmat i0 j0)) = eF.symm (α₂ * eF (Hmat i0 j0)) := funext fun k => by
      have hk := congrFun h (ePack (i0, j0, k))
      simpa [scaleSol] using hk
    exact mul_right_cancel₀ hHnz (eF.symm.injective hfun)
  have hKer_eq : FixSet.image scaleSol = KerFinset :=
    Finset.eq_of_subset_of_card_le
      (fun w hw => by rcases Finset.mem_image.1 hw with ⟨α, hα, rfl⟩; exact hscale_in α hα)
      (by rw [Finset.card_image_of_injective _ hscale_inj, hFix_card]; exact hKer_card_le)
  -- Now prove `gA ∈ GammaUV K_Q A H` for every `g : GalLab f ℓ`!
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb3] at horb3_spec
  have hinj_idx : Function.Injective idxVec := fun u v h => by simpa [hiv] using congrArg vecIdx h
  let w0 : B := Pi.single ⟨0, by omega⟩ 1
  have hw0_nz : w0 ≠ 0 := fun h => by
    have h1 : w0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
    simp [w0] at h1
  refine ⟨f_u, σ₀, hdQ_eq, hfu1, hσ₀_symm, hσ₀_ne, fun _ => rfl, hH_herm, hr0_iso, fun g => ?_⟩
  obtain ⟨σ, σB, gA, gB, _, hgA_add, hgA_smul, hgB_add, _, hL_tmul⟩ := hWsplit g
  have hgA0 : gA 0 = 0 := by
    have := hgA_add 0 0; rw [add_zero] at this
    exact add_left_cancel (a := gA 0) (by rw [add_zero]; exact this.symm)
  have hgB0 : gB 0 = 0 := by
    have := hgB_add 0 0; rw [add_zero] at this
    exact add_left_cancel (a := gB 0) (by rw [add_zero]; exact this.symm)
  have hgw0_nz : gB w0 ≠ 0 := fun h => hw0_nz (gB.injective (h.trans hgB0.symm))
  -- From `hchk_su`, `∀ u : A, H u u = 0 → H (gA u) (gA u) = 0`
  have hvecAOf_tmul : ∀ (u : A) (w : B), u ≠ 0 → w ≠ 0 →
      let t := toTensor (idxVec (ι.symm (u ⊗ₜ[K_q] w)))
      ∃ (m0 : Fin b) (ua : Fin a₀ → Fin dQ → ZMod p), w m0 ≠ 0 ∧
        (if !((match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
            | none => false
            | some m0 => (List.finRange b).all fun m =>
                if (List.finRange a₀).all fun i => c2IsZeroQ (t i m) then true
                else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
                  | none => false
                  | some i0 =>
                    let ratio := c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))
                    (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) ratio).isSome && (List.finRange a₀).all fun i =>
                      let prod := c2FQMul F ratio (t i m0); (List.finRange dQ).all fun k => prod k == t i m k)) then none
         else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m))).map fun m0 i => t i m0) =
          some ua ∧
        ∀ i : Fin a₀, eF (ua i) = algebraMap K_q K_Q (w m0) * u i := by
    intro u w hu hw
    let t := toTensor (idxVec (ι.symm (u ⊗ₜ[K_q] w)))
    have ht_eF : ∀ i m, eF (t i m) = algebraMap K_q K_Q (w m) * u i := fun i m => by
      have h := hι_mat (ι.symm (u ⊗ₜ[K_q] w)) i m
      rw [AddEquiv.apply_symm_apply, c2MatTensorEquiv_symm_tmul] at h; exact h.symm
    obtain ⟨i1, hi1⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    obtain ⟨m1, hm1⟩ : ∃ m, w m ≠ 0 := by by_contra h; push Not at h; exact hw (funext h)
    cases hm0 : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
    | none =>
      exfalso; have hn := List.find?_eq_none.1 hm0 m1 (List.mem_finRange m1)
      have hnz : eF (t i1 m1) ≠ 0 := by rw [ht_eF]; exact mul_ne_zero ((map_ne_zero _).2 hm1) hi1
      have hzf : c2IsZeroQ (t i1 m1) = false := Bool.eq_false_iff.2 fun hz => hnz ((c2IsZeroQ_iff he0 _).1 hz)
      have hany : ((List.finRange a₀).any fun i => !(c2IsZeroQ (t i m1))) = true :=
        List.any_eq_true.2 ⟨i1, List.mem_finRange i1, by simp [hzf]⟩
      simp [hany] at hn
    | some m0 =>
      obtain ⟨i2, _, hi2⟩ := List.any_eq_true.1 (List.find?_some (p := fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m))) hm0)
      have hi2_nz : eF (t i2 m0) ≠ 0 := fun h0 => by rw [(c2IsZeroQ_iff he0 _).2 h0] at hi2; simp at hi2
      have hwm0_nz : w m0 ≠ 0 := fun h0 => hi2_nz (by rw [ht_eF, h0, map_zero, zero_mul])
      cases hi0 : (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
      | none => exfalso; have := List.find?_eq_none.1 hi0 i2 (List.mem_finRange i2); simp [hi2] at this
      | some i0 =>
        have hi0_nz : eF (t i0 m0) ≠ 0 := fun h0 => by
          have := List.find?_some (p := fun i => !(c2IsZeroQ (t i m0))) hi0; rw [(c2IsZeroQ_iff he0 _).2 h0] at this; simp at this
        have hui0_nz : u i0 ≠ 0 := fun h0 => hi0_nz (by rw [ht_eF, h0, mul_zero])
        have hrk : (match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (t i m)) with
            | none => false
            | some m0 => (List.finRange b).all fun m =>
                if (List.finRange a₀).all fun i => c2IsZeroQ (t i m) then true
                else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (t i m0)) with
                  | none => false
                  | some i0 =>
                    let ratio := c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))
                    (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) ratio).isSome && (List.finRange a₀).all fun i =>
                      let prod := c2FQMul F ratio (t i m0); (List.finRange dQ).all fun k => prod k == t i m k) = true := by
          rw [hm0]; refine List.all_eq_true.2 fun m _ => ?_
          split_ifs with hcol0
          · rfl
          · rw [hi0]; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
            have hrat : eF (c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))) = algebraMap K_q K_Q (w m * (w m0)⁻¹) := by
              rw [heMul, heInv _ hi0_nz, ht_eF, ht_eF, map_mul, map_inv₀]
              field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz, hui0_nz]
            refine ⟨(hSub _).2 ⟨w m * (w m0)⁻¹, hrat.symm⟩, fun i k => ?_⟩
            have hfeq : c2FQMul F (c2FQMul F (t i0 m) (c2FQInv F (t i0 m0))) (t i m0) = t i m :=
              eF.injective (by
                rw [heMul, hrat, ht_eF, ht_eF, map_mul, map_inv₀]
                field_simp [(map_ne_zero (algebraMap K_q K_Q)).2 hwm0_nz])
            exact congrFun hfeq k
        exact ⟨m0, fun i => t i m0, hwm0_nz, by rw [hrk, Bool.not_true, if_neg (by decide), hm0]; rfl, fun i => ht_eF i m0⟩
  have hpres_iso : ∀ u : A, H u u = 0 → H (gA u) (gA u) = 0 := by
    intro u hHu
    by_cases hu : u = 0
    · subst hu; rw [hgA0]; simp [H]
    · obtain ⟨v, hv, huv⟩ : ∃ v : A, v ≠ 0 ∧ u ≠ v := by
        by_cases hu0 : u = Pi.single ⟨0, by omega⟩ 1
        · refine ⟨Pi.single ⟨1, by omega⟩ 1, fun h => by
              have h1 : (Pi.single (M := fun _ => K_Q) ⟨1, by omega⟩ 1 : A) ⟨1, by omega⟩ = 0 := congrFun h ⟨1, by omega⟩
              simp at h1,
            fun h => by
              rw [hu0] at h
              have h1 : (Pi.single (M := fun _ => K_Q) ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ =
                (Pi.single (M := fun _ => K_Q) ⟨1, by omega⟩ 1 : A) ⟨0, by omega⟩ := congrFun h ⟨0, by omega⟩
              simp [Fin.ext_iff] at h1⟩
        · exact ⟨Pi.single ⟨0, by omega⟩ 1, fun h => by
            have h1 : (Pi.single (M := fun _ => K_Q) ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩
            simp at h1, hu0⟩
      let xu := idxVec (ι.symm (u ⊗ₜ[K_q] w0))
      let xv := idxVec (ι.symm (v ⊗ₜ[K_q] w0))
      have ht_inj : Function.Injective ![idxVec 0, xu, xv] := fun i j hij => by
        have hne_u : u ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
          obtain ⟨r, hr⟩ : ∃ r, u r ≠ 0 := by by_contra hh; push Not at hh; exact hu (funext hh)
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
        have hne_v : v ⊗ₜ[K_q] w0 ≠ 0 := fun h => by
          obtain ⟨r, hr⟩ : ∃ r, v r ≠ 0 := by by_contra hh; push Not at hh; exact hv (funext hh)
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, map_zero] at this; simp [w0] at this; exact hr this
        have hne_uv : u ⊗ₜ[K_q] w0 ≠ v ⊗ₜ[K_q] w0 := fun h => huv (funext fun r => by
          have := congrFun (congrFun (congrArg (c2MatTensorEquiv a₀ b).symm h) r) ⟨0, by omega⟩
          rw [c2MatTensorEquiv_symm_tmul, c2MatTensorEquiv_symm_tmul] at this; simpa [w0] using this)
        fin_cases i <;> fin_cases j <;>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
        · rfl
        · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
        · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).symm.trans (map_zero _).symm))
        · exfalso; exact hne_u (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
        · rfl
        · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij))
        · exfalso; exact hne_v (ι.symm.injective ((hinj_idx hij).trans (map_zero _).symm))
        · exfalso; exact hne_uv (ι.symm.injective (hinj_idx hij).symm)
        · rfl
      let tr0 : Fin 3 ↪ Fin f.natDegree := ⟨![idxVec 0, xu, xv], ht_inj⟩
      obtain ⟨B_orb, hB_orb, htr0, htr1⟩ := (horb3_spec tr0 (tr0.trans g.1.toEmbedding)).2 ⟨g.1, g.2, rfl⟩
      obtain ⟨m1, ua1, hm1_nz, hua1_eq, hua1_eF⟩ := hvecAOf_tmul u w0 hu hw0_nz
      let isIsoSU (t : Fin 3 ↪ Fin f.natDegree) : Bool :=
        let uM := toTensor (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k))
        match (if !((match (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (uM i m)) with
            | none => false
            | some m0 => (List.finRange b).all fun m =>
                if (List.finRange a₀).all fun i => c2IsZeroQ (uM i m) then true
                else match (List.finRange a₀).find? fun i => !(c2IsZeroQ (uM i m0)) with
                  | none => false
                  | some i0 =>
                    let ratio := c2FQMul F (uM i0 m) (c2FQInv F (uM i0 m0))
                    (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F) ratio).isSome && (List.finRange a₀).all fun i =>
                      let prod := c2FQMul F ratio (uM i m0); (List.finRange dQ).all fun k => prod k == uM i m k)) then none
          else ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (uM i m))).map fun m0 i => uM i m0) with
        | some ua => c2IsZeroQ (∑ i : Fin a₀, ∑ j : Fin a₀, c2FQMul F (c2FQMul F (c2FQFrob F (ua i) f_u) (Hmat i j)) (ua j))
        | none => false
      have hchk_su' : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, isIsoSU t = isIsoSU hd := by
        unfold c2CheckPolarInN1 at hchk_su; dsimp only at hchk_su
        intro B hB hd tl hBeq t ht
        have h1 := List.all_eq_true.1 hchk_su B hB; rw [hBeq] at h1
        exact beq_iff_eq.1 (List.all_eq_true.1 h1 t (hBeq ▸ ht))
      have hp0 : isIsoSU tr0 = true := by
        dsimp only [isIsoSU]
        have hd1 : idxVec (fun k => vecIdx (tr0 1) k - vecIdx (tr0 0) k) = xu := by simp [tr0, xu, hiv]
        rw [hd1, hua1_eq]
        refine (c2IsZeroQ_iff he0 _).2 ?_
        rw [hevalH_eF]
        have hsm : (fun i => eF (ua1 i)) = algebraMap K_q K_Q (w0 m1) • u := funext fun i => hua1_eF i
        rw [hsm]
        have hHsm : H (algebraMap K_q K_Q (w0 m1) • u) (algebraMap K_q K_Q (w0 m1) • u) =
            σ₀ (algebraMap K_q K_Q (w0 m1)) * algebraMap K_q K_Q (w0 m1) * H u u := by
          change ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (algebraMap K_q K_Q (w0 m1) * u i) * eF (Hmat i j) *
            (algebraMap K_q K_Q (w0 m1) * u j) = _ * ∑ i : Fin a₀, ∑ j : Fin a₀, _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
        rw [hHsm, hHu, mul_zero]
      have hp1 := c2OrbConstancy _ hchk_su' hB_orb htr0 htr1 hp0
      dsimp only [isIsoSU] at hp1
      have hgAu_nz : gA u ≠ 0 := fun h => hu (gA.injective (h.trans hgA0.symm))
      obtain ⟨m1', ua2, hm1'_nz, hua2_eq, hua2_eF⟩ := hvecAOf_tmul (gA u) (gB w0) hgAu_nz hgw0_nz
      have hgd1 : idxVec (fun k => vecIdx ((tr0.trans g.1.toEmbedding) 1) k - vecIdx ((tr0.trans g.1.toEmbedding) 0) k) =
          idxVec (ι.symm (gA u ⊗ₜ[K_q] gB w0)) := by
        congr 1; change c2LinPartHom hvi hiv hAGL g (ι.symm (u ⊗ₜ[K_q] w0)) = ι.symm (gA u ⊗ₜ[K_q] gB w0)
        exact ι.injective (by simpa [AddEquiv.apply_symm_apply] using hL_tmul u w0)
      rw [hgd1, hua2_eq] at hp1
      have hz1 := (c2IsZeroQ_iff he0 _).1 hp1
      rw [hevalH_eF] at hz1
      have hsm : (fun i => eF (ua2 i)) = algebraMap K_q K_Q (gB w0 m1') • gA u := funext fun i => hua2_eF i
      rw [hsm] at hz1
      have hHsm : H (algebraMap K_q K_Q (gB w0 m1') • gA u) (algebraMap K_q K_Q (gB w0 m1') • gA u) =
          (σ₀ (algebraMap K_q K_Q (gB w0 m1')) * algebraMap K_q K_Q (gB w0 m1')) * H (gA u) (gA u) := by
        change ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (algebraMap K_q K_Q (gB w0 m1') * gA u i) * eF (Hmat i j) *
          (algebraMap K_q K_Q (gB w0 m1') * gA u j) = _ * ∑ i : Fin a₀, ∑ j : Fin a₀, _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring
      rw [hHsm] at hz1
      exact (mul_eq_zero.1 hz1).resolve_left
        (mul_ne_zero ((map_ne_zero σ₀).2 ((map_ne_zero _).2 hm1'_nz)) ((map_ne_zero _).2 hm1'_nz))
  -- Pack `H' u v := σ.symm (H (gA u) (gA v))` into `solH' ∈ KerFinset = FixSet.image scaleSol`
  have hσ_comm : ∀ x : K_Q, σ.symm (σ₀ x) = σ₀ (σ.symm x) := fun x => map_pow σ.symm x (p ^ f_u)
  let H' : A → A → K_Q := fun u v => σ.symm (H (gA u) (gA v))
  have hH'_eval : ∀ u v : A,
      H' u v = ∑ i : Fin a₀, ∑ j : Fin a₀, σ₀ (u i) * H' (Pi.single i 1) (Pi.single j 1) * v j := by
    intro u v
    have hexp : ∀ z : A, gA z = ∑ i : Fin a₀, σ (z i) • gA (Pi.single i 1) := fun z => by
      have hz : z = ∑ i : Fin a₀, z i • Pi.single i (1 : K_Q) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      have hadd_s : ∀ s : Finset (Fin a₀), gA (∑ i ∈ s, z i • Pi.single i 1) = ∑ i ∈ s, σ (z i) • gA (Pi.single i 1) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp [hgA0]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hgA_add, hgA_smul, ih]
      conv_lhs => rw [hz]
      exact hadd_s Finset.univ
    have hH_sum_l : ∀ (s : Finset (Fin a₀)) (fn : Fin a₀ → A) (y : A), H (∑ i ∈ s, fn i) y = ∑ i ∈ s, H (fn i) y := fun s fn y => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, H]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          change σ₀ (0 : K_Q) * _ * _ = 0; rw [map_zero, zero_mul, zero_mul]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have haddL : ∀ x₁ x₂ : A, H (x₁ + x₂) y = H x₁ y + H x₂ y := fun x₁ x₂ => by
          rw [hH_herm.2.2.1 (x₁ + x₂) y, hH_herm.1 y x₁ x₂, map_add, ← hH_herm.2.2.1 x₁ y, ← hH_herm.2.2.1 x₂ y]
        rw [haddL, ih]
    have hH_sum_r : ∀ (s : Finset (Fin a₀)) (x : A) (fn : Fin a₀ → A), H x (∑ j ∈ s, fn j) = ∑ j ∈ s, H x (fn j) := fun s x fn => by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, H]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          change _ * (0 : K_Q) = 0; rw [mul_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hH_herm.1, ih]
    have hH_smul_l : ∀ (c : K_Q) (x y : A), H (c • x) y = σ₀ c * H x y := fun c x y => by
      rw [hH_herm.2.2.1 (c • x) y, hH_herm.2.1 c y x, map_mul, ← hH_herm.2.2.1 x y]
    change σ.symm (H (gA u) (gA v)) = _
    rw [hexp u, hexp v, hH_sum_l, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hH_sum_r, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hH_smul_l, hH_herm.2.1, map_mul, map_mul, hσ_comm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    change σ₀ (u i) * (v j * H' (Pi.single i 1) (Pi.single j 1)) = _; ring
  let solH' : Fin nHVars → ZMod p := fun col =>
    let ⟨i, j, k⟩ := ePack.symm col
    eF.symm (H' (Pi.single i 1) (Pi.single j 1)) k
  have hsolH'_in : solH' ∈ KerFinset := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun row hrow => ?_⟩
    have hM' : ∀ i j : Fin a₀, (fun k => solH' (packIdx (i, j, k))) = eF.symm (H' (Pi.single i 1) (Pi.single j 1)) :=
      fun i j => funext fun k => by
        change (let p := ePack.symm (ePack (i, j, k)); eF.symm (H' (Pi.single p.1 1) (Pi.single p.2.1 1)) p.2.2) = _
        rw [Equiv.symm_apply_apply]
    rcases List.mem_append.1 hrow with hs | he
    · refine (hsym_iff solH').2 (fun i j => ?_) row hs
      dsimp only
      rw [hM' j i, hM' i j, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change σ.symm (H (gA (Pi.single j 1)) (gA (Pi.single i 1))) =
        σ₀ (σ.symm (H (gA (Pi.single i 1)) (gA (Pi.single j 1))))
      rw [hH_herm.2.2.1 (gA (Pi.single j 1)) (gA (Pi.single i 1)), hσ_comm]
    · refine (heval_iff solH').2 (fun v hv => ?_) row he
      simp_rw [hM', Equiv.apply_symm_apply, ← hH'_eval]
      obtain ⟨C, hC_sa, hC_hd⟩ := List.mem_filterMap.1 hv
      have hv_r0 : v ∈ r0 := hsaBig_sub C hC_sa v (List.mem_of_head? hC_hd)
      have hHv : H (fun i => eF (coordsA v i)) (fun i => eF (coordsA v i)) = 0 :=
        ((hr0_iso v (hr0_sub v hv_r0).1).1 hv_r0).2
      change σ.symm (H (gA _) (gA _)) = 0
      rw [hpres_iso _ hHv, map_zero]
  rw [← hKer_eq] at hsolH'_in
  obtain ⟨α, hα_fix, hα_eq⟩ := Finset.mem_image.1 hsolH'_in
  have hH'_scaled : ∀ u v : A, H' u v = α * H u v := fun u v => by
    rw [hH'_eval u v]
    have hentry : ∀ i j : Fin a₀, H' (Pi.single i 1) (Pi.single j 1) = α * eF (Hmat i j) := fun i j => by
      have hfun : eF.symm (α * eF (Hmat i j)) = eF.symm (H' (Pi.single i 1) (Pi.single j 1)) := funext fun k => by
        have hk := congrFun hα_eq (ePack (i, j, k))
        simpa [scaleSol, solH'] using hk
      exact (eF.symm.injective hfun).symm
    simp_rw [hentry, H]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hα_nz : α ≠ 0 := fun h0 => by
    have hH0 : ∀ w : A, H (gA (Pi.single ⟨0, by omega⟩ 1)) w = 0 := fun w => by
      have h1 := hH'_scaled (Pi.single ⟨0, by omega⟩ 1) (gA.symm w)
      rw [h0, zero_mul] at h1
      change σ.symm (H (gA (Pi.single ⟨0, by omega⟩ 1)) (gA (gA.symm w))) = 0 at h1
      rw [Equiv.apply_symm_apply] at h1
      exact σ.symm.injective (h1.trans (map_zero _).symm)
    have h1 : (Pi.single (M := fun _ => K_Q) ⟨0, by omega⟩ 1 : A) ⟨0, by omega⟩ = 0 :=
      congrFun (gA.injective ((hH_herm.2.2.2 _ hH0).trans hgA0.symm)) ⟨0, by omega⟩
    simp at h1
  refine ⟨gA, gB, ⟨⟨σ, hgA_add, hgA_smul⟩, σ, σ α, (map_ne_zero σ).2 hα_nz, hgA_smul, fun u v => ?_⟩, hL_tmul⟩
  have h1 := congrArg σ (hH'_scaled u v)
  change σ (σ.symm (H (gA u) (gA v))) = σ (α * H u v) at h1
  rw [RingEquiv.apply_symm_apply, map_mul] at h1
  exact h1

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

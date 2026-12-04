import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompGeom
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompFol

/-!
# Completeness of Cartesian Coordinate Construction (`c2BuildCartesianCoords`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Completeness of `c2BuildCartesianCoords` -/

private lemma c2_array_getD_set! {α : Type*} {N : ℕ} (arr : Array α) (d : α) (hsz : arr.size = N)
    (z y : Fin N) (val : α) :
    (arr.set! z.1 val).getD y.1 d = if y = z then val else arr.getD y.1 d := by
  have hz : z.1 < arr.size := hsz.symm ▸ z.2
  have hy : y.1 < arr.size := hsz.symm ▸ y.2
  have hset : arr.set! z.1 val = arr.set z.1 val hz := by simp [Array.set!, Array.setIfInBounds, hz]
  rw [hset]
  have hy' : y.1 < (arr.set z.1 val hz).size := by simp [hy]
  have hgetD : ∀ (a : Array α) (i : ℕ) (hi : i < a.size), a.getD i d = a[i]'hi := fun a i hi => by simp [Array.getD, hi]
  rw [hgetD _ y.1 hy', hgetD _ y.1 hy]
  split_ifs with hyz
  · subst hyz; simp
  · rw [Array.getElem_set, if_neg (show z.1 ≠ y.1 from fun h => hyz (Fin.ext h.symm))]

private lemma c2BuildCartesianCoords_greedy_skip (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (b m : ℕ) (aCand : List (Fin Γ.N)) (rest chosen : List (List (Fin Γ.N)))
    (fols : List (Array (List (Fin Γ.N)))) (span : List (Fin Γ.N)) (vis : Array Bool)
    (parArr : Array (Option (Fin Γ.N × ℕ))) (coords : Array (List (Fin Γ.N)))
    (hcb : chosen.length ≠ b) (hall : (aCand.all fun z => vis.getD z.1 false) = true) :
    c2BuildCartesianCoords.greedy Γ rsArr src0 b m (aCand :: rest) chosen fols span vis parArr coords =
      c2BuildCartesianCoords.greedy Γ rsArr src0 b m rest chosen fols span vis parArr coords := by
  rw [c2BuildCartesianCoords.greedy]; dsimp only
  rw [if_neg (by rw [beq_iff_eq]; exact hcb), if_pos (by rw [Bool.or_eq_true]; exact Or.inr hall)]

private lemma c2BuildCartesianCoords_greedy_step (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (b m : ℕ) (aCand : List (Fin Γ.N)) (rest chosen : List (List (Fin Γ.N)))
    (fols : List (Array (List (Fin Γ.N)))) (span : List (Fin Γ.N)) (vis : Array Bool)
    (parArr : Array (Option (Fin Γ.N × ℕ))) (coords : Array (List (Fin Γ.N)))
    (hcb : chosen.length ≠ b) (hlen : aCand.length = m) (hnot : (aCand.all fun z => vis.getD z.1 false) = false)
    {folS : Array (List (Fin Γ.N))}
    (hfolS : c2PropagateFoliation Γ rsArr src0 aCand = some folS)
    {csArr : Array (Option (Fin Γ.N))}
    (hcs : span.foldlM (fun (csArr : Array (Option (Fin Γ.N))) x =>
      if x == src0 then some (aCand.foldl (fun arr z => arr.set! z.1 (some z)) csArr)
      else match parArr.getD x.1 none with
        | none => none
        | some (par, t) =>
          let folT := fols.getD t (Array.replicate Γ.N [])
          let fx := folS.getD x.1 []; let fp := folS.getD par.1 []
          fx.foldlM (fun arr z =>
            let ftz := folT.getD z.1 []
            match fp.filter fun z' => ftz.any (· == z') with
            | [z'] => match arr.getD z'.1 none with
              | none => none
              | some cs => some (arr.set! z.1 (some cs))
            | _ => none) csArr) (Array.replicate Γ.N none) = some csArr)
    {span' : List (Fin Γ.N)} {vis' : Array Bool} {par' : Array (Option (Fin Γ.N × ℕ))} {coords' : Array (List (Fin Γ.N))}
    (hupd : span.foldlM
      (fun (st : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))) x =>
        let cx := st.2.2.2.getD x.1 []
        let fx := folS.getD x.1 []
        fx.foldlM (fun st' z =>
          match csArr.getD z.1 none with
          | none => none
          | some csz =>
            if z == x then some (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.set! z.1 (cx ++ [src0]))
            else if st'.2.1.getD z.1 false then none
            else some (st'.1 ++ [z], st'.2.1.set! z.1 true,
              st'.2.2.1.set! z.1 (some (x, chosen.length)), st'.2.2.2.set! z.1 (cx ++ [csz]))) st)
      (span, vis, parArr, coords) = some (span', vis', par', coords')) :
    c2BuildCartesianCoords.greedy Γ rsArr src0 b m (aCand :: rest) chosen fols span vis parArr coords =
      c2BuildCartesianCoords.greedy Γ rsArr src0 b m rest (chosen ++ [aCand]) (fols ++ [folS]) span' vis' par' coords' := by
  rw [c2BuildCartesianCoords.greedy]; dsimp only
  rw [if_neg (by rw [beq_iff_eq]; exact hcb),
      if_neg (by rw [Bool.or_eq_true]; push Not; exact ⟨fun h => (bne_iff_ne.1 h) hlen, by rw [hnot]; decide⟩)]
  erw [hfolS]; dsimp only; erw [hcs]; dsimp only; erw [hupd]

private lemma c2BuildCartesianCoords_of_greedy (Γ : GraphData) (rsArr : Array (List (List (Fin Γ.N))))
    (src0 : Fin Γ.N) (b m : ℕ) (aSpaces : List (List (Fin Γ.N)))
    {bs : List (List (Fin Γ.N))} {ca : Array (List (Fin Γ.N))}
    (hgr : c2BuildCartesianCoords.greedy Γ rsArr src0 b m aSpaces [] [] [src0]
      ((Array.replicate Γ.N false).set! src0.1 true)
      (Array.replicate Γ.N none)
      ((Array.replicate Γ.N ([] : List (Fin Γ.N))).set! src0.1 []) = some (bs, ca))
    (hallIn : ((List.finRange Γ.N).all fun x =>
      let cx := ca.getD x.1 []
      cx.length == b && (List.range b).all fun t => (bs.getD t []).any (· == cx.getD t src0)) = true)
    (hnoDup : ((List.finRange Γ.N).all fun x =>
      ((List.finRange Γ.N).filter fun y => ca.getD y.1 [] == ca.getD x.1 []).length == 1) = true) :
    c2BuildCartesianCoords Γ rsArr src0 b m aSpaces = some (bs, ca) := by
  unfold c2BuildCartesianCoords; dsimp only
  erw [hgr]; dsimp only
  rw [if_pos (by dsimp only at hallIn hnoDup; erw [hallIn, hnoDup]; rfl)]

set_option maxHeartbeats 800000 in
/-- Exact completeness of `c2BuildCartesianCoords`: succeeds on `aSpaces = c2RowSpacesAt Γ src0`
and returns `(basisSpaces, coordArr)` together with a `K_q`-basis `wBas : Fin b → B` (`wBas t ∈ pg.WB`)
such that `basisSpaces[t] = src0 + A ⊗ wBas t` and `coordArr[x]` gives the exact Cartesian coordinates
of `x` in `∑ t, u_t ⊗ wBas t = τ x - τ src0`. -/
lemma c2BuildCartesianCoords_complete {p f₀ dQ a₀ b : ℕ} [Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pg : C2PureGraph alg Γ τ SA)
    (src0 : Fin Γ.N) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
    let aSpaces : List (List (Fin Γ.N)) := c2RowSpacesAt Γ src0
    ∃ (basisSpaces : List (List (Fin Γ.N))) (coordArr : Array (List (Fin Γ.N)))
      (wBas : Fin b → Fin b → K_q),
      c2BuildCartesianCoords Γ rsArr src0 b ((p ^ dQ) ^ a₀) aSpaces = some (basisSpaces, coordArr) ∧
      LinearIndependent K_q wBas ∧
      (∀ t : Fin b, wBas t ∈ pg.WB) ∧
      basisSpaces.length = b ∧
      coordArr.size = Γ.N ∧
      (∀ t : Fin b, (basisSpaces.getD t.1 []).Nodup ∧ (basisSpaces.getD t.1 []).length = (p ^ dQ) ^ a₀ ∧
        ∀ y, y ∈ basisSpaces.getD t.1 [] ↔ ∃ v : Fin a₀ → K_Q, τ y - τ src0 = v ⊗ₜ[K_q] wBas t) ∧
      (∀ x : Fin Γ.N, (coordArr.getD x.1 []).length = b ∧
        (∀ t : Fin b, (coordArr.getD x.1 []).getD t.1 src0 ∈ basisSpaces.getD t.1 []) ∧
        τ x - τ src0 = ∑ t : Fin b, (τ ((coordArr.getD x.1 []).getD t.1 src0) - τ src0)) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let rsArr : Array (List (List (Fin Γ.N))) := Array.ofFn fun x => c2RowSpacesAt Γ x
  let aSpaces : List (List (Fin Γ.N)) := c2RowSpacesAt Γ src0
  let m := (p ^ dQ) ^ a₀
  have hrow0 := c2RowSpacesAt_complete hf0 hfdQ ha0 hb h6b alg pg src0
  -- Helper: given `ws : List B` linearly independent, define `inSpan ws x` iff `τ x - τ src0 = ∑ i, u i ⊗ₜ ws[i]`.
  let wVec (ws : List B) : Fin ws.length → B := fun t => ws.getD t.1 0
  let inSpan (ws : List B) (x : Fin Γ.N) : Prop :=
    ∃ u : Fin ws.length → A, τ x - τ src0 = ∑ t : Fin ws.length, (u t) ⊗ₜ[K_q] wVec ws t
  -- Helper: if `ws` is independent and `span ws = ⊤`, then `ws.length = b` and every `x` is in `inSpan ws`!
  have hspan_top : ∀ ws : List B, LinearIndependent K_q (wVec ws) →
      Submodule.span K_q {w | w ∈ ws} = ⊤ →
      ws.length = b ∧ ∀ x : Fin Γ.N, inSpan ws x := fun ws hind htop => by
    have hrange : Set.range (wVec ws) = {w | w ∈ ws} := by
      ext w; constructor
      · rintro ⟨t, rfl⟩; simp [wVec, List.getD_eq_getElem _ _ t.2]
      · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
        exact ⟨⟨i, hi⟩, by simp [wVec, List.getD_eq_getElem _ _ hi]⟩
    let hbas : Module.Basis (Fin ws.length) K_q B := Module.Basis.mk hind (by rw [hrange, htop])
    have hlen : ws.length = b := by
      have h1 := Module.finrank_eq_card_basis hbas
      rw [Module.finrank_fin_fun, Fintype.card_fin] at h1
      exact h1.symm
    refine ⟨hlen, fun x => ?_⟩
    -- Express `τ x - τ src0` in the `B`-basis `hbas`!
    have hex : ∀ t : TensorProduct K_q A B, ∃ u : Fin ws.length → A, t = ∑ i : Fin ws.length, (u i) ⊗ₜ[K_q] wVec ws i := fun t => by
      refine TensorProduct.induction_on (motive := fun t => ∃ u : Fin ws.length → A, t = ∑ i : Fin ws.length, (u i) ⊗ₜ[K_q] wVec ws i) t
        ⟨fun _ => 0, by simp⟩
        (fun v w0 => ?_)
        (fun t1 t2 ⟨u1, hu1⟩ ⟨u2, hu2⟩ => ⟨fun i => u1 i + u2 i, by
          rw [hu1, hu2, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (TensorProduct.add_tmul _ _ _).symm⟩)
      refine ⟨fun i => (hbas.repr w0 i) • v, ?_⟩
      have hw0_eq : w0 = ∑ i : Fin ws.length, hbas.repr w0 i • wVec ws i := by
        simpa [hbas, Module.Basis.coe_mk] using (hbas.sum_repr w0).symm
      conv_lhs => rw [hw0_eq, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun i _ => (TensorProduct.smul_tmul (hbas.repr w0 i) v (wVec ws i)).symm
    exact hex (τ x - τ src0)
  -- Helper: extending an independent list `ws` by `wCand ∉ span ws` keeps independence!
  have hind_ext : ∀ (ws : List B) (wCand : B), LinearIndependent K_q (wVec ws) →
      wCand ∉ Submodule.span K_q {w | w ∈ ws} →
      LinearIndependent K_q (wVec (ws ++ [wCand])) := fun ws wCand hind hnot => by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    have hsplit : ∑ i : Fin (ws ++ [wCand]).length, g i • wVec (ws ++ [wCand]) i =
        (∑ i : Fin ws.length, g ⟨i.1, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.2⟩ • wVec ws i) +
        g ⟨ws.length, by simp⟩ • wCand := by
      have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
      let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
      rw [← Fintype.sum_equiv e (fun j => g (e j) • wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
        Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : wVec (ws ++ [wCand]) (e i.castSucc) = wVec ws i := by
          simp [wVec, e, List.getD_eq_getElem, List.getElem_append_left i.2]
        rw [h1]; rfl
      · have h2 : wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = wCand := by
          simp [wVec, e, List.getD_eq_getElem]
        rw [h2]; rfl
    rw [hsplit] at hsum
    have hlast : g ⟨ws.length, by simp⟩ = 0 := by
      by_contra hnz
      apply hnot
      have h1 : g ⟨ws.length, by simp⟩ • wCand =
          -(∑ i : Fin ws.length, g ⟨i.1, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.2⟩ • wVec ws i) :=
        eq_neg_of_add_eq_zero_right hsum
      have h2 := congrArg ((g ⟨ws.length, by simp⟩)⁻¹ • ·) h1
      rw [inv_smul_smul₀ hnz] at h2
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      simp [wVec, List.getD_eq_getElem _ _ i.2]
    rw [hlast, zero_smul, add_zero] at hsum
    have hprev := (Fintype.linearIndependent_iff.1 hind)
      (fun i => g ⟨i.1, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.2⟩) hsum
    intro i
    by_cases hlt : i.1 < ws.length
    · exact hprev ⟨i.1, hlt⟩
    · have heq : i = ⟨ws.length, by simp⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_eq i.2 (by simp))) (Nat.not_lt.1 hlt))
      rw [heq]; exact hlast
  -- State invariant for `c2BuildCartesianCoords.greedy`:
  let GoodState (rem chosen : List (List (Fin Γ.N))) (fols : List (Array (List (Fin Γ.N))))
      (span : List (Fin Γ.N)) (vis : Array Bool) (parArr : Array (Option (Fin Γ.N × ℕ)))
      (coords : Array (List (Fin Γ.N))) (ws : List B) : Prop :=
    ws.length = chosen.length ∧ chosen.length ≤ b ∧ fols.length = chosen.length ∧
    LinearIndependent K_q (wVec ws) ∧
    (∀ t : Fin ws.length, wVec ws t ∈ pg.WB) ∧
    (∀ t : Fin ws.length, (chosen.getD t.1 []).Nodup ∧ (chosen.getD t.1 []).length = m ∧
      ∀ y, y ∈ chosen.getD t.1 [] ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] wVec ws t) ∧
    (∀ t : Fin ws.length, (fols.getD t.1 (Array.replicate Γ.N [])).size = Γ.N ∧
      ∀ x : Fin Γ.N, ((fols.getD t.1 (Array.replicate Γ.N [])).getD x.1 []).Nodup ∧
        ((fols.getD t.1 (Array.replicate Γ.N [])).getD x.1 []).length = m ∧
        ∀ y, y ∈ (fols.getD t.1 (Array.replicate Γ.N [])).getD x.1 [] ↔ ∃ v : A, τ y - τ x = v ⊗ₜ[K_q] wVec ws t) ∧
    (∀ S ∈ rem, S ∈ aSpaces) ∧
    Submodule.span K_q ({w | w ∈ ws} ∪ {w | ∃ S ∈ rem, ∀ y, y ∈ S ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] w}) = ⊤ ∧
    span.Nodup ∧ (∀ x : Fin Γ.N, x ∈ span ↔ inSpan ws x) ∧
    vis.size = Γ.N ∧ (∀ x : Fin Γ.N, vis.getD x.1 false = true ↔ x ∈ span) ∧
    parArr.size = Γ.N ∧
    (∀ idx (hidx : idx < span.length),
      let x := span[idx]
      x = src0 ∨ ∃ par t, parArr.getD x.1 none = some (par, t) ∧ ∃ ht : t < ws.length,
        (∃ pidx, ∃ hp : pidx < idx, span[pidx]'(lt_trans hp hidx) = par) ∧
        ∃ v : A, τ x - τ par = v ⊗ₜ[K_q] wVec ws ⟨t, ht⟩) ∧
    coords.size = Γ.N ∧
    (∀ x ∈ span, (coords.getD x.1 []).length = ws.length ∧
      (∀ t : Fin ws.length, (coords.getD x.1 []).getD t.1 src0 ∈ chosen.getD t.1 []) ∧
      τ x - τ src0 = ∑ t : Fin ws.length, (τ ((coords.getD x.1 []).getD t.1 src0) - τ src0))
  -- Terminal helper: if `chosen.length = b` in `GoodState`, return the exact result!
  have hdone : ∀ (rem chosen fols span vis parArr coords ws),
      GoodState rem chosen fols span vis parArr coords ws → chosen.length = b →
      ∃ (wBas : Fin b → B),
        (if span.length == Γ.N && (List.finRange Γ.N).all fun x => (coords.getD x.1 []).length == b then
          some (chosen, coords) else none) = some (chosen, coords) ∧
        LinearIndependent K_q wBas ∧ (∀ t : Fin b, wBas t ∈ pg.WB) ∧
        chosen.length = b ∧ coords.size = Γ.N ∧
        (∀ t : Fin b, (chosen.getD t.1 []).Nodup ∧ (chosen.getD t.1 []).length = m ∧
          ∀ y, y ∈ chosen.getD t.1 [] ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] wBas t) ∧
        (∀ x : Fin Γ.N, (coords.getD x.1 []).length = b ∧
          (∀ t : Fin b, (coords.getD x.1 []).getD t.1 src0 ∈ chosen.getD t.1 []) ∧
          τ x - τ src0 = ∑ t : Fin b, (τ ((coords.getD x.1 []).getD t.1 src0) - τ src0)) := by
    intro rem chosen fols span vis parArr coords ws hG hcb
    rcases hG with ⟨hwc, _, _, hind, hwb, hch, _, _, _, hsp_nd, hsp_iff, _, _, _, _, hcsz, hcoords⟩
    have hwb_len : ws.length = b := hwc.trans hcb
    -- Since `ws` is independent of length `b = finrank K_q B`, `span ws = ⊤`, so every `x ∈ span`!
    have htop_ws : Submodule.span K_q {w | w ∈ ws} = ⊤ := by
      have hrange : Set.range (wVec ws) = {w | w ∈ ws} := by
        ext w; constructor
        · rintro ⟨t, rfl⟩; simp [wVec, List.getD_eq_getElem _ _ t.2]
        · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
          exact ⟨⟨i, hi⟩, by simp [wVec, List.getD_eq_getElem _ _ hi]⟩
      rw [← hrange]
      exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun, hwb_len])
    have hall_sp : ∀ x : Fin Γ.N, x ∈ span := fun x => (hsp_iff x).2 ((hspan_top ws hind htop_ws).2 x)
    have hsp_len : span.length = Γ.N := by
      rw [← List.toFinset_card_of_nodup hsp_nd]
      have : span.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hall_sp x)
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hall_clen : ∀ x : Fin Γ.N, (coords.getD x.1 []).length = b := fun x =>
      (hcoords x (hall_sp x)).1.trans hwb_len
    let wBas : Fin b → B := fun t => wVec ws ⟨t.1, hwb_len.symm ▸ t.2⟩
    have hind_b : LinearIndependent K_q wBas := hind.comp (finCongr hwb_len.symm) (finCongr hwb_len.symm).injective
    refine ⟨wBas, ?_, hind_b, fun t => hwb ⟨t.1, hwb_len.symm ▸ t.2⟩, hcb, hcsz,
      fun t => hch ⟨t.1, hwb_len.symm ▸ t.2⟩, fun x => ⟨hall_clen x,
        fun t => (hcoords x (hall_sp x)).2.1 ⟨t.1, hwb_len.symm ▸ t.2⟩, ?_⟩⟩
    · have hcond : (span.length == Γ.N && (List.finRange Γ.N).all fun x => (coords.getD x.1 []).length == b) = true := by
        rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.2 hsp_len, List.all_eq_true.2 fun x _ => beq_iff_eq.2 (hall_clen x)⟩
      rw [if_pos hcond]
    · rw [(hcoords x (hall_sp x)).2.2]
      exact Fintype.sum_equiv (finCongr hwb_len) _ _ fun _ => rfl
  -- Main induction on `rem` for `c2BuildCartesianCoords.greedy`!
  have hgreedy : ∀ (rem chosen : List (List (Fin Γ.N))) (fols : List (Array (List (Fin Γ.N))))
      (span : List (Fin Γ.N)) (vis : Array Bool) (parArr : Array (Option (Fin Γ.N × ℕ)))
      (coords : Array (List (Fin Γ.N))) (ws : List B),
      GoodState rem chosen fols span vis parArr coords ws →
      ∃ (basisSpaces : List (List (Fin Γ.N))) (coordArr : Array (List (Fin Γ.N))) (wBas : Fin b → B),
        c2BuildCartesianCoords.greedy Γ rsArr src0 b m rem chosen fols span vis parArr coords = some (basisSpaces, coordArr) ∧
        LinearIndependent K_q wBas ∧ (∀ t : Fin b, wBas t ∈ pg.WB) ∧
        basisSpaces.length = b ∧ coordArr.size = Γ.N ∧
        (∀ t : Fin b, (basisSpaces.getD t.1 []).Nodup ∧ (basisSpaces.getD t.1 []).length = m ∧
          ∀ y, y ∈ basisSpaces.getD t.1 [] ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] wBas t) ∧
        (∀ x : Fin Γ.N, (coordArr.getD x.1 []).length = b ∧
          (∀ t : Fin b, (coordArr.getD x.1 []).getD t.1 src0 ∈ basisSpaces.getD t.1 []) ∧
          τ x - τ src0 = ∑ t : Fin b, (τ ((coordArr.getD x.1 []).getD t.1 src0) - τ src0)) := by
    intro rem; induction rem with
    | nil =>
      intro chosen fols span vis parArr coords ws hG
      have htop : Submodule.span K_q {w | w ∈ ws} = ⊤ := by
        have h := hG.2.2.2.2.2.2.2.2.1; simpa using h
      have hcb : chosen.length = b := hG.1.symm.trans (hspan_top ws hG.2.2.2.1 htop).1
      obtain ⟨wBas, hif, hrest⟩ := hdone [] chosen fols span vis parArr coords ws hG hcb
      refine ⟨chosen, coords, wBas, ?_, hrest⟩
      unfold c2BuildCartesianCoords.greedy
      simpa [hcb, Bool.and_assoc] using hif
    | cons aCand rest ih =>
      intro chosen fols span vis parArr coords ws hG
      by_cases hcb : chosen.length = b
      · obtain ⟨wBas, hif, hrest⟩ := hdone (aCand :: rest) chosen fols span vis parArr coords ws hG hcb
        refine ⟨chosen, coords, wBas, ?_, hrest⟩
        unfold c2BuildCartesianCoords.greedy
        simpa [hcb] using hif
      · rcases hG with ⟨hwc, hcb_le, hfc, hind, hwb, hch, hfols, hrem_sub, hcov, hsp_nd, hsp_iff,
          hvsz,Hvis, hpsz, hpar, hcsz, hcoords⟩
        have haCand_mem : aCand ∈ aSpaces := hrem_sub aCand List.mem_cons_self
        obtain ⟨haCand_nd, haCand_len, wCand, hwCand_WB, haCand_iff⟩ := hrow0.1 aCand haCand_mem
        -- Case split: `wCand ∈ span K_q {w | w ∈ ws}` vs `wCand ∉ span K_q {w | w ∈ ws}`!
        by_cases hwIn : wCand ∈ Submodule.span K_q {w | w ∈ ws}
        · -- Every `z ∈ aCand` already lies in `span`, so `aCand.all (vis[·]) = true` and `greedy` skips `aCand`!
          have hall_vis : (aCand.all fun z => vis.getD z.1 false) = true := by
            refine List.all_eq_true.2 fun z hz => (Hvis z).2 ((hsp_iff z).2 ?_)
            obtain ⟨v, hv⟩ := (haCand_iff z).1 hz
            have hrange : {w | w ∈ ws} = Set.range (wVec ws) := by
              ext w; constructor
              · intro hw; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
                exact ⟨⟨i, hi⟩, by simp [wVec, List.getD_eq_getElem _ _ hi]⟩
              · rintro ⟨t, rfl⟩; simp [wVec, List.getD_eq_getElem _ _ t.2]
            rw [hrange] at hwIn
            obtain ⟨cs, hcs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hwIn
            rw [Finsupp.sum_fintype cs (fun i a => a • wVec ws i) (fun _ => zero_smul K_q _)] at hcs
            refine ⟨fun t => cs t • v, ?_⟩
            rw [hv, ← hcs, TensorProduct.tmul_sum]
            exact Finset.sum_congr rfl fun t _ => (TensorProduct.smul_tmul (cs t) v (wVec ws t)).symm
          have hcov_rest : Submodule.span K_q ({w | w ∈ ws} ∪
              {w | ∃ S ∈ rest, ∀ y, y ∈ S ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] w}) = ⊤ := by
            rw [← hcov]
            refine le_antisymm (Submodule.span_mono fun w hw => by
              rcases hw with h | ⟨S, hS, hiff⟩
              · exact Or.inl h
              · exact Or.inr ⟨S, List.mem_cons_of_mem _ hS, hiff⟩) (Submodule.span_le.2 fun w hw => ?_)
            rcases hw with h | ⟨S, hS, hiff⟩
            · exact Submodule.subset_span (Or.inl h)
            · rcases List.mem_cons.1 hS with rfl | hSr
              · -- `w` and `wCand` define the same row space `aCand`, so `w ∈ K_q • wCand ⊆ span ws`!
                obtain ⟨v₀, hv₀⟩ := SA.nonempty
                have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
                have hmem := (haCand_iff (τ.symm (τ src0 + v₀ ⊗ₜ[K_q] w))).1 ((hiff _).2 ⟨v₀, by simp⟩)
                obtain ⟨v', heq'⟩ := hmem; simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at heq'
                by_cases hw0 : w = 0
                · rw [hw0]; exact Submodule.zero_mem _
                · obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw0).1 heq'
                  have hw_eq : w = c • wCand := by rw [hweq, smul_smul, mul_inv_cancel₀ hc, one_smul]
                  rw [hw_eq]
                  exact Submodule.smul_mem _ c (Submodule.span_mono Set.subset_union_left hwIn)
              · exact Submodule.subset_span (Or.inr ⟨S, hSr, hiff⟩)
          obtain ⟨bs, ca, wBas, hres, hrest⟩ := ih chosen fols span vis parArr coords ws
            ⟨hwc, hcb_le, hfc, hind, hwb, hch, hfols, fun S hS => hrem_sub S (List.mem_cons_of_mem _ hS),
              hcov_rest, hsp_nd, hsp_iff, hvsz, Hvis, hpsz, hpar, hcsz, hcoords⟩
          refine ⟨bs, ca, wBas, ?_, hrest⟩
          rw [c2BuildCartesianCoords_greedy_skip Γ rsArr src0 b m aCand rest chosen fols span vis parArr coords hcb hall_vis]
          exact hres
        · -- `wCand ∉ span ws`: `aCand` is selected as the next basis slice!
          have hind' := hind_ext ws wCand hind hwIn
          have hnot_all_vis : (aCand.all fun z => vis.getD z.1 false) = false := by
            obtain ⟨v₀, hv₀⟩ := SA.nonempty
            have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
            let z0 := τ.symm (τ src0 + v₀ ⊗ₜ[K_q] wCand)
            have hz0_mem : z0 ∈ aCand := (haCand_iff z0).2 ⟨v₀, by dsimp only [z0]; rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩
            have hz0_nspan : z0 ∉ span := fun hsp => by
              obtain ⟨u, hu⟩ := (hsp_iff z0).1 hsp
              simp only [z0, Equiv.apply_symm_apply, add_sub_cancel_left] at hu
              let u1 : Fin (ws ++ [wCand]).length → A := fun i =>
                if hi : i.1 < ws.length then 0 else v₀
              let u2 : Fin (ws ++ [wCand]).length → A := fun i =>
                if hi : i.1 < ws.length then u ⟨i.1, hi⟩ else 0
              have heq_sum : ∑ i : Fin (ws ++ [wCand]).length, u1 i ⊗ₜ[K_q] wVec (ws ++ [wCand]) i =
                  ∑ i : Fin (ws ++ [wCand]).length, u2 i ⊗ₜ[K_q] wVec (ws ++ [wCand]) i := by
                have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
                let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
                rw [← Fintype.sum_equiv e (fun j => u1 (e j) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                  ← Fintype.sum_equiv e (fun j => u2 (e j) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                  Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
                have hL : ∑ i : Fin ws.length, u1 (e i.castSucc) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc) = 0 :=
                  Finset.sum_eq_zero fun i _ => by simp [u1, e, i.2]
                have hL2 : u1 (e (Fin.last ws.length)) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = v₀ ⊗ₜ[K_q] wCand := by
                  simp [u1, wVec, e, List.getD_eq_getElem]
                have hR : ∑ i : Fin ws.length, u2 (e i.castSucc) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc) =
                    ∑ i : Fin ws.length, u i ⊗ₜ[K_q] wVec ws i :=
                  Finset.sum_congr rfl fun i _ => by
                    simp [u2, wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
                have hR2 : u2 (e (Fin.last ws.length)) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = 0 := by
                  simp [u2, e]
                rw [hL, zero_add, hL2, hR, hR2, add_zero]; exact hu
              have hu12 := c2_tensor_sum_unique hind' heq_sum
              have hlast := congrFun hu12 ⟨ws.length, by simp⟩
              simp [u1, u2] at hlast; exact hv₀_nz hlast
            exact Bool.eq_false_iff.2 fun h => hz0_nspan ((Hvis z0).1 (List.all_eq_true.1 h z0 hz0_mem))
          -- `c2PropagateFoliation` returns `some folS` with `folS[x] = x + A ⊗ wCand`!
          obtain ⟨folS, hfolS_eq, hfolS_sz, hfolS_spec⟩ :=
            c2PropagateFoliation_complete hf0 hfdQ ha0 hb h6b alg pg src0 hwCand_WB haCand_nd haCand_len haCand_iff
          -- Key disjointness: for `x₁, x₂ ∈ span`, `(x₁ + A ⊗ wCand) ∩ (x₂ + A ⊗ wCand) ≠ ∅ → x₁ = x₂`
          -- AND if `x + v₁ ⊗ wCand = x + v₂ ⊗ wCand` then `v₁ = v₂`!
          have hfiber_disj : ∀ (x₁ x₂ : Fin Γ.N) (v₁ v₂ : A), x₁ ∈ span → x₂ ∈ span →
              τ x₁ + v₁ ⊗ₜ[K_q] wCand = τ x₂ + v₂ ⊗ₜ[K_q] wCand → x₁ = x₂ ∧ v₁ = v₂ := by
            intro x₁ x₂ v₁ v₂ hx1 hx2 heq
            obtain ⟨u1, hu1⟩ := (hsp_iff x₁).1 hx1
            obtain ⟨u2, hu2⟩ := (hsp_iff x₂).1 hx2
            let f1 : Fin (ws ++ [wCand]).length → A := fun i => if hi : i.1 < ws.length then u1 ⟨i.1, hi⟩ else v₁
            let f2 : Fin (ws ++ [wCand]).length → A := fun i => if hi : i.1 < ws.length then u2 ⟨i.1, hi⟩ else v₂
            have hsum_eq : ∑ i : Fin (ws ++ [wCand]).length, f1 i ⊗ₜ[K_q] wVec (ws ++ [wCand]) i =
                ∑ i : Fin (ws ++ [wCand]).length, f2 i ⊗ₜ[K_q] wVec (ws ++ [wCand]) i := by
              have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
              let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
              rw [← Fintype.sum_equiv e (fun j => f1 (e j) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                ← Fintype.sum_equiv e (fun j => f2 (e j) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              have h1 : (∑ i : Fin ws.length, f1 (e i.castSucc) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc)) +
                  f1 (e (Fin.last ws.length)) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) =
                  (τ x₁ - τ src0) + v₁ ⊗ₜ[K_q] wCand := by
                rw [hu1]; congr 1
                · refine Finset.sum_congr rfl fun i _ => ?_
                  simp [f1, wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
                · simp [f1, wVec, e, List.getD_eq_getElem]
              have h2 : (∑ i : Fin ws.length, f2 (e i.castSucc) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc)) +
                  f2 (e (Fin.last ws.length)) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) =
                  (τ x₂ - τ src0) + v₂ ⊗ₜ[K_q] wCand := by
                rw [hu2]; congr 1
                · refine Finset.sum_congr rfl fun i _ => ?_
                  simp [f2, wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
                · simp [f2, wVec, e, List.getD_eq_getElem]
              rw [h1, h2]; linear_combination heq
            have hf12 := c2_tensor_sum_unique hind' hsum_eq
            have hv12 : v₁ = v₂ := by
              have := congrFun hf12 ⟨ws.length, by simp⟩; simpa [f1, f2] using this
            have hu12 : u1 = u2 := funext fun i => by
              have := congrFun hf12 ⟨i.1, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.2⟩
              simpa [f1, f2, i.2] using this
            exact ⟨τ.injective (by have := hu1.trans (hu12 ▸ hu2.symm); linear_combination this), hv12⟩
          -- Step A: Prove `csArr?` succeeds with `some csArr` mapping `x + v ⊗ wCand ↦ τ.symm (τ src0 + v ⊗ wCand)`!
          have hcs_fold : ∀ (k : ℕ) (hk : k ≤ span.length),
              ∃ csArr : Array (Option (Fin Γ.N)),
                (span.take k).foldlM (fun (csArr : Array (Option (Fin Γ.N))) x =>
                  if x == src0 then
                    some (aCand.foldl (fun arr z => arr.set! z.1 (some z)) csArr)
                  else match parArr.getD x.1 none with
                    | none => none
                    | some (par, t) =>
                      let folT := fols.getD t (Array.replicate Γ.N [])
                      let fx := folS.getD x.1 []; let fp := folS.getD par.1 []
                      fx.foldlM (fun arr z =>
                        let ftz := folT.getD z.1 []
                        match fp.filter fun z' => ftz.any (· == z') with
                        | [z'] => match arr.getD z'.1 none with
                          | none => none
                          | some cs => some (arr.set! z.1 (some cs))
                        | _ => none) csArr) (Array.replicate Γ.N none) = some csArr ∧
                csArr.size = Γ.N ∧
                ∀ (j : ℕ) (hj : j < k) (v : A),
                  csArr.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj hk)) + v ⊗ₜ[K_q] wCand)).1 none =
                    some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)) := by
            intro k; induction k with
            | zero =>
              intro _; exact ⟨Array.replicate Γ.N none, rfl, Array.size_replicate, fun _ hj => by omega⟩
            | succ k ihk =>
              intro hk
              obtain ⟨cs0, hcs0_eq, hcs0_sz, hcs0_val⟩ := ihk (Nat.le_of_succ_le hk)
              rw [List.take_succ_eq_append_getElem (by omega), List.foldlM_append, hcs0_eq]
              simp only [List.foldlM_cons, List.foldlM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_fun_some]
              set x := span[k]'(by omega)
              have hx_sp : x ∈ span := List.getElem_mem (by omega)
              -- Helper: setting `arr.set! z.1 (some val)` along `l ⊆ folS[x]` preserves all previous fibers `j < k`!
              have hset_fx : ∀ (l : List (Fin Γ.N)) (arr0 : Array (Option (Fin Γ.N)))
                  (f : Fin Γ.N → Option (Fin Γ.N)),
                  arr0.size = Γ.N →
                  (∀ z ∈ l, z ∈ folS.getD x.1 []) →
                  (∀ z ∈ l, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand → f z = some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) →
                  (∀ j (hj : j < k) (v : A),
                    arr0.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                      some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) →
                  ∃ arr1, l.foldlM (fun arr z => match f z with | none => none | some cs => some (arr.set! z.1 (some cs))) arr0 = some arr1 ∧
                    arr1.size = Γ.N ∧
                    (∀ z ∈ l, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand → arr1.getD z.1 none = some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) ∧
                    (∀ j (hj : j < k) (v : A),
                      arr1.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                        some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) := by
                intro l; induction l with
                | nil => intro arr0 f hsz _ _ hprev; exact ⟨arr0, rfl, hsz, (fun _ h => by cases h), hprev⟩
                | cons z rest ihr =>
                  intro arr0 f hsz hl hf hprev
                  have hz_fx : z ∈ folS.getD x.1 [] := hl z List.mem_cons_self
                  obtain ⟨vz, hvz⟩ := ((hfolS_spec x).2.2 z).1 hz_fx
                  have hvz' : τ z = τ x + vz ⊗ₜ[K_q] wCand := eq_add_of_sub_eq' hvz
                  have hfz : f z = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) := hf z List.mem_cons_self vz hvz'
                  simp only [List.foldlM_cons, hfz, Option.bind_eq_bind, Option.bind_some]
                  have hget_set : ∀ y : Fin Γ.N, (arr0.set! z.1 (some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)))).getD y.1 none =
                      if y = z then some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) else arr0.getD y.1 none := fun y =>
                    c2_array_getD_set! arr0 none hsz z y _
                  -- For any `j < k`, `span[j] ≠ x` (by `span.Nodup`), so fiber `j` is disjoint from `z ∈ folS[x]`!
                  have hprev' : ∀ j (hj : j < k) (v : A),
                      (arr0.set! z.1 (some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)))).getD
                        (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                        some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)) := fun j hj v => by
                    rw [hget_set]; split_ifs with hyz
                    · exfalso
                      have heq_t : τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand = τ x + vz ⊗ₜ[K_q] wCand := by
                        rw [← hvz', ← hyz, Equiv.apply_symm_apply]
                      have hxj := (hfiber_disj _ x v vz (List.getElem_mem _) hx_sp heq_t).1
                      have hne := (List.nodup_iff_injective_getElem.1 hsp_nd).ne (a₁ := ⟨j, lt_of_lt_of_le hj (Nat.le_of_succ_le hk)⟩)
                        (a₂ := ⟨k, hk⟩) (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                      exact hne hxj
                    · exact hprev j hj v
                  obtain ⟨arr1, hfr, hsz1, hl1, hp1⟩ := ihr (arr0.set! z.1 (some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)))) f
                    (by rw [Array.size_set!, hsz]) (fun y hy => hl y (List.mem_cons_of_mem _ hy))
                    (fun y hy => hf y (List.mem_cons_of_mem _ hy)) hprev'
                  refine ⟨arr1, hfr, hsz1, fun y hy v hv => ?_, hp1⟩
                  rcases List.mem_cons.1 hy with hyz | hyr
                  · rw [hyz] at hv ⊢
                    have hpres_z : ∀ (l' : List (Fin Γ.N)) (a : Array (Option (Fin Γ.N))) (a1 : Array (Option (Fin Γ.N))),
                        a.size = Γ.N → (∀ u ∈ l', u ∈ folS.getD x.1 []) →
                        (∀ u ∈ l', ∀ v', τ u = τ x + v' ⊗ₜ[K_q] wCand → f u = some (τ.symm (τ src0 + v' ⊗ₜ[K_q] wCand))) →
                        a.getD z.1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) →
                        l'.foldlM (fun arr u => match f u with | none => none | some cs => some (arr.set! u.1 (some cs))) a = some a1 →
                        a1.getD z.1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) := by
                      intro l'; induction l' with
                      | nil => intro a a1 _ _ _ haz hfl; cases hfl; exact haz
                      | cons u us ihu =>
                        intro a a1 hasz hul hfu haz hfl
                        obtain ⟨vu, hvu⟩ := ((hfolS_spec x).2.2 u).1 (hul u List.mem_cons_self)
                        have hvu' : τ u = τ x + vu ⊗ₜ[K_q] wCand := eq_add_of_sub_eq' hvu
                        have hfu_eq := hfu u List.mem_cons_self vu hvu'
                        simp only [List.foldlM_cons, hfu_eq, Option.bind_eq_bind, Option.bind_some] at hfl
                        refine ihu (a.set! u.1 (some (τ.symm (τ src0 + vu ⊗ₜ[K_q] wCand)))) a1
                          (by rw [Array.size_set!, hasz]) (fun w hw => hul w (List.mem_cons_of_mem _ hw))
                          (fun w hw => hfu w (List.mem_cons_of_mem _ hw)) ?_ hfl
                        rw [c2_array_getD_set! a none hasz u z]
                        by_cases hzu : z = u
                        · rw [if_pos hzu]; subst hzu
                          have hvv : vu = vz := (hfiber_disj x x vu vz hx_sp hx_sp (hvu'.symm.trans hvz')).2
                          rw [hvv]
                        · rw [if_neg hzu]; exact haz
                    have hvv : v = vz := (hfiber_disj x x v vz hx_sp hx_sp (hv.symm.trans hvz')).2
                    rw [hvv]
                    exact hpres_z rest _ arr1 (by rw [Array.size_set!, hsz])
                      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (fun y hy => hf y (List.mem_cons_of_mem _ hy))
                      (by rw [hget_set z, if_pos rfl]) hfr
                  · exact hl1 y hyr v hv
              by_cases hxs : x = src0
              · simp only [hxs, beq_self_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
                have hfl_eq : aCand.foldl (fun arr z => arr.set! z.1 (some z)) cs0 =
                    ((aCand.foldlM (m := Option) (fun arr z => match some z with | none => none | some cs => some (arr.set! z.1 (some cs))) cs0).getD cs0) := by
                  have haux : ∀ (l : List (Fin Γ.N)) (a : Array (Option (Fin Γ.N))),
                      l.foldlM (m := Option) (fun arr z => some (arr.set! z.1 (some z))) a =
                        some (l.foldl (fun arr z => arr.set! z.1 (some z)) a) := fun l => by
                    induction l with | nil => intro _; rfl | cons z zs ihz => intro a; simp only [List.foldlM_cons, List.foldl_cons, Option.bind_eq_bind, Option.bind_some, ihz]
                  rw [haux]; rfl
                obtain ⟨arr1, harr1_eq, harr1_sz, harr1_val, harr1_prev⟩ :=
                  hset_fx aCand cs0 (fun z => some z) hcs0_sz
                    (fun z hz => ((hfolS_spec x).2.2 z).2 (by rw [hxs]; exact (haCand_iff z).1 hz))
                    (fun z _ v hv => by rw [hxs] at hv; exact congrArg some (τ.injective (by rw [Equiv.apply_symm_apply, hv])))
                    hcs0_val
                have harr1_is : aCand.foldl (fun arr z => arr.set! z.1 (some z)) cs0 = arr1 := by
                  rw [hfl_eq, harr1_eq]; rfl
                refine ⟨arr1, by rw [harr1_is], harr1_sz, fun j hj v => ?_⟩
                by_cases hjk : j < k
                · exact harr1_prev j hjk v
                · have hjk_eq : j = k := by omega
                  subst hjk_eq
                  exact harr1_val (τ.symm (τ x + v ⊗ₜ[K_q] wCand))
                    ((haCand_iff _).2 ⟨v, by rw [hxs, Equiv.apply_symm_apply, add_sub_cancel_left]⟩) v (by rw [Equiv.apply_symm_apply])
              · rw [if_neg (by rw [beq_iff_eq]; exact hxs)]
                rcases (hpar k hk).resolve_left hxs with ⟨par, t, hpar_eq, ht, ⟨pidx, hpidx, hpar_idx⟩, vpar, hvpar⟩
                rw [hpar_eq]; dsimp only
                let folT := fols.getD t (Array.replicate Γ.N [])
                let fx := folS.getD x.1 []; let fp := folS.getD par.1 []
                -- For every `z ∈ fx` (`τ z = τ x + v ⊗ wCand`), `fp.filter (ftz.any (· == ·))` is singleton `[z']`
                -- with `z' = τ.symm (τ par + v ⊗ wCand)`!
                have hfp_uniq : ∀ z ∈ fx, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand →
                    fp.filter (fun z' => (folT.getD z'.1 []).any (· == z')) = fp.filter (fun z' => (folT.getD z.1 []).any (· == z')) ∨ True := fun _ _ _ _ => Or.inr trivial
                have hfilt_eq : ∀ z ∈ fx, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand →
                    fp.filter (fun z' => (folT.getD z.1 []).any (· == z')) = [τ.symm (τ par + v ⊗ₜ[K_q] wCand)] := by
                  intro z hz v hvz
                  set z0 := τ.symm (τ par + v ⊗ₜ[K_q] wCand)
                  have hfp_nd : fp.Nodup := (hfolS_spec par).1
                  have hftz_iff := (hfols ⟨t, ht⟩).2 z
                  have hpred_z' : ∀ z' ∈ fp, (folT.getD z.1 []).any (· == z') = true ↔ z' = z0 := fun z' hz' => by
                    rw [List.any_eq_true]; constructor
                    · rintro ⟨z'', hz'', hbe⟩
                      rw [beq_iff_eq.1 hbe] at hz''
                      obtain ⟨v', hv'⟩ := ((hfolS_spec par).2.2 z').1 hz'
                      obtain ⟨u', hu'⟩ := hftz_iff.2.2 z' |>.1 hz''
                      have hdiff : (v' - v) ⊗ₜ[K_q] wCand = (vpar + u') ⊗ₜ[K_q] wVec ws ⟨t, ht⟩ := by
                        rw [TensorProduct.sub_tmul, TensorProduct.add_tmul, ← hv', ← hvpar, ← hu', hvz]; abel
                      have hpar_sp : par ∈ span := hpar_idx ▸ List.getElem_mem (lt_trans hpidx hk)
                      -- Use `hfiber_disj` on `par` and `par + (vpar + u') ⊗ w_t` (both in `span`!)!
                      let y2 := τ.symm (τ par + (vpar + u') ⊗ₜ[K_q] wVec ws ⟨t, ht⟩)
                      have hy2_sp : y2 ∈ span := (hsp_iff y2).2 (by
                        obtain ⟨up, hup⟩ := (hsp_iff par).1 hpar_sp
                        refine ⟨fun j => if j = ⟨t, ht⟩ then up j + (vpar + u') else up j, ?_⟩
                        simp only [y2, Equiv.apply_symm_apply]
                        have hsum_upd : ∑ j : Fin ws.length, (if j = ⟨t, ht⟩ then up j + (vpar + u') else up j) ⊗ₜ[K_q] wVec ws j =
                            (∑ j : Fin ws.length, up j ⊗ₜ[K_q] wVec ws j) + (vpar + u') ⊗ₜ[K_q] wVec ws ⟨t, ht⟩ := by
                          have hsingle : (vpar + u') ⊗ₜ[K_q] wVec ws ⟨t, ht⟩ =
                              ∑ j : Fin ws.length, (if j = ⟨t, ht⟩ then (vpar + u') ⊗ₜ[K_q] wVec ws j else 0) := by
                            simp [Finset.sum_ite_eq']
                          rw [hsingle, ← Finset.sum_add_distrib]
                          refine Finset.sum_congr rfl fun j _ => ?_
                          split_ifs
                          · rw [TensorProduct.add_tmul]
                          · rw [add_zero]
                        rw [hsum_upd, ← hup]; abel)
                      have hvv := (hfiber_disj par y2 v' v hpar_sp hy2_sp (by
                        simp only [y2, Equiv.apply_symm_apply]; rw [TensorProduct.sub_tmul] at hdiff; linear_combination hdiff)).2
                      exact τ.injective (by simp only [z0, Equiv.apply_symm_apply]; rw [← hvv, eq_add_of_sub_eq' hv'])
                    · rintro rfl
                      refine ⟨z0, hftz_iff.2.2 z0 |>.2 ⟨-vpar, ?_⟩, beq_self_eq_true z0⟩
                      simp only [z0, Equiv.apply_symm_apply, TensorProduct.neg_tmul, hvz, ← hvpar]; abel
                  have hz0_fp : z0 ∈ fp := ((hfolS_spec par).2.2 z0).2 ⟨v, by dsimp only [z0]; rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩
                  have hnd_f : (fp.filter fun z' => (folT.getD z.1 []).any (· == z')).Nodup := hfp_nd.filter _
                  have hmem_f : ∀ z', z' ∈ fp.filter (fun z' => (folT.getD z.1 []).any (· == z')) ↔ z' = z0 := fun z' => by
                    rw [List.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => (hpred_z' z' h1).1 h2, fun h => h ▸ ⟨hz0_fp, (hpred_z' z0 hz0_fp).2 rfl⟩⟩
                  cases hf : fp.filter (fun z' => (folT.getD z.1 []).any (· == z')) with
                  | nil => exact absurd ((hmem_f z0).2 rfl) (by rw [hf]; simp)
                  | cons a tl =>
                    have ha : a = z0 := (hmem_f a).1 (by rw [hf]; simp)
                    cases tl with
                    | nil => rw [ha]
                    | cons b tl' =>
                      have hb' : b = z0 := (hmem_f b).1 (by rw [hf]; simp)
                      rw [hf] at hnd_f; exact absurd (by rw [ha, hb']; simp) (List.nodup_cons.1 hnd_f).1
                -- Use `hset_fx` with the `foldlM` step function!
                -- Since every `z' ∈ fp` lies in fiber `pidx < k`, `arr.getD z'.1 none` is preserved through `fx.foldlM`!
                have hfx_fold : ∀ (l : List (Fin Γ.N)) (arr0 : Array (Option (Fin Γ.N))),
                    arr0.size = Γ.N → (∀ z ∈ l, z ∈ fx) →
                    (∀ j (hj : j < k) (v : A),
                      arr0.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                        some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) →
                    ∃ arr1, l.foldlM (fun arr z =>
                      let ftz := folT.getD z.1 []
                      match fp.filter fun z' => ftz.any (· == z') with
                      | [z'] => match arr.getD z'.1 none with
                        | none => none
                        | some cs => some (arr.set! z.1 (some cs))
                      | _ => none) arr0 = some arr1 ∧
                      arr1.size = Γ.N ∧
                      (∀ z ∈ l, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand → arr1.getD z.1 none = some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) ∧
                      (∀ j (hj : j < k) (v : A),
                        arr1.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                          some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand))) := by
                  intro l; induction l with
                  | nil => intro arr0 hsz _ hprev; exact ⟨arr0, rfl, hsz, (fun _ h => by cases h), hprev⟩
                  | cons z rest ihr =>
                    intro arr0 hsz hl hprev
                    obtain ⟨vz, hvz⟩ := ((hfolS_spec x).2.2 z).1 (hl z List.mem_cons_self)
                    have hvz' : τ z = τ x + vz ⊗ₜ[K_q] wCand := eq_add_of_sub_eq' hvz
                    have hflz := hfilt_eq z (hl z List.mem_cons_self) vz hvz'
                    have hpval : arr0.getD (τ.symm (τ par + vz ⊗ₜ[K_q] wCand)).1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) := by
                      rw [← hpar_idx]; exact hprev pidx hpidx vz
                    simp only [List.foldlM_cons, hflz, hpval, Option.bind_eq_bind, Option.bind_some]
                    have hget_set : ∀ y : Fin Γ.N, (arr0.set! z.1 (some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)))).getD y.1 none =
                        if y = z then some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) else arr0.getD y.1 none := fun y =>
                      c2_array_getD_set! arr0 none hsz z y _
                    have hprev' : ∀ j (hj : j < k) (v : A),
                        (arr0.set! z.1 (some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)))).getD
                          (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v ⊗ₜ[K_q] wCand)).1 none =
                          some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)) := fun j hj v => by
                      rw [hget_set]; split_ifs with hyz
                      · exfalso
                        have hxj := (hfiber_disj _ x v vz (List.getElem_mem _) hx_sp (by rw [← hvz', ← hyz, Equiv.apply_symm_apply])).1
                        exact (List.nodup_iff_injective_getElem.1 hsp_nd).ne
                          (a₁ := ⟨j, lt_of_lt_of_le hj (Nat.le_of_succ_le hk)⟩) (a₂ := ⟨k, hk⟩)
                          (fun h => by have := congrArg Fin.val h; dsimp at this; omega) hxj
                      · exact hprev j hj v
                    obtain ⟨arr1, hfr, hsz1, hl1, hp1⟩ := ihr _ (by rw [Array.size_set!, hsz])
                      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hprev'
                    refine ⟨arr1, hfr, hsz1, fun y hy v hv => ?_, hp1⟩
                    rcases List.mem_cons.1 hy with hyz | hyr
                    · rw [hyz] at hv ⊢
                      have hpres : ∀ (l' : List (Fin Γ.N)) (a a1 : Array (Option (Fin Γ.N))),
                          a.size = Γ.N → (∀ u ∈ l', u ∈ fx) →
                          (∀ j (hj : j < k) (v' : A),
                            a.getD (τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v' ⊗ₜ[K_q] wCand)).1 none =
                              some (τ.symm (τ src0 + v' ⊗ₜ[K_q] wCand))) →
                          a.getD z.1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) →
                          l'.foldlM (fun arr u =>
                            let ftz := folT.getD u.1 []
                            match fp.filter fun z' => ftz.any (· == z') with
                            | [z'] => match arr.getD z'.1 none with
                              | none => none
                              | some cs => some (arr.set! u.1 (some cs))
                            | _ => none) a = some a1 →
                          a1.getD z.1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) := by
                        intro l'; induction l' with
                        | nil => intro a a1 _ _ _ haz hfl; cases hfl; exact haz
                        | cons u us ihu =>
                          intro a a1 hasz hul hpa haz hfl
                          obtain ⟨vu, hvu⟩ := ((hfolS_spec x).2.2 u).1 (hul u List.mem_cons_self)
                          have hvu' : τ u = τ x + vu ⊗ₜ[K_q] wCand := eq_add_of_sub_eq' hvu
                          have hflu := hfilt_eq u (hul u List.mem_cons_self) vu hvu'
                          have hpu : a.getD (τ.symm (τ par + vu ⊗ₜ[K_q] wCand)).1 none = some (τ.symm (τ src0 + vu ⊗ₜ[K_q] wCand)) := by
                            rw [← hpar_idx]; exact hpa pidx hpidx vu
                          simp only [List.foldlM_cons, hflu, hpu, Option.bind_eq_bind, Option.bind_some] at hfl
                          refine ihu _ a1 (by rw [Array.size_set!, hasz]) (fun w hw => hul w (List.mem_cons_of_mem _ hw))
                            (fun j hj v' => by
                              rw [c2_array_getD_set! a none hasz u]
                              by_cases hju : τ.symm (τ (span[j]'(lt_of_lt_of_le hj (Nat.le_of_succ_le hk))) + v' ⊗ₜ[K_q] wCand) = u
                              · exfalso
                                have hxj := (hfiber_disj _ x v' vu (List.getElem_mem _) hx_sp
                                  (by rw [← hvu', ← hju, Equiv.apply_symm_apply])).1
                                exact (List.nodup_iff_injective_getElem.1 hsp_nd).ne
                                  (a₁ := ⟨j, lt_of_lt_of_le hj (Nat.le_of_succ_le hk)⟩) (a₂ := ⟨k, hk⟩)
                                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega) hxj
                              · rw [if_neg hju]; exact hpa j hj v')
                            ?_ hfl
                          rw [c2_array_getD_set! a none hasz u z]
                          by_cases hzu : z = u
                          · rw [if_pos hzu]; subst hzu
                            rw [(hfiber_disj x x vu vz hx_sp hx_sp (hvu'.symm.trans hvz')).2]
                          · rw [if_neg hzu]; exact haz
                      rw [(hfiber_disj x x v vz hx_sp hx_sp (hv.symm.trans hvz')).2]
                      exact hpres rest _ arr1 (by rw [Array.size_set!, hsz])
                        (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hprev' (by rw [hget_set z, if_pos rfl]) hfr
                    · exact hl1 y hyr v hv
                obtain ⟨arr1, harr1_eq, harr1_sz, harr1_val, harr1_prev⟩ :=
                  hfx_fold fx cs0 hcs0_sz (fun _ h => h) hcs0_val
                refine ⟨arr1, harr1_eq, harr1_sz, fun j hj v => ?_⟩
                by_cases hjk : j < k
                · exact harr1_prev j hjk v
                · have hjk_eq : j = k := by omega
                  subst hjk_eq
                  exact harr1_val (τ.symm (τ x + v ⊗ₜ[K_q] wCand))
                    (((hfolS_spec x).2.2 _).2 ⟨v, by rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩) v (by rw [Equiv.apply_symm_apply])
          obtain ⟨csArr, hcsArr_eq, hcsArr_sz, hcsArr_val⟩ := hcs_fold span.length le_rfl
          rw [List.take_length] at hcsArr_eq
          have hcsArr_at : ∀ (x : Fin Γ.N) (v : A), x ∈ span →
              csArr.getD (τ.symm (τ x + v ⊗ₜ[K_q] wCand)).1 none = some (τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)) := by
            intro x v hx
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
            exact hcsArr_val j hj v
          -- Step B: Prove `updated?` succeeds and produces the exact next `GoodState` for `ws ++ [wCand]`!
          let s := chosen.length
          let UpdInv (done : List (Fin Γ.N))
              (st : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))) : Prop :=
            let (sp', v', p', c') := st
            sp'.Nodup ∧ (∃ tail, sp' = span ++ tail) ∧
            (∀ y : Fin Γ.N, y ∈ sp' ↔ y ∈ span ∨ ∃ x ∈ done, y ∈ folS.getD x.1 []) ∧
            v'.size = Γ.N ∧ (∀ y : Fin Γ.N, v'.getD y.1 false = true ↔ y ∈ sp') ∧
            p'.size = Γ.N ∧
            (∀ idx (hidx : idx < sp'.length),
              let y := sp'[idx]
              y = src0 ∨ ∃ par t, p'.getD y.1 none = some (par, t) ∧ ∃ ht : t < (ws ++ [wCand]).length,
                (∃ pidx, ∃ hp : pidx < idx, sp'[pidx]'(lt_trans hp hidx) = par) ∧
                ∃ v : A, τ y - τ par = v ⊗ₜ[K_q] wVec (ws ++ [wCand]) ⟨t, ht⟩) ∧
            c'.size = Γ.N ∧
            (∀ x ∈ span, x ∉ done → c'.getD x.1 [] = coords.getD x.1 []) ∧
            (∀ x ∈ done, ∀ v : A,
              let y := τ.symm (τ x + v ⊗ₜ[K_q] wCand)
              c'.getD y.1 [] = coords.getD x.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)])
          have hupd_fold : ∀ (remSp done : List (Fin Γ.N))
              (st0 : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))),
              (∀ x ∈ remSp, x ∈ span) → (∀ x ∈ done, x ∈ span) →
              remSp.Nodup → (∀ x ∈ remSp, x ∉ done) →
              UpdInv done st0 →
              ∃ st1, remSp.foldlM (fun (st : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))) x =>
                let cx := st.2.2.2.getD x.1 []
                let fx := folS.getD x.1 []
                fx.foldlM (fun st' z =>
                  match csArr.getD z.1 none with
                  | none => none
                  | some csz =>
                    if z == x then some (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.set! z.1 (cx ++ [src0]))
                    else if st'.2.1.getD z.1 false then none
                    else some (st'.1 ++ [z], st'.2.1.set! z.1 true,
                      st'.2.2.1.set! z.1 (some (x, s)), st'.2.2.2.set! z.1 (cx ++ [csz]))) st) st0 = some st1 ∧
                UpdInv (done ++ remSp) st1 := by
            intro remSp; induction remSp with
            | nil => intro done st0 _ _ _ _ hI; exact ⟨st0, rfl, by simpa using hI⟩
            | cons x rest ihr =>
              intro done st0 hrem hdone_sp hrem_nd hdisj hI
              have hx_sp : x ∈ span := hrem x List.mem_cons_self
              have hx_nd : x ∉ done := hdisj x List.mem_cons_self
              have hcx_eq : st0.2.2.2.getD x.1 [] = coords.getD x.1 [] := hI.2.2.2.2.2.2.2.2.1 x hx_sp hx_nd
              -- Inner fold over `fx := folS.getD x.1 []` (nodup):
              have hinner : ∀ (l ldone : List (Fin Γ.N))
                  (st : List (Fin Γ.N) × Array Bool × Array (Option (Fin Γ.N × ℕ)) × Array (List (Fin Γ.N))),
                  l.Nodup → (∀ z ∈ l, z ∈ folS.getD x.1 []) → (∀ z ∈ ldone, z ∈ folS.getD x.1 []) →
                  (∀ z ∈ l, z ∉ ldone) →
                  (st.1.Nodup ∧ (∃ tail, st.1 = span ++ tail) ∧
                    (∀ y : Fin Γ.N, y ∈ st.1 ↔ y ∈ span ∨ (∃ x' ∈ done, y ∈ folS.getD x'.1 []) ∨ y ∈ ldone) ∧
                    st.2.1.size = Γ.N ∧ (∀ y : Fin Γ.N, st.2.1.getD y.1 false = true ↔ y ∈ st.1) ∧
                    st.2.2.1.size = Γ.N ∧
                    (∀ idx (hidx : idx < st.1.length),
                      let y := st.1[idx]
                      y = src0 ∨ ∃ par t, st.2.2.1.getD y.1 none = some (par, t) ∧ ∃ ht : t < (ws ++ [wCand]).length,
                        (∃ pidx, ∃ hp : pidx < idx, st.1[pidx]'(lt_trans hp hidx) = par) ∧
                        ∃ v : A, τ y - τ par = v ⊗ₜ[K_q] wVec (ws ++ [wCand]) ⟨t, ht⟩) ∧
                    st.2.2.2.size = Γ.N ∧
                    (∀ x' ∈ span, x' ∉ done → x' ∉ ldone → st.2.2.2.getD x'.1 [] = coords.getD x'.1 []) ∧
                    (∀ x' ∈ done, ∀ v : A,
                      st.2.2.2.getD (τ.symm (τ x' + v ⊗ₜ[K_q] wCand)).1 [] =
                        coords.getD x'.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)]) ∧
                    (∀ z ∈ ldone, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand →
                      st.2.2.2.getD z.1 [] = coords.getD x.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)])) →
                  ∃ st1, l.foldlM (fun st' z =>
                    match csArr.getD z.1 none with
                    | none => none
                    | some csz =>
                      if z == x then some (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.set! z.1 (coords.getD x.1 [] ++ [src0]))
                      else if st'.2.1.getD z.1 false then none
                      else some (st'.1 ++ [z], st'.2.1.set! z.1 true,
                        st'.2.2.1.set! z.1 (some (x, s)), st'.2.2.2.set! z.1 (coords.getD x.1 [] ++ [csz]))) st = some st1 ∧
                    (st1.1.Nodup ∧ (∃ tail, st1.1 = span ++ tail) ∧
                      (∀ y : Fin Γ.N, y ∈ st1.1 ↔ y ∈ span ∨ (∃ x' ∈ done, y ∈ folS.getD x'.1 []) ∨ y ∈ ldone ++ l) ∧
                      st1.2.1.size = Γ.N ∧ (∀ y : Fin Γ.N, st1.2.1.getD y.1 false = true ↔ y ∈ st1.1) ∧
                      st1.2.2.1.size = Γ.N ∧
                      (∀ idx (hidx : idx < st1.1.length),
                        let y := st1.1[idx]
                        y = src0 ∨ ∃ par t, st1.2.2.1.getD y.1 none = some (par, t) ∧ ∃ ht : t < (ws ++ [wCand]).length,
                          (∃ pidx, ∃ hp : pidx < idx, st1.1[pidx]'(lt_trans hp hidx) = par) ∧
                          ∃ v : A, τ y - τ par = v ⊗ₜ[K_q] wVec (ws ++ [wCand]) ⟨t, ht⟩) ∧
                      st1.2.2.2.size = Γ.N ∧
                      (∀ x' ∈ span, x' ∉ done → x' ∉ ldone ++ l → st1.2.2.2.getD x'.1 [] = coords.getD x'.1 []) ∧
                      (∀ x' ∈ done, ∀ v : A,
                        st1.2.2.2.getD (τ.symm (τ x' + v ⊗ₜ[K_q] wCand)).1 [] =
                          coords.getD x'.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)]) ∧
                      (∀ z ∈ ldone ++ l, ∀ v : A, τ z = τ x + v ⊗ₜ[K_q] wCand →
                        st1.2.2.2.getD z.1 [] = coords.getD x.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)])) := by
                intro l; induction l with
                | nil => intro ldone st _ _ _ _ hst; exact ⟨st, rfl, by simpa using hst⟩
                | cons z zs ihz =>
                  intro ldone st hl_nd hl_fx hld_fx hld_disj hst
                  rcases List.nodup_cons.1 hl_nd with ⟨hz_nzs, hzs_nd⟩
                  rcases hst with ⟨h1nd, ⟨tail, h1eq⟩, h1mem, h2sz, h2v, h3sz, h3p, h4sz, h4u, h4d, h4l⟩
                  obtain ⟨vz, hvz⟩ := ((hfolS_spec x).2.2 z).1 (hl_fx z List.mem_cons_self)
                  have hvz' : τ z = τ x + vz ⊗ₜ[K_q] wCand := eq_add_of_sub_eq' hvz
                  have hz_eq : z = τ.symm (τ x + vz ⊗ₜ[K_q] wCand) := τ.injective (by simp [hvz'])
                  have hcsz : csArr.getD z.1 none = some (τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)) := by
                    rw [hz_eq]; exact hcsArr_at x vz hx_sp
                  simp only [List.foldlM_cons, hcsz, Option.bind_eq_bind]
                  have hget_c : ∀ (arr : Array (List (Fin Γ.N))) (val : List (Fin Γ.N)) (y : Fin Γ.N),
                      arr.size = Γ.N → (arr.set! z.1 val).getD y.1 [] = if y = z then val else arr.getD y.1 [] := fun arr val y hasz =>
                    c2_array_getD_set! arr [] hasz z y val
                  -- Helper: `z` is NOT in any done fiber `x' ∈ done`!
                  have hz_ndone : ∀ x' ∈ done, ∀ v' : A, z ≠ τ.symm (τ x' + v' ⊗ₜ[K_q] wCand) := fun x' hx' v' heq => by
                    have hxx' := (hfiber_disj x x' vz v' hx_sp (hdone_sp x' hx') (by rw [← hvz', heq, Equiv.apply_symm_apply])).1
                    exact hx_nd (hxx' ▸ hx')
                  by_cases hzx : z = x
                  · rw [if_pos (beq_iff_eq.2 hzx), Option.bind_some]
                    have hvz0 : vz = 0 := (hfiber_disj x x vz 0 hx_sp hx_sp (by rw [← hvz', hzx, TensorProduct.zero_tmul, add_zero])).2
                    have hsrc_eq : τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand) = src0 := by simp [hvz0]
                    obtain ⟨st1, hfr, hst1⟩ := ihz (ldone ++ [z]) (st.1, st.2.1, st.2.2.1, st.2.2.2.set! z.1 (coords.getD x.1 [] ++ [src0]))
                      hzs_nd (fun u hu => hl_fx u (List.mem_cons_of_mem _ hu))
                      (fun u hu => match List.mem_append.1 hu with | Or.inl h => hld_fx u h | Or.inr h => List.mem_singleton.1 h ▸ hl_fx z List.mem_cons_self)
                      (fun u hu hm => match List.mem_append.1 hm with | Or.inl h => hld_disj u (List.mem_cons_of_mem _ hu) h | Or.inr h => hz_nzs (List.mem_singleton.1 h ▸ hu))
                      ⟨h1nd, ⟨tail, h1eq⟩,
                       (fun y => by
                         rw [h1mem y]; constructor
                         · rintro (h | h | h)
                           · exact Or.inl h
                           · exact Or.inr (Or.inl h)
                           · exact Or.inr (Or.inr (List.mem_append.2 (Or.inl h)))
                         · rintro (h | h | h)
                           · exact Or.inl h
                           · exact Or.inr (Or.inl h)
                           · rcases List.mem_append.1 h with h' | h'
                             · exact Or.inr (Or.inr h')
                             · rw [List.mem_singleton.1 h', hzx]; exact Or.inl hx_sp),
                       h2sz, h2v, h3sz, h3p, by rw [Array.size_set!, h4sz],
                       fun x' hx' hxd hxl => by
                         have hx'z : x' ≠ z := fun h => hxl (List.mem_append.2 (Or.inr (by simp [h])))
                         rw [hget_c _ _ x' h4sz, if_neg hx'z]
                         exact h4u x' hx' hxd (fun h => hxl (List.mem_append.2 (Or.inl h))),
                       fun x' hx' v' => by
                         rw [hget_c _ _ _ h4sz, if_neg (Ne.symm (hz_ndone x' hx' v'))]; exact h4d x' hx' v',
                       fun u hu vu hvu => by
                         rcases List.mem_append.1 hu with h | h
                         · have huz : u ≠ z := fun heq => hld_disj z List.mem_cons_self (heq ▸ h)
                           rw [hget_c _ _ u h4sz, if_neg huz]; exact h4l u h vu hvu
                         · obtain rfl := List.mem_singleton.1 h
                           rw [hget_c _ _ u h4sz, if_pos rfl]
                           have hvv : vu = vz := (hfiber_disj x x vu vz hx_sp hx_sp (hvu.symm.trans hvz')).2
                           rw [hvv, hsrc_eq]⟩
                    exact ⟨st1, hfr, by simpa only [List.append_assoc, List.singleton_append] using hst1⟩
                  · rw [if_neg (by rw [beq_iff_eq]; exact hzx)]
                    -- `z ∉ st.1`, so `st.2.1.getD z.1 false = false`!
                    have hz_nst : z ∉ st.1 := fun hz1 => by
                      rcases (h1mem z).1 hz1 with hzsp | ⟨x', hx', hz'⟩ | hzld
                      · exact hzx (hfiber_disj x z vz 0 hx_sp hzsp (by rw [← hvz', TensorProduct.zero_tmul, add_zero])).1.symm
                      · obtain ⟨v', hv'⟩ := ((hfolS_spec x').2.2 z).1 hz'
                        exact hz_ndone x' hx' v' (τ.injective (by rw [Equiv.apply_symm_apply, ← eq_add_of_sub_eq' hv']))
                      · exact hld_disj z List.mem_cons_self hzld
                    have hvz_false : st.2.1.getD z.1 false = false := Bool.eq_false_iff.2 fun h => hz_nst ((h2v z).1 h)
                    rw [if_neg (by simp [hvz_false]), Option.bind_some]
                    have hx_in_st : x ∈ st.1 := (h1mem x).2 (Or.inl hx_sp)
                    obtain ⟨xidx, hxidx, hx_get⟩ := List.mem_iff_getElem.1 hx_in_st
                    have hget_v : ∀ y : Fin Γ.N, (st.2.1.set! z.1 true).getD y.1 false = if y = z then true else st.2.1.getD y.1 false := fun y =>
                      c2_array_getD_set! st.2.1 false h2sz z y true
                    have hget_p : ∀ y : Fin Γ.N, (st.2.2.1.set! z.1 (some (x, s))).getD y.1 none = if y = z then some (x, s) else st.2.2.1.getD y.1 none := fun y =>
                      c2_array_getD_set! st.2.2.1 none h3sz z y (some (x, s))
                    obtain ⟨st1, hfr, hst1⟩ := ihz (ldone ++ [z])
                      (st.1 ++ [z], st.2.1.set! z.1 true, st.2.2.1.set! z.1 (some (x, s)),
                        st.2.2.2.set! z.1 (coords.getD x.1 [] ++ [τ.symm (τ src0 + vz ⊗ₜ[K_q] wCand)]))
                      hzs_nd (fun u hu => hl_fx u (List.mem_cons_of_mem _ hu))
                      (fun u hu => match List.mem_append.1 hu with | Or.inl h => hld_fx u h | Or.inr h => List.mem_singleton.1 h ▸ hl_fx z List.mem_cons_self)
                      (fun u hu hm => match List.mem_append.1 hm with | Or.inl h => hld_disj u (List.mem_cons_of_mem _ hu) h | Or.inr h => hz_nzs (List.mem_singleton.1 h ▸ hu))
                      ⟨List.nodup_append.2 ⟨h1nd, List.nodup_singleton z, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact fun h => hz_nst (h ▸ ha)⟩,
                       ⟨tail ++ [z], by rw [h1eq, List.append_assoc]⟩,
                       (fun y => by
                         simp only [List.mem_append, List.mem_singleton, h1mem y]
                         constructor
                         · rintro ((h | h | h) | rfl)
                           · exact Or.inl h
                           · exact Or.inr (Or.inl h)
                           · exact Or.inr (Or.inr (Or.inl h))
                           · exact Or.inr (Or.inr (Or.inr rfl))
                         · rintro (h | h | (h | rfl))
                           · exact Or.inl (Or.inl h)
                           · exact Or.inl (Or.inr (Or.inl h))
                           · exact Or.inl (Or.inr (Or.inr h))
                           · exact Or.inr rfl),
                       by rw [Array.size_set!, h2sz],
                       (fun y => by
                         rw [hget_v y]; simp only [List.mem_append, List.mem_singleton]
                         split_ifs with hyz
                         · subst hyz; simp
                         · rw [h2v y]; simp [hyz]),
                       by rw [Array.size_set!, h3sz],
                       fun idx hidx => by
                         by_cases hlt : idx < st.1.length
                         · have hget_idx : (st.1 ++ [z])[idx] = st.1[idx] := List.getElem_append_left hlt
                           rw [hget_idx]
                           have hne_z : st.1[idx] ≠ z := fun h => hz_nst (h ▸ List.getElem_mem hlt)
                           rcases h3p idx hlt with h0 | ⟨par, t, hp_eq, ht, ⟨pidx, hpidx, hpar_g⟩, v, hv⟩
                           · exact Or.inl h0
                           · refine Or.inr ⟨par, t, by rw [hget_p _ , if_neg hne_z]; exact hp_eq, ht,
                               ⟨pidx, hpidx, by rw [List.getElem_append_left (lt_trans hpidx hlt)]; exact hpar_g⟩, v, hv⟩
                         · have hidx_eq : idx = st.1.length := by simp at hidx; omega
                           have hget_idx : (st.1 ++ [z])[idx] = z := by simp [hidx_eq]
                           rw [hget_idx]
                           refine Or.inr ⟨x, s, by rw [hget_p z, if_pos rfl], by simp [s, hwc],
                             ⟨xidx, by omega, by rw [List.getElem_append_left hxidx]; exact hx_get⟩, vz, ?_⟩
                           have hws_s : wVec (ws ++ [wCand]) ⟨s, by simp [s, hwc]⟩ = wCand := by
                             simp [wVec, s, hwc, List.getD_eq_getElem]
                           rw [hws_s]; exact hvz,
                       by rw [Array.size_set!, h4sz],
                       fun x' hx' hxd hxl => by
                         have hx'z : x' ≠ z := fun h => hz_nst ((h1mem z).2 (Or.inl (h ▸ hx')))
                         rw [hget_c _ _ x' h4sz, if_neg hx'z]
                         exact h4u x' hx' hxd (fun h => hxl (List.mem_append.2 (Or.inl h))),
                       fun x' hx' v' => by
                         rw [hget_c _ _ _ h4sz, if_neg (Ne.symm (hz_ndone x' hx' v'))]; exact h4d x' hx' v',
                       fun u hu vu hvu => by
                         rcases List.mem_append.1 hu with h | h
                         · have huz : u ≠ z := fun heq => hld_disj z List.mem_cons_self (heq ▸ h)
                           rw [hget_c _ _ u h4sz, if_neg huz]; exact h4l u h vu hvu
                         · obtain rfl := List.mem_singleton.1 h
                           rw [hget_c _ _ u h4sz, if_pos rfl]
                           rw [(hfiber_disj x x vu vz hx_sp hx_sp (hvu.symm.trans hvz')).2]⟩
                    exact ⟨st1, hfr, by simpa only [List.append_assoc, List.singleton_append] using hst1⟩
              simp only [List.foldlM_cons, hcx_eq, Option.bind_eq_bind]
              rcases hI with ⟨h1nd, h1eq, h1mem, h2sz, h2v, h3sz, h3p, h4sz, h4u, h4d⟩
              obtain ⟨stMid, hmid_eq, hmid⟩ := hinner (folS.getD x.1 []) [] st0
                (hfolS_spec x).1 (fun _ h => h) (fun _ h => by cases h) (fun _ _ h => by cases h)
                ⟨h1nd, h1eq, fun y => by simpa using h1mem y, h2sz, h2v, h3sz, h3p, h4sz,
                 fun x' hx' hxd _ => h4u x' hx' hxd, h4d, (fun _ h => by cases h)⟩
              rw [hmid_eq]; simp only [Option.bind_some]
              rcases List.nodup_cons.1 hrem_nd with ⟨hx_nrest, hrest_nd⟩
              have hmid_inv : UpdInv (done ++ [x]) stMid := by
                rcases hmid with ⟨m1nd, m1eq, m1mem, m2sz, m2v, m3sz, m3p, m4sz, m4u, m4d, m4l⟩
                refine ⟨m1nd, m1eq,
                  (fun y => by
                    rw [m1mem y]; simp only [List.nil_append, List.mem_append, List.mem_singleton]
                    constructor
                    · rintro (h | ⟨x', hx', hy⟩ | hy)
                      · exact Or.inl h
                      · exact Or.inr ⟨x', Or.inl hx', hy⟩
                      · exact Or.inr ⟨x, Or.inr rfl, hy⟩
                    · rintro (h | ⟨x', hx' | rfl, hy⟩)
                      · exact Or.inl h
                      · exact Or.inr (Or.inl ⟨x', hx', hy⟩)
                      · exact Or.inr (Or.inr hy)),
                  m2sz, m2v, m3sz, m3p, m4sz,
                  fun x' hx' hxn => m4u x' hx' (fun h => hxn (List.mem_append.2 (Or.inl h))) (by
                    simp only [List.nil_append]; intro hfx'
                    obtain ⟨v', hv'⟩ := ((hfolS_spec x).2.2 x').1 hfx'
                    have hxx' := (hfiber_disj x x' v' 0 hx_sp hx' (by rw [TensorProduct.zero_tmul, add_zero, ← eq_add_of_sub_eq' hv'])).1
                    exact hxn (List.mem_append.2 (Or.inr (by simp [hxx'])))),
                  fun x' hx' v => by
                    rcases List.mem_append.1 hx' with h | h
                    · exact m4d x' h v
                    · rw [List.mem_singleton.1 h]
                      exact m4l _ (by rw [List.nil_append]; exact ((hfolS_spec x).2.2 _).2 ⟨v, by rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩) v (by rw [Equiv.apply_symm_apply])⟩
              obtain ⟨st1, hrest_eq, hst1⟩ := ihr (done ++ [x]) stMid
                (fun y hy => hrem y (List.mem_cons_of_mem _ hy))
                (fun y hy => match List.mem_append.1 hy with | Or.inl h => hdone_sp y h | Or.inr h => List.mem_singleton.1 h ▸ hx_sp)
                hrest_nd
                (fun y hy hm => match List.mem_append.1 hm with | Or.inl h => hdisj y (List.mem_cons_of_mem _ hy) h | Or.inr h => hx_nrest (List.mem_singleton.1 h ▸ hy))
                hmid_inv
              exact ⟨st1, hrest_eq, by simpa only [List.append_assoc, List.singleton_append] using hst1⟩
          have hinit_upd : UpdInv [] (span, vis, parArr, coords) :=
            ⟨hsp_nd, ⟨[], by simp⟩, fun y => by simp, hvsz, Hvis, hpsz,
             fun idx hidx => by
               rcases hpar idx hidx with h0 | ⟨par, t, hp, ht, hpidx, v, hv⟩
               · exact Or.inl h0
               · refine Or.inr ⟨par, t, hp, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt ht, hpidx, v, ?_⟩
                 have hw_eq : wVec (ws ++ [wCand]) ⟨t, by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt ht⟩ = wVec ws ⟨t, ht⟩ := by
                   simp [wVec, List.getD_eq_getElem, List.getElem_append_left ht]
                 rw [hw_eq]; exact hv,
             hcsz, fun _ _ _ => rfl, (fun _ h => by cases h)⟩
          obtain ⟨⟨span', vis', par', coords'⟩, hupd_eq, hupd_inv⟩ :=
            hupd_fold span [] (span, vis, parArr, coords) (fun _ h => h) (fun _ h => by cases h) hsp_nd (fun _ _ h => by cases h) hinit_upd
          rw [List.nil_append] at hupd_inv
          -- Verify `GoodState` for `rest, chosen ++ [aCand], fols ++ [folS], span', vis', par', coords', ws ++ [wCand]`!
          rcases hupd_inv with ⟨hsp'_nd, _, hsp'_mem, hv'_sz, hv'_iff, hp'_sz, hp'_par, hc'_sz, _, hc'_val⟩
          have hcb'_le : (chosen ++ [aCand]).length ≤ b := by
            -- `ws ++ [wCand]` is linearly independent in `B = Fin b → K_q`, so `(ws ++ [wCand]).length ≤ b`!
            have hle := hind'.fintype_card_le_finrank
            rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
            simp only [List.length_append, List.length_singleton] at hle ⊢; omega
          have hsp'_iff : ∀ y : Fin Γ.N, y ∈ span' ↔ inSpan (ws ++ [wCand]) y := fun y => by
            rw [hsp'_mem y]; constructor
            · rintro (hy | ⟨x, hx, hy⟩)
              · obtain ⟨u, hu⟩ := (hsp_iff y).1 hy
                refine ⟨fun i => if hi : i.1 < ws.length then u ⟨i.1, hi⟩ else 0, ?_⟩
                have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
                let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
                rw [← Fintype.sum_equiv e (fun j => (if hi : (e j).1 < ws.length then u ⟨(e j).1, hi⟩ else 0) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                  Fin.sum_univ_castSucc, hu]
                have hlast : (if hi : (e (Fin.last ws.length)).1 < ws.length then u ⟨(e (Fin.last ws.length)).1, hi⟩ else 0) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = 0 := by
                  simp [e]
                rw [hlast, add_zero]
                exact Finset.sum_congr rfl fun i _ => by
                  simp [wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
              · obtain ⟨u, hu⟩ := (hsp_iff x).1 hx
                obtain ⟨v, hv⟩ := ((hfolS_spec x).2.2 y).1 hy
                refine ⟨fun i => if hi : i.1 < ws.length then u ⟨i.1, hi⟩ else v, ?_⟩
                have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
                let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
                rw [← Fintype.sum_equiv e (fun j => (if hi : (e j).1 < ws.length then u ⟨(e j).1, hi⟩ else v) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                  Fin.sum_univ_castSucc]
                have h1 : ∑ i : Fin ws.length, (if hi : (e i.castSucc).1 < ws.length then u ⟨(e i.castSucc).1, hi⟩ else v) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc) = τ x - τ src0 := by
                  rw [hu]; exact Finset.sum_congr rfl fun i _ => by
                    simp [wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
                have h2 : (if hi : (e (Fin.last ws.length)).1 < ws.length then u ⟨(e (Fin.last ws.length)).1, hi⟩ else v) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = τ y - τ x := by
                  have he_last : (e (Fin.last ws.length)).1 = ws.length := rfl
                  rw [dif_neg (by rw [he_last]; omega), hv]; congr 1
                  simp [wVec, he_last, List.getD_eq_getElem]
                rw [h1, h2]; abel
            · rintro ⟨u, hu⟩
              have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
              let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
              rw [← Fintype.sum_equiv e (fun j => u (e j) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e j)) _ (fun _ => rfl),
                Fin.sum_univ_castSucc] at hu
              let x := τ.symm (τ src0 + ∑ i : Fin ws.length, u (e i.castSucc) ⊗ₜ[K_q] wVec ws i)
              have hx_sp' : x ∈ span := (hsp_iff x).2 ⟨fun i => u (e i.castSucc), by simp [x]⟩
              refine Or.inr ⟨x, hx_sp', ((hfolS_spec x).2.2 y).2 ⟨u (e (Fin.last ws.length)), ?_⟩⟩
              have h1 : ∑ i : Fin ws.length, u (e i.castSucc) ⊗ₜ[K_q] wVec (ws ++ [wCand]) (e i.castSucc) = τ x - τ src0 := by
                simp only [x, Equiv.apply_symm_apply, add_sub_cancel_left]
                exact Finset.sum_congr rfl fun i _ => by simp [wVec, e, i.2, List.getD_eq_getElem, List.getElem_append_left i.2]
              have h2 : wVec (ws ++ [wCand]) (e (Fin.last ws.length)) = wCand := by simp [wVec, e, List.getD_eq_getElem]
              rw [h1, h2] at hu; linear_combination hu
          have hcov' : Submodule.span K_q ({w | w ∈ ws ++ [wCand]} ∪
              {w | ∃ S ∈ rest, ∀ y, y ∈ S ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] w}) = ⊤ := by
            rw [← hcov]
            refine le_antisymm (Submodule.span_le.2 fun w hw => ?_) (Submodule.span_le.2 fun w hw => ?_)
            · rcases hw with h | ⟨S, hS, hiff⟩
              · rcases List.mem_append.1 h with h1 | h2
                · exact Submodule.subset_span (Or.inl h1)
                · rw [List.mem_singleton.1 h2]
                  exact Submodule.subset_span (Or.inr ⟨aCand, List.mem_cons_self, haCand_iff⟩)
              · exact Submodule.subset_span (Or.inr ⟨S, List.mem_cons_of_mem _ hS, hiff⟩)
            · rcases hw with h | ⟨S, hS, hiff⟩
              · exact Submodule.subset_span (Or.inl (List.mem_append.2 (Or.inl h)))
              · rcases List.mem_cons.1 hS with rfl | hSr
                · obtain ⟨v₀, hv₀⟩ := SA.nonempty
                  have hv₀_nz : v₀ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀)
                  by_cases hw0 : w = 0
                  · rw [hw0]; exact Submodule.zero_mem _
                  · have hmem := (haCand_iff (τ.symm (τ src0 + v₀ ⊗ₜ[K_q] w))).1 ((hiff _).2 ⟨v₀, by simp⟩)
                    obtain ⟨v', heq'⟩ := hmem; simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at heq'
                    obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀_nz hw0).1 heq'
                    have hw_eq : w = c • wCand := by rw [hweq, smul_smul, mul_inv_cancel₀ hc, one_smul]
                    rw [hw_eq]
                    exact Submodule.smul_mem _ c (Submodule.subset_span (Or.inl (List.mem_append.2 (Or.inr List.mem_cons_self))))
                · exact Submodule.subset_span (Or.inr ⟨S, hSr, hiff⟩)
          have hgetD_app_lt : ∀ {α : Type} (l : List α) (a d : α) (n : ℕ), n < l.length → (l ++ [a]).getD n d = l.getD n d :=
            fun l a d n hn => by rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hn, List.getElem_append_left hn]
          have hgetD_app_eq : ∀ {α : Type} (l : List α) (a d : α), (l ++ [a]).getD l.length d = a :=
            fun l a d => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp
          have hcoords' : ∀ y ∈ span', (coords'.getD y.1 []).length = (ws ++ [wCand]).length ∧
              (∀ t : Fin (ws ++ [wCand]).length, (coords'.getD y.1 []).getD t.1 src0 ∈ (chosen ++ [aCand]).getD t.1 []) ∧
              τ y - τ src0 = ∑ t : Fin (ws ++ [wCand]).length, (τ ((coords'.getD y.1 []).getD t.1 src0) - τ src0) := by
            intro y hy
            have hy' : ∃ x ∈ span, ∃ v : A, y = τ.symm (τ x + v ⊗ₜ[K_q] wCand) := by
              rcases (hsp'_mem y).1 hy with h | ⟨x, hx, hyx⟩
              · exact ⟨y, h, 0, by simp⟩
              · obtain ⟨v, hv⟩ := ((hfolS_spec x).2.2 y).1 hyx
                exact ⟨x, hx, v, τ.injective (by rw [Equiv.apply_symm_apply, eq_add_of_sub_eq' hv])⟩
            obtain ⟨x, hx, v, rfl⟩ := hy'
            have hc_eq := hc'_val x hx v
            obtain ⟨hclen, hcmem, hcsum⟩ := hcoords x hx
            refine ⟨by rw [hc_eq, List.length_append, List.length_singleton, List.length_append, List.length_singleton, hclen], fun t => ?_, ?_⟩
            · rw [hc_eq]
              by_cases hlt : t.1 < ws.length
              · rw [hgetD_app_lt _ _ _ t.1 (by omega), hgetD_app_lt _ _ _ t.1 (by omega)]
                exact hcmem ⟨t.1, hlt⟩
              · have ht_eq : t.1 = ws.length :=
                  Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_eq t.2 (by simp))) (Nat.not_lt.1 hlt)
                rw [ht_eq, ← hclen, hgetD_app_eq, hclen, hwc, hgetD_app_eq]
                exact (haCand_iff _).2 ⟨v, by rw [Equiv.apply_symm_apply, add_sub_cancel_left]⟩
            · have hlen : (ws ++ [wCand]).length = ws.length + 1 := by simp
              let e : Fin (ws.length + 1) ≃ Fin (ws ++ [wCand]).length := finCongr hlen.symm
              rw [← Fintype.sum_equiv e (fun j => τ ((coords'.getD (τ.symm (τ x + v ⊗ₜ[K_q] wCand)).1 []).getD (e j).1 src0) - τ src0) _ (fun _ => rfl),
                Fin.sum_univ_castSucc, hc_eq]
              have h1 : ∑ i : Fin ws.length, (τ ((coords.getD x.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)]).getD (e i.castSucc).1 src0) - τ src0) =
                  τ x - τ src0 := by
                rw [hcsum]; exact Finset.sum_congr rfl fun i _ => by
                  have hei : (e i.castSucc).1 = i.1 := rfl
                  rw [hei, hgetD_app_lt _ _ _ i.1 (by omega)]
              have h2 : τ ((coords.getD x.1 [] ++ [τ.symm (τ src0 + v ⊗ₜ[K_q] wCand)]).getD (e (Fin.last ws.length)).1 src0) - τ src0 = v ⊗ₜ[K_q] wCand := by
                have hel : (e (Fin.last ws.length)).1 = ws.length := rfl
                rw [hel, ← hclen, hgetD_app_eq, Equiv.apply_symm_apply, add_sub_cancel_left]
              rw [h1, h2, Equiv.apply_symm_apply]; abel
          have hG' : GoodState rest (chosen ++ [aCand]) (fols ++ [folS]) span' vis' par' coords' (ws ++ [wCand]) :=
            ⟨by simp [hwc], hcb'_le, by simp [hfc], hind',
             fun t => by
               by_cases hlt : t.1 < ws.length
               · change (ws ++ [wCand]).getD t.1 0 ∈ pg.WB; rw [hgetD_app_lt _ _ _ t.1 hlt]; exact hwb ⟨t.1, hlt⟩
               · have ht_eq : t.1 = ws.length :=
                   Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_eq t.2 (by simp))) (Nat.not_lt.1 hlt)
                 change (ws ++ [wCand]).getD t.1 0 ∈ pg.WB; rw [ht_eq, hgetD_app_eq]; exact hwCand_WB,
             fun t => by
               by_cases hlt : t.1 < ws.length
               · have h1 : (chosen ++ [aCand]).getD t.1 [] = chosen.getD t.1 [] := hgetD_app_lt _ _ _ t.1 (by omega)
                 have h2 : wVec (ws ++ [wCand]) t = wVec ws ⟨t.1, hlt⟩ := hgetD_app_lt _ _ _ t.1 hlt
                 rw [h1, h2]; exact hch ⟨t.1, hlt⟩
               · have ht_eq : t.1 = ws.length :=
                   Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_eq t.2 (by simp))) (Nat.not_lt.1 hlt)
                 have h1 : (chosen ++ [aCand]).getD t.1 [] = aCand := by rw [ht_eq, hwc, hgetD_app_eq]
                 have h2 : wVec (ws ++ [wCand]) t = wCand := by change (ws ++ [wCand]).getD t.1 0 = wCand; rw [ht_eq, hgetD_app_eq]
                 rw [h1, h2]; exact ⟨haCand_nd, haCand_len, haCand_iff⟩,
             fun t => by
               by_cases hlt : t.1 < ws.length
               · have h1 : (fols ++ [folS]).getD t.1 (Array.replicate Γ.N []) = fols.getD t.1 (Array.replicate Γ.N []) :=
                   hgetD_app_lt _ _ _ t.1 (by omega)
                 have h2 : wVec (ws ++ [wCand]) t = wVec ws ⟨t.1, hlt⟩ := hgetD_app_lt _ _ _ t.1 hlt
                 rw [h1, h2]; exact hfols ⟨t.1, hlt⟩
               · have ht_eq : t.1 = ws.length :=
                   Nat.le_antisymm (Nat.lt_succ_iff.1 (Nat.lt_of_lt_of_eq t.2 (by simp))) (Nat.not_lt.1 hlt)
                 have h1 : (fols ++ [folS]).getD t.1 (Array.replicate Γ.N []) = folS := by rw [ht_eq, hwc, ← hfc, hgetD_app_eq]
                 have h2 : wVec (ws ++ [wCand]) t = wCand := by change (ws ++ [wCand]).getD t.1 0 = wCand; rw [ht_eq, hgetD_app_eq]
                 rw [h1, h2]; exact ⟨hfolS_sz, hfolS_spec⟩,
             fun S hS => hrem_sub S (List.mem_cons_of_mem _ hS), hcov', hsp'_nd, hsp'_iff,
             hv'_sz, hv'_iff, hp'_sz, hp'_par, hc'_sz, hcoords'⟩
          obtain ⟨bs, ca, wBas, hres, hrest⟩ := ih (chosen ++ [aCand]) (fols ++ [folS]) span' vis' par' coords' (ws ++ [wCand]) hG'
          refine ⟨bs, ca, wBas, ?_, hrest⟩
          rw [c2BuildCartesianCoords_greedy_step Γ rsArr src0 b m aCand rest chosen fols span vis parArr coords
            hcb haCand_len hnot_all_vis hfolS_eq hcsArr_eq hupd_eq]
          exact hres
  -- Initial `GoodState` at `aSpaces, [], [], [src0], initVis, initPar, initCoords, []`!
  let initVis := (Array.replicate Γ.N false).set! src0.1 true
  let initPar : Array (Option (Fin Γ.N × ℕ)) := Array.replicate Γ.N none
  let initCoords := (Array.replicate Γ.N ([] : List (Fin Γ.N))).set! src0.1 []
  have hinit_cov : Submodule.span K_q ({w | w ∈ ([] : List B)} ∪
      {w | ∃ S ∈ aSpaces, ∀ y, y ∈ S ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] w}) = ⊤ := by
    rw [eq_top_iff, ← pg.wb_span_top]
    refine Submodule.span_le.2 fun w hw => Submodule.subset_span (Or.inr ?_)
    obtain ⟨S, ⟨hS, hiff⟩, _⟩ := hrow0.2 w hw
    exact ⟨S, hS, hiff⟩
  have hinit_G : GoodState aSpaces [] [] [src0] initVis initPar initCoords [] :=
    ⟨rfl, Nat.zero_le b, rfl,
     (by haveI : IsEmpty (Fin ([] : List B).length) := ⟨fun i => Fin.elim0 i⟩; exact linearIndependent_empty_type),
     fun t => Fin.elim0 t,
     fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun _ h => h, hinit_cov,
     List.nodup_singleton src0,
     fun x => by
       simp only [List.mem_singleton, inSpan, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty]
       exact ⟨fun h => ⟨Fin.elim0, by rw [h, sub_self]⟩, fun ⟨_, h⟩ => τ.injective (sub_eq_zero.1 h)⟩,
     by simp [initVis],
     fun x => by
       rw [c2_array_getD_set! (Array.replicate Γ.N false) false Array.size_replicate src0 x true]
       simp only [List.mem_singleton]
       split_ifs with hxs
       · simp [hxs]
       · simp [hxs, Array.getD, x.2],
     by simp [initPar],
     fun idx hidx => by
       have h0 : idx = 0 := by simp at hidx; omega
       subst h0; exact Or.inl rfl,
     by simp [initCoords],
     fun x hx => by
       rw [List.mem_singleton.1 hx]
       have hget : initCoords.getD src0.1 [] = [] := by
         rw [c2_array_getD_set! (Array.replicate Γ.N ([] : List (Fin Γ.N))) [] Array.size_replicate src0 src0 []]
         simp
       simp [hget]⟩
  obtain ⟨bs, ca, wBas, hgreedy_eq, hind_b, hwb_b, hbs_len, hca_sz, hbs_spec, hca_spec⟩ :=
    hgreedy aSpaces [] [] [src0] initVis initPar initCoords [] hinit_G
  -- Verify `allIn = true` and `noDup = true`!
  have hallIn : ((List.finRange Γ.N).all fun x =>
      let cx := ca.getD x.1 []
      cx.length == b && (List.range b).all fun t => (bs.getD t []).any (· == cx.getD t src0)) = true := by
    refine List.all_eq_true.2 fun x _ => by
      rw [Bool.and_eq_true]
      exact ⟨beq_iff_eq.2 (hca_spec x).1,
        List.all_eq_true.2 fun t ht => List.any_eq_true.2 ⟨(ca.getD x.1 []).getD t src0,
          (hca_spec x).2.1 ⟨t, List.mem_range.1 ht⟩, beq_self_eq_true _⟩⟩
  have hnoDup : ((List.finRange Γ.N).all fun x =>
      ((List.finRange Γ.N).filter fun y => ca.getD y.1 [] == ca.getD x.1 []).length == 1) = true := by
    refine List.all_eq_true.2 fun x _ => beq_iff_eq.2 ?_
    have hfilt : (List.finRange Γ.N).filter (fun y => ca.getD y.1 [] == ca.getD x.1 []) = [x] := by
      have hnd := (List.nodup_finRange Γ.N).filter (fun y => ca.getD y.1 [] == ca.getD x.1 [])
      have hmem : ∀ y, y ∈ (List.finRange Γ.N).filter (fun y => ca.getD y.1 [] == ca.getD x.1 []) ↔ y = x := fun y => by
        rw [List.mem_filter]; simp only [List.mem_finRange, true_and, beq_iff_eq]
        refine ⟨fun heq => τ.injective ?_, fun h => h ▸ rfl⟩
        have h1 := (hca_spec y).2.2; have h2 := (hca_spec x).2.2
        rw [heq] at h1; exact sub_left_inj.1 (h1.trans h2.symm)
      cases hf : (List.finRange Γ.N).filter (fun y => ca.getD y.1 [] == ca.getD x.1 []) with
      | nil => exact absurd ((hmem x).2 rfl) (by rw [hf]; simp)
      | cons a tl =>
        have ha : a = x := (hmem a).1 (by rw [hf]; simp)
        cases tl with
        | nil => rw [ha]
        | cons b tl' =>
          have hb' : b = x := (hmem b).1 (by rw [hf]; simp)
          rw [hf] at hnd; exact absurd (by rw [ha, hb']; simp) (List.nodup_cons.1 hnd).1
    rw [hfilt]; rfl
  exact ⟨bs, ca, wBas, c2BuildCartesianCoords_of_greedy Γ rsArr src0 b m aSpaces hgreedy_eq hallIn hnoDup,
    hind_b, hwb_b, hbs_len, hca_sz, hbs_spec, hca_spec⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

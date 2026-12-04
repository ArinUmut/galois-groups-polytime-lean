import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompTrans

/-!
# Completeness of `c2BuildBasisFromPerms`, `okΓInv`, `okIrredG0`, and `c2CheckAGL`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial Pointwise
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-- The degree of a `GoodInput` polynomial over `ℤ` is positive (via reduction to `ℚ`). -/
private lemma c2Basis_natDegree_pos {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 0 < f.natDegree := by
  have hpos := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
  rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at hpos

/-- Exact completeness of `c2BuildBasisFromPerms`: if `cands` consists solely of nonzero true translations
`addV d` (`d ∈ V \ {0}`) and contains a `ZMod p`-spanning subset of `V = A ⊗_{K_q} B` (of `ZMod p`-dimension `e`),
then `c2BuildBasisFromPerms` succeeds and returns `(transGens, vecIdx, idxVec)` where every `t ∈ transGens` is
a true translation `addV d` and `vecIdx ∘ τ.symm (τ src0 + ·)` is a `ZMod p`-linear isomorphism `V ≃ₗ[ZMod p] (Fin e → ZMod p)`. -/
lemma c2BuildBasisFromPerms_complete {n p e : ℕ} [hp : Fact p.Prime] (hp2 : 2 ≤ p) (hn : n = p ^ e)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (hV_dim : Module.finrank (ZMod p) V = e)
    (τ : Fin n ≃ V) (src0 : Fin n) (cands : List (Perm (Fin n)))
    (honly : ∀ π ∈ cands, ∃ d : V, d ≠ 0 ∧ π = τ.trans ((Equiv.addRight d).trans τ.symm))
    (hspan : Submodule.span (ZMod p) {d : V | τ.trans ((Equiv.addRight d).trans τ.symm) ∈ cands} = ⊤) :
    ∃ (transGens : List (Perm (Fin n))) (vecIdx : Fin n → Fin e → ZMod p)
      (idxVec : (Fin e → ZMod p) → Fin n) (eV : V ≃ₗ[ZMod p] (Fin e → ZMod p)),
      c2BuildBasisFromPerms n p e hp2 hn src0 cands = some (transGens, vecIdx, idxVec) ∧
      (∀ t ∈ transGens, ∃ d : V, d ≠ 0 ∧ t = τ.trans ((Equiv.addRight d).trans τ.symm)) ∧
      (∀ x : Fin n, vecIdx x = eV (τ x - τ src0)) ∧
      (∀ v : Fin e → ZMod p, idxVec v = τ.symm (τ src0 + eV.symm v)) := by
  classical
  letI : NeZero p := ⟨hp.out.ne_zero⟩
  let addV (d : V) : Perm (Fin n) := τ.trans ((Equiv.addRight d).trans τ.symm)
  have haddV_mul : ∀ d₁ d₂ : V, addV d₁ * addV d₂ = addV (d₁ + d₂) := fun d₁ d₂ => by
    ext x; simp [addV, add_assoc, add_comm d₂ d₁]
  have haddV_one : addV 0 = 1 := by ext x; simp [addV]
  have haddV_pow : ∀ (d : V) (k : ℕ), addV d ^ k = addV ((k : ZMod p) • d) := fun d k => by
    induction k with
    | zero => simp [haddV_one]
    | succ k ih => rw [pow_succ, ih, haddV_mul, Nat.cast_succ, add_smul, one_smul]
  have haddV_ordP : ∀ d : V, d ≠ 0 → (addV d != 1 && (addV d ^ p == 1)) = true := fun d hd => by
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    refine ⟨fun h1 => hd (by
      have := congrArg (fun g : Perm (Fin n) => τ (g src0)) h1
      simpa [addV] using this), by rw [haddV_pow, ZMod.natCast_self, zero_smul, haddV_one]⟩
  let dVec (ds : List V) : Fin ds.length → V := fun i => ds.getD i.1 0
  let GoodG (rem chosen : List (Perm (Fin n))) (covered : List (Fin n)) (ds : List V) : Prop :=
    ds.length = chosen.length ∧ chosen.length ≤ e ∧
    (∀ i : Fin ds.length, chosen.getD i.1 1 = addV (dVec ds i)) ∧
    LinearIndependent (ZMod p) (dVec ds) ∧
    (∀ x : Fin n, x ∈ covered ↔ τ x - τ src0 ∈ Submodule.span (ZMod p) {d | d ∈ ds}) ∧
    (∀ π ∈ rem, ∃ d : V, d ≠ 0 ∧ π = addV d) ∧
    Submodule.span (ZMod p) ({d | d ∈ ds} ∪ {d : V | addV d ∈ rem}) = ⊤
  have hgreedy : ∀ (rem chosen : List (Perm (Fin n))) (covered : List (Fin n)) (ds : List V),
      GoodG rem chosen covered ds →
      ∃ dsEnd : List V,
        dsEnd.length = e ∧
        LinearIndependent (ZMod p) (dVec dsEnd) ∧
        c2BuildBasisFromPerms.greedy n p e src0 (fun t => t != 1 && (t ^ p == 1)) rem chosen covered =
          dsEnd.map addV := by
    intro rem; induction rem with
    | nil =>
      intro chosen covered ds ⟨hdc, _, hch, hind, _, _, hcov⟩
      have htop : Submodule.span (ZMod p) {d | d ∈ ds} = ⊤ := by simpa using hcov
      have hrange : Set.range (dVec ds) = {d | d ∈ ds} := by
        ext d; constructor
        · rintro ⟨i, rfl⟩; simp [dVec, List.getD_eq_getElem _ _ i.2]
        · intro hd; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
          exact ⟨⟨i, hi⟩, by simp [dVec, List.getD_eq_getElem _ _ hi]⟩
      have hlen : ds.length = e := by
        have h1 := finrank_span_eq_card hind
        rw [hrange, htop, finrank_top, hV_dim, Fintype.card_fin] at h1; exact h1.symm
      refine ⟨ds.reverse, by simp [hlen], ?_, ?_⟩
      · have hrev : dVec ds.reverse = fun i : Fin ds.reverse.length =>
            dVec ds ⟨ds.length - 1 - i.1, by have := i.2; simp at this; omega⟩ := funext fun i => by
          simp [dVec, List.getD_eq_getElem, List.getElem_reverse]
        rw [hrev]
        exact hind.comp _ fun a b h => Fin.ext (by
          have ha := a.2; have hb := b.2; simp at ha hb
          have := congrArg Fin.val h; dsimp at this; omega)
      · unfold c2BuildBasisFromPerms.greedy
        have hch_eq : chosen = ds.map addV := List.ext_getElem (by simp [hdc]) fun i hi _ => by
          rw [← List.getD_eq_getElem _ 1 hi, hch ⟨i, hdc.symm ▸ hi⟩, List.getElem_map]
          simp [dVec, List.getD_eq_getElem]
        rw [hch_eq, List.map_reverse]
    | cons π rest ih =>
      intro chosen covered ds ⟨hdc, hce, hch, hind, hcov_x, hrem, hcov_sp⟩
      by_cases hce_eq : chosen.length = e
      · have hlen : ds.length = e := hdc.trans hce_eq
        refine ⟨ds.reverse, by simp [hlen], ?_, ?_⟩
        · have hrev : dVec ds.reverse = fun i : Fin ds.reverse.length =>
              dVec ds ⟨ds.length - 1 - i.1, by have := i.2; simp at this; omega⟩ := funext fun i => by
            simp [dVec, List.getD_eq_getElem, List.getElem_reverse]
          rw [hrev]
          exact hind.comp _ fun a b h => Fin.ext (by
            have ha := a.2; have hb := b.2; simp at ha hb
            have := congrArg Fin.val h; dsimp at this; omega)
        · unfold c2BuildBasisFromPerms.greedy
          simp only [beq_iff_eq, hce_eq, ↓reduceIte]
          have hch_eq : chosen = ds.map addV := List.ext_getElem (by simp [hdc]) fun i hi _ => by
            rw [← List.getD_eq_getElem _ 1 hi, hch ⟨i, hdc.symm ▸ hi⟩, List.getElem_map]
            simp [dVec, List.getD_eq_getElem]
          rw [hch_eq, List.map_reverse]
      · obtain ⟨d, hd_nz, rfl⟩ := hrem π List.mem_cons_self
        have hord := haddV_ordP d hd_nz
        have hcomm : (chosen.all fun s => s * addV d == addV d * s) = true :=
          List.all_eq_true.2 fun s hs => by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hs
            rw [← List.getD_eq_getElem _ 1 hi, hch ⟨i, hdc.symm ▸ hi⟩]
            simp [haddV_mul, add_comm]
        by_cases hd_in : d ∈ Submodule.span (ZMod p) {v | v ∈ ds}
        · have hcov_hit : (covered.any (· == addV d src0)) = true :=
            List.any_eq_true.2 ⟨addV d src0, (hcov_x _).2 (by simpa [addV] using hd_in), beq_self_eq_true _⟩
          have hcov_sp' : Submodule.span (ZMod p) ({v | v ∈ ds} ∪ {v : V | addV v ∈ rest}) = ⊤ := by
            rw [← hcov_sp]; refine le_antisymm (Submodule.span_mono fun v hv => by
              rcases hv with h | h; exact Or.inl h; exact Or.inr (List.mem_cons_of_mem _ h)) (Submodule.span_le.2 fun v hv => ?_)
            rcases hv with h | h
            · exact Submodule.subset_span (Or.inl h)
            · rcases List.mem_cons.1 h with heq | hrest
              · have hvd : v = d := by
                  have := congrArg (fun g : Perm (Fin n) => τ (g src0) - τ src0) heq; simpa [addV] using this
                rw [hvd]; exact Submodule.span_mono Set.subset_union_left hd_in
              · exact Submodule.subset_span (Or.inr hrest)
          obtain ⟨dsEnd, h1, h2, h3⟩ := ih chosen covered ds
            ⟨hdc, hce, hch, hind, hcov_x, fun q hq => hrem q (List.mem_cons_of_mem _ hq), hcov_sp'⟩
          refine ⟨dsEnd, h1, h2, ?_⟩
          unfold c2BuildBasisFromPerms.greedy
          simp only [beq_iff_eq, hce_eq, ↓reduceIte, hord, hcomm, hcov_hit, Bool.not_true, Bool.false_or, Bool.or_true]
          exact h3
        · have hcov_miss : (covered.any (· == addV d src0)) = false := Bool.eq_false_iff.2 fun h => by
            obtain ⟨x, hx, hbe⟩ := List.any_eq_true.1 h
            rw [beq_iff_eq.1 hbe] at hx
            exact hd_in (by simpa [addV] using (hcov_x _).1 hx)
          have hind' : LinearIndependent (ZMod p) (dVec (d :: ds)) := by
            rw [Fintype.linearIndependent_iff]
            intro g hsum
            have hsplit : ∑ i : Fin (d :: ds).length, g i • dVec (d :: ds) i =
                g ⟨0, by simp⟩ • d + ∑ i : Fin ds.length, g ⟨i.1 + 1, by simp⟩ • dVec ds i := by
              show (∑ i : Fin (ds.length + 1), g i • dVec (d :: ds) i) =
                g ⟨0, by simp⟩ • d + ∑ i : Fin ds.length, g ⟨i.1 + 1, by simp⟩ • dVec ds i
              rw [Fin.sum_univ_succ]
              rfl
            rw [hsplit] at hsum
            have hg0 : g ⟨0, by simp⟩ = 0 := by
              by_contra h0
              apply hd_in
              have h1 : g ⟨0, by simp⟩ • d = -(∑ i : Fin ds.length, g ⟨i.1 + 1, by simp⟩ • dVec ds i) :=
                eq_neg_of_add_eq_zero_left hsum
              have h2 := congrArg ((g ⟨0, by simp⟩)⁻¹ • ·) h1
              rw [inv_smul_smul₀ h0] at h2; rw [h2]
              refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span (by simp [dVec, List.getD_eq_getElem _ _ i.2]))))
            rw [hg0, zero_smul, zero_add] at hsum
            have hrest0 := (Fintype.linearIndependent_iff.1 hind) (fun i => g ⟨i.1 + 1, by simp⟩) hsum
            intro i; cases hi : i.1 with
            | zero => exact (show i = ⟨0, by simp⟩ from Fin.ext hi) ▸ hg0
            | succ j =>
              have hj : j < ds.length := by have := i.2; simp at this; omega
              exact (show i = ⟨j + 1, by simp only [List.length_cons]; omega⟩ from Fin.ext hi) ▸ hrest0 ⟨j, hj⟩
          have hce' : (addV d :: chosen).length ≤ e := by
            have hle := hind'.fintype_card_le_finrank
            rw [Fintype.card_fin, hV_dim] at hle; simp only [List.length_cons] at hle ⊢; omega
          have hnewCov : ∀ x : Fin n, x ∈ ((List.range p).flatMap fun c => covered.map fun y => (addV d ^ c) y) ↔
              τ x - τ src0 ∈ Submodule.span (ZMod p) {v | v ∈ d :: ds} := fun x => by
            simp only [List.mem_flatMap, List.mem_range, List.mem_map]
            constructor
            · rintro ⟨c, _, y, hy, rfl⟩
              rw [haddV_pow]
              have h1 : τ (addV ((c : ZMod p) • d) y) - τ src0 = (c : ZMod p) • d + (τ y - τ src0) := by
                simp only [addV, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply]; abel
              rw [h1]
              exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
                (Submodule.span_mono (fun v hv => List.mem_cons_of_mem _ hv) ((hcov_x y).1 hy))
            · intro hx
              have hset : {v | v ∈ d :: ds} = insert d {v | v ∈ ds} := by ext v; simp
              rw [hset, Submodule.mem_span_insert] at hx
              obtain ⟨c, w, hw, hxw⟩ := hx
              let y := τ.symm (τ src0 + w)
              refine ⟨c.val, c.val_lt, y, (hcov_x y).2 (by simpa [y] using hw), ?_⟩
              rw [haddV_pow, ZMod.natCast_zmod_val]
              apply τ.injective; simp only [addV, y, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply]
              rw [eq_add_of_sub_eq' hxw]; abel
          have hcov_sp' : Submodule.span (ZMod p) ({v | v ∈ d :: ds} ∪ {v : V | addV v ∈ rest}) = ⊤ := by
            rw [← hcov_sp]; refine le_antisymm (Submodule.span_mono fun v hv => by
              rcases hv with h | h
              · rcases List.mem_cons.1 h with rfl | hds; exact Or.inr List.mem_cons_self; exact Or.inl hds
              · exact Or.inr (List.mem_cons_of_mem _ h)) (Submodule.span_le.2 fun v hv => ?_)
            rcases hv with h | h
            · exact Submodule.subset_span (Or.inl (List.mem_cons_of_mem _ h))
            · rcases List.mem_cons.1 h with heq | hrest
              · have hvd : v = d := by
                  have := congrArg (fun g : Perm (Fin n) => τ (g src0) - τ src0) heq; simpa [addV] using this
                rw [hvd]; exact Submodule.subset_span (Or.inl List.mem_cons_self)
              · exact Submodule.subset_span (Or.inr hrest)
          obtain ⟨dsEnd, h1, h2, h3⟩ := ih (addV d :: chosen)
            ((List.range p).flatMap fun c => covered.map fun y => (addV d ^ c) y) (d :: ds)
            ⟨by simp [hdc], hce', fun i => by
              cases hi : i.1 with
              | zero => simp [dVec, hi]
              | succ j =>
                have hj : j < ds.length := by have := i.2; simp at this; omega
                simpa [dVec, hi, List.getD_eq_getElem, hdc] using hch ⟨j, hj⟩,
             hind', hnewCov, fun q hq => hrem q (List.mem_cons_of_mem _ hq), hcov_sp'⟩
          refine ⟨dsEnd, h1, h2, ?_⟩
          unfold c2BuildBasisFromPerms.greedy
          simp only [beq_iff_eq, hce_eq, ↓reduceIte, hord, hcomm, hcov_miss, Bool.not_true, Bool.not_false,
            Bool.false_or, Bool.false_eq_true]
          exact h3
  haveI : IsEmpty (Fin ([] : List V).length) := ⟨fun i => absurd i.2 (by simp)⟩
  obtain ⟨dsEnd, hds_len, hds_ind, hbasis_eq⟩ := hgreedy cands [] [src0] []
    ⟨rfl, Nat.zero_le e, (fun i : Fin ([] : List V).length => absurd i.2 (by simp)), linearIndependent_empty_type,
     fun x => by simp [sub_eq_zero, τ.injective.eq_iff], honly, by simpa using hspan⟩
  let basVec : Fin e → V := fun i => dVec dsEnd ⟨i.1, hds_len.symm ▸ i.2⟩
  have hbas_ind : LinearIndependent (ZMod p) basVec :=
    hds_ind.comp (finCongr hds_len.symm) (finCongr hds_len.symm).injective
  have hbas_top : Submodule.span (ZMod p) (Set.range basVec) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hbas_ind, Fintype.card_fin, hV_dim])
  let bas : Module.Basis (Fin e) (ZMod p) V := Module.Basis.mk hbas_ind hbas_top.ge
  let eV : V ≃ₗ[ZMod p] (Fin e → ZMod p) := bas.equivFun
  have heV_symm : ∀ v : Fin e → ZMod p, eV.symm v = ∑ i : Fin e, v i • basVec i := fun v => by
    change bas.equivFun.symm v = _
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [bas, Module.Basis.coe_mk]
  let basis := dsEnd.map addV
  have heval_eq : ∀ v : Fin e → ZMod p,
      ((List.finRange e).foldl (fun (π : Perm (Fin n)) i => (basis.getD i.1 1 ^ (v i).val) * π) 1) src0 =
        τ.symm (τ src0 + eV.symm v) := fun v => by
    have hfold : ∀ (l : List (Fin e)) (d0 : V),
        l.foldl (fun (π : Perm (Fin n)) i => (basis.getD i.1 1 ^ (v i).val) * π) (addV d0) =
          addV (d0 + (l.map fun i => v i • basVec i).sum) := fun l => by
      induction l with
      | nil => intro d0; simp
      | cons i is ih =>
        intro d0
        have hi_lt : i.1 < basis.length := by simp [basis, hds_len]
        have hget : basis.getD i.1 1 = addV (basVec i) := by
          rw [List.getD_eq_getElem _ _ hi_lt, List.getElem_map]; simp [basVec, dVec, List.getD_eq_getElem, hds_len]
        simp only [List.foldl_cons, hget, haddV_pow, ZMod.natCast_zmod_val, haddV_mul, List.map_cons, List.sum_cons]
        rw [ih (v i • basVec i + d0)]; congr 1; abel
    have h1 := hfold (List.finRange e) 0
    rw [haddV_one, zero_add] at h1
    rw [h1, heV_symm v]
    have hsum : ((List.finRange e).map fun i => v i • basVec i).sum = ∑ i : Fin e, v i • basVec i :=
      (Fin.sum_univ_def _).symm
    rw [hsum]; simp [addV]
  let invArr : Array (Option (Fin e → ZMod p)) :=
    (List.finRange (p ^ e)).foldl (fun arr idx =>
      let v := (zvecEquivFin p e hp2).symm idx
      arr.set! (τ.symm (τ src0 + eV.symm v)).1 (some v)) (Array.replicate n none)
  have hinv_get : ∀ x : Fin n, invArr.getD x.1 none = some (eV (τ x - τ src0)) := by
    let step : Array (Option (Fin e → ZMod p)) → Fin (p ^ e) → Array (Option (Fin e → ZMod p)) :=
      fun arr idx => (let v := (zvecEquivFin p e hp2).symm idx
        arr.set! (τ.symm (τ src0 + eV.symm v)).1 (some v))
    have hinv : invArr = (List.finRange (p ^ e)).foldl step (Array.replicate n none) := rfl
    have hget_set : ∀ (arr : Array (Option (Fin e → ZMod p))), arr.size = n →
        ∀ (v : Fin e → ZMod p) (y : Fin n),
        (arr.set! (τ.symm (τ src0 + eV.symm v)).1 (some v)).getD y.1 none =
          if y = τ.symm (τ src0 + eV.symm v) then some v else arr.getD y.1 none := by
      intro arr hsz v y
      rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds]
      have hlt : (τ.symm (τ src0 + eV.symm v)).1 < arr.size := by rw [hsz]; exact (τ.symm _).2
      by_cases hy : y = τ.symm (τ src0 + eV.symm v)
      · subst hy
        rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using hlt), if_pos rfl]
        rfl
      · rw [Array.getElem?_setIfInBounds_ne (fun h => hy (Fin.ext h.symm)), if_neg hy]
        exact (Array.getD_eq_getD_getElem?).symm
    have hsize : ∀ (l : List (Fin (p ^ e))) (arr : Array (Option (Fin e → ZMod p))), arr.size = n →
        (l.foldl step arr).size = n := by
      intro l; induction l with
      | nil => intro arr h; exact h
      | cons idx rest ih =>
        intro arr h
        simp only [List.foldl_cons, step]
        exact ih _ (by rw [Array.size_set!, h])
    have hpres : ∀ (l : List (Fin (p ^ e))) (arr : Array (Option (Fin e → ZMod p))) (y : Fin n),
        arr.size = n → arr.getD y.1 none = some (eV (τ y - τ src0)) →
        (l.foldl step arr).getD y.1 none = some (eV (τ y - τ src0)) := by
      intro l; induction l with
      | nil => intro arr y _ h; exact h
      | cons idx rest ih =>
        intro arr y hsz hval
        simp only [List.foldl_cons, step]
        refine ih _ y (by rw [Array.size_set!]; exact hsz) ?_
        rw [hget_set arr hsz ((zvecEquivFin p e hp2).symm idx) y]
        by_cases hy : y = τ.symm (τ src0 + eV.symm ((zvecEquivFin p e hp2).symm idx))
        · rw [if_pos hy]
          have hv : eV (τ y - τ src0) = (zvecEquivFin p e hp2).symm idx := by
            rw [hy, Equiv.apply_symm_apply, add_sub_cancel_left, LinearEquiv.apply_symm_apply]
          rw [hv]
        · rw [if_neg hy]; exact hval
    intro x
    have hmem : zvecEquivFin p e hp2 (eV (τ x - τ src0)) ∈ List.finRange (p ^ e) := List.mem_finRange _
    obtain ⟨l₁, l₂, hl⟩ := List.mem_iff_append.1 hmem
    rw [hinv, hl, List.foldl_append]
    simp only [List.foldl_cons, step]
    have hpos : τ.symm (τ src0 + eV.symm ((zvecEquivFin p e hp2).symm
        (zvecEquivFin p e hp2 (eV (τ x - τ src0))))) = x := by
      rw [Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply, Equiv.symm_apply_eq]
      abel
    have hval : ((l₁.foldl step (Array.replicate n none)).set!
        (τ.symm (τ src0 + eV.symm ((zvecEquivFin p e hp2).symm
          (zvecEquivFin p e hp2 (eV (τ x - τ src0)))))).1
        (some ((zvecEquivFin p e hp2).symm (zvecEquivFin p e hp2 (eV (τ x - τ src0)))))).getD x.1 none =
        some (eV (τ x - τ src0)) := by
      rw [hget_set _ (hsize _ _ (by simp)) _ x, if_pos hpos.symm, Equiv.symm_apply_apply]
    exact hpres l₂ _ x (by rw [Array.size_set!]; exact hsize _ _ (by simp)) hval
  refine ⟨basis, fun x => eV (τ x - τ src0), fun v => τ.symm (τ src0 + eV.symm v), eV, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · unfold c2BuildBasisFromPerms
    dsimp only
    rw [hbasis_eq]
    have hblen : basis.length = e := by simp [basis, hds_len]
    rw [if_pos (beq_iff_eq.2 hblen)]
    have hfold_eq : ((List.finRange (p ^ e)).foldl (fun arr idx =>
        let v := (zvecEquivFin p e hp2).symm idx
        arr.set! (((List.finRange e).foldl (fun (π : Perm (Fin n)) i => (basis.getD i.1 1 ^ (v i).val) * π) 1) src0).1 (some v))
        (Array.replicate n none)) = invArr := by
      have hinv' : invArr = (List.finRange (p ^ e)).foldl (fun arr idx =>
          let v := (zvecEquivFin p e hp2).symm idx
          arr.set! (τ.symm (τ src0 + eV.symm v)).1 (some v)) (Array.replicate n none) := rfl
      rw [hinv']
      congr 1
      funext arr idx
      dsimp only
      rw [heval_eq]
    rw [hfold_eq]
    have hall_some : ((List.finRange n).all fun x => (invArr.getD x.1 none).isSome) = true :=
      List.all_eq_true.2 fun x _ => by rw [hinv_get x]; rfl
    rw [if_pos hall_some]
    have hvec_app : ∀ x : Fin n, (invArr.getD x.1 none).getD (fun _ => 0) = eV (τ x - τ src0) := fun x => by
      rw [hinv_get x]; rfl
    have hbasis_get : ∀ i : Fin e, basis.getD i.1 1 = (Option.map addV dsEnd[i.1]?).getD 1 := fun i => by
      simp [basis, List.getD_eq_getElem?_getD, List.getElem?_map]
    have hok1 : ((List.finRange n).all fun x => τ.symm (τ src0 + eV.symm (eV (τ x - τ src0))) == x) = true :=
      List.all_eq_true.2 fun x _ => beq_iff_eq.2 (by simp)
    have hok2 : ((List.finRange (p ^ e)).all fun idx =>
        let v := (zvecEquivFin p e hp2).symm idx
        (List.finRange e).all fun j => eV (τ (τ.symm (τ src0 + eV.symm v)) - τ src0) j == v j) = true :=
      List.all_eq_true.2 fun idx _ => List.all_eq_true.2 fun j _ => beq_iff_eq.2 (by simp)
    have hok3 : (τ.symm (τ src0 + eV.symm 0) == src0 && (List.finRange e).all fun j => eV (τ src0 - τ src0) j == 0) = true := by
      simp
    have hok4 : ((List.finRange e).all fun i =>
        let ti := basis.getD i.1 1
        (List.finRange n).all fun x => (List.finRange e).all fun j =>
          eV (τ (ti x) - τ src0) j == eV (τ x - τ src0) j + if j == i then (1 : ZMod p) else 0) = true :=
      List.all_eq_true.2 fun i _ => List.all_eq_true.2 fun x _ => List.all_eq_true.2 fun j _ => beq_iff_eq.2 (by
        have hi_lt : i.1 < basis.length := by rw [hblen]; exact i.2
        have hget : basis.getD i.1 1 = addV (basVec i) := by
          rw [List.getD_eq_getElem _ _ hi_lt, List.getElem_map]; simp [basVec, dVec, List.getD_eq_getElem, hds_len]
        rw [hget]
        have h1 : τ (addV (basVec i) x) - τ src0 = (τ x - τ src0) + basVec i := by
          simp only [addV, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply]; abel
        rw [h1, map_add, Pi.add_apply]
        have hbi : eV (basVec i) = Pi.single i (1 : ZMod p) := by
          have hcoe : bas i = basVec i := by simp [bas, Module.Basis.coe_mk]
          rw [← hcoe]
          ext k; simp [eV, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
        rw [hbi, Pi.single_apply]
        by_cases hji : j = i
        · subst hji; simp
        · have hbe : (j == i) = false := beq_false_of_ne hji
          simp [hji, hbe])
    have hidx' : ∀ v : Fin e → ZMod p,
        ((List.finRange e).foldl (fun (π : Perm (Fin n)) i =>
          ((List.map addV dsEnd).getD i.1 1 ^ (v i).val) * π) 1) src0 = τ.symm (τ src0 + eV.symm v) := by
      intro v
      have h1 := heval_eq v
      simpa [basis] using h1
    simp only [basis, hvec_app, hidx', hok1, hok2, hok3, hok4]
    simp
  · intro t ht
    rcases List.mem_map.1 ht with ⟨d, hd, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
    have hne : dsEnd[i] ≠ 0 := by
      have := hds_ind.ne_zero ⟨i, hi⟩; simpa [dVec, List.getD_eq_getElem _ _ hi] using this
    exact ⟨dsEnd[i], hne, rfl⟩

/-- Completeness of `okΓInv`, `okIrredG0`, and `c2CheckAGL` under `IsPrimitiveGal f` and affine action of `GalLab f ℓ`. -/
lemma c2_okΓInv_okIrredG0_checkAGL_complete {n p e : ℕ} [hp : Fact p.Prime]
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {O : GOracle} {ℓ : Labelling f}
    (hO : Level0Spec O) (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hfn : f.natDegree = n)
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hzero : vecIdx (⟨0, by rw [← hfn]; exact c2Basis_natDegree_pos hg⟩ : Fin n) = 0)
    {transGens : List (Perm (Fin n))}
    (htrans_in : ∀ t ∈ transGens, (finCongr hfn.symm).permCongr t ∈ GalLab f ℓ)
    (hG_aff : ∀ g ∈ GalLab f ℓ, ∃ (L : (Fin e → ZMod p) →ₗ[ZMod p] (Fin e → ZMod p)) (c : Fin e → ZMod p),
      ∀ x : Fin n, vecIdx (Fin.cast hfn (g (Fin.cast hfn.symm x))) = L (vecIdx x) + c)
    (hV_in : ∀ v : Fin e → ZMod p, (finCongr hfn.symm).permCongr
      { toFun := fun x => idxVec (vecIdx x + v), invFun := fun x => idxVec (vecIdx x - v),
        left_inv := fun x => by simp [hiv, hvi], right_inv := fun x => by simp [hiv, hvi] } ∈ GalLab f ℓ) :
    let graphs := (symOrbitalGraphsP f a).run O
    let orb3 := ((tupleOrbBoundedP f a 3 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)
    let orb4? := if p == 2 then some (((tupleOrbBoundedP f a 4 (by decide)).run O).map (·.map fun t => t.trans (finCongr hfn).toEmbedding)) else none
    let src0 : Fin n := ⟨0, by rw [← hfn]; exact c2Basis_natDegree_pos hg⟩
    (graphs.all fun Γ' =>
      if hN' : Γ'.N = n then
        transGens.all fun t => (List.finRange n).all fun x => (List.finRange n).all fun y =>
          Γ'.adj (Fin.cast hN'.symm x) (Fin.cast hN'.symm y) ==
            Γ'.adj (Fin.cast hN'.symm (t x)) (Fin.cast hN'.symm (t y))
      else false) = true ∧
    (graphs.all fun Γ' =>
      if hN' : Γ'.N = n then
        let nbrs := c2Nbrs Γ' (Fin.cast hN'.symm src0)
        nbrs.isEmpty || (c2NullspaceZMod p e (nbrs.map fun u => vecIdx (Fin.cast hN' u))).isEmpty
      else false) = true ∧
    c2CheckAGL n p e vecIdx orb3 orb4? = true := by
  classical
  let graphs := (symOrbitalGraphsP f a).run O
  let src0 : Fin n := ⟨0, by rw [← hfn]; exact c2Basis_natDegree_pos hg⟩
  have hgs := symOrbitalGraphsP_spec hO hg
  have hprim_gal : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `okΓInv = true`
    refine List.all_eq_true.2 fun Γ' hΓ' => ?_
    obtain ⟨hN0, hsymm, hirr, hinv, _⟩ := hgs.1 Γ' hΓ'
    have hN' : Γ'.N = n := hN0.trans hfn
    rw [dite_cond_eq_true (eq_true hN')]
    refine List.all_eq_true.2 fun t ht => List.all_eq_true.2 fun x _ => List.all_eq_true.2 fun y _ => beq_iff_eq.2 ?_
    have hadj_iff : ∀ a b : Fin Γ'.N, Γ'.toGraph.Adj a b ↔ Γ'.adj a b = true := fun a b => by
      simp only [GraphData.toGraph, SimpleGraph.fromRel_adj, hsymm b a, or_self]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨(fun heq => by subst heq; rw [hirr] at h; cases h), h⟩
    have h1 := hinv ((finCongr hfn.symm).permCongr t) (htrans_in t ht) (Fin.cast hfn.symm x) (Fin.cast hfn.symm y)
    have hcast : ∀ z : Fin n, finCongr hN0.symm (Fin.cast hfn.symm z) = Fin.cast hN'.symm z := fun _ => Fin.ext rfl
    have hact : ∀ z : Fin n, ((finCongr hfn.symm).permCongr t) (Fin.cast hfn.symm z) = Fin.cast hfn.symm (t z) := fun _ => by
      simp [Equiv.permCongr_apply]
    rw [hact x, hact y, hcast, hcast, hcast, hcast, hadj_iff, hadj_iff] at h1
    exact Bool.eq_iff_iff.2 h1.symm
  · -- 2. `okIrredG0 = true`
    refine List.all_eq_true.2 fun Γ' hΓ' => ?_
    obtain ⟨hN0, hsymm, hirr, hinv, _⟩ := hgs.1 Γ' hΓ'
    have hN' : Γ'.N = n := hN0.trans hfn
    rw [dite_cond_eq_true (eq_true hN')]
    set nbrs := c2Nbrs Γ' (Fin.cast hN'.symm src0)
    by_cases hemp : nbrs.isEmpty = true
    · simp [hemp]
    · simp only [hemp, Bool.false_or]
      obtain ⟨u0, hu0⟩ : ∃ u0, u0 ∈ nbrs := by cases hn0 : nbrs with | nil => simp [hn0] at hemp | cons u _ => exact ⟨u, by simp⟩
      have hu0_adj : c2Adj Γ' (Fin.cast hN'.symm src0) u0 = true := (List.mem_filter.1 hu0).2
      have hu0_ne : Fin.cast hN' u0 ≠ src0 := fun h => by
        have h1 : u0 = Fin.cast hN'.symm src0 := Fin.ext (by simpa using congrArg Fin.val h)
        rw [h1] at hu0_adj
        simp only [c2Adj, bne_self_eq_false, Bool.false_and] at hu0_adj; cases hu0_adj
      let U : Submodule (ZMod p) (Fin e → ZMod p) :=
        Submodule.span (ZMod p) (Set.range fun u : {u // u ∈ nbrs} => vecIdx (Fin.cast hN' u.1))
      let S : Set (Fin f.natDegree) := {x | vecIdx (Fin.cast hfn x) ∈ U}
      have hS_block : MulAction.IsBlock (GalLab f ℓ) S := by
        rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
        intro g
        obtain ⟨L, c, hgL⟩ := hG_aff g.1 g.2
        by_cases hdisj : Disjoint (g • S) S
        · exact Or.inr hdisj
        · left
          rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨y, ⟨x, hxS, rfl⟩, hyS⟩ := hdisj
          have hgx_y : vecIdx (Fin.cast hfn (g.1 x)) = L (vecIdx (Fin.cast hfn x)) + c := by
            have := hgL (Fin.cast hfn x); simpa using this
          let τmc : Perm (Fin n) :=
            { toFun := fun z => idxVec (vecIdx z - c), invFun := fun z => idxVec (vecIdx z + c),
              left_inv := fun z => by simp [hiv, hvi], right_inv := fun z => by simp [hiv, hvi] }
          have hτmc_mem : (finCongr hfn.symm).permCongr τmc ∈ GalLab f ℓ := by
            have h := hV_in (-c)
            convert h using 1; ext z; simp [τmc, Equiv.permCongr_apply, sub_eq_add_neg]
          let g0 : Perm (Fin f.natDegree) := (finCongr hfn.symm).permCongr τmc * g.1
          have hg0_mem : g0 ∈ GalLab f ℓ := Subgroup.mul_mem _ hτmc_mem g.2
          have hg0_act : ∀ z : Fin n, vecIdx (Fin.cast hfn (g0 (Fin.cast hfn.symm z))) = L (vecIdx z) := fun z => by
            simp only [g0, Perm.mul_apply, Equiv.permCongr_apply, τmc, Equiv.coe_fn_mk, finCongr_symm, finCongr_apply]
            have := hgL z
            have h1 : Fin.cast hfn (Fin.cast hfn.symm (idxVec (vecIdx (Fin.cast hfn (g.1 (Fin.cast hfn.symm z))) - c))) =
                idxVec (vecIdx (Fin.cast hfn (g.1 (Fin.cast hfn.symm z))) - c) := Fin.ext rfl
            rw [h1, hiv, this, add_sub_cancel_right]
          have hg0_fix : g0 (Fin.cast hfn.symm src0) = Fin.cast hfn.symm src0 := by
            apply Fin.ext; have h1 := hg0_act src0; rw [hzero, map_zero] at h1
            have h2 := congrArg idxVec h1; rw [hvi, ← hzero, hvi] at h2
            simpa [src0] using congrArg Fin.val h2
          have hLU : ∀ w ∈ U, L w ∈ U := fun w hw => by
            refine Submodule.span_induction (p := fun w _ => L w ∈ U) (fun w hw' => ?_)
              (by simp) (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
              (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hw
            rcases hw' with ⟨⟨u, hu⟩, rfl⟩
            have hu_adj : c2Adj Γ' (Fin.cast hN'.symm src0) u = true := (List.mem_filter.1 hu).2
            have hadj_g : ∀ a b : Fin Γ'.N, c2Adj Γ' a b = true ↔ Γ'.toGraph.Adj a b := fun a b => by
              simp only [c2Adj, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, GraphData.toGraph, SimpleGraph.fromRel_adj]
            have hcast0 : Fin.cast hN'.symm src0 = finCongr hN0.symm (Fin.cast hfn.symm src0) := Fin.ext rfl
            have hcastu : u = finCongr hN0.symm (Fin.cast hN0 u) := Fin.ext rfl
            let u' : Fin Γ'.N := finCongr hN0.symm (g0 (Fin.cast hN0 u))
            have hgu_adj : c2Adj Γ' (Fin.cast hN'.symm src0) u' = true := by
              rw [hadj_g, hcast0, ← hg0_fix, hinv g0 hg0_mem (Fin.cast hfn.symm src0) (Fin.cast hN0 u)]
              rw [← hadj_g, ← hcast0, ← hcastu]; exact hu_adj
            have hu'_mem : u' ∈ nbrs := List.mem_filter.2 ⟨List.mem_finRange u', hgu_adj⟩
            have hLu : L (vecIdx (Fin.cast hN' u)) = vecIdx (Fin.cast hN' u') := by
              rw [← hg0_act (Fin.cast hN' u)]; congr 2
            rw [hLu]; exact Submodule.subset_span ⟨⟨u', hu'_mem⟩, rfl⟩
          have hcU : c ∈ U := by
            have h1 : L (vecIdx (Fin.cast hfn x)) + c ∈ U := by rw [← hgx_y]; exact hyS
            have h2 : L (vecIdx (Fin.cast hfn x)) ∈ U := hLU _ hxS
            simpa using Submodule.sub_mem U h1 h2
          have hsub : g • S ⊆ S := by
            rintro _ ⟨z, hz, rfl⟩
            show vecIdx (Fin.cast hfn (g.1 z)) ∈ U
            have h1 := hgL (Fin.cast hfn z)
            have h2 : Fin.cast hfn.symm (Fin.cast hfn z) = z := Fin.ext rfl
            rw [h2] at h1; rw [h1]
            exact Submodule.add_mem U (hLU _ hz) hcU
          exact Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_smul_set])
      have hU_top : U = ⊤ := by
        rcases hprim_gal.isTrivialBlock_of_isBlock hS_block with hsub | huniv
        · exfalso
          have h0_in : Fin.cast hfn.symm src0 ∈ S := by
            change vecIdx (Fin.cast hfn (Fin.cast hfn.symm src0)) ∈ U
            rw [show Fin.cast hfn (Fin.cast hfn.symm src0) = src0 from Fin.ext rfl, hzero]; exact Submodule.zero_mem U
          have hu_in : Fin.cast hfn.symm (Fin.cast hN' u0) ∈ S := by
            change vecIdx (Fin.cast hfn (Fin.cast hfn.symm (Fin.cast hN' u0))) ∈ U
            rw [show Fin.cast hfn (Fin.cast hfn.symm (Fin.cast hN' u0)) = Fin.cast hN' u0 from Fin.ext rfl]
            exact Submodule.subset_span ⟨⟨u0, hu0⟩, rfl⟩
          have heq := hsub hu_in h0_in
          exact hu0_ne (Fin.ext (by simpa using congrArg Fin.val heq))
        · rw [eq_top_iff]; intro v _
          have hv_in : Fin.cast hfn.symm (idxVec v) ∈ S := huniv ▸ Set.mem_univ _
          change vecIdx (Fin.cast hfn (Fin.cast hfn.symm (idxVec v))) ∈ U at hv_in
          rwa [show Fin.cast hfn (Fin.cast hfn.symm (idxVec v)) = idxVec v from Fin.ext rfl, hiv] at hv_in
      cases hns : c2NullspaceZMod p e (nbrs.map fun u => vecIdx (Fin.cast hN' u)) with
      | nil => rfl
      | cons w ws =>
        exfalso
        have hw_mem : w ∈ c2NullspaceZMod p e (nbrs.map fun u => vecIdx (Fin.cast hN' u)) := by rw [hns]; simp
        have hw_nz : w ≠ 0 := by
          intro h0
          have hmem' := hw_mem
          rw [c2NullspaceZMod] at hmem'
          simp only [List.mem_map] at hmem'
          obtain ⟨fc, hfc, hfc_eq⟩ := hmem'
          have h1 : w fc = 1 := by rw [← hfc_eq]; simp
          rw [h0] at h1
          simpa using h1
        have hw_orth : ∀ u ∈ nbrs, ∑ j : Fin e, vecIdx (Fin.cast hN' u) j * w j = 0 := fun u hu =>
          c2NullspaceZMod_mem_orth _ hw_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩)
        have hw_all : ∀ v : Fin e → ZMod p, ∑ j : Fin e, v j * w j = 0 := fun v => by
          have hv : v ∈ U := hU_top.symm ▸ Submodule.mem_top
          refine Submodule.span_induction (p := fun v _ => ∑ j : Fin e, v j * w j = 0)
            (fun v hv' => by rcases hv' with ⟨⟨u, hu⟩, rfl⟩; exact hw_orth u hu)
            (by simp) (fun a b _ _ ha hb => by simp [add_mul, Finset.sum_add_distrib, ha, hb])
            (fun r a _ ha => by simp [mul_assoc, ← Finset.mul_sum, ha]) hv
        apply hw_nz; funext j
        have := hw_all (Pi.single j 1)
        simpa [Pi.single_apply] using this
  · -- 3. `c2CheckAGL = true`
    unfold c2CheckAGL
    by_cases hp3 : 3 ≤ p
    · rw [if_pos hp3]
      have horb3 := tupleOrbBoundedP_spec hO hg 3 (by decide)
      refine List.all_eq_true.2 fun B hB => ?_
      cases B with
      | nil => rfl
      | cons t0 rest =>
        refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
        rcases List.mem_map.1 hB with ⟨B0, hB0, hBeq⟩
        have ht0_in : t0 ∈ t0 :: rest := List.mem_cons_self
        rw [← hBeq] at ht0_in ht
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 ht0_in
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        obtain ⟨g, hg_mem, hgu⟩ := (horb3.2 u0 u).1 ⟨B0, hB0, hu0, hu⟩
        obtain ⟨L, c, hgL⟩ := hG_aff g hg_mem
        have hstep : ∀ i : Fin 3, vecIdx (Fin.cast hfn (u i)) = L (vecIdx (Fin.cast hfn (u0 i))) + c := fun i => by
          have h1 := hgL (Fin.cast hfn (u0 i))
          have h2 : g (Fin.cast hfn.symm (Fin.cast hfn (u0 i))) = u i := by
            have := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e i) hgu; simpa using this
          rw [h2] at h1; exact h1
        have hL_inj : Function.Injective L := fun v1 v2 hv => by
          have h1 := hgL (idxVec v1); have h2 := hgL (idxVec v2)
          rw [hiv v1] at h1; rw [hiv v2] at h2; rw [hv] at h1
          have h3 : Fin.cast hfn (g (Fin.cast hfn.symm (idxVec v1))) =
              Fin.cast hfn (g (Fin.cast hfn.symm (idxVec v2))) := by
            have := congrArg idxVec (h1.trans h2.symm)
            simpa [hvi] using this
          have h4 : g (Fin.cast hfn.symm (idxVec v1)) = g (Fin.cast hfn.symm (idxVec v2)) :=
            (Fin.cast_inj hfn).1 h3
          have h5 : Fin.cast hfn.symm (idxVec v1) = Fin.cast hfn.symm (idxVec v2) := g.injective h4
          have h6 : idxVec v1 = idxVec v2 := by
            have := congrArg (Fin.cast hfn) h5
            simpa using this
          have h7 := congrArg vecIdx h6
          simpa [hiv] using h7
        have heq_iff : (∀ i : Fin e, vecIdx (Fin.cast hfn (u 0)) i + vecIdx (Fin.cast hfn (u 1)) i =
              (2 : ZMod p) * vecIdx (Fin.cast hfn (u 2)) i) ↔
            (∀ i : Fin e, vecIdx (Fin.cast hfn (u0 0)) i + vecIdx (Fin.cast hfn (u0 1)) i =
              (2 : ZMod p) * vecIdx (Fin.cast hfn (u0 2)) i) := by
          have hL_eq : vecIdx (Fin.cast hfn (u 0)) + vecIdx (Fin.cast hfn (u 1)) - (2 : ZMod p) • vecIdx (Fin.cast hfn (u 2)) =
              L (vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) - (2 : ZMod p) • vecIdx (Fin.cast hfn (u0 2))) := by
            rw [hstep 0, hstep 1, hstep 2, map_sub, map_add, map_smul, smul_add, two_smul]; module
          constructor
          · intro h i
            have h0 : L (vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) - (2 : ZMod p) • vecIdx (Fin.cast hfn (u0 2))) = 0 := by
              rw [← hL_eq]; funext j; simpa [sub_eq_zero] using h j
            have h1 := congrFun (hL_inj (h0.trans (map_zero L).symm)) i
            simpa [sub_eq_zero] using h1
          · intro h i
            have h0 : vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) - (2 : ZMod p) • vecIdx (Fin.cast hfn (u0 2)) = 0 := by
              funext j; simpa [sub_eq_zero] using h j
            have h1 := congrFun (by rw [hL_eq, h0, map_zero] : vecIdx (Fin.cast hfn (u 0)) + vecIdx (Fin.cast hfn (u 1)) - (2 : ZMod p) • vecIdx (Fin.cast hfn (u 2)) = 0) i
            simpa [sub_eq_zero] using h1
        apply Bool.eq_iff_iff.2
        simpa only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, finCongr_apply] using heq_iff
    · rw [if_neg hp3]
      have hp2 : p = 2 := by have := hp.out.two_le; omega
      simp only [hp2, beq_self_eq_true, ↓reduceIte]
      have horb4 := tupleOrbBoundedP_spec hO hg 4 (by decide)
      refine List.all_eq_true.2 fun B hB => ?_
      cases B with
      | nil => rfl
      | cons t0 rest =>
        refine List.all_eq_true.2 fun t ht => beq_iff_eq.2 ?_
        rcases List.mem_map.1 hB with ⟨B0, hB0, hBeq⟩
        have ht0_in : t0 ∈ t0 :: rest := List.mem_cons_self
        rw [← hBeq] at ht0_in ht
        obtain ⟨u0, hu0, rfl⟩ := List.mem_map.1 ht0_in
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        obtain ⟨g, hg_mem, hgu⟩ := (horb4.2 u0 u).1 ⟨B0, hB0, hu0, hu⟩
        obtain ⟨L, c, hgL⟩ := hG_aff g hg_mem
        have hstep : ∀ i : Fin 4, vecIdx (Fin.cast hfn (u i)) = L (vecIdx (Fin.cast hfn (u0 i))) + c := fun i => by
          have h1 := hgL (Fin.cast hfn (u0 i))
          have h2 : g (Fin.cast hfn.symm (Fin.cast hfn (u0 i))) = u i := by
            have := congrArg (fun e : Fin 4 ↪ Fin f.natDegree => e i) hgu; simpa using this
          rw [h2] at h1; exact h1
        have hL_inj : Function.Injective L := fun v1 v2 hv => by
          have h1 := hgL (idxVec v1); have h2 := hgL (idxVec v2)
          rw [hiv v1] at h1; rw [hiv v2] at h2; rw [hv] at h1
          have h3 : Fin.cast hfn (g (Fin.cast hfn.symm (idxVec v1))) =
              Fin.cast hfn (g (Fin.cast hfn.symm (idxVec v2))) := by
            have := congrArg idxVec (h1.trans h2.symm)
            simpa [hvi] using this
          have h4 : g (Fin.cast hfn.symm (idxVec v1)) = g (Fin.cast hfn.symm (idxVec v2)) :=
            (Fin.cast_inj hfn).1 h3
          have h5 : Fin.cast hfn.symm (idxVec v1) = Fin.cast hfn.symm (idxVec v2) := g.injective h4
          have h6 : idxVec v1 = idxVec v2 := by
            have := congrArg (Fin.cast hfn) h5
            simpa using this
          have h7 := congrArg vecIdx h6
          simpa [hiv] using h7
        have h4c : c + c + c + c = 0 := by
          funext j
          have h2 : (2 : ZMod p) = 0 := by
            have h : ((2 : ℕ) : ZMod p) = ((p : ℕ) : ZMod p) := by
              congr 1; exact hp2.symm
            show ((2 : ℕ) : ZMod p) = 0
            rw [h, ZMod.natCast_self]
          calc c j + c j + c j + c j = (2 : ZMod p) * (c j + c j) := by ring
            _ = 0 := by rw [h2, zero_mul]
        have hL_eq : vecIdx (Fin.cast hfn (u 0)) + vecIdx (Fin.cast hfn (u 1)) +
              vecIdx (Fin.cast hfn (u 2)) + vecIdx (Fin.cast hfn (u 3)) =
            L (vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) +
              vecIdx (Fin.cast hfn (u0 2)) + vecIdx (Fin.cast hfn (u0 3))) := by
          rw [hstep 0, hstep 1, hstep 2, hstep 3, map_add, map_add, map_add]
          have hrearr : (L (vecIdx (Fin.cast hfn (u0 0))) + c) + (L (vecIdx (Fin.cast hfn (u0 1))) + c) +
              (L (vecIdx (Fin.cast hfn (u0 2))) + c) + (L (vecIdx (Fin.cast hfn (u0 3))) + c) =
              (L (vecIdx (Fin.cast hfn (u0 0))) + L (vecIdx (Fin.cast hfn (u0 1))) +
                L (vecIdx (Fin.cast hfn (u0 2))) + L (vecIdx (Fin.cast hfn (u0 3)))) + (c + c + c + c) := by abel
          rw [hrearr, h4c, add_zero]
        have heq_iff : (∀ i : Fin e, vecIdx (Fin.cast hfn (u 0)) i + vecIdx (Fin.cast hfn (u 1)) i +
              vecIdx (Fin.cast hfn (u 2)) i + vecIdx (Fin.cast hfn (u 3)) i = 0) ↔
            (∀ i : Fin e, vecIdx (Fin.cast hfn (u0 0)) i + vecIdx (Fin.cast hfn (u0 1)) i +
              vecIdx (Fin.cast hfn (u0 2)) i + vecIdx (Fin.cast hfn (u0 3)) i = 0) := by
          constructor
          · intro h i
            have h0 : L (vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) +
                vecIdx (Fin.cast hfn (u0 2)) + vecIdx (Fin.cast hfn (u0 3))) = 0 := by
              rw [← hL_eq]; funext j; exact h j
            exact congrFun (hL_inj (h0.trans (map_zero L).symm)) i
          · intro h i
            have h0 : vecIdx (Fin.cast hfn (u0 0)) + vecIdx (Fin.cast hfn (u0 1)) +
                vecIdx (Fin.cast hfn (u0 2)) + vecIdx (Fin.cast hfn (u0 3)) = 0 := funext h
            have h1 : vecIdx (Fin.cast hfn (u 0)) + vecIdx (Fin.cast hfn (u 1)) +
                vecIdx (Fin.cast hfn (u 2)) + vecIdx (Fin.cast hfn (u 3)) = 0 := by
              rw [hL_eq, h0, map_zero]
            exact congrFun h1 i
        apply Bool.eq_iff_iff.2
        simpa only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, finCongr_apply] using heq_iff

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

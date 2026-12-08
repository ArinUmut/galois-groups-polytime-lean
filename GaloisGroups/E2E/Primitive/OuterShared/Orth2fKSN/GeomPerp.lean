import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomETheta
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Induction
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.EntryBounds

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Hyperbolic Perp Subinput
(`OuterShared.Orth2fKSN.GeomPerp`)

Proves `findHyperbolicPairs_head_spec`, `f2qVPerpBasis_spec`, `f2qVPerpEquiv`,
`inducedHyperbolicSubInput_Q_eq`, `inducedHyperbolicSubInput_valid`, and `sPrimeIndices_spec`
establishing validity of the induced `m₀ - 1` geometric input on `V' = ⟨e₁, f₁⟩^⊥`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. Hyperbolic Pair Extraction & `inducedHyperbolicSubInput` Validity -/

section HyperbolicSubInput

theorem findHyperbolicPairs_head_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    ∃ (ie jf : ℕ) (rest : List (ℕ × ℕ)) (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length),
      findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ = (ie, jf) :: rest ∧
        ie ≠ jf ∧
        evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero := by
  have hne := hv.findHyperbolicPairs_nonempty
  cases hfp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
  | nil => exact absurd hfp hne
  | cons p rest =>
    rcases p with ⟨ie, jf⟩
    have hm : inp.m₀ = (inp.m₀ - 1) + 1 := by have := hv.hm_ge2; omega
    have hfp' : findHyperbolicPairsAux inp.ops inp.qMat inp.sReps ((inp.m₀ - 1) + 1) [] =
        (ie, jf) :: rest := by
      rw [← hfp]; unfold findHyperbolicPairs; rw [← hm]
    dsimp only [findHyperbolicPairsAux] at hfp'
    simp only [List.all_nil, List.filter_true] at hfp'
    split at hfp'
    · simp at hfp'
    · rename_i hfs
      simp only [List.cons.injEq, Prod.mk.injEq] at hfp'
      rcases hfp' with ⟨⟨hie_eq, hjf_eq⟩, _⟩
      obtain ⟨i, hi_mem, hi_eq⟩ := List.exists_of_findSome?_eq_some hfs
      rw [List.mem_range] at hi_mem
      split at hi_eq
      · rename_i j hfj
        simp only [Option.some.injEq, Prod.mk.injEq] at hi_eq
        rcases hi_eq with ⟨hi_eq', hj_eq'⟩
        have hie' : i = ie := hi_eq'.trans hie_eq
        have hjf' : j = jf := hj_eq'.trans hjf_eq
        subst hie'; subst hjf'
        have hj_mem := List.mem_of_find?_eq_some hfj
        rw [List.mem_range] at hj_mem
        have hj_pred := List.find?_some hfj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_pred
        refine ⟨i, j, rest, hi_mem, hj_mem, rfl, hj_pred.1, ?_⟩
        rw [List.getD_eq_getElem _ _ hi_mem, List.getD_eq_getElem _ _ hj_mem] at hj_pred
        exact hj_pred.2
      · simp at hi_eq

def vecToCarrier {n q : ℕ} (v : Fin n → Fin q) (ops : F2qOps q) :
    Fin n → F2qCarrier ops := fun i => ⟨v i⟩

theorem vecToCarrier_f2qVecAdd {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (u v : Fin n → Fin q) :
    vecToCarrier (f2qVecAdd ops u v) ops = vecToCarrier u ops + vecToCarrier v ops := by
  funext i; exact (f2q_add_def' h hF (u i) (v i)).symm

theorem vecToCarrier_f2qVecScale {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (c : Fin q) (v : Fin n → Fin q) :
    vecToCarrier (f2qVecScale ops c v) ops =
      (F2qCarrier.mk c : F2qCarrier ops) • vecToCarrier v ops := by
  funext i; exact (f2q_mul_def' h hF c (v i)).symm

theorem f2qOps_inv_eq {q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    {c : Fin q} (hc : c ≠ ops.zero) :
    (F2qCarrier.mk (ops.inv c) : F2qCarrier ops) = (F2qCarrier.mk c : F2qCarrier ops)⁻¹ := by
  subst hF; change _ = (⟨if c = ops.zero then ops.zero else ops.inv c⟩ : F2qCarrier ops); simp [hc]

private theorem vecToCarrier_f2qProjPerp {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (h : checkF2qOps ops = true) [instF : Field (F2qCarrier ops)]
    (hF : instF = F2qOps.toField ops h) [CharP (F2qCarrier ops) 2]
    (e f : Fin n → Fin q) (hBef : evalPolarF2q ops qMat e f ≠ ops.zero)
    (x : Fin n → Fin q) :
    let qs := toChar2QuadSpace ops qMat h hF
    let ev := vecToCarrier e ops
    let fv := vecToCarrier f ops
    let xv := vecToCarrier x ops
    let pv := vecToCarrier (f2qProjPerp ops qMat e f (evalPolarF2q ops qMat e f) x) ops
    pv = xv + ((qs.B ev fv)⁻¹ * qs.B fv xv) • ev + ((qs.B ev fv)⁻¹ * qs.B ev xv) • fv ∧
      pv ∈ perpSubmodule qs ev fv := by
  intro qs ev fv xv pv
  have hB : ∀ a b : Fin n → Fin q,
      qs.B (vecToCarrier a ops) (vecToCarrier b ops) =
        (⟨evalPolarF2q ops qMat a b⟩ : F2qCarrier ops) := fun a b => by
    subst hF; rfl
  have hpv : pv = xv + ((qs.B ev fv)⁻¹ * qs.B fv xv) • ev +
      ((qs.B ev fv)⁻¹ * qs.B ev xv) • fv := by
    dsimp only [pv, f2qProjPerp]
    rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecAdd ops h hF,
      vecToCarrier_f2qVecScale ops h hF, vecToCarrier_f2qVecScale ops h hF]
    rw [← f2q_mul_def' h hF, ← f2q_mul_def' h hF, f2qOps_inv_eq ops h hF hBef,
      ← hB e f, ← hB f x, ← hB e x, add_assoc]
  refine ⟨hpv, ?_⟩
  have hBef_ne : qs.B ev fv ≠ 0 := fun h0 =>
    hBef ((toChar2QuadSpace_B_eq_zero_iff h hF e f).1 h0)
  have h2 : ∀ z : F2qCarrier ops, z + z = 0 := CharTwo.add_self_eq_zero
  constructor
  · rw [hpv, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right, qs.B_self,
      mul_zero, add_zero,
      show (qs.B ev fv)⁻¹ * qs.B ev xv * qs.B ev fv = qs.B ev xv by
        rw [mul_assoc, mul_comm (qs.B ev xv), ← mul_assoc, inv_mul_cancel₀ hBef_ne, one_mul],
      qs.B_symm ev xv, h2]
  · rw [hpv, qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right, qs.B_self,
      mul_zero, add_zero, qs.B_symm fv ev,
      show (qs.B ev fv)⁻¹ * qs.B fv xv * qs.B ev fv = qs.B fv xv by
        rw [mul_assoc, mul_comm (qs.B fv xv), ← mul_assoc, inv_mul_cancel₀ hBef_ne, one_mul],
      h2]

private structure RrefInv {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (W : Submodule (F2qCarrier ops) (Fin n → F2qCarrier ops))
    (st : List (Fin n) × List (Fin n → Fin q)) : Prop where
  len_eq : st.1.length = st.2.length
  nodup : st.1.Nodup
  mem_W : ∀ b ∈ st.2, vecToCarrier b ops ∈ W
  pivot_eq : ∀ k (hk : k < st.1.length) j (hj : j < st.1.length),
    (⟨(st.2[k]'(len_eq ▸ hk)) (st.1[j]'hj)⟩ : F2qCarrier ops) = if k = j then 1 else 0

private theorem f2qElimCandidate_spec {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2]
    {W : Submodule (F2qCarrier ops) (Fin n → F2qCarrier ops)}
    {st : List (Fin n) × List (Fin n → Fin q)} (hst : RrefInv ops h hF W st)
    (w : Fin n → Fin q) (hw : vecToCarrier w ops ∈ W) :
    let w' := f2qElimCandidate ops st.1 st.2 w
    vecToCarrier w' ops ∈ W ∧
      (∀ j (hj : j < st.1.length), (⟨w' (st.1[j]'hj)⟩ : F2qCarrier ops) = 0) ∧
      (∀ s : Submodule (F2qCarrier ops) (Fin n → F2qCarrier ops),
        (∀ b ∈ st.2, vecToCarrier b ops ∈ s) →
          (vecToCarrier w' ops ∈ s ↔ vecToCarrier w ops ∈ s)) := by
  have hfold : ∀ (m : ℕ) (hm : m ≤ st.1.length) (cur : Fin n → Fin q),
      vecToCarrier cur ops ∈ W →
      let out := ((List.zip st.1 st.2).take m).foldl
        (fun cur pb => f2qVecAdd ops cur (f2qVecScale ops (cur pb.1) pb.2)) cur
      vecToCarrier out ops ∈ W ∧
        (∀ j (hj : j < m), (⟨out (st.1[j]'(by omega))⟩ : F2qCarrier ops) = 0) ∧
        (∀ s : Submodule (F2qCarrier ops) (Fin n → F2qCarrier ops),
          (∀ b ∈ st.2, vecToCarrier b ops ∈ s) →
            (vecToCarrier out ops ∈ s ↔ vecToCarrier cur ops ∈ s)) := by
    intro m
    induction m with
    | zero =>
      intro hm cur hcur
      refine ⟨hcur, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => Iff.rfl⟩
    | succ m ih =>
      intro hm cur hcur
      have hzip_len : (List.zip st.1 st.2).length = st.1.length := by
        rw [List.length_zip, ← hst.len_eq, min_self]
      have hm_lt : m < (List.zip st.1 st.2).length := by rw [hzip_len]; exact hm
      have htake : (List.zip st.1 st.2).take (m + 1) =
          (List.zip st.1 st.2).take m ++ [(List.zip st.1 st.2)[m]'hm_lt] :=
        List.take_succ_eq_append_getElem hm_lt
      have hprev := ih (Nat.le_of_lt hm) cur hcur
      rcases hprev with ⟨hprev_W, hprev_z, hprev_s⟩
      let cur1 := ((List.zip st.1 st.2).take m).foldl
        (fun cur pb => f2qVecAdd ops cur (f2qVecScale ops (cur pb.1) pb.2)) cur
      have hpb : (List.zip st.1 st.2)[m]'hm_lt = (st.1[m]'hm, st.2[m]'(hst.len_eq ▸ hm)) :=
        List.getElem_zip
      let nxt := f2qVecAdd ops cur1 (f2qVecScale ops (cur1 (st.1[m]'hm)) (st.2[m]'(hst.len_eq ▸ hm)))
      have hnxt_eq : ((List.zip st.1 st.2).take (m + 1)).foldl
          (fun cur pb => f2qVecAdd ops cur (f2qVecScale ops (cur pb.1) pb.2)) cur = nxt := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, hpb]
      rw [hnxt_eq]
      have hvec_nxt : vecToCarrier nxt ops =
          vecToCarrier cur1 ops +
            (F2qCarrier.mk (cur1 (st.1[m]'hm)) : F2qCarrier ops) •
              vecToCarrier (st.2[m]'(hst.len_eq ▸ hm)) ops := by
        dsimp only [nxt]
        rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF]
      have hbm_mem : vecToCarrier (st.2[m]'(hst.len_eq ▸ hm)) ops ∈ W :=
        hst.mem_W _ (List.getElem_mem _)
      refine ⟨by rw [hvec_nxt]; exact W.add_mem hprev_W (W.smul_mem _ hbm_mem), ?_, ?_⟩
      · intro j hj
        have hj' : j < m ∨ j = m := by omega
        rcases hj' with hjm | hj_eq
        · have hv := congrFun hvec_nxt (st.1[j]'(by omega))
          have hmj : m ≠ j := by omega
          have hpiv : (⟨(st.2[m]'(hst.len_eq ▸ hm)) (st.1[j]'(by omega))⟩ : F2qCarrier ops) = 0 := by
            rw [hst.pivot_eq m hm j (by omega)]; simp [hmj]
          have hz1 : (⟨cur1 (st.1[j]'(by omega))⟩ : F2qCarrier ops) = 0 := hprev_z j hjm
          change (vecToCarrier nxt ops) (st.1[j]'(by omega)) = 0
          rw [hv]; change (⟨cur1 (st.1[j]'(by omega))⟩ : F2qCarrier ops) +
            _ * ⟨(st.2[m]'(hst.len_eq ▸ hm)) (st.1[j]'(by omega))⟩ = 0
          rw [hz1, hpiv, mul_zero, add_zero]
        · subst hj_eq
          have hv := congrFun hvec_nxt (st.1[j]'hm)
          have hpiv : (⟨(st.2[j]'(hst.len_eq ▸ hm)) (st.1[j]'hm)⟩ : F2qCarrier ops) = 1 := by
            rw [hst.pivot_eq j hm j hm]; simp
          change (vecToCarrier nxt ops) (st.1[j]'hm) = 0
          rw [hv]; change (⟨cur1 (st.1[j]'hm)⟩ : F2qCarrier ops) +
            (⟨cur1 (st.1[j]'hm)⟩ : F2qCarrier ops) *
              ⟨(st.2[j]'(hst.len_eq ▸ hm)) (st.1[j]'hm)⟩ = 0
          rw [hpiv, mul_one, CharTwo.add_self_eq_zero]
      · intro s hs
        have hbm_s : (⟨cur1 (st.1[m]'hm)⟩ : F2qCarrier ops) •
            vecToCarrier (st.2[m]'(hst.len_eq ▸ hm)) ops ∈ s :=
          s.smul_mem _ (hs _ (List.getElem_mem _))
        rw [hvec_nxt, s.add_mem_iff_left hbm_s]
        exact hprev_s s hs
  have hfull := hfold st.1.length (le_refl _) w hw
  have hzip_len : (List.zip st.1 st.2).length = st.1.length := by
    rw [List.length_zip, ← hst.len_eq, min_self]
  have htake_all : (List.zip st.1 st.2).take st.1.length = List.zip st.1 st.2 := by
    rw [← hzip_len, List.take_length]
  simpa only [f2qElimCandidate, htake_all] using hfull

private theorem f2qRrefInsert_spec {n q : ℕ} (ops : F2qOps q) (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2]
    {W : Submodule (F2qCarrier ops) (Fin n → F2qCarrier ops)}
    {st : List (Fin n) × List (Fin n → Fin q)} (hst : RrefInv ops h hF W st)
    (w : Fin n → Fin q) (hw : vecToCarrier w ops ∈ W) :
    let st' := f2qRrefInsert ops st w
    RrefInv ops h hF W st' ∧
      Submodule.span (F2qCarrier ops) (Set.range fun i : Fin st'.2.length => vecToCarrier st'.2[i] ops) =
        Submodule.span (F2qCarrier ops) (Set.range fun i : Fin st.2.length => vecToCarrier st.2[i] ops) ⊔
          Submodule.span (F2qCarrier ops) {vecToCarrier w ops} := by
  have hz : (0 : F2qCarrier ops) = ⟨ops.zero⟩ := f2q_zero_def' h hF
  obtain ⟨hw'_W, hw'_piv, hw'_span⟩ := f2qElimCandidate_spec ops h hF hst w hw
  let w' := f2qElimCandidate ops st.1 st.2 w
  let spanOld := Submodule.span (F2qCarrier ops)
    (Set.range fun i : Fin st.2.length => vecToCarrier st.2[i] ops)
  have hold_mem : ∀ b ∈ st.2, vecToCarrier b ops ∈ spanOld := fun b hb => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hrepl : ∀ {st1 st2 : List (Fin n) × List (Fin n → Fin q)}, st1 = st2 →
      (RrefInv ops h hF W st2 ∧
        Submodule.span (F2qCarrier ops)
            (Set.range fun i : Fin st2.2.length => vecToCarrier st2.2[i] ops) =
          spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops}) →
      (RrefInv ops h hF W st1 ∧
        Submodule.span (F2qCarrier ops)
            (Set.range fun i : Fin st1.2.length => vecToCarrier st1.2[i] ops) =
          spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops}) := by
    rintro st1 _ rfl hok; exact hok
  cases hfind : (List.finRange n).find? fun p =>
      decide (f2qElimCandidate ops st.1 st.2 w p ≠ ops.zero) with
  | none =>
    have hst_eq : f2qRrefInsert ops st w = st := by
      dsimp only [f2qRrefInsert]; rw [hfind]
    refine hrepl hst_eq ?_
    have hw'_zero : w' = fun _ => ops.zero := by
      funext p
      by_contra hne
      have hp : (decide (f2qElimCandidate ops st.1 st.2 w p ≠ ops.zero)) = true :=
        decide_eq_true hne
      have hnone' := List.find?_eq_none.1 hfind p (List.mem_finRange p)
      rw [hp] at hnone'; simp at hnone'
    have hw'_vec0 : vecToCarrier w' ops = 0 := funext fun p => by
      change (⟨w' p⟩ : F2qCarrier ops) = 0; rw [hw'_zero, hz]
    have hw_mem : vecToCarrier w ops ∈ spanOld :=
      (hw'_span spanOld hold_mem).1 (by rw [hw'_vec0]; exact spanOld.zero_mem)
    refine ⟨hst, le_antisymm le_sup_left (sup_le le_rfl (Submodule.span_le.2 ?_))⟩
    intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact hw_mem
  | some p =>
    let u := f2qVecScale ops (ops.inv (w' p)) w'
    let basis' := st.2.map fun b => f2qVecAdd ops b (f2qVecScale ops (b p) u)
    have hst_eq : f2qRrefInsert ops st w = (st.1 ++ [p], basis' ++ [u]) := by
      dsimp only [f2qRrefInsert]; rw [hfind]
    refine hrepl hst_eq ?_
    have hp_nz : w' p ≠ ops.zero := by
      simpa using List.find?_some hfind
    have hp_not_mem : p ∉ st.1 := by
      intro hmem
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hmem
      have h0 := hw'_piv j hj
      exact hp_nz (congrArg F2qCarrier.val (h0.trans hz))
    have hu_vec : vecToCarrier u ops =
        (F2qCarrier.mk (w' p) : F2qCarrier ops)⁻¹ • vecToCarrier w' ops := by
      dsimp only [u]; rw [vecToCarrier_f2qVecScale ops h hF, f2qOps_inv_eq ops h hF hp_nz]
    have hu_W : vecToCarrier u ops ∈ W := by
      rw [hu_vec]; exact W.smul_mem _ hw'_W
    have hu_p : (⟨u p⟩ : F2qCarrier ops) = 1 := by
      have hc : (F2qCarrier.mk (w' p) : F2qCarrier ops) ≠ 0 := fun h0 =>
        hp_nz (congrArg F2qCarrier.val (h0.trans hz))
      change (vecToCarrier u ops) p = 1
      rw [hu_vec]; change (⟨w' p⟩ : F2qCarrier ops)⁻¹ * ⟨w' p⟩ = 1
      exact inv_mul_cancel₀ hc
    have hu_piv : ∀ j (hj : j < st.1.length), (⟨u (st.1[j]'hj)⟩ : F2qCarrier ops) = 0 := fun j hj => by
      change (vecToCarrier u ops) (st.1[j]'hj) = 0
      rw [hu_vec]; change (⟨w' p⟩ : F2qCarrier ops)⁻¹ * ⟨w' (st.1[j]'hj)⟩ = 0
      rw [hw'_piv j hj, mul_zero]
    have hinv_new : RrefInv ops h hF W (st.1 ++ [p], basis' ++ [u]) := by
      have hlen : (st.1 ++ [p]).length = (basis' ++ [u]).length := by
        simp [basis', hst.len_eq]
      refine ⟨hlen, List.nodup_append.2 ⟨hst.nodup, List.nodup_singleton _, fun x hx y hy => by
        rw [List.mem_singleton] at hy; subst hy; exact fun hxy => hp_not_mem (hxy ▸ hx)⟩, ?_, ?_⟩
      · intro b hb
        rw [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
          rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF]
          exact W.add_mem (hst.mem_W b0 hb0) (W.smul_mem _ hu_W)
        · exact hu_W
      · intro k hk j hj
        have hlen1 : (st.1 ++ [p]).length = st.1.length + 1 := by simp
        dsimp only at hk hj
        rw [hlen1] at hk hj
        have hk' : k < st.1.length ∨ k = st.1.length := by omega
        have hj' : j < st.1.length ∨ j = st.1.length := by omega
        have hbk_eq : ∀ (k0 : ℕ) (hk0 : k0 < st.1.length),
            (basis' ++ [u])[k0]'(by simp [basis', ← hst.len_eq]; omega) =
              f2qVecAdd ops (st.2[k0]'(hst.len_eq ▸ hk0))
                (f2qVecScale ops ((st.2[k0]'(hst.len_eq ▸ hk0)) p) u) := fun k0 hk0 => by
          rw [List.getElem_append_left (by simp [basis', ← hst.len_eq]; exact hk0), List.getElem_map]
        have hu_eq : (basis' ++ [u])[st.1.length]'(by simp [basis', ← hst.len_eq]) = u := by
          rw [List.getElem_append_right (by simp [basis', ← hst.len_eq])]
          simp [basis', hst.len_eq]
        rcases hk' with hk0 | rfl <;> rcases hj' with hj0 | rfl
        · rw [hbk_eq k hk0, List.getElem_append_left hj0]
          have hv := congrFun (by
            rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF] :
            vecToCarrier (f2qVecAdd ops (st.2[k]'(hst.len_eq ▸ hk0))
              (f2qVecScale ops ((st.2[k]'(hst.len_eq ▸ hk0)) p) u)) ops = _) (st.1[j]'hj0)
          change (vecToCarrier (f2qVecAdd ops (st.2[k]'(hst.len_eq ▸ hk0))
            (f2qVecScale ops ((st.2[k]'(hst.len_eq ▸ hk0)) p) u)) ops) (st.1[j]'hj0) = _
          rw [hv]; change (⟨(st.2[k]'(hst.len_eq ▸ hk0)) (st.1[j]'hj0)⟩ : F2qCarrier ops) +
            _ * ⟨u (st.1[j]'hj0)⟩ = _
          rw [hu_piv j hj0, mul_zero, add_zero, hst.pivot_eq k hk0 j hj0]
        · rw [hbk_eq k hk0, List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          have hv := congrFun (by
            rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF] :
            vecToCarrier (f2qVecAdd ops (st.2[k]'(hst.len_eq ▸ hk0))
              (f2qVecScale ops ((st.2[k]'(hst.len_eq ▸ hk0)) p) u)) ops = _) p
          change (vecToCarrier (f2qVecAdd ops (st.2[k]'(hst.len_eq ▸ hk0))
            (f2qVecScale ops ((st.2[k]'(hst.len_eq ▸ hk0)) p) u)) ops) p = _
          rw [hv]; change (⟨(st.2[k]'(hst.len_eq ▸ hk0)) p⟩ : F2qCarrier ops) +
            (⟨(st.2[k]'(hst.len_eq ▸ hk0)) p⟩ : F2qCarrier ops) * ⟨u p⟩ = _
          rw [hu_p, mul_one, CharTwo.add_self_eq_zero]
          have hne : k ≠ st.1.length := by omega
          simp [hne]
        · rw [hu_eq, List.getElem_append_left hj0]
          have hne : st.1.length ≠ j := by omega
          rw [hu_piv j hj0]; simp [hne]
        · rw [hu_eq, List.getElem_append_right (le_refl _)]
          simp [hu_p]
    refine ⟨hinv_new, le_antisymm (Submodule.span_le.2 ?_) (sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_))⟩
    · rintro x ⟨i, rfl⟩
      have hi_lt : i.1 < st.2.length ∨ i.1 = st.2.length := by
        have := i.2; simp [basis'] at this; omega
      rcases hi_lt with hi0 | hi_eq
      · have hi_b : i.1 < basis'.length := by simp [basis', hi0]
        change vecToCarrier ((basis' ++ [u])[i.1]'(by exact i.2)) ops ∈ _
        rw [List.getElem_append_left hi_b]
        simp only [basis', List.getElem_map]
        rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF]
        have hb_mem : vecToCarrier st.2[i.1] ops ∈ spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops} :=
          Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.1, hi0⟩, rfl⟩)
        have hu_mem : vecToCarrier u ops ∈ spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops} := by
          rw [hu_vec]
          refine Submodule.smul_mem _ _ ((hw'_span (spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops})
            fun b hb => Submodule.mem_sup_left (hold_mem b hb)).2 (Submodule.mem_sup_right (Submodule.subset_span rfl)))
        exact Submodule.add_mem _ hb_mem (Submodule.smul_mem _ _ hu_mem)
      · have heq : (basis' ++ [u])[i.1]'(by exact i.2) = u := by
          rw [List.getElem_append_right (by simp [basis', hi_eq])]
          simp [basis', hi_eq]
        change vecToCarrier ((basis' ++ [u])[i.1]'(by exact i.2)) ops ∈ _
        rw [heq, hu_vec]
        refine Submodule.smul_mem _ _ ((hw'_span (spanOld ⊔ Submodule.span (F2qCarrier ops) {vecToCarrier w ops})
          fun b hb => Submodule.mem_sup_left (hold_mem b hb)).2 (Submodule.mem_sup_right (Submodule.subset_span rfl)))
    · rintro x ⟨i, rfl⟩
      let spanNew := Submodule.span (F2qCarrier ops)
        (Set.range fun j : Fin (basis' ++ [u]).length => vecToCarrier (basis' ++ [u])[j] ops)
      have hu_in : vecToCarrier u ops ∈ spanNew := by
        have hidx : st.2.length < (basis' ++ [u]).length := by simp [basis']
        have heq : (basis' ++ [u])[st.2.length]'hidx = u := by
          rw [List.getElem_append_right (by simp [basis'])]
          simp [basis']
        exact heq ▸ Submodule.subset_span ⟨⟨st.2.length, hidx⟩, rfl⟩
      have hbi_in : vecToCarrier (basis'[i.1]'(by simp [basis'])) ops ∈ spanNew := by
        have hidx : i.1 < (basis' ++ [u]).length := by simp [basis']
        have heq : (basis' ++ [u])[i.1]'hidx = basis'[i.1]'(by simp [basis']) :=
          List.getElem_append_left (by simp [basis'])
        exact heq ▸ Submodule.subset_span ⟨⟨i.1, hidx⟩, rfl⟩
      have hadd : vecToCarrier (basis'[i.1]'(by simp [basis'])) ops +
          (F2qCarrier.mk (st.2[i.1] p) : F2qCarrier ops) • vecToCarrier u ops =
          vecToCarrier st.2[i.1] ops := by
        simp only [basis', List.getElem_map]
        rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF,
          add_assoc, ← two_smul (F2qCarrier ops), CharTwo.two_eq_zero, zero_smul, add_zero]
      change vecToCarrier (st.2[i.1]'i.2) ops ∈ _
      rw [← hadd]
      exact spanNew.add_mem hbi_in (spanNew.smul_mem _ hu_in)
    · intro x hx; rw [Set.mem_singleton_iff.1 hx]
      let spanNew := Submodule.span (F2qCarrier ops)
        (Set.range fun j : Fin (basis' ++ [u]).length => vecToCarrier (basis' ++ [u])[j] ops)
      have hu_in : vecToCarrier u ops ∈ spanNew := by
        have hidx : st.2.length < (basis' ++ [u]).length := by simp [basis']
        have heq : (basis' ++ [u])[st.2.length]'hidx = u := by
          rw [List.getElem_append_right (by simp [basis'])]
          simp [basis']
        exact heq ▸ Submodule.subset_span ⟨⟨st.2.length, hidx⟩, rfl⟩
      have hc : (F2qCarrier.mk (w' p) : F2qCarrier ops) ≠ 0 := fun h0 =>
        hp_nz (congrArg F2qCarrier.val (h0.trans hz))
      have hw'_in : vecToCarrier w' ops ∈ spanNew := by
        have heq : (F2qCarrier.mk (w' p) : F2qCarrier ops) • vecToCarrier u ops = vecToCarrier w' ops := by
          rw [hu_vec, smul_smul, mul_inv_cancel₀ hc, one_smul]
        rw [← heq]; exact spanNew.smul_mem _ hu_in
      refine (hw'_span spanNew fun b hb => ?_).1 hw'_in
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
      have hidx : i < (basis' ++ [u]).length := by simp [basis']; omega
      have hbi_in : vecToCarrier (basis'[i]'(by simp [basis', hi])) ops ∈ spanNew := by
        have heq : (basis' ++ [u])[i]'hidx = basis'[i]'(by simp [basis', hi]) :=
          List.getElem_append_left (by simp [basis', hi])
        exact heq ▸ Submodule.subset_span ⟨⟨i, hidx⟩, rfl⟩
      have hadd : vecToCarrier (basis'[i]'(by simp [basis', hi])) ops +
          (F2qCarrier.mk (st.2[i] p) : F2qCarrier ops) • vecToCarrier u ops =
          vecToCarrier st.2[i] ops := by
        simp only [basis', List.getElem_map]
        rw [vecToCarrier_f2qVecAdd ops h hF, vecToCarrier_f2qVecScale ops h hF,
          add_assoc, ← two_smul (F2qCarrier ops), CharTwo.two_eq_zero, zero_smul, add_zero]
      rw [← hadd]; exact spanNew.add_mem hbi_in (spanNew.smul_mem _ hu_in)

private theorem f2qVPerpBasis_gen_span {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {e f : Fin (2 * inp.m₀) → Fin inp.q}
    (hBef : evalPolarF2q inp.ops inp.qMat e f ≠ inp.ops.zero)
    (gen : Fin (2 * inp.m₀) → Fin (2 * inp.m₀) → Fin inp.q)
    (hgen_eq_fn : ∀ i, gen i = f2qProjPerp inp.ops inp.qMat e f (evalPolarF2q inp.ops inp.qMat e f)
      (fun j => if j == i then inp.ops.one else inp.ops.zero)) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    let ev := vecToCarrier e inp.ops
    let fv := vecToCarrier f inp.ops
    let V' := perpSubmodule qs ev fv
    Submodule.span (F2qCarrier inp.ops) (Set.range fun i => vecToCarrier (gen i) inp.ops) = V' := by
  intro qs ev fv V'
  have hzero_vec : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hone_vec : (1 : F2qCarrier inp.ops) = ⟨inp.ops.one⟩ := by subst hF; rfl
  have hgen_mem : ∀ i : Fin (2 * inp.m₀), vecToCarrier (gen i) inp.ops ∈ V' := fun i => by
    rw [hgen_eq_fn i]
    exact (vecToCarrier_f2qProjPerp inp.ops inp.qMat hv.hops hF e f hBef _).2
  have hB_sum_right : ∀ (s : Finset (Fin (2 * inp.m₀))) (u : Fin (2 * inp.m₀) → F2qCarrier inp.ops)
      (f : Fin (2 * inp.m₀) → Fin (2 * inp.m₀) → F2qCarrier inp.ops),
      qs.B u (∑ i ∈ s, f i) = ∑ i ∈ s, qs.B u (f i) := by
    intro s u fn
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := qs.B_smul_right 0 u 0; simpa using this
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, qs.B_add_right, ih]
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgen_mem i)) ?_
  intro x hx
  have hstd_sum : ∀ y : Fin (2 * inp.m₀) → F2qCarrier inp.ops,
      y = ∑ i : Fin (2 * inp.m₀), y i • Pi.single i (1 : F2qCarrier inp.ops) := fun y => by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i _ hij
      rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_eq_mul, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hB_sum : ∀ u : Fin (2 * inp.m₀) → F2qCarrier inp.ops,
      qs.B u x = ∑ i : Fin (2 * inp.m₀), x i * qs.B u (Pi.single i 1) := fun u => by
    have h1 := hB_sum_right Finset.univ u (fun i => x i • Pi.single i (1 : F2qCarrier inp.ops))
    have h2 : qs.B u (∑ i : Fin (2 * inp.m₀), x i • Pi.single i (1 : F2qCarrier inp.ops)) = qs.B u x := by
      congr 1; exact (hstd_sum x).symm
    rw [h2] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => by rw [qs.B_smul_right]
  have hstd_eq : ∀ i : Fin (2 * inp.m₀),
      vecToCarrier (fun j => if j == i then inp.ops.one else inp.ops.zero) inp.ops =
        Pi.single i (1 : F2qCarrier inp.ops) := fun i => by
    funext j; dsimp only [vecToCarrier]
    by_cases hji : j = i
    · subst hji; simp [Pi.single_eq_same, hone_vec]
    · simp [hji, hzero_vec]
  have hgen_eq : ∀ i : Fin (2 * inp.m₀),
      vecToCarrier (gen i) inp.ops =
        Pi.single i (1 : F2qCarrier inp.ops) +
          ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1)) • ev +
          ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1)) • fv := fun i => by
    rw [hgen_eq_fn i]
    have hp := (vecToCarrier_f2qProjPerp inp.ops inp.qMat hv.hops hF e f hBef
      (fun j => if j == i then inp.ops.one else inp.ops.zero)).1
    rw [hp, hstd_eq i]
  have hf_sum : (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1)) • ev) = 0 := by
    have h_factor :
        (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1)) • ev) =
          (∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1))) • ev := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    rw [h_factor]
    have h0 : ∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1)) = 0 := by
      calc ∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1))
          = (qs.B ev fv)⁻¹ * ∑ i : Fin (2 * inp.m₀), x i * qs.B fv (Pi.single i 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (qs.B ev fv)⁻¹ * qs.B fv x := by rw [← hB_sum fv]
        _ = (qs.B ev fv)⁻¹ * 0 := by rw [hx.2]
        _ = 0 := mul_zero _
    rw [h0, zero_smul]
  have he_sum : (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1)) • fv) = 0 := by
    have h_factor :
        (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1)) • fv) =
          (∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1))) • fv := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
    rw [h_factor]
    have h0 : ∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1)) = 0 := by
      calc ∑ i : Fin (2 * inp.m₀), x i * ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1))
          = (qs.B ev fv)⁻¹ * ∑ i : Fin (2 * inp.m₀), x i * qs.B ev (Pi.single i 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (qs.B ev fv)⁻¹ * qs.B ev x := by rw [← hB_sum ev]
        _ = (qs.B ev fv)⁻¹ * 0 := by rw [hx.1]
        _ = 0 := mul_zero _
    rw [h0, zero_smul]
  have hx_eq : x = ∑ i : Fin (2 * inp.m₀), x i • vecToCarrier (gen i) inp.ops := by
    calc x = (∑ i : Fin (2 * inp.m₀), x i • Pi.single i (1 : F2qCarrier inp.ops)) +
            (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B fv (Pi.single i 1)) • ev) +
            (∑ i : Fin (2 * inp.m₀), x i • ((qs.B ev fv)⁻¹ * qs.B ev (Pi.single i 1)) • fv) := by
          rw [← hstd_sum x, hf_sum, he_sum, add_zero, add_zero]
      _ = ∑ i : Fin (2 * inp.m₀), x i • vecToCarrier (gen i) inp.ops := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgen_eq i, smul_add, smul_add]
  rw [hx_eq]
  refine Submodule.sum_mem (Submodule.span (F2qCarrier inp.ops) (Set.range fun i => vecToCarrier (gen i) inp.ops))
    fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem f2qVPerpBasis_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {e f : Fin (2 * inp.m₀) → Fin inp.q}
    (heQ : evalQuadF2q inp.ops inp.qMat e = inp.ops.zero)
    (hfQ : evalQuadF2q inp.ops inp.qMat f = inp.ops.zero)
    (hBef : evalPolarF2q inp.ops inp.qMat e f ≠ inp.ops.zero) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    let ev := vecToCarrier e inp.ops
    let fv := vecToCarrier f inp.ops
    let V' := perpSubmodule qs ev fv
    let pb := f2qVPerpBasis inp.ops inp.qMat e f
    pb.1.length = 2 * (inp.m₀ - 1) ∧ pb.2.length = 2 * (inp.m₀ - 1) ∧ pb.1.Nodup ∧
      (∀ k : Fin (2 * (inp.m₀ - 1)), vecToCarrier (pb.2.getD k.1 (fun _ => inp.ops.zero)) inp.ops ∈ V') ∧
      (∀ k j : Fin (2 * (inp.m₀ - 1)),
        (⟨(pb.2.getD k.1 (fun _ => inp.ops.zero))
          (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩)⟩ : F2qCarrier inp.ops) =
          if k = j then 1 else 0) ∧
      (∀ x : V', x.1 = ∑ k : Fin (2 * (inp.m₀ - 1)),
        (x.1 (pb.1.getD k.1 ⟨0, by have := hv.hm_ge2; omega⟩)) •
          vecToCarrier (pb.2.getD k.1 (fun _ => inp.ops.zero)) inp.ops) := by
  intro qs ev fv V' pb
  let c := evalPolarF2q inp.ops inp.qMat e f
  let gen : Fin (2 * inp.m₀) → Fin (2 * inp.m₀) → Fin inp.q := fun i =>
    f2qProjPerp inp.ops inp.qMat e f c (fun j => if j == i then inp.ops.one else inp.ops.zero)
  have hgen_mem : ∀ i : Fin (2 * inp.m₀), vecToCarrier (gen i) inp.ops ∈ V' := fun i =>
    (vecToCarrier_f2qProjPerp inp.ops inp.qMat hv.hops hF e f hBef _).2
  have hfold_inv : ∀ (l : List (Fin (2 * inp.m₀))) (st : List (Fin (2 * inp.m₀)) × List (Fin (2 * inp.m₀) → Fin inp.q)),
      RrefInv inp.ops hv.hops hF V' st →
      let st' := l.foldl (fun s i => f2qRrefInsert inp.ops s (gen i)) st
      RrefInv inp.ops hv.hops hF V' st' ∧
        Submodule.span (F2qCarrier inp.ops)
          (Set.range fun k : Fin st'.2.length => vecToCarrier st'.2[k] inp.ops) =
        Submodule.span (F2qCarrier inp.ops)
          (Set.range fun k : Fin st.2.length => vecToCarrier st.2[k] inp.ops) ⊔
          Submodule.span (F2qCarrier inp.ops) (Set.image (fun i => vecToCarrier (gen i) inp.ops) {i | i ∈ l}) := by
    intro l
    induction l with
    | nil =>
      intro st hst; simp [List.foldl_nil, hst]
    | cons i t ih =>
      intro st hst
      simp only [List.foldl_cons]
      have h1 := f2qRrefInsert_spec inp.ops hv.hops hF hst (gen i) (hgen_mem i)
      have h2 := ih _ h1.1
      refine ⟨h2.1, ?_⟩
      rw [h2.2, h1.2, sup_assoc]
      congr 1
      have hset : Set.image (fun j => vecToCarrier (gen j) inp.ops) {j | j ∈ i :: t} =
          {vecToCarrier (gen i) inp.ops} ∪ Set.image (fun j => vecToCarrier (gen j) inp.ops) {j | j ∈ t} := by
        ext x; simp [eq_comm]
      rw [hset, Submodule.span_union]
  have hinit : RrefInv inp.ops hv.hops hF V' ([], []) :=
    ⟨rfl, List.nodup_nil, fun _ h => by simp at h, fun _ hk _ _ => by simp at hk⟩
  have hres := hfold_inv (List.finRange (2 * inp.m₀)) ([], []) hinit
  change RrefInv inp.ops hv.hops hF V' pb ∧
      Submodule.span (F2qCarrier inp.ops)
        (Set.range fun k : Fin pb.2.length => vecToCarrier pb.2[k] inp.ops) =
      Submodule.span (F2qCarrier inp.ops)
        (Set.range fun k : Fin ([] : List (Fin (2 * inp.m₀) → Fin inp.q)).length =>
          vecToCarrier ([] : List (Fin (2 * inp.m₀) → Fin inp.q))[k] inp.ops) ⊔
        Submodule.span (F2qCarrier inp.ops)
          (Set.image (fun i => vecToCarrier (gen i) inp.ops) {i | i ∈ List.finRange (2 * inp.m₀)}) at hres
  rcases hres with ⟨hinv, hspan⟩
  have hspan_V' : Submodule.span (F2qCarrier inp.ops)
      (Set.range fun k : Fin pb.2.length => vecToCarrier pb.2[k] inp.ops) = V' := by
    rw [hspan]
    have hbot : Submodule.span (F2qCarrier inp.ops)
        (Set.range fun k : Fin ([] : List (Fin (2 * inp.m₀) → Fin inp.q)).length =>
          vecToCarrier ([] : List (Fin (2 * inp.m₀) → Fin inp.q))[k] inp.ops) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨k, _⟩; exact Fin.elim0 k
    rw [hbot, bot_sup_eq]
    have himg : Set.image (fun i => vecToCarrier (gen i) inp.ops) {i | i ∈ List.finRange (2 * inp.m₀)} =
        Set.range (fun i => vecToCarrier (gen i) inp.ops) := by
      ext x; simp [List.mem_finRange]
    rw [himg]
    exact f2qVPerpBasis_gen_span hv hF hBef gen (fun _ => rfl)
  have hlin : LinearIndependent (F2qCarrier inp.ops)
      (fun k : Fin pb.2.length => vecToCarrier pb.2[k] inp.ops) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hk1 : k.1 < pb.1.length := by rw [hinv.len_eq]; exact k.2
    have hval := congrFun hg (pb.1[k.1]'hk1)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
    have hsum_single : (∑ i : Fin pb.2.length, g i * (vecToCarrier pb.2[i] inp.ops) (pb.1[k.1]'hk1)) =
        g k := by
      rw [Finset.sum_eq_single k]
      · have hp := hinv.pivot_eq k.1 hk1 k.1 hk1
        change g k * ⟨pb.2[k.1] (pb.1[k.1]'hk1)⟩ = g k
        simp only [hp, ↓reduceIte, mul_one]
      · intro i _ hik
        have hi1 : i.1 < pb.1.length := by rw [hinv.len_eq]; exact i.2
        have hp := hinv.pivot_eq i.1 hi1 k.1 hk1
        have hik' : i.1 ≠ k.1 := fun h => hik (Fin.ext h)
        change g i * ⟨pb.2[i.1] (pb.1[k.1]'hk1)⟩ = 0
        simp only [hp, hik', ite_false, mul_zero]
      · intro hk_univ; exact absurd (Finset.mem_univ k) hk_univ
    rw [← hsum_single, hval]
  have hlen_pb2 : pb.2.length = 2 * (inp.m₀ - 1) := by
    have hev_Q : qs.Q ev = 0 := (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF e).2 heQ
    have hfv_Q : qs.Q fv = 0 := (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF f).2 hfQ
    have hBef_ne : qs.B ev fv ≠ 0 := fun h0 =>
      hBef ((toChar2QuadSpace_B_eq_zero_iff hv.hops hF e f).1 h0)
    let e₁ := (qs.B ev fv)⁻¹ • ev
    have he₁_Q : qs.Q e₁ = 0 := by rw [qs.Q_smul, hev_Q, mul_zero]
    have he₁f : qs.B e₁ fv = 1 := by rw [qs.B_smul_left, inv_mul_cancel₀ hBef_ne]
    have hV'_eq : V' = perpSubmodule qs e₁ fv := by
      ext x; constructor <;> rintro ⟨hx1, hx2⟩
      · exact ⟨by rw [qs.B_smul_left, hx1, mul_zero], hx2⟩
      · refine ⟨?_, hx2⟩
        have hx1' : (qs.B ev fv)⁻¹ * qs.B ev x = 0 := by simpa [e₁, qs.B_smul_left] using hx1
        exact (mul_eq_zero.1 hx1').resolve_left (inv_ne_zero hBef_ne)
    have hsplit_rank := LinearEquiv.finrank_eq (hyperbolicSplitEquiv qs e₁ fv he₁_Q hfv_Q he₁f)
    simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hsplit_rank
    have hdimV' : Module.finrank (F2qCarrier inp.ops) V' = 2 * (inp.m₀ - 1) := by
      rw [hV'_eq]; have := hv.hm_ge2; omega
    have hspan_V'_sub : Submodule.span (F2qCarrier inp.ops)
        (Set.range fun k : Fin pb.2.length =>
          (⟨vecToCarrier pb.2[k] inp.ops, hinv.mem_W _ (List.getElem_mem _)⟩ : V')) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hx_in : x ∈ Submodule.span (F2qCarrier inp.ops)
          (Set.range fun k : Fin pb.2.length => vecToCarrier pb.2[k] inp.ops) := by
        rw [hspan_V']; exact hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_in ⊢
      obtain ⟨c', hc'⟩ := hx_in
      refine ⟨c', Subtype.ext ?_⟩
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hc'
    have hlin_V' : LinearIndependent (F2qCarrier inp.ops)
        (fun k : Fin pb.2.length =>
          (⟨vecToCarrier pb.2[k] inp.ops, hinv.mem_W _ (List.getElem_mem _)⟩ : V')) := by
      rw [Fintype.linearIndependent_iff]; intro g hg k
      apply Fintype.linearIndependent_iff.1 hlin g _ k
      have hg' := congrArg Subtype.val hg
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hg'
    have hrank_eq := Module.finrank_eq_card_basis
      (Module.Basis.mk hlin_V' (le_of_eq hspan_V'_sub.symm))
    rw [Fintype.card_fin] at hrank_eq
    omega
  have hlen_pb1 : pb.1.length = 2 * (inp.m₀ - 1) := hinv.len_eq.trans hlen_pb2
  refine ⟨hlen_pb1, hlen_pb2, hinv.nodup, ?_, ?_, ?_⟩
  · intro k
    have hk : k.1 < pb.2.length := hlen_pb2.symm ▸ k.2
    rw [List.getD_eq_getElem _ _ hk]
    exact hinv.mem_W _ (List.getElem_mem hk)
  · intro k j
    have hk2 : k.1 < pb.2.length := hlen_pb2.symm ▸ k.2
    have hk1 : k.1 < pb.1.length := hlen_pb1.symm ▸ k.2
    have hj1 : j.1 < pb.1.length := hlen_pb1.symm ▸ j.2
    rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hj1]
    have hp := hinv.pivot_eq k.1 hk1 j.1 hj1
    simp only [Fin.ext_iff]
    exact hp
  · intro x
    have hx_in : x.1 ∈ Submodule.span (F2qCarrier inp.ops)
        (Set.range fun k : Fin pb.2.length => vecToCarrier pb.2[k] inp.ops) := by
      rw [hspan_V']; exact x.2
    obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun (R := F2qCarrier inp.ops)).1 hx_in
    have hx_sum : x.1 = ∑ k : Fin (2 * (inp.m₀ - 1)),
        c' (Fin.cast hlen_pb2.symm k) •
          vecToCarrier (pb.2.getD k.1 (fun _ => inp.ops.zero)) inp.ops := by
      rw [← hc']
      refine Finset.sum_bij (fun k _ => Fin.cast hlen_pb2 k)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun k _ => ⟨Fin.cast hlen_pb2.symm k, Finset.mem_univ _, Fin.ext rfl⟩) fun k _ => ?_
      have hgd : pb.2.getD (Fin.cast hlen_pb2 k).1 (fun _ => inp.ops.zero) = pb.2[k.1]'k.2 :=
        List.getD_eq_getElem pb.2 _ k.2
      rw [hgd]; rfl
    have hc_eq : ∀ j : Fin (2 * (inp.m₀ - 1)),
        x.1 (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩) =
          c' (Fin.cast hlen_pb2.symm j) := fun j => by
      have hj1 : j.1 < pb.1.length := hlen_pb1.symm ▸ j.2
      rw [hx_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have hp : (⟨(pb.2.getD j.1 (fun _ => inp.ops.zero))
            (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩)⟩ : F2qCarrier inp.ops) = 1 := by
          have hj2 : j.1 < pb.2.length := hlen_pb2.symm ▸ j.2
          rw [List.getD_eq_getElem _ _ hj2, List.getD_eq_getElem _ _ hj1]
          simpa using hinv.pivot_eq j.1 hj1 j.1 hj1
        change c' (Fin.cast hlen_pb2.symm j) *
          (⟨(pb.2.getD j.1 (fun _ => inp.ops.zero)) (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩)⟩ :
            F2qCarrier inp.ops) = c' (Fin.cast hlen_pb2.symm j)
        rw [hp, mul_one]
      · intro k _ hkj
        have hk2 : k.1 < pb.2.length := hlen_pb2.symm ▸ k.2
        have hk1 : k.1 < pb.1.length := hlen_pb1.symm ▸ k.2
        have hp : (⟨(pb.2.getD k.1 (fun _ => inp.ops.zero))
            (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩)⟩ : F2qCarrier inp.ops) = 0 := by
          rw [List.getD_eq_getElem _ _ hk2, List.getD_eq_getElem _ _ hj1]
          have hkj' : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
          simpa [hkj'] using hinv.pivot_eq k.1 hk1 j.1 hj1
        change c' (Fin.cast hlen_pb2.symm k) *
          (⟨(pb.2.getD k.1 (fun _ => inp.ops.zero)) (pb.1.getD j.1 ⟨0, by have := hv.hm_ge2; omega⟩)⟩ :
            F2qCarrier inp.ops) = 0
        rw [hp, mul_zero]
      · intro hj_u; exact absurd (Finset.mem_univ j) hj_u
    conv_lhs => rw [hx_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [hc_eq k]

private theorem quad_sum_finset {F V : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (qs : Char2QuadSpace F V) {n : ℕ}
    (s : Finset (Fin n)) (c : Fin n → F) (b : Fin n → V) :
    qs.Q (∑ i ∈ s, c i • b i) =
      (∑ i ∈ s, c i ^ 2 * qs.Q (b i)) +
        ∑ i ∈ s, ∑ j ∈ s, if i.1 < j.1 then c i * c j * qs.B (b i) (b j) else 0 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, add_zero]
    have := qs.Q_smul 0 0; simpa using this
  | @insert a s ha ih =>
    have hB_sum_right : ∀ (t : Finset (Fin n)) (u : V) (f : Fin n → V),
        qs.B u (∑ i ∈ t, f i) = ∑ i ∈ t, qs.B u (f i) := by
      intro t u f; induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; have := qs.B_smul_right 0 u 0; simpa using this
      | @insert x t hx iht => rw [Finset.sum_insert hx, Finset.sum_insert hx, qs.B_add_right, iht]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, qs.polar, qs.Q_smul, ih,
      Finset.sum_insert ha]
    have hBa : qs.B (c a • b a) (∑ i ∈ s, c i • b i) =
        ∑ i ∈ s, c a * c i * qs.B (b a) (b i) := by
      rw [qs.B_smul_left, hB_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [qs.B_smul_right]; ring
    have haa : (∑ j ∈ s, if a.1 < j.1 then c a * c j * qs.B (b a) (b j) else 0) +
        ∑ i ∈ s, (if i.1 < a.1 then c i * c a * qs.B (b i) (b a) else 0) =
        ∑ i ∈ s, c a * c i * qs.B (b a) (b i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h ▸ hi)
      rcases lt_or_gt_of_ne hne with hia | hai
      · have h1 : ¬(a.1 < i.1) := by omega
        simp only [h1, ite_false, hia, ite_true, zero_add, qs.B_symm (b i) (b a)]; ring
      · have h1 : ¬(i.1 < a.1) := by omega
        simp only [hai, ite_true, h1, ite_false, add_zero]
    have houter : (∑ j ∈ insert a s, if a.1 < j.1 then c a * c j * qs.B (b a) (b j) else 0) =
        ∑ j ∈ s, if a.1 < j.1 then c a * c j * qs.B (b a) (b j) else 0 := by
      rw [Finset.sum_insert ha]; simp only [lt_irrefl, ite_false, zero_add]
    have hinner : (∑ i ∈ s, ∑ j ∈ insert a s, if i.1 < j.1 then c i * c j * qs.B (b i) (b j) else 0) =
        (∑ i ∈ s, if i.1 < a.1 then c i * c a * qs.B (b i) (b a) else 0) +
          ∑ i ∈ s, ∑ j ∈ s, if i.1 < j.1 then c i * c j * qs.B (b i) (b j) else 0 := by
      simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib]
    rw [hBa, houter, hinner]
    linear_combination -haa

theorem toChar2QuadSpace_Q_apply {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (h : checkF2qOps ops = true) [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    [CharP (F2qCarrier ops) 2] (v : Fin n → F2qCarrier ops) :
    (toChar2QuadSpace ops qMat h hF).Q v =
      ∑ i : Fin n, ∑ j : Fin n, (⟨qMat i j⟩ : F2qCarrier ops) * (v i * v j) := by
  dsimp only [toChar2QuadSpace]
  exact evalQuadF2q_eq_sum ops h hF qMat v

/-- Linear equivalence between `V' = perpSubmodule qs e f` and `𝔽_q^{2(m₀ - 1)}` via the RREF
basis computed by `f2qVPerpBasis`. -/
noncomputable def f2qVPerpEquiv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {e f : Fin (2 * inp.m₀) → Fin inp.q}
    (heQ : evalQuadF2q inp.ops inp.qMat e = inp.ops.zero)
    (hfQ : evalQuadF2q inp.ops inp.qMat f = inp.ops.zero)
    (hBef : evalPolarF2q inp.ops inp.qMat e f ≠ inp.ops.zero) :
    perpSubmodule (toChar2QuadSpace inp.ops inp.qMat hv.hops hF)
        (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) ≃ₗ[F2qCarrier inp.ops]
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
  let pb := f2qVPerpBasis inp.ops inp.qMat e f
  let hspec := f2qVPerpBasis_spec hv hF heQ hfQ hBef
  let bVec : Fin (2 * (inp.m₀ - 1)) → Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
    fun k => vecToCarrier (pb.2.getD k.1 (fun _ => inp.ops.zero)) inp.ops
  let pivAt : Fin (2 * (inp.m₀ - 1)) → Fin (2 * inp.m₀) :=
    fun k => pb.1.getD k.1 ⟨0, by have := hv.hm_ge2; omega⟩
  { toFun := fun x k => x.1 (pivAt k)
    invFun := fun c => ⟨∑ k : Fin (2 * (inp.m₀ - 1)), c k • bVec k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hspec.2.2.2.1 k)⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun x => Subtype.ext (hspec.2.2.2.2.2 x).symm
    right_inv := fun c => by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · have hp := hspec.2.2.2.2.1 j j
        rw [ite_eq_left_iff.2 (fun h => absurd rfl h)] at hp
        change c j * (⟨(pb.2.getD j.1 (fun _ => inp.ops.zero)) (pivAt j)⟩ : F2qCarrier inp.ops) = c j
        rw [hp, mul_one]
      · intro k _ hkj
        have hp := hspec.2.2.2.2.1 k j
        rw [ite_eq_right_iff.2 (fun h => absurd h hkj)] at hp
        change c k * (⟨(pb.2.getD k.1 (fun _ => inp.ops.zero)) (pivAt j)⟩ : F2qCarrier inp.ops) = 0
        rw [hp, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj }

theorem inducedHyperbolicSubInput_Q_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero)
    (c : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    let inp' := inducedHyperbolicSubInput inp ie jf
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    let qs' := toChar2QuadSpace inp.ops inp'.qMat hv.hops hF
    let heQ := hv.hsReps_mem_sing _ (List.getElem_mem hie)
    let hfQ := hv.hsReps_mem_sing _ (List.getElem_mem hjf)
    let eV' := f2qVPerpEquiv hv hF heQ hfQ hBef
    qs'.Q c = qs.Q (eV'.symm c).1 := by
  intro inp' qs _ heQ hfQ eV'
  let e := inp.sReps[ie]
  let f := inp.sReps[jf]
  let qMat' : Fin (2 * (inp.m₀ - 1)) → Fin (2 * (inp.m₀ - 1)) → Fin inp.q := inp'.qMat
  let qs' := toChar2QuadSpace inp.ops qMat' hv.hops hF
  have hQ_base : ∀ v : Fin (2 * inp.m₀) → Fin inp.q,
      (⟨evalQuadF2q inp.ops inp.qMat v⟩ : F2qCarrier inp.ops) = qs.Q (vecToCarrier v inp.ops) := fun v => by
    rw [evalQuadF2q_eq_sum inp.ops hv.hops hF, toChar2QuadSpace_Q_apply]; rfl
  have hB_base : ∀ u v : Fin (2 * inp.m₀) → Fin inp.q,
      (⟨evalPolarF2q inp.ops inp.qMat u v⟩ : F2qCarrier inp.ops) =
        qs.B (vecToCarrier u inp.ops) (vecToCarrier v inp.ops) := fun u v => by
    subst hF; rfl
  have he_eq : inp.sReps.getD ie (fun _ => inp.ops.zero) = e := List.getD_eq_getElem _ _ hie
  have hf_eq : inp.sReps.getD jf (fun _ => inp.ops.zero) = f := List.getD_eq_getElem _ _ hjf
  let pb := f2qVPerpBasis inp.ops inp.qMat e f
  let bVec : Fin (2 * (inp.m₀ - 1)) → Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
    fun k => vecToCarrier (pb.2.getD k.1 (fun _ => inp.ops.zero)) inp.ops
  have hqs'_Q : qs'.Q c =
      (∑ i : Fin (2 * (inp.m₀ - 1)), (c i) ^ 2 * qs.Q (bVec i)) +
        ∑ i : Fin (2 * (inp.m₀ - 1)), ∑ j : Fin (2 * (inp.m₀ - 1)),
          if i.1 < j.1 then c i * c j * qs.B (bVec i) (bVec j) else 0 := by
    rw [toChar2QuadSpace_Q_apply]
    have hqMat' : ∀ i j : Fin (2 * (inp.m₀ - 1)),
        (⟨qMat' i j⟩ : F2qCarrier inp.ops) =
          if i.1 < j.1 then qs.B (bVec i) (bVec j)
          else if i.1 = j.1 then qs.Q (bVec i) else 0 := fun i j => by
      dsimp only [qMat', inp', inducedHyperbolicSubInput]
      rw [he_eq, hf_eq]
      split_ifs with h1 h2
      · exact hB_base _ _
      · exact hQ_base _
      · exact (f2q_zero_def' hv.hops hF).symm
    simp_rw [hqMat']
    have hsplit : (∑ i : Fin (2 * (inp.m₀ - 1)), ∑ j : Fin (2 * (inp.m₀ - 1)),
        (if i.1 < j.1 then qs.B (bVec i) (bVec j) else if i.1 = j.1 then qs.Q (bVec i) else 0) *
          (c i * c j)) =
        (∑ i : Fin (2 * (inp.m₀ - 1)),
          ∑ j : Fin (2 * (inp.m₀ - 1)), (if i.1 = j.1 then c i ^ 2 * qs.Q (bVec i) else 0)) +
          ∑ i : Fin (2 * (inp.m₀ - 1)), ∑ j : Fin (2 * (inp.m₀ - 1)),
            if i.1 < j.1 then c i * c j * qs.B (bVec i) (bVec j) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : i.1 < j.1
      · simp [h1, Nat.ne_of_lt h1]; ring
      · by_cases h2 : i.1 = j.1
        · have hij : i = j := Fin.ext h2
          subst hij; simp; ring
        · simp [h1, h2]
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
      simp [hij]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  change qs'.Q c = qs.Q (eV'.symm c).1
  rw [hqs'_Q]
  exact (quad_sum_finset qs Finset.univ c bVec).symm

private theorem inducedHyperbolicSubInput_nondeg_Q0 {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm3 : 3 ≤ inp.m₀) [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero) :
    let inp' := inducedHyperbolicSubInput inp ie jf
    (∀ u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      (∀ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        evalPolarF2q inp.ops inp'.qMat (fun i => (u i).val) (fun i => (v i).val) = inp.ops.zero) →
      u = fun _ => ⟨inp.ops.zero⟩) ∧
    ((Fintype.card {v : Fin (2 * (inp.m₀ - 1)) → Fin inp.q //
        evalQuadF2q inp.ops inp'.qMat v = inp.ops.zero} : ℤ) =
      (inp.q : ℤ) ^ (2 * (inp.m₀ - 1) - 1) +
        inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ ((inp.m₀ - 1) - 1)) := by
  let inp' := inducedHyperbolicSubInput inp ie jf
  let qMat' : Fin (2 * (inp.m₀ - 1)) → Fin (2 * (inp.m₀ - 1)) → Fin inp.q := inp'.qMat
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  let qs' := toChar2QuadSpace inp.ops qMat' hv.hops hF
  let e := inp.sReps[ie]
  let f := inp.sReps[jf]
  have heQ : evalQuadF2q inp.ops inp.qMat e = inp.ops.zero :=
    hv.hsReps_mem_sing _ (List.getElem_mem hie)
  have hfQ : evalQuadF2q inp.ops inp.qMat f = inp.ops.zero :=
    hv.hsReps_mem_sing _ (List.getElem_mem hjf)
  generalize heV'_eq : f2qVPerpEquiv hv hF heQ hfQ hBef = eV'
  have hQ_eq : ∀ c : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      qs'.Q c = qs.Q (eV'.symm c).1 := fun c => by
    rw [← heV'_eq]
    exact inducedHyperbolicSubInput_Q_eq hv hF hie hjf hBef c
  have hB_eq : ∀ u v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      qs'.B u v = qs.B (eV'.symm u).1 (eV'.symm v).1 := fun u v => by
    have h1 := qs'.polar u v
    have h2 := qs.polar (eV'.symm u).1 (eV'.symm v).1
    have hsum : (eV'.symm (u + v)).1 = (eV'.symm u).1 + (eV'.symm v).1 := by
      rw [map_add]; rfl
    rw [hQ_eq (u + v), hQ_eq u, hQ_eq v, hsum] at h1
    linear_combination -h1 + h2
  have hev_Q : qs.Q (vecToCarrier e inp.ops) = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF e).2 heQ
  have hfv_Q : qs.Q (vecToCarrier f inp.ops) = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF f).2 hfQ
  have hBef_ne : qs.B (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) ≠ 0 := fun h0 =>
    hBef ((toChar2QuadSpace_B_eq_zero_iff hv.hops hF e f).1 h0)
  let e₁ := (qs.B (vecToCarrier e inp.ops) (vecToCarrier f inp.ops))⁻¹ • vecToCarrier e inp.ops
  let f₁ := vecToCarrier f inp.ops
  have he₁_Q : qs.Q e₁ = 0 := by rw [qs.Q_smul, hev_Q, mul_zero]
  have he₁f : qs.B e₁ f₁ = 1 := by rw [qs.B_smul_left, inv_mul_cancel₀ hBef_ne]
  have hperp_eq : perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) =
      perpSubmodule qs e₁ f₁ := by
    ext x; constructor <;> rintro ⟨hx1, hx2⟩
    · exact ⟨by rw [qs.B_smul_left, hx1, mul_zero], hx2⟩
    · refine ⟨?_, hx2⟩
      have hx1' : (qs.B (vecToCarrier e inp.ops) (vecToCarrier f inp.ops))⁻¹ *
          qs.B (vecToCarrier e inp.ops) x = 0 := by
        simpa [e₁, qs.B_smul_left] using hx1
      exact (mul_eq_zero.1 hx1').resolve_left (inv_ne_zero hBef_ne)
  have hB_nondeg : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext i; rw [congrFun h0 i]; exact hz.symm
  have hmem_ef_1f : ∀ {x}, x ∈ perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) →
      x ∈ perpSubmodule qs e₁ f₁ := fun hx => hperp_eq ▸ hx
  have hmem_1f_ef : ∀ {x}, x ∈ perpSubmodule qs e₁ f₁ →
      x ∈ perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) := fun hx => hperp_eq.symm ▸ hx
  refine ⟨?_, ?_⟩
  · intro u hu
    have hu_B : ∀ v, qs'.B u v = 0 := fun v =>
      (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 (hu v)
    have hperp_nd := perpSubmodule_nondeg qs hB_nondeg e₁ f₁ he₁_Q hfv_Q he₁f
    have hsub_u : (⟨(eV'.symm u).1, hmem_ef_1f (eV'.symm u).2⟩ : perpSubmodule qs e₁ f₁) = 0 := by
      apply hperp_nd
      intro v
      have h0 := hu_B (eV' ⟨v.1, hmem_1f_ef v.2⟩)
      rw [hB_eq, eV'.symm_apply_apply] at h0
      exact h0
    have he0 : eV'.symm u = 0 := Subtype.ext (congrArg Subtype.val hsub_u : (eV'.symm u).1 = 0)
    have hu0 : u = (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) := by
      rw [← eV'.apply_symm_apply u, he0, map_zero]
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    funext k; rw [congrFun hu0 k, Pi.zero_apply, hz]
  · have hQ0_V := valid_Q0_card hv hF
    dsimp only at hQ0_V
    have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
        2 * inp.m₀ := by simp
    obtain ⟨_, hV'_Q0, _⟩ :=
      hyperbolicPerp_Q0_card_exact qs hv.hm_ge2 hdimV hv.hε hQ0_V e₁ f₁ he₁_Q hfv_Q he₁f
    rw [f2qCarrier_card] at hV'_Q0
    have heqv1 : {v : Fin (2 * (inp.m₀ - 1)) → Fin inp.q //
        evalQuadF2q inp.ops inp'.qMat v = inp.ops.zero} ≃
        {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // qs'.Q v = 0} :=
      { toFun := fun ⟨v, hvQ⟩ => ⟨vecToCarrier v inp.ops, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF v).2 hvQ⟩
        invFun := fun ⟨v, hvQ⟩ => ⟨fun i => (v i).val, (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).1 hvQ⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have heqv2 : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // qs'.Q v = 0} ≃
        {x : perpSubmodule qs e₁ f₁ // qs.Q x.1 = 0} :=
      { toFun := fun ⟨v, hvQ⟩ => ⟨⟨(eV'.symm v).1, hmem_ef_1f (eV'.symm v).2⟩, by
          change qs.Q (eV'.symm v).1 = 0; rw [← hQ_eq v, hvQ]⟩
        invFun := fun ⟨x, hxQ⟩ => ⟨eV' ⟨x.1, hmem_1f_ef x.2⟩, by
          rw [hQ_eq, eV'.symm_apply_apply]; exact hxQ⟩
        left_inv := fun ⟨v, _⟩ => Subtype.ext (eV'.apply_symm_apply v)
        right_inv := fun ⟨⟨x, hx_mem⟩, hxQ⟩ => by
          dsimp only
          apply Subtype.ext
          dsimp only
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (eV'.symm_apply_apply ⟨x, hmem_1f_ef hx_mem⟩) }
    rw [Fintype.card_congr (heqv1.trans heqv2), ← Nat.card_eq_fintype_card, hV'_Q0]
    have hexp : inp.m₀ - 2 = inp.m₀ - 1 - 1 := by omega
    rw [hexp]

private theorem inducedHyperbolicSubInput_sReps_valid {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm3 : 3 ≤ inp.m₀) [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero) :
    let inp' := inducedHyperbolicSubInput inp ie jf
    inp'.sReps.Nodup ∧
      (∀ s' ∈ inp'.sReps, ∃ k, s' k ≠ inp.ops.zero) ∧
      (∀ s' ∈ inp'.sReps, evalQuadF2q inp.ops inp'.qMat s' = inp.ops.zero) ∧
      (∀ i j : Fin inp'.sReps.length, i ≠ j → projEqB inp.ops inp'.sReps[i] inp'.sReps[j] = false) ∧
      (∀ v' : Fin (2 * (inp.m₀ - 1)) → Fin inp.q,
        (∃ i, v' i ≠ inp.ops.zero) → evalQuadF2q inp.ops inp'.qMat v' = inp.ops.zero →
        ∃ s' ∈ inp'.sReps, projEqB inp.ops s' v' = true) := by
  let inp' := inducedHyperbolicSubInput inp ie jf
  let qMat' : Fin (2 * (inp.m₀ - 1)) → Fin (2 * (inp.m₀ - 1)) → Fin inp.q := inp'.qMat
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  let qs' := toChar2QuadSpace inp.ops qMat' hv.hops hF
  let e := inp.sReps[ie]
  let f := inp.sReps[jf]
  have he_eq : inp.sReps.getD ie (fun _ => inp.ops.zero) = e := List.getD_eq_getElem _ _ hie
  have hf_eq : inp.sReps.getD jf (fun _ => inp.ops.zero) = f := List.getD_eq_getElem _ _ hjf
  have heQ : evalQuadF2q inp.ops inp.qMat e = inp.ops.zero :=
    hv.hsReps_mem_sing _ (List.getElem_mem hie)
  have hfQ : evalQuadF2q inp.ops inp.qMat f = inp.ops.zero :=
    hv.hsReps_mem_sing _ (List.getElem_mem hjf)
  generalize heV'_eq : f2qVPerpEquiv hv hF heQ hfQ hBef = eV'
  have hQ_eq : ∀ c : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      qs'.Q c = qs.Q (eV'.symm c).1 := fun c => by
    rw [← heV'_eq]
    exact inducedHyperbolicSubInput_Q_eq hv hF hie hjf hBef c
  let pb := f2qVPerpBasis inp.ops inp.qMat e f
  let pivAt : Fin (2 * (inp.m₀ - 1)) → Fin (2 * inp.m₀) :=
    fun k => pb.1.getD k.1 ⟨0, by omega⟩
  let filt := inp.sReps.filter fun s =>
    evalPolarF2q inp.ops inp.qMat e s == inp.ops.zero &&
    evalPolarF2q inp.ops inp.qMat f s == inp.ops.zero
  let sReps' : List (Fin (2 * (inp.m₀ - 1)) → Fin inp.q) := filt.map fun s k => s (pivAt k)
  have hsReps'_eq : inp'.sReps = sReps' := by
    dsimp only [inp', inducedHyperbolicSubInput, sReps', filt, pivAt, pb]
    rw [he_eq, hf_eq]
  have hfilt_mem : ∀ {s}, s ∈ filt →
      vecToCarrier s inp.ops ∈ perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) := by
    intro s hs
    simp only [filt, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hs
    exact ⟨(toChar2QuadSpace_B_eq_zero_iff hv.hops hF e s).2 hs.2.1,
      (toChar2QuadSpace_B_eq_zero_iff hv.hops hF f s).2 hs.2.2⟩
  have hmap_eq : ∀ {s} (hs : s ∈ filt),
      vecToCarrier (fun k => s (pivAt k)) inp.ops = eV' ⟨vecToCarrier s inp.ops, hfilt_mem hs⟩ := by
    intro s hs; rw [← heV'_eq]; rfl
  have hfilt_nodup : filt.Nodup := hv.hsReps_nodup.filter _
  have hsReps'_nodup : sReps'.Nodup := by
    refine (List.nodup_map_iff_inj_on hfilt_nodup).2 ?_
    intro s₁ hs₁ s₂ hs₂ heq
    have hc := congrArg (fun fn => eV'.symm (vecToCarrier fn inp.ops)) heq
    rw [hmap_eq hs₁, hmap_eq hs₂, eV'.symm_apply_apply, eV'.symm_apply_apply] at hc
    exact funext fun i => congrArg F2qCarrier.val (congrFun (congrArg Subtype.val hc) i)
  have hsReps'_nz : ∀ s' ∈ sReps', ∃ k, s' k ≠ inp.ops.zero := by
    intro s' hs'
    rw [List.mem_map] at hs'
    obtain ⟨s, hs_mem, rfl⟩ := hs'
    have hs_in : s ∈ inp.sReps := (List.mem_filter.1 hs_mem).1
    obtain ⟨i, hi⟩ := hv.hsReps_mem_nonzero s hs_in
    by_contra hall; push Not at hall
    have hv0 : vecToCarrier (fun k => s (pivAt k)) inp.ops = 0 := funext fun k => by
      change (⟨s (pivAt k)⟩ : F2qCarrier inp.ops) = 0
      rw [hall k, f2q_zero_def' hv.hops hF]
    rw [hmap_eq hs_mem] at hv0
    have hs0 := congrArg (fun y => (eV'.symm y).1) hv0
    rw [eV'.symm_apply_apply, map_zero] at hs0
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    exact hi ((congrArg F2qCarrier.val (congrFun hs0 i)).trans (congrArg F2qCarrier.val hz))
  have hsReps'_sing : ∀ s' ∈ sReps', evalQuadF2q inp.ops qMat' s' = inp.ops.zero := by
    intro s' hs'
    rw [List.mem_map] at hs'
    obtain ⟨s, hs_mem, rfl⟩ := hs'
    have hs_in : s ∈ inp.sReps := (List.mem_filter.1 hs_mem).1
    have hQs : qs.Q (vecToCarrier s inp.ops) = 0 :=
      (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF s).2 (hv.hsReps_mem_sing s hs_in)
    rw [← toChar2QuadSpace_Q_eq_zero_iff hv.hops hF]
    change qs'.Q (vecToCarrier (fun k => s (pivAt k)) inp.ops) = 0
    rw [hmap_eq hs_mem, hQ_eq, eV'.symm_apply_apply]
    exact hQs
  have hsReps'_nonprop : ∀ i j : Fin sReps'.length, i ≠ j →
      projEqB inp.ops sReps'[i] sReps'[j] = false := by
    intro i j hij
    by_contra htrue
    have htb : projEqB inp.ops sReps'[i] sReps'[j] = true := Bool.eq_true_of_not_eq_false htrue
    obtain ⟨c, hc_ne, hsmul⟩ := (projEqB_iff hv.hops hF _ _).1 htb
    have hsi_mem : sReps'[i] ∈ sReps' := List.getElem_mem i.2
    have hsj_mem : sReps'[j] ∈ sReps' := List.getElem_mem j.2
    obtain ⟨si, hsi_f, hsi_eq⟩ := List.mem_map.1 hsi_mem
    obtain ⟨sj, hsj_f, hsj_eq⟩ := List.mem_map.1 hsj_mem
    have hsi_v : vecToCarrier sReps'[i] inp.ops = eV' ⟨vecToCarrier si inp.ops, hfilt_mem hsi_f⟩ := by
      rw [← hsi_eq]; exact hmap_eq hsi_f
    have hsj_v : vecToCarrier sReps'[j] inp.ops = eV' ⟨vecToCarrier sj inp.ops, hfilt_mem hsj_f⟩ := by
      rw [← hsj_eq]; exact hmap_eq hsj_f
    change vecToCarrier sReps'[i] inp.ops = c • vecToCarrier sReps'[j] inp.ops at hsmul
    rw [hsi_v, hsj_v] at hsmul
    have hsmul' : eV' ⟨vecToCarrier si inp.ops, hfilt_mem hsi_f⟩ =
        eV' (c • ⟨vecToCarrier sj inp.ops, hfilt_mem hsj_f⟩) :=
      hsmul.trans (eV'.map_smul c ⟨vecToCarrier sj inp.ops, hfilt_mem hsj_f⟩).symm
    have hsub := eV'.injective hsmul'
    have hvec_eq : vecToCarrier si inp.ops = c • vecToCarrier sj inp.ops := congrArg Subtype.val hsub
    have hproj : projEqB inp.ops si sj = true := (projEqB_iff hv.hops hF si sj).2 ⟨c, hc_ne, hvec_eq⟩
    have hsi_s : si ∈ inp.sReps := (List.mem_filter.1 hsi_f).1
    have hsj_s : sj ∈ inp.sReps := (List.mem_filter.1 hsj_f).1
    obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.1 hsi_s
    obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.1 hsj_s
    have hij0 : i0 = j0 := by
      by_contra hne0
      have hf := hv.hsReps_pair_nonprop ⟨i0, hi0⟩ ⟨j0, hj0⟩ (fun h => hne0 (Fin.ext_iff.1 h))
      change projEqB inp.ops inp.sReps[i0] inp.sReps[j0] = false at hf
      rw [hproj] at hf; simp at hf
    subst hij0
    exact hij (Fin.ext ((hsReps'_nodup.getElem_inj_iff).1 (hsi_eq.symm.trans hsj_eq)))
  have hsReps'_comp : ∀ v' : Fin (2 * (inp.m₀ - 1)) → Fin inp.q,
      (∃ i, v' i ≠ inp.ops.zero) → evalQuadF2q inp.ops qMat' v' = inp.ops.zero →
      ∃ s' ∈ sReps', projEqB inp.ops s' v' = true := by
    intro v' hv'_nz hv'_Q
    generalize hw_eq : eV'.symm (vecToCarrier v' inp.ops) = w
    have hw_nz : ∃ i, (w.1 i).val ≠ inp.ops.zero := by
      by_contra h0; push Not at h0
      have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
      have hw0 : w = 0 := Subtype.ext (funext fun i => F2qCarrier.ext ((h0 i).trans (congrArg F2qCarrier.val hz.symm)))
      have hv0 : vecToCarrier v' inp.ops = 0 := by
        rw [← eV'.apply_symm_apply (vecToCarrier v' inp.ops), hw_eq, hw0, eV'.map_zero]
      obtain ⟨i, hi⟩ := hv'_nz
      exact hi ((congrArg F2qCarrier.val (congrFun hv0 i)).trans (congrArg F2qCarrier.val hz))
    have hw_Q : evalQuadF2q inp.ops inp.qMat (fun i => (w.1 i).val) = inp.ops.zero := by
      rw [← toChar2QuadSpace_Q_eq_zero_iff hv.hops hF]
      have hw_q1 : qs.Q (eV'.symm (vecToCarrier v' inp.ops)).1 = 0 := by
        rw [← hQ_eq (vecToCarrier v' inp.ops)]
        exact (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF v').2 hv'_Q
      rw [hw_eq] at hw_q1
      exact hw_q1
    obtain ⟨s, hs_mem, hs_proj⟩ := hv.hsReps_complete (fun i => (w.1 i).val) hw_nz hw_Q
    obtain ⟨c, hc_ne, hsmul⟩ := (projEqB_iff hv.hops hF s (fun i => (w.1 i).val)).1 hs_proj
    have hs_in_V' : vecToCarrier s inp.ops ∈
        perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops) := by
      have hw_e : qs.B (vecToCarrier e inp.ops) w.1 = 0 := w.2.1
      have hw_f : qs.B (vecToCarrier f inp.ops) w.1 = 0 := w.2.2
      change vecToCarrier s inp.ops = c • w.1 at hsmul
      refine ⟨?_, ?_⟩
      · rw [hsmul, qs.B_smul_right, hw_e, mul_zero]
      · rw [hsmul, qs.B_smul_right, hw_f, mul_zero]
    have hs_filt : s ∈ filt := by
      rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨hs_mem, (toChar2QuadSpace_B_eq_zero_iff hv.hops hF e s).1 hs_in_V'.1,
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF f s).1 hs_in_V'.2⟩
    refine ⟨fun k => s (pivAt k), ?_, ?_⟩
    · rw [List.mem_map]; exact ⟨s, hs_filt, rfl⟩
    · rw [projEqB_iff hv.hops hF]
      refine ⟨c, hc_ne, ?_⟩
      change vecToCarrier (fun k => s (pivAt k)) inp.ops = c • vecToCarrier v' inp.ops
      rw [hmap_eq hs_filt]
      have hc_eq : (⟨vecToCarrier s inp.ops, hfilt_mem hs_filt⟩ :
          perpSubmodule qs (vecToCarrier e inp.ops) (vecToCarrier f inp.ops)) = c • w :=
        Subtype.ext hsmul
      rw [hc_eq, map_smul, ← hw_eq, eV'.apply_symm_apply]
  have hpack : ∀ {sr1 sr2 : List (Fin (2 * (inp.m₀ - 1)) → Fin inp.q)}, sr1 = sr2 →
      sr2.Nodup →
      (∀ s' ∈ sr2, ∃ k, s' k ≠ inp.ops.zero) →
      (∀ s' ∈ sr2, evalQuadF2q inp.ops qMat' s' = inp.ops.zero) →
      (∀ i j : Fin sr2.length, i ≠ j → projEqB inp.ops sr2[i] sr2[j] = false) →
      (∀ v' : Fin (2 * (inp.m₀ - 1)) → Fin inp.q,
        (∃ i, v' i ≠ inp.ops.zero) → evalQuadF2q inp.ops qMat' v' = inp.ops.zero →
        ∃ s' ∈ sr2, projEqB inp.ops s' v' = true) →
      sr1.Nodup ∧
      (∀ s' ∈ sr1, ∃ k, s' k ≠ inp.ops.zero) ∧
      (∀ s' ∈ sr1, evalQuadF2q inp.ops qMat' s' = inp.ops.zero) ∧
      (∀ i j : Fin sr1.length, i ≠ j → projEqB inp.ops sr1[i] sr1[j] = false) ∧
      (∀ v' : Fin (2 * (inp.m₀ - 1)) → Fin inp.q,
        (∃ i, v' i ≠ inp.ops.zero) → evalQuadF2q inp.ops qMat' v' = inp.ops.zero →
        ∃ s' ∈ sr1, projEqB inp.ops s' v' = true) := by
    rintro sr1 _ rfl h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
  exact hpack hsReps'_eq hsReps'_nodup hsReps'_nz hsReps'_sing hsReps'_nonprop hsReps'_comp

theorem inducedHyperbolicSubInput_valid {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm3 : 3 ≤ inp.m₀) {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero) :
    ValidOrth2fQuad (inducedHyperbolicSubInput inp ie jf) := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  obtain ⟨hnd, hq0⟩ := inducedHyperbolicSubInput_nondeg_Q0 hv hm3 rfl hie hjf hBef
  obtain ⟨h1, h2, h3, h4, h5⟩ := inducedHyperbolicSubInput_sReps_valid hv hm3 rfl hie hjf hBef
  have hq0' := (congrArg (Nat.cast (R := ℤ)) (@Fintype.card_congr _ _
    (@Subtype.fintype _ _ (fun v => inferInstance) Pi.instFintype)
    (@Subtype.fintype _ _ (Classical.decPred _) Pi.instFintype)
    (Equiv.refl {v : Fin (2 * (inp.m₀ - 1)) → Fin inp.q //
      evalQuadF2q inp.ops (inducedHyperbolicSubInput inp ie jf).qMat v = inp.ops.zero}))).trans hq0
  exact ⟨by change 2 ≤ inp.m₀ - 1; omega, hv.hq_ge2, hv.hq_even, hv.hε, hv.hops,
    hnd, hq0', h1, h2, h3, h4, h5⟩

private theorem list_filter_range_map_getElem {α : Type*} (l : List α) (p : α → Bool) (d : α) :
    ((List.range l.length).filter fun i => p (l.getD i d)).map (fun i => l.getD i d) =
      l.filter p := by
  have h1 : ∀ (n : ℕ) (hn : n ≤ l.length),
      ((List.range n).filter fun i => p (l.getD i d)).map (fun i => l.getD i d) =
        (l.take n).filter p := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.filter_append, List.map_append, ih (Nat.le_of_lt hn),
        List.take_succ_eq_append_getElem (by omega), List.filter_append]
      congr 1
      have hgd : l[n]?.getD d = l[n]'(by omega) := by
        simpa [List.getD] using List.getD_eq_getElem l d (by omega)
      by_cases hp : p (l[n]'(by omega)) = true
      · have hfilt1 : List.filter (fun i => p (l.getD i d)) [n] = [n] := by
          simp [List.getD, hgd, hp]
        have hfilt2 : List.filter p [l[n]'(by omega)] = [l[n]'(by omega)] := by simp [hp]
        rw [hfilt1, hfilt2]; simp [List.getD, hgd]
      · have hfilt1 : List.filter (fun i => p (l.getD i d)) [n] = [] := by
          simp [List.getD, hgd, hp]
        have hfilt2 : List.filter p [l[n]'(by omega)] = [] := by simp [hp]
        rw [hfilt1, hfilt2]; simp
  have h2 := h1 l.length (le_refl l.length)
  rwa [List.take_length] at h2

theorem sPrimeIndices_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length) :
    let sp := sPrimeIndices inp ie jf
    let inp' := inducedHyperbolicSubInput inp ie jf
    let pb := f2qVPerpBasis inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf]
    let pivAt : Fin (2 * inp'.m₀) → Fin (2 * inp.m₀) :=
      fun k => pb.1.getD k.1 ⟨0, by have := hv.hm_ge2; omega⟩
    sp.Nodup ∧ (∀ x ∈ sp, x < inp.sReps.length) ∧ sp.length = inp'.sReps.length ∧
      (∀ (i : ℕ) (hi : i < sp.length) (hi' : i < inp'.sReps.length),
        have hlt : sp[i] < inp.sReps.length := by
          have hx := List.mem_filter.1 (List.getElem_mem hi)
          exact List.mem_range.1 hx.1
        evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[sp[i]] = inp.ops.zero ∧
        evalPolarF2q inp.ops inp.qMat inp.sReps[jf] inp.sReps[sp[i]] = inp.ops.zero ∧
        inp'.sReps[i]'hi' = fun k => inp.sReps[sp[i]] (pivAt k)) := by
  intro sp inp' pb pivAt
  have he_eq : inp.sReps.getD ie (fun _ => inp.ops.zero) = inp.sReps[ie] :=
    List.getD_eq_getElem _ _ hie
  have hf_eq : inp.sReps.getD jf (fun _ => inp.ops.zero) = inp.sReps[jf] :=
    List.getD_eq_getElem _ _ hjf
  have hsp_nodup : sp.Nodup := (List.nodup_range).filter _
  have hsp_lt : ∀ x ∈ sp, x < inp.sReps.length := fun x hx =>
    List.mem_range.1 (List.mem_filter.1 hx).1
  let pred : (Fin (2 * inp.m₀) → Fin inp.q) → Bool := fun s =>
    evalPolarF2q inp.ops inp.qMat inp.sReps[ie] s == inp.ops.zero &&
    evalPolarF2q inp.ops inp.qMat inp.sReps[jf] s == inp.ops.zero
  have hsp_eq : sp = (List.range inp.sReps.length).filter fun i =>
      pred (inp.sReps.getD i (fun _ => inp.ops.zero)) := by
    dsimp only [sp, sPrimeIndices, pred]; rw [he_eq, hf_eq]
  have hfilt : sp.map (fun i => inp.sReps.getD i (fun _ => inp.ops.zero)) = inp.sReps.filter pred := by
    rw [hsp_eq]; exact list_filter_range_map_getElem inp.sReps pred (fun _ => inp.ops.zero)
  have hsp_len : sp.length = inp'.sReps.length := by
    dsimp only [inp', inducedHyperbolicSubInput]
    rw [he_eq, hf_eq, List.length_map, ← hfilt, List.length_map]
  refine ⟨hsp_nodup, hsp_lt, hsp_len, fun i hi hi' => ?_⟩
  have hmem := List.mem_filter.1 (List.getElem_mem hi)
  have hlt : sp[i] < inp.sReps.length := List.mem_range.1 hmem.1
  have hpred : pred (inp.sReps[sp[i]]) = true := by
    have hp := hmem.2
    rw [List.getD_eq_getElem _ _ hlt] at hp
    dsimp only [pred] at hp ⊢
    rw [he_eq, hf_eq] at hp
    exact hp
  have hpair : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[sp[i]] = inp.ops.zero ∧
      evalPolarF2q inp.ops inp.qMat inp.sReps[jf] inp.sReps[sp[i]] = inp.ops.zero := by
    simpa [pred, Bool.and_eq_true, beq_iff_eq] using hpred
  refine ⟨hpair.1, hpair.2, ?_⟩
  have hget_filt : (inp.sReps.filter pred)[i]'(by rw [← hfilt, List.length_map]; exact hi) =
      inp.sReps[sp[i]] := by
    have h1 := congrArg (fun l => l.getD i (fun _ => inp.ops.zero)) hfilt
    have hgi : (sp.map fun j => inp.sReps.getD j (fun _ => inp.ops.zero)).getD i (fun _ => inp.ops.zero) =
        inp.sReps[sp[i]] := by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hlt]
    have hgf : (inp.sReps.filter pred).getD i (fun _ => inp.ops.zero) =
        (inp.sReps.filter pred)[i]'(by rw [← hfilt, List.length_map]; exact hi) :=
      List.getD_eq_getElem _ _ (by rw [← hfilt, List.length_map]; exact hi)
    rw [← hgi, ← hgf, h1]
  dsimp only [inp', inducedHyperbolicSubInput] at *
  simp only [he_eq, hf_eq]
  have hi_filt : i < (inp.sReps.filter pred).length := by rw [← hfilt, List.length_map]; exact hi
  have helem : (List.map (fun s (k : Fin (2 * (inp.m₀ - 1))) => s (pivAt k))
      (inp.sReps.filter pred))[i]'(by simpa [List.length_map] using hi_filt) =
      fun k => ((inp.sReps.filter pred)[i]'hi_filt) (pivAt k) := by
    rw [List.getElem_map]; rfl
  change (List.map (fun s (k : Fin (2 * (inp.m₀ - 1))) => s (pivAt k))
      (inp.sReps.filter pred))[i]'(by simpa [List.length_map] using hi_filt) = _
  rw [helem, hget_filt]; rfl

end HyperbolicSubInput

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

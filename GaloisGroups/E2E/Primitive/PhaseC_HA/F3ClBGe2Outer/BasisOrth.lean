import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.BasisS0

/-!
# `F3.cl b ≥ 2` Orthogonal Basis & Perp Basis (`PhaseC_HA/F3ClBGe2Outer/BasisOrth.lean`)

Proves specifications for `c2OrthOddBasis?` and `c2PerpBasisQ`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section BasisOrth

private lemma c2OrthOdd_setLastInv {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (cur : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (hlen : cur.length = M.a₀) (hpos : 0 < cur.length)
    (hor : ∀ i j : Fin cur.length, QuadraticMap.polarBilin Q (vecOf C.ρ cur[i.1]) (vecOf C.ρ cur[j.1]) =
      if i = j then 2 * Q (vecOf C.ρ cur[i.1]) else 0)
    (h1k : ∀ i : Fin cur.length, i.1 < M.a₀ - 1 → Q (vecOf C.ρ cur[i.1]) = 1)
    (y d0 : Fin (M.p ^ M.dQ))
    (hyd : Q (vecOf C.ρ (cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos))) * (C.ρ y * C.ρ y) = C.ρ d0) :
    let last := cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
    let r := cur.set (cur.length - 1) (vScale C.ops y last)
    r.length = M.a₀ ∧
    (∀ i j : Fin r.length, QuadraticMap.polarBilin Q (vecOf C.ρ r[i.1]) (vecOf C.ρ r[j.1]) =
      if i = j then 2 * Q (vecOf C.ρ r[i.1]) else 0) ∧
    (∀ i : Fin r.length, Q (vecOf C.ρ r[i.1]) = if i.1 + 1 = M.a₀ then C.ρ d0 else 1) := by
  let B := QuadraticMap.polarBilin Q
  let last := cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
  have hqy : Q (vecOf C.ρ (vScale C.ops y last)) = C.ρ d0 := by
    rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, QuadraticMap.map_smul, smul_eq_mul, mul_comm]; exact hyd
  let r := cur.set (cur.length - 1) (vScale C.ops y last)
  have hrl : r.length = cur.length := List.length_set
  refine ⟨by rw [hrl, hlen], fun i j => ?_, fun i => ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [ite_eq_left rfl]; exact polar_self_eq Q _
    · rw [ite_eq_right hij]
      have hi_lt : i.1 < cur.length := Nat.lt_of_lt_of_eq i.2 hrl
      have hj_lt : j.1 < cur.length := Nat.lt_of_lt_of_eq j.2 hrl
      have hget : ∀ m : Fin r.length, r[m.1] = if m.1 = cur.length - 1 then vScale C.ops y last
          else cur[m.1]'(Nat.lt_of_lt_of_eq m.2 hrl) := fun m => by
        by_cases hm : m.1 = cur.length - 1
        · rw [ite_eq_left hm]; simp only [r, hm]; exact List.getElem_set_self (by rw [List.length_set]; exact Nat.sub_lt hpos Nat.one_pos)
        · rw [ite_eq_right hm]; exact List.getElem_set_ne (Ne.symm hm) _
      rw [hget i, hget j]
      by_cases hi : i.1 = cur.length - 1 <;> by_cases hj : j.1 = cur.length - 1
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
      · rw [ite_eq_left hi, ite_eq_right hj, vecOf_vScale C.ρ C.hT.2.2.2.2.1, LinearMap.map_smul₂, smul_eq_mul]
        have h0' := hor ⟨cur.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ ⟨j.1, hj_lt⟩
        rw [ite_eq_right (by simp [Fin.ext_iff, Ne.symm hj])] at h0'; rw [h0', mul_zero]
      · rw [ite_eq_right hi, ite_eq_left hj, vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul]
        have h0' := hor ⟨i.1, hi_lt⟩ ⟨cur.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
        rw [ite_eq_right (by simp [Fin.ext_iff, hi])] at h0'; rw [h0', mul_zero]
      · rw [ite_eq_right hi, ite_eq_right hj]
        exact (hor ⟨i.1, hi_lt⟩ ⟨j.1, hj_lt⟩).trans (ite_eq_right (fun h => hij (Fin.ext (Fin.mk.inj h))))
  · have hi_lt : i.1 < cur.length := Nat.lt_of_lt_of_eq i.2 hrl
    by_cases hi : i.1 = cur.length - 1
    · have hset_self : r[i.1] = vScale C.ops y last := by
        simp only [r, hi]; exact List.getElem_set_self (by rw [List.length_set]; exact Nat.sub_lt hpos Nat.one_pos)
      have hi_eq : i.1 + 1 = M.a₀ := by omega
      rw [hset_self, ite_eq_left hi_eq, hqy]
    · have hset_ne : r[i.1] = cur[i.1]'hi_lt := List.getElem_set_ne (Ne.symm hi) _
      have hi_ne : i.1 + 1 ≠ M.a₀ := by omega
      have hi_lt' : i.1 < M.a₀ - 1 := by omega
      rw [hset_ne, ite_eq_right hi_ne]
      exact h1k ⟨i.1, hi_lt⟩ hi_lt'

set_option maxHeartbeats 800000 in
private lemma c2OrthOdd_orthoFold {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) = Q (vecOf C.ρ u))
    (hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops qMatQ u v) = QuadraticMap.polarBilin Q (vecOf C.ρ u) (vecOf C.ρ v))
    (htwoNe : (2 : GaloisField M.p M.dQ) ≠ 0)
    (htwoK : C.ρ (C.ops.add C.ops.one C.ops.one) = 2)
    (ζ : Fin (M.p ^ M.dQ)) :
    let two := C.ops.add C.ops.one C.ops.one
    let cands := c2CandVecsA C.ops ζ M.a₀
    let orthoFn := fun (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (_ : ℕ) =>
      (cands.findSome? fun x =>
        let v := acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
          (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) x
        if evalQuadMat C.ops M.a₀ qMatQ v != C.ops.zero then some v else none).map fun enew => acc ++ [enew]
    let invO (k : ℕ) (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) : Prop :=
      acc.length = k ∧ (∀ i : Fin acc.length, Q (vecOf C.ρ acc[i.1]) ≠ 0) ∧
      (∀ i j : Fin acc.length, QuadraticMap.polarBilin Q (vecOf C.ρ acc[i.1]) (vecOf C.ρ acc[j.1]) =
        if i = j then 2 * Q (vecOf C.ρ acc[i.1]) else 0)
    (∃ es0, (List.range M.a₀).foldlM orthoFn [] = some es0 ∧ invO M.a₀ es0) ∧
    (∀ es1, (List.range M.a₀).foldlM orthoFn [] = some es1 → invO M.a₀ es1) := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K; let B := QuadraticMap.polarBilin Q
  let two := C.ops.add C.ops.one C.ops.one; let cands := c2CandVecsA C.ops ζ M.a₀
  let orthoFn := fun (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (_ : ℕ) =>
    (cands.findSome? fun x =>
      let v := acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
        (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) x
      if evalQuadMat C.ops M.a₀ qMatQ v != C.ops.zero then some v else none).map fun enew => acc ++ [enew]
  let invO (k : ℕ) (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) : Prop :=
    acc.length = k ∧ (∀ i : Fin acc.length, Q (vecOf C.ρ acc[i.1]) ≠ 0) ∧
    (∀ i j : Fin acc.length, B (vecOf C.ρ acc[i.1]) (vecOf C.ρ acc[j.1]) = if i = j then 2 * Q (vecOf C.ρ acc[i.1]) else 0)
  have hfold_eq : ∀ (l : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (w0 : Fin M.a₀ → Fin (M.p ^ M.dQ)),
      (∀ i : Fin l.length, Q (vecOf C.ρ l[i.1]) ≠ 0) →
      (∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 2 * Q (vecOf C.ρ l[i.1]) else 0) →
      vecOf C.ρ (l.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
        (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) w0) =
        vecOf C.ρ w0 - ∑ i : Fin l.length, (B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) / (2 * Q (vecOf C.ρ l[i.1]))) • vecOf C.ρ l[i.1] ∧
      ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ (l.foldl (fun w ei => vSub C.ops w (vScale C.ops
        (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w) (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) w0)) = 0 := by
    intro l; induction l using List.reverseRecOn with
    | nil => intro w0 _ _; simp
    | append_singleton l e ih =>
      intro w0 hqn hor
      have hqn' : ∀ i : Fin l.length, Q (vecOf C.ρ l[i.1]) ≠ 0 := fun i => by
        simpa [List.getElem_append_left i.2] using hqn ⟨i.1, by simp⟩
      have hor' : ∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 2 * Q (vecOf C.ρ l[i.1]) else 0 := fun i j => by
        simpa [List.getElem_append_left i.2, List.getElem_append_left j.2, Fin.ext_iff] using
          hor ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
      obtain ⟨ih_eq, ih_p⟩ := ih w0 hqn' hor'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set w1 := l.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
        (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) w0
      have hqe : Q (vecOf C.ρ e) ≠ 0 := by simpa using hqn ⟨l.length, by simp⟩
      have hden : C.ρ (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ e)) = 2 * Q (vecOf C.ρ e) := by
        rw [C.hT.2.2.2.2.1, htwoK, hQ_ff]
      have hden_ne : C.ρ (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ e)) ≠ 0 := hden ▸ mul_ne_zero htwoNe hqe
      have hv_eq : vecOf C.ρ (vSub C.ops w1 (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ e w1)
          (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ e))) e)) =
          vecOf C.ρ w1 - (B (vecOf C.ρ e) (vecOf C.ρ w1) / (2 * Q (vecOf C.ρ e))) • vecOf C.ρ e := by
        rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
          ffDiv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 hden_ne, hB_ff, hden]
      have hpe : ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ e) = 0 := fun i => by
        have h := hor ⟨i.1, by simp⟩ ⟨l.length, by simp⟩
        simp only [List.getElem_append_left i.2, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h
        exact h.trans (ite_eq_right fun he => Nat.ne_of_lt i.2 (congrArg Fin.val he))
      have hBew1 : B (vecOf C.ρ e) (vecOf C.ρ w1) = B (vecOf C.ρ e) (vecOf C.ρ w0) := by
        rw [ih_eq, map_sub, map_sum]
        have hz : ∑ i : Fin l.length, B (vecOf C.ρ e) ((B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) /
            (2 * Q (vecOf C.ρ l[i.1]))) • vecOf C.ρ l[i.1]) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            rw [map_smul, smul_eq_mul, show B (vecOf C.ρ e) (vecOf C.ρ l[i.1]) = B (vecOf C.ρ l[i.1]) (vecOf C.ρ e) from
              QuadraticMap.polar_comm Q _ _, hpe i, mul_zero]
        rw [hz, sub_zero]
      have hee : B (vecOf C.ρ e) (vecOf C.ρ e) = 2 * Q (vecOf C.ρ e) := polar_self_eq Q _
      refine ⟨?_, fun i => ?_⟩
      · have hsum_app : ∑ i : Fin (l ++ [e]).length,
            (B (vecOf C.ρ (l ++ [e])[i.1]) (vecOf C.ρ w0) / (2 * Q (vecOf C.ρ (l ++ [e])[i.1]))) •
              vecOf C.ρ (l ++ [e])[i.1] =
            (∑ i : Fin l.length,
              (B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) / (2 * Q (vecOf C.ρ l[i.1]))) • vecOf C.ρ l[i.1]) +
            (B (vecOf C.ρ e) (vecOf C.ρ w0) / (2 * Q (vecOf C.ρ e))) • vecOf C.ρ e := by
          let eL : Fin (l.length + 1) ≃ Fin (l ++ [e]).length :=
            ⟨fun i => ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; exact i.2⟩,
             fun i => ⟨i.1, by have hi := i.2; simp only [List.length_append, List.length_cons, List.length_nil] at hi; exact hi⟩,
             fun _ => by ext; rfl, fun _ => by ext; rfl⟩
          rw [← Equiv.sum_comp eL, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hget : (l ++ [e])[(eL i.castSucc).1] = l[i.1] := List.getElem_append_left i.2
            simp_rw [hget]
          · have hget : (l ++ [e])[(eL (Fin.last l.length)).1] = e := by simp [eL]
            simp_rw [hget]
        rw [hv_eq, hBew1, ih_eq, hsum_app]; module
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
        · rw [List.getElem_append_left hi, hv_eq, map_sub, map_smul, smul_eq_mul, ih_p ⟨i.1, hi⟩, hpe ⟨i.1, hi⟩, mul_zero, sub_zero]
        · simp only [hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hv_eq]
          rw [map_sub, map_smul, smul_eq_mul, hee]; field_simp [htwoNe, hqe]; ring
  have hstepO_sound : ∀ k acc a acc', invO k acc → orthoFn acc a = some acc' → invO (k + 1) acc' := by
    intro k acc a acc' ⟨hlen, hqn, hor⟩ hs
    simp only [orthoFn, Option.map_eq_some_iff] at hs; rcases hs with ⟨enew, hcand, rfl⟩
    obtain ⟨x, _, hx⟩ := (findSome?_spec cands _).2 enew hcand
    split_ifs at hx with hqv
    have hv_eq : acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
        (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) x = enew := Option.some.inj hx
    have hqne : Q (vecOf C.ρ enew) ≠ 0 := by
      rw [← hv_eq]; exact fun h => (bne_iff_ne.1 hqv) (C.ρ.injective (by rw [hQ_ff, h, C.hT.1]))
    have hp : ∀ i : Fin acc.length, B (vecOf C.ρ acc[i.1]) (vecOf C.ρ enew) = 0 := by
      rw [← hv_eq]; exact (hfold_eq acc x hqn hor).2
    refine ⟨by simp [hlen], fun i => ?_, fun i j => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · simpa [List.getElem_append_left hi] using hqn ⟨i.1, hi⟩
      · simpa [hi] using hqne
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
      · simpa [List.getElem_append_left hi, List.getElem_append_left hj, Fin.ext_iff] using hor ⟨i.1, hi⟩ ⟨j.1, hj⟩
      · rw [ite_eq_right (fun h => by subst h; omega), List.getElem_append_left hi, show (acc ++ [enew])[j.1] = enew by simp [hj]]
        exact hp ⟨i.1, hi⟩
      · rw [ite_eq_right (fun h => by subst h; omega), List.getElem_append_left hj, show (acc ++ [enew])[i.1] = enew by simp [hi],
          show B (vecOf C.ρ enew) (vecOf C.ρ acc[j.1]) = B (vecOf C.ρ acc[j.1]) (vecOf C.ρ enew) from QuadraticMap.polar_comm Q _ _]
        exact hp ⟨j.1, hj⟩
      · rw [ite_eq_left (Fin.ext (hi.trans hj.symm)), show (acc ++ [enew])[i.1] = enew by simp [hi],
          show (acc ++ [enew])[j.1] = enew by simp [hj]]; exact polar_self_eq Q _
  have hstepO_ex : ∀ acc, acc.length < M.a₀ → invO acc.length acc → ∃ acc', orthoFn acc 0 = some acc' ∧ invO (acc.length + 1) acc' := by
    intro acc hlt ⟨_, hqn, hor⟩
    let P (x : Fin M.a₀ → Fin (M.p ^ M.dQ)) := vecOf C.ρ (acc.foldl (fun w ei =>
      vSub C.ops w (vScale C.ops (ffDiv C.ops (ffPolarBilin C.ops qMatQ ei w)
        (C.ops.mul two (evalQuadMat C.ops M.a₀ qMatQ ei))) ei)) x)
    have hP_lin : ∀ w1 w2, P (vAdd C.ops w1 w2) = P w1 + P w2 := fun w1 w2 => by
      dsimp only [P]
      rw [(hfold_eq acc (vAdd C.ops w1 w2) hqn hor).1, (hfold_eq acc w1 hqn hor).1, (hfold_eq acc w2 hqn hor).1,
        vecOf_vAdd C.ρ C.hT.2.2.1]; simp_rw [map_add, add_div, add_smul, Finset.sum_add_distrib]; rw [sub_add_sub_comm]
    have hex_nz : ∃ x ∈ cands, Q (P x) ≠ 0 := by
      by_contra hall; push Not at hall
      have hPe : ∀ i j : Fin M.a₀, B (P (stdBasisVecQ C.ops M.a₀ i)) (P (stdBasisVecQ C.ops M.a₀ j)) = 0 := fun i j => by
        let ei := stdBasisVecQ C.ops M.a₀ i; let ej := stdBasisVecQ C.ops M.a₀ j
        have h1 := hall ei ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).1 i)
        have h2 := hall ej ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).1 j)
        have h3 := hall (vAdd C.ops ei ej) ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).2.1 i j)
        rw [hP_lin] at h3
        have hsum := QuadraticMap.map_add Q (P ei) (P ej)
        rw [h3, h1, h2, zero_add, zero_add] at hsum; exact hsum.symm
      have hPe0 : ∀ i : Fin M.a₀, P (stdBasisVecQ C.ops M.a₀ i) = 0 := fun i => by
        apply hNd.1 (P (stdBasisVecQ C.ops M.a₀ i))
        intro y
        have hy : y = ∑ j : Fin M.a₀, y j • vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j) := by
          funext k; simp [c2_stdBasisVecQ_vecOf C M.a₀, Pi.single_apply]
        rw [hy, map_sum]; refine Finset.sum_eq_zero fun j _ => ?_; rw [map_smul, smul_eq_mul]
        have hsub := (hfold_eq acc (stdBasisVecQ C.ops M.a₀ j) hqn hor).1
        change P (stdBasisVecQ C.ops M.a₀ j) = _ at hsub
        have hPeq : vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j) = P (stdBasisVecQ C.ops M.a₀ j) +
            ∑ k : Fin acc.length, (B (vecOf C.ρ acc[k.1]) (vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j)) /
              (2 * Q (vecOf C.ρ acc[k.1]))) • vecOf C.ρ acc[k.1] := by
          rw [hsub, sub_add_cancel]
        rw [hPeq, map_add, map_sum, hPe i j, zero_add]
        have hz2 : ∑ k : Fin acc.length, B (P (stdBasisVecQ C.ops M.a₀ i))
            ((B (vecOf C.ρ acc[k.1]) (vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j)) / (2 * Q (vecOf C.ρ acc[k.1]))) •
              vecOf C.ρ acc[k.1]) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have hk_p : B (vecOf C.ρ acc[k.1]) (P (stdBasisVecQ C.ops M.a₀ i)) = 0 :=
              (hfold_eq acc (stdBasisVecQ C.ops M.a₀ i) hqn hor).2 k
            rw [map_smul, smul_eq_mul,
              show B (P (stdBasisVecQ C.ops M.a₀ i)) (vecOf C.ρ acc[k.1]) = B (vecOf C.ρ acc[k.1]) (P (stdBasisVecQ C.ops M.a₀ i)) from
                QuadraticMap.polar_comm Q _ _, hk_p, mul_zero]
        rw [hz2, mul_zero]
      have htop : Submodule.span K (Set.range fun k : Fin acc.length => vecOf C.ρ acc[k.1]) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = ∑ i : Fin M.a₀, v i • vecOf C.ρ (stdBasisVecQ C.ops M.a₀ i) := by
          funext k; simp [c2_stdBasisVecQ_vecOf C M.a₀, Pi.single_apply]
        rw [hv]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        have hp := (hfold_eq acc (stdBasisVecQ C.ops M.a₀ i) hqn hor).1
        change P (stdBasisVecQ C.ops M.a₀ i) = _ at hp
        rw [hPe0 i, eq_comm, sub_eq_zero] at hp
        rw [hp]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hdim := htop ▸ (finrank_span_le_card (Set.range fun k : Fin acc.length => vecOf C.ρ acc[k.1]))
      rw [finrank_top, Module.finrank_fin_fun, Set.toFinset_range] at hdim
      have hcard : (Finset.univ.image fun k : Fin acc.length => vecOf C.ρ acc[k.1]).card ≤ acc.length :=
        Finset.card_image_le.trans (by simp)
      omega
    obtain ⟨x, hx_mem, hx_q⟩ := hex_nz
    have hsome : (orthoFn acc 0).isSome := by
      cases hs : orthoFn acc 0 with
      | some _ => rfl
      | none =>
        dsimp only [orthoFn] at hs; rw [Option.map_eq_none_iff] at hs
        have h1 := (findSome?_spec cands _).1 hs x hx_mem
        rw [ite_eq_left (bne_iff_ne.2 fun h => hx_q (by rw [← hQ_ff, h, C.hT.1]))] at h1; cases h1
    obtain ⟨acc', hacc'⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨acc', hacc', hstepO_sound acc.length acc 0 acc' ⟨rfl, hqn, hor⟩ hacc'⟩
  have hfoldO : ∀ (l : List ℕ) (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))),
      acc.length + l.length ≤ M.a₀ → invO acc.length acc →
      ∃ acc', l.foldlM orthoFn acc = some acc' ∧ invO (acc.length + l.length) acc' := by
    intro l; induction l with
    | nil => intro acc _ h; exact ⟨acc, rfl, h⟩
    | cons a l ih =>
      intro acc hle hinv
      obtain ⟨acc1, h1s, h1i⟩ := hstepO_ex acc (by simp at hle; omega) hinv
      have hs0 : orthoFn acc a = some acc1 := by simpa [orthoFn] using h1s
      obtain ⟨acc', h2s, h2i⟩ := ih acc1 (by simp [h1i.1] at hle ⊢; omega) (h1i.1 ▸ h1i)
      exact ⟨acc', by simp [List.foldlM_cons, hs0, h2s], by
        simp [h1i.1] at h2i ⊢; rwa [show acc.length + (l.length + 1) = acc.length + 1 + l.length by omega]⟩
  refine ⟨?_, ?_⟩
  · have hres := hfoldO (List.range M.a₀) [] (by simp)
      ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    simp only [List.length_nil, zero_add, List.length_range] at hres; exact hres
  · intro es1 hes1
    have hinvO := option_foldlM_sound invO orthoFn hstepO_sound (List.range M.a₀) 0 [] es1
      ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hes1
    rwa [zero_add, List.length_range] at hinvO

set_option maxHeartbeats 400000 in
/-- Specification of `c2OrthOddBasis?`: produces an orthogonal basis of `Fin M.a₀ → K_Q`
with `Q(e_i) = 1` for `i < a₀ - 1` and `Q(e_{a₀-1}) = C.ρ d ∈ {1, C.ρ δ₀}`. -/
lemma c2OrthOddBasis?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (hp2 : M.p ≠ 2)
    {Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p}
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    {ζ δ₀ : Fin (M.p ^ M.dQ)} (hδ₀ : C.ρ δ₀ ≠ 0 ∧ ¬ IsSquare (C.ρ δ₀)) :
    let eZ := zvecEquivFin M.p M.dQ M.hp
    let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Qmat i j)
    (∃ res, c2OrthOddBasis? C.ops M.a₀ ζ δ₀ qMatQ = some res) ∧
    (∀ es d, c2OrthOddBasis? C.ops M.a₀ ζ δ₀ qMatQ = some (es, d) →
      es.length = M.a₀ ∧ (d = C.ops.one ∨ d = δ₀) ∧
      (∀ i j : Fin es.length, QuadraticMap.polarBilin Q (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) =
        if i = j then 2 * Q (vecOf C.ρ es[i.1]) else 0) ∧
      (∀ i : Fin es.length, Q (vecOf C.ρ es[i.1]) = if i.1 + 1 = M.a₀ then C.ρ d else 1)) := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K; let B := QuadraticMap.polarBilin Q
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Qmat i j)
  have hQ_qm : Q = quadFormOfMat C.ρ qMatQ := QuadraticMap.ext fun u => by
    rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMatQ, C2Ctx.ρ, eZ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
    · rfl
  have hQ_ff : ∀ u, C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) = Q (vecOf C.ρ u) := fun u => by
    rw [hQ_qm]; exact evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u
  have hB_ff : ∀ u v, C.ρ (ffPolarBilin C.ops qMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    change _ = QuadraticMap.polarBilin Q _ _; rw [hQ_qm]
    exact ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ u v
  let two := C.ops.add C.ops.one C.ops.one
  have htwoK : C.ρ two = 2 := by rw [C.hT.2.2.1, C.hT.2.1, one_add_one_eq_two]
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2) (Fact.out : M.p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K M.p 2).1 h)).symm
  obtain ⟨⟨es0, hes0, hinv0⟩, hfoldO_sound⟩ :=
    c2OrthOdd_orthoFold C Q hNd qMatQ hQ_ff hB_ff htwoNe htwoK ζ
  let stepNorm (cur : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (idx : ℕ) : Option (List (Fin M.a₀ → Fin (M.p ^ M.dQ))) :=
    if h : idx + 1 < cur.length then
      let u := cur[idx]'(Nat.lt_of_succ_lt h); let v := cur[idx + 1]'h
      (ffSumSqRep? (M.p ^ M.dQ) C.ops (evalQuadMat C.ops M.a₀ qMatQ u) (evalQuadMat C.ops M.a₀ qMatQ v) C.ops.one).map fun (a, b) =>
        (cur.set idx (vAdd C.ops (vScale C.ops a u) (vScale C.ops b v))).set (idx + 1)
          (vAdd C.ops (vScale C.ops (ffNeg C.ops (C.ops.mul b (evalQuadMat C.ops M.a₀ qMatQ v))) u)
            (vScale C.ops (C.ops.mul a (evalQuadMat C.ops M.a₀ qMatQ u)) v))
    else none
  let invN (k : ℕ) (cur : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) : Prop :=
    cur.length = M.a₀ ∧ (∀ i : Fin cur.length, Q (vecOf C.ρ cur[i.1]) ≠ 0) ∧
    (∀ i j : Fin cur.length, B (vecOf C.ρ cur[i.1]) (vecOf C.ρ cur[j.1]) = if i = j then 2 * Q (vecOf C.ρ cur[i.1]) else 0) ∧
    (∀ i : Fin cur.length, i.1 < k → Q (vecOf C.ρ cur[i.1]) = 1)
  have hstepN_sound : ∀ k cur cur', invN k cur → stepNorm cur k = some cur' → invN (k + 1) cur' := by
    intro k cur cur' ⟨hlen, hqn, hor, h1k⟩ hs
    dsimp only [stepNorm] at hs; split_ifs at hs with hlt
    simp only [Option.map_eq_some_iff] at hs; rcases hs with ⟨⟨a1, b1⟩, hab, rfl⟩
    let u := cur[k]'(Nat.lt_of_succ_lt hlt); let v := cur[k + 1]'hlt
    let u' := vAdd C.ops (vScale C.ops a1 u) (vScale C.ops b1 v)
    let v' := vAdd C.ops (vScale C.ops (ffNeg C.ops (C.ops.mul b1 (evalQuadMat C.ops M.a₀ qMatQ v))) u)
      (vScale C.ops (C.ops.mul a1 (evalQuadMat C.ops M.a₀ qMatQ u)) v)
    have hsum : C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) * (C.ρ a1 * C.ρ a1) +
        C.ρ (evalQuadMat C.ops M.a₀ qMatQ v) * (C.ρ b1 * C.ρ b1) = C.ρ C.ops.one := by
      unfold ffSumSqRep? at hab
      obtain ⟨a1', _, ha1'⟩ := (findSome?_spec (List.finRange (M.p ^ M.dQ)) _).2 (a1, b1) hab
      obtain ⟨b1', _, hb1'⟩ := (findSome?_spec (List.finRange (M.p ^ M.dQ)) _).2 (a1, b1) ha1'
      split_ifs at hb1' with heq
      cases hb1'
      have hp := congrArg C.ρ (beq_iff_eq.1 heq)
      simpa [C.hT.2.2.1, C.hT.2.2.2.2.1] using hp
    have hqu' : Q (vecOf C.ρ u') = 1 := by
      rw [vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1]
      have huv0 : B (vecOf C.ρ u) (vecOf C.ρ v) = 0 := by
        simpa [u, v, Fin.ext_iff] using hor ⟨k, Nat.lt_of_succ_lt hlt⟩ ⟨k + 1, hlt⟩
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul,
        show QuadraticMap.polar Q (C.ρ a1 • vecOf C.ρ u) (C.ρ b1 • vecOf C.ρ v) =
          C.ρ a1 * C.ρ b1 * B (vecOf C.ρ u) (vecOf C.ρ v) by
          rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
            ← QuadraticMap.polarBilin_apply_apply]; ring,
        huv0, mul_zero, add_zero, ← hQ_ff u, ← hQ_ff v]
      have hsum' := hsum; rw [C.hT.2.1] at hsum'; linear_combination hsum'
    have hqv' : Q (vecOf C.ρ v') = Q (vecOf C.ρ u) * Q (vecOf C.ρ v) := by
      rw [vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
        ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, hQ_ff u, hQ_ff v]
      have huv0 : B (vecOf C.ρ u) (vecOf C.ρ v) = 0 := by
        simpa [u, v, Fin.ext_iff] using hor ⟨k, Nat.lt_of_succ_lt hlt⟩ ⟨k + 1, hlt⟩
      rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul,
        show QuadraticMap.polar Q _ _ = _ by
          rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
            ← QuadraticMap.polarBilin_apply_apply],
        huv0]; simp only [mul_zero, add_zero]
      have hsum' : Q (vecOf C.ρ u) * C.ρ a1 ^ 2 + Q (vecOf C.ρ v) * C.ρ b1 ^ 2 = 1 := by
        simpa [hQ_ff u, hQ_ff v, C.hT.2.1, sq] using hsum
      linear_combination (Q (vecOf C.ρ u) * Q (vecOf C.ρ v)) * hsum'
    have huv' : B (vecOf C.ρ u') (vecOf C.ρ v') = 0 := by
      rw [vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
        vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
        ffNeg_eq C.ρ C.hT.1 C.hT.2.2.1, C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, hQ_ff u, hQ_ff v]
      have huv0 : B (vecOf C.ρ u) (vecOf C.ρ v) = 0 := by
        simpa [u, v, Fin.ext_iff] using hor ⟨k, Nat.lt_of_succ_lt hlt⟩ ⟨k + 1, hlt⟩
      have hvu0 : B (vecOf C.ρ v) (vecOf C.ρ u) = 0 := by
        rw [show B (vecOf C.ρ v) (vecOf C.ρ u) = B (vecOf C.ρ u) (vecOf C.ρ v) from QuadraticMap.polar_comm Q _ _]
        exact huv0
      dsimp only [B] at huv0 hvu0 ⊢
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        huv0, hvu0, polar_self_eq Q]; ring
    set nxt := (cur.set k u').set (k + 1) v'
    have hnxt_len : nxt.length = M.a₀ := by simp [nxt, hlen]
    have hget : ∀ i : Fin nxt.length, nxt[i.1] =
        if i.1 = k then u' else if i.1 = k + 1 then v' else cur[i.1]'(by omega) := fun i => by
      dsimp only [nxt]; split_ifs with h1 h2
      · simp [h1, List.getElem_set_ne (by omega : k + 1 ≠ k)]
      · simp [h2]
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega)]
    refine ⟨hnxt_len, fun i => ?_, fun i j => ?_, fun i hi => ?_⟩
    · rw [hget i]; split_ifs; · rw [hqu']; exact one_ne_zero
      · rw [hqv']; exact mul_ne_zero (hqn ⟨k, by omega⟩) (hqn ⟨k + 1, hlt⟩)
      · exact hqn ⟨i.1, by omega⟩
    · by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl]; exact polar_self_eq Q _
      · rw [ite_eq_right hij, hget i, hget j]
        have hb_other : ∀ m : Fin cur.length, m.1 ≠ k → m.1 ≠ k + 1 →
            B (vecOf C.ρ cur[m.1]) (vecOf C.ρ u') = 0 ∧ B (vecOf C.ρ cur[m.1]) (vecOf C.ρ v') = 0 := fun m hmk hm1 => by
          have hu0 := (hor m ⟨k, by omega⟩).trans (ite_eq_right (fun h => hmk (congrArg Fin.val h)))
          have hv0 := (hor m ⟨k + 1, hlt⟩).trans (ite_eq_right (fun h => hm1 (congrArg Fin.val h)))
          constructor
          · rw [vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
              map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu0, hv0, mul_zero, mul_zero, add_zero]
          · rw [vecOf_vAdd C.ρ C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1,
              map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu0, hv0, mul_zero, mul_zero, add_zero]
        have hsymm : ∀ x y : V, B x y = B y x := fun x y => QuadraticMap.polar_comm Q x y
        by_cases hi1 : i.1 = k
        · rw [ite_eq_left hi1]; by_cases hj1 : j.1 = k
          · exact absurd (Fin.ext (hi1.trans hj1.symm)) hij
          · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
            · rw [ite_eq_left hj2]; exact huv'
            · rw [ite_eq_right hj2, hsymm]
              exact (hb_other ⟨j.1, by omega⟩ hj1 hj2).1
        · rw [ite_eq_right hi1]; by_cases hi2 : i.1 = k + 1
          · rw [ite_eq_left hi2]; by_cases hj1 : j.1 = k
            · rw [ite_eq_left hj1, hsymm]; exact huv'
            · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
              · exact absurd (Fin.ext (hi2.trans hj2.symm)) hij
              · rw [ite_eq_right hj2, hsymm]; exact (hb_other ⟨j.1, by omega⟩ hj1 hj2).2
          · rw [ite_eq_right hi2]; by_cases hj1 : j.1 = k
            · rw [ite_eq_left hj1]; exact (hb_other ⟨i.1, by omega⟩ hi1 hi2).1
            · rw [ite_eq_right hj1]; by_cases hj2 : j.1 = k + 1
              · rw [ite_eq_left hj2]; exact (hb_other ⟨i.1, by omega⟩ hi1 hi2).2
              · rw [ite_eq_right hj2]; simpa [Fin.ext_iff, show i.1 ≠ j.1 from fun h => hij (Fin.ext h)] using
                  hor ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    · rw [hget i]; split_ifs with h1 h2
      · exact hqu'
      · omega
      · have hi_lt : i.1 < k := by have : i.1 < k + 1 := hi; omega
        exact h1k ⟨i.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq i.2 hnxt_len) hlen.symm⟩ hi_lt
  have hfoldN_ex : ∀ (l : List ℕ) (k : ℕ) (cur : List (Fin M.a₀ → Fin (M.p ^ M.dQ))),
      l = (List.range (M.a₀ - 1)).drop k → invN k cur → k ≤ M.a₀ - 1 →
      ∃ cur', l.foldlM stepNorm cur = some cur' ∧ invN (M.a₀ - 1) cur' := by
    intro l; induction l with
    | nil =>
      intro k cur hl hinv hle
      have : M.a₀ - 1 - k = 0 := by
        have := congrArg List.length hl; simp [List.length_drop, List.length_range] at this; omega
      have hke : k = M.a₀ - 1 := by omega
      subst hke; exact ⟨cur, rfl, hinv⟩
    | cons a l ih =>
      intro k cur hl hinv hle
      have hlt : k + 1 < cur.length := by
        have := congrArg List.length hl; simp [List.length_drop, List.length_range] at this; rw [hinv.1]; omega
      have ha : a = k := by
        have hdrop : (List.range (M.a₀ - 1)).drop k = k :: (List.range (M.a₀ - 1)).drop (k + 1) := by
          rw [← List.getElem_cons_drop (as := List.range (M.a₀ - 1)) (by simp; omega)]; simp
        rw [← hl] at hdrop; exact (List.cons.inj hdrop).1
      subst ha
      have hl' : l = (List.range (M.a₀ - 1)).drop (a + 1) := by
        have hdrop : (List.range (M.a₀ - 1)).drop a = a :: (List.range (M.a₀ - 1)).drop (a + 1) := by
          rw [← List.getElem_cons_drop (as := List.range (M.a₀ - 1)) (by simp; omega)]; simp
        rw [← hl] at hdrop; exact (List.cons.inj hdrop).2
      have hqu := hinv.2.1 ⟨a, Nat.lt_of_succ_lt hlt⟩; have hqv := hinv.2.1 ⟨a + 1, hlt⟩
      obtain ⟨α, β, hαβ, _⟩ := ffSumSqRep?_exists C.hdQ1 rfl hp2 C.ρ C.hT.2.2.1 C.hT.2.2.2.2.1
        (a := evalQuadMat C.ops M.a₀ qMatQ (cur[a]'(Nat.lt_of_succ_lt hlt)))
        (b := evalQuadMat C.ops M.a₀ qMatQ (cur[a + 1]'hlt))
        (by rwa [hQ_ff]) (by rwa [hQ_ff]) C.ops.one
      have ⟨acc_nxt, hs⟩ : ∃ acc_nxt, stepNorm cur a = some acc_nxt :=
        ⟨_, by dsimp only [stepNorm]; rw [dite_eq_left hlt, hαβ]; rfl⟩
      have hinv' := hstepN_sound a cur acc_nxt hinv hs
      obtain ⟨cur', hc', hinvF⟩ := ih (a + 1) acc_nxt hl' hinv' (by omega)
      exact ⟨cur', by rw [List.foldlM_cons, hs]; simpa using hc', hinvF⟩
  have hlast_ex : ∀ cur : List (Fin M.a₀ → Fin (M.p ^ M.dQ)),
      invN (M.a₀ - 1) cur →
      ∃ (es : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (d : Fin (M.p ^ M.dQ)),
        (if hpos : 0 < cur.length then
          match (List.finRange (M.p ^ M.dQ)).find? fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ (cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos))) (C.ops.mul y y) == C.ops.one with
          | some y => some (cur.set (cur.length - 1) (vScale C.ops y (cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos))), C.ops.one)
          | none => ((List.finRange (M.p ^ M.dQ)).find? fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ (cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos))) (C.ops.mul y y) == δ₀).map
              fun y => (cur.set (cur.length - 1) (vScale C.ops y (cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos))), δ₀)
        else none) = some (es, d) := by
    intro cur ⟨hlen, hqn, _, _⟩
    have hpos : 0 < cur.length := by have := C.hV.2.2.2.2.1; omega
    let last := cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
    let ql := evalQuadMat C.ops M.a₀ qMatQ last
    have hql : C.ρ ql ≠ 0 := by rw [hQ_ff]; exact hqn ⟨cur.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    by_cases hsq : IsSquare ((C.ρ ql)⁻¹)
    · obtain ⟨yK, hyK⟩ := hsq
      let y := C.ρ.symm yK
      have hy : C.ops.mul ql (C.ops.mul y y) = C.ops.one := C.ρ.injective (by
        rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, Equiv.apply_symm_apply, ← hyK, mul_inv_cancel₀ hql, C.hT.2.1])
      obtain ⟨y', hy', _⟩ := find?_finRange_some_of_ex (p := fun y => C.ops.mul ql (C.ops.mul y y) == C.ops.one)
        ⟨y, beq_iff_eq.2 hy⟩
      refine ⟨cur.set (cur.length - 1) (vScale C.ops y' last), C.ops.one, ?_⟩
      rw [dite_eq_left hpos]; rw [hy']
    · have hnd_ql : ¬ IsSquare (C.ρ ql) := fun ⟨z, hz⟩ => hsq ⟨z⁻¹, by rw [hz, ← mul_inv]⟩
      have hsq2 : IsSquare (C.ρ δ₀ / C.ρ ql) :=
        non_sq_div_isSquare C.hdQ1 rfl C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.2.2.1 hql hnd_ql hδ₀.2
      rw [div_eq_mul_inv] at hsq2
      obtain ⟨yK, hyK⟩ := hsq2
      let y := C.ρ.symm yK
      have hy : C.ops.mul ql (C.ops.mul y y) = δ₀ := C.ρ.injective (by
        rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, Equiv.apply_symm_apply, ← hyK]; field_simp [hql])
      obtain ⟨y', hy', _⟩ := find?_finRange_some_of_ex (p := fun y => C.ops.mul ql (C.ops.mul y y) == δ₀)
        ⟨y, beq_iff_eq.2 hy⟩
      have hnone : (List.finRange (M.p ^ M.dQ)).find? (fun y => C.ops.mul ql (C.ops.mul y y) == C.ops.one) = none := by
        cases hf : (List.finRange (M.p ^ M.dQ)).find? (fun y => C.ops.mul ql (C.ops.mul y y) == C.ops.one) with
        | none => rfl
        | some y0 =>
          exfalso; apply hsq
          have heq := congrArg C.ρ (beq_iff_eq.1 (List.find?_some (p := fun y => C.ops.mul ql (C.ops.mul y y) == C.ops.one) hf))
          rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, C.hT.2.1] at heq
          exact ⟨C.ρ y0, by field_simp [hql] at heq ⊢; exact heq.symm⟩
      refine ⟨cur.set (cur.length - 1) (vScale C.ops y' last), δ₀, ?_⟩
      rw [dite_eq_left hpos]; rw [hnone, hy']; rfl
  obtain ⟨cur0, hcur0, hinvN0⟩ := hfoldN_ex (List.range (M.a₀ - 1)) 0 es0 (by simp)
    ⟨hinv0.1, hinv0.2.1, hinv0.2.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩ (Nat.zero_le _)
  obtain ⟨esF, dF, hlast0⟩ := hlast_ex cur0 hinvN0
  have hex_res : c2OrthOddBasis? C.ops M.a₀ ζ δ₀ qMatQ = some (esF, dF) := by
    unfold c2OrthOddBasis?; dsimp only
    rw [show (List.range M.a₀).foldlM (fun acc _ => _) [] = some es0 from hes0, Option.bind_some]
    rw [show (List.range (M.a₀ - 1)).foldlM _ es0 = some cur0 from hcur0, Option.bind_some]
    have hpos0 : 0 < cur0.length := by have := hinvN0.1; have := C.hV.2.2.2.2.1; omega
    rw [dite_eq_left hpos0] at hlast0 ⊢
    revert hlast0
    cases hfind : (List.finRange (M.p ^ M.dQ)).find? (fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ
        (cur0[cur0.length - 1]'(Nat.sub_lt hpos0 Nat.one_pos))) (C.ops.mul y y) == C.ops.one) <;>
      intro hlast0 <;> exact hlast0
  refine ⟨⟨(esF, dF), hex_res⟩, fun es d hes => ?_⟩
  unfold c2OrthOddBasis? at hes; dsimp only at hes
  rw [Option.bind_eq_some_iff] at hes; rcases hes with ⟨es1, hes1, hes⟩
  have hinvO := hfoldO_sound es1 hes1
  rw [Option.bind_eq_some_iff] at hes; rcases hes with ⟨cur, hcur, hes⟩
  have hinvN : invN (M.a₀ - 1) cur := by
    have hfold_s : ∀ (l : List ℕ) (k : ℕ) (acc cur' : List (Fin M.a₀ → Fin (M.p ^ M.dQ))),
        l = (List.range (M.a₀ - 1)).drop k → k ≤ M.a₀ - 1 → invN k acc → l.foldlM stepNorm acc = some cur' →
        invN (M.a₀ - 1) cur' := by
      intro l; induction l with
      | nil =>
        intro k acc cur' hl hle hinv hf; cases Option.some.inj hf
        have := congrArg List.length hl; simp [List.length_drop, List.length_range] at this
        have hke : k = M.a₀ - 1 := by omega
        subst hke; exact hinv
      | cons a l ih =>
        intro k acc cur' hl hle hinv hf
        have hlt : k < M.a₀ - 1 := by
          have := congrArg List.length hl; simp [List.length_drop, List.length_range] at this; omega
        have ha : a = k := by
          have hd := List.getElem_cons_drop (as := List.range (M.a₀ - 1)) (i := k) (by simp; omega)
          rw [← hl] at hd; simp at hd; exact hd.1.symm
        subst ha
        have hl' : l = (List.range (M.a₀ - 1)).drop (a + 1) := by
          have hd := List.getElem_cons_drop (as := List.range (M.a₀ - 1)) (i := a) (by simp; omega)
          rw [← hl] at hd; simp at hd; exact hd.symm
        simp only [List.foldlM_cons] at hf
        cases hs' : stepNorm acc a with
        | none => simp [hs'] at hf
        | some acc' =>
          simp [hs'] at hf
          exact ih (a + 1) acc' cur' hl' (by omega) (hstepN_sound a acc acc' hinv hs') hf
    exact hfold_s (List.range (M.a₀ - 1)) 0 es1 cur (by simp) (Nat.zero_le _)
      ⟨hinvO.1, hinvO.2.1, hinvO.2.2, fun _ h => absurd h (Nat.not_lt_zero _)⟩ hcur
  split_ifs at hes with hpos
  let last := cur[cur.length - 1]'(Nat.sub_lt hpos Nat.one_pos)
  cases hfind1 : (List.finRange (M.p ^ M.dQ)).find? (fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ last) (C.ops.mul y y) == C.ops.one) with
  | some y =>
    rw [hfind1] at hes; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hes)
    have hy := congrArg C.ρ (beq_iff_eq.1 (List.find?_some (p := fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ last) (C.ops.mul y y) == C.ops.one) hfind1))
    rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, hQ_ff] at hy
    have hlast := c2OrthOdd_setLastInv C Q cur hinvN.1 hpos hinvN.2.2.1 hinvN.2.2.2 y C.ops.one hy
    exact ⟨hlast.1, Or.inl rfl, hlast.2.1, hlast.2.2⟩
  | none =>
    rw [hfind1, Option.map_eq_some_iff] at hes; rcases hes with ⟨y, hfind2, hes⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hes
    have hy := congrArg C.ρ (beq_iff_eq.1 (List.find?_some (p := fun y => C.ops.mul (evalQuadMat C.ops M.a₀ qMatQ last) (C.ops.mul y y) == δ₀) hfind2))
    rw [C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, hQ_ff] at hy
    have hlast := c2OrthOdd_setLastInv C Q cur hinvN.1 hpos hinvN.2.2.1 hinvN.2.2.2 y δ₀ hy
    exact ⟨hlast.1, Or.inr rfl, hlast.2.1, hlast.2.2⟩

set_option maxHeartbeats 500000 in
/-- Specification of `c2PerpBasisQ`: returns a basis of `{v | B (vecOf C.ρ u) v = 0}` of length `≤ a₀`. -/
lemma c2PerpBasisQ_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p}
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    (u : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    let eZ := zvecEquivFin M.p M.dQ M.hp
    let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Qmat i j)
    let basis := c2PerpBasisQ M.hp M.fqData C.ops qMatQ u
    (∀ w ∈ basis, QuadraticMap.polarBilin Q (vecOf C.ρ u) (vecOf C.ρ w) = 0) ∧
    (∀ v : Fin M.a₀ → GaloisField M.p M.dQ, QuadraticMap.polarBilin Q (vecOf C.ρ u) v = 0 →
      v ∈ Submodule.span (GaloisField M.p M.dQ) (vecOf C.ρ '' {w | w ∈ basis})) ∧
    basis.length ≤ M.a₀ := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K; let B := QuadraticMap.polarBilin Q
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Qmat i j)
  have hQ_qm : Q = quadFormOfMat C.ρ qMatQ := QuadraticMap.ext fun v => by
    rw [hQeq, quadFormOfMat]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · simp only [qMatQ, C2Ctx.ρ, eZ, Equiv.trans_apply, Equiv.symm_apply_apply]; ring
    · rfl
  have hB_ff : ∀ w1 w2, C.ρ (ffPolarBilin C.ops qMatQ w1 w2) = B (vecOf C.ρ w1) (vecOf C.ρ w2) := fun w1 w2 => by
    change _ = QuadraticMap.polarBilin Q _ _; rw [hQ_qm]
    exact ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 qMatQ w1 w2
  let row : Fin M.a₀ → Fin M.dQ → ZMod M.p := fun j => eZ.symm (ffPolarBilin C.ops qMatQ u (stdBasisVecQ C.ops M.a₀ j))
  have hrow_eq : ∀ v : V, ∑ j : Fin M.a₀, C.eF (row j) * v j = B (vecOf C.ρ u) v := fun v => by
    have hv : v = ∑ j : Fin M.a₀, v j • vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j) := by
      funext k; simp [c2_stdBasisVecQ_vecOf C M.a₀, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    congr 1
    change C.eF (eZ.symm (ffPolarBilin C.ops qMatQ u (stdBasisVecQ C.ops M.a₀ j))) = _
    rw [← hB_ff]; rfl
  let res := c2FQRref M.fqData M.a₀ [row]
  let resK := c2FieldRref M.a₀ ([row].map fun r c => C.eF (r c))
  have hmap := c2FQRref_map C.he0 C.heAdd C.heMul C.heInv [row]
  have h1 : res.1 = resK.1 := congrArg Prod.fst hmap
  have h2 : res.2.1 = resK.2.1 := congrArg (fun s => s.2.1) hmap
  have h3 : res.2.2.map (fun r c => C.eF (r c)) = resK.2.2 := congrArg (fun s => s.2.2) hmap
  let freeCols := (List.finRange M.a₀).filter fun c => !(res.2.1.any (· == c))
  have hfc_nd : freeCols.Nodup := (List.nodup_finRange M.a₀).filter _
  let kerU : Submodule K (Fin M.a₀ → K) :=
    { carrier := {v | ∀ r ∈ [row], ∑ j : Fin M.a₀, C.eF (r j) * v j = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun hx hy r hr => by simp [mul_add, Finset.sum_add_distrib, hx r hr, hy r hr]
      smul_mem' := fun c v hx r hr => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j : Fin M.a₀, C.eF (r j) * (c * v j) = c * ∑ j : Fin M.a₀, C.eF (r j) * v j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 0 := by rw [hx r hr, mul_zero] }
  have hker_eq : ∀ v : V, v ∈ kerU ↔ B (vecOf C.ρ u) v = 0 := fun v => by
    change (∀ r ∈ [row], _) ↔ _; simp [hrow_eq v]
  let basis := c2PerpBasisQ M.hp M.fqData C.ops qMatQ u
  have hsol_fc : ∀ fc ∈ freeCols, ∃ w ∈ basis,
      (∀ c : Fin M.a₀, vecOf C.ρ w c = if c == fc then 1 else
        match (List.range resK.1).find? fun i => resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => 0 | some rowIdx => -(resK.2.2.getD rowIdx (fun _ => 0) fc)) ∧
      B (vecOf C.ρ u) (vecOf C.ρ w) = 0 ∧
      (∀ fc' ∈ freeCols, vecOf C.ρ w fc' = if fc' = fc then 1 else 0) := by
    intro fc hfc
    have hfc_nmem : fc ∉ resK.2.1 := by
      have hf := (List.mem_filter.1 hfc).2; simp only [Bool.not_eq_true'] at hf
      exact fun h => Bool.false_ne_true (hf.symm.trans (List.any_eq_true.2 ⟨fc, h2 ▸ h, beq_self_eq_true fc⟩))
    let sol : Fin M.a₀ → Fin M.dQ → ZMod M.p := fun c =>
      if c == fc then M.fqData.oneVec else match (List.range res.1).find? fun i =>
          res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => fun _ => 0 | some rowIdx => fun k => -(res.2.2.getD rowIdx (fun _ _ => 0) fc k)
    let w : Fin M.a₀ → Fin (M.p ^ M.dQ) := fun j => eZ (sol j)
    have hw_mem : w ∈ basis := List.mem_map.2 ⟨sol, List.mem_map.2 ⟨fc, hfc, rfl⟩, rfl⟩
    have hw_eq : ∀ c : Fin M.a₀, vecOf C.ρ w c = if c == fc then 1 else
        match (List.range resK.1).find? fun i => resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => 0 | some rowIdx => -(resK.2.2.getD rowIdx (fun _ => 0) fc) := fun c => by
      have hce : vecOf C.ρ w c = C.eF (sol c) := by simp [vecOf, w, C2Ctx.ρ, eZ]
      rw [hce]; dsimp only [sol]; rw [← h1, ← h2]
      by_cases hc : c = fc
      · subst hc; simp [C.he1]
      · simp only [beq_iff_eq, hc, ↓reduceIte]
        cases (List.range res.1).find? fun i =>
            res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩ == c with
        | none => exact C.he0
        | some rowIdx =>
          dsimp only; rw [c2FQ_map_neg C.he0 C.heAdd, ← h3]
          congr 1
          by_cases hr : rowIdx < res.2.2.length
          · rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr),
              List.getD_eq_default _ _ (by simp; exact Nat.le_of_not_lt hr), C.he0]
    have hw_orth : B (vecOf C.ρ u) (vecOf C.ρ w) = 0 := by
      rw [← hrow_eq]
      have ho := c2FieldRref_foldl_back (List.finRange M.a₀) (0, [], [row].map fun r c => C.eF (r c))
        (vecOf C.ρ w) (by
          have h := c2FieldNullVec_orth_of_inv (List.finRange M.a₀) resK (c2FieldRref_inv _)
            (List.mem_finRange fc) hfc_nmem (fun x _ => List.mem_finRange x)
          intro r hr; rw [← h r hr]; refine Finset.sum_congr rfl fun j _ => ?_
          congr 1; exact hw_eq j)
      exact ho _ (List.mem_map.2 ⟨row, List.mem_singleton_self _, rfl⟩)
    refine ⟨w, hw_mem, hw_eq, hw_orth, fun fc' hfc' => ?_⟩
    have hfc'_nmem : fc' ∉ resK.2.1 := by
      have hf := (List.mem_filter.1 hfc').2; simp only [Bool.not_eq_true'] at hf
      exact fun h => Bool.false_ne_true (hf.symm.trans (List.any_eq_true.2 ⟨fc', h2 ▸ h, beq_self_eq_true fc'⟩))
    rw [hw_eq fc']
    by_cases heq : fc' = fc
    · simp [heq]
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      cases hfd : (List.range resK.1).find? (fun i =>
          resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) fc'.isLt⟩ == fc') with
      | none => rfl
      | some rowIdx =>
        exfalso; apply hfc'_nmem
        have hfind_mem : ∀ (l : List ℕ) (p : ℕ → Bool) (x : ℕ), l.find? p = some x → x ∈ l := by
          intro l p x h; induction l with
          | nil => cases h
          | cons a t ih =>
            cases hpa : p a <;> simp [List.find?, hpa] at h
            · exact List.mem_cons_of_mem _ (ih h)
            · cases h; exact List.mem_cons_self
        have hmem := List.mem_range.1 (hfind_mem (List.range resK.1)
          (fun i => resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) fc'.isLt⟩ == fc') rowIdx hfd)
        have hinv_k := c2FieldRref_inv ([row].map fun r c => C.eF (r c))
        have hr_lt : rowIdx < resK.2.1.length := by rw [hinv_k.hlen]; exact hmem
        have hget := beq_iff_eq.1 (List.find?_some (p := fun i =>
          resK.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) fc'.isLt⟩ == fc') hfd)
        rw [List.getD_eq_getElem _ _ hr_lt] at hget
        exact hget ▸ List.getElem_mem hr_lt
  have hmem_orth : ∀ w ∈ basis, B (vecOf C.ρ u) (vecOf C.ρ w) = 0 := fun w hw => by
    obtain ⟨sol, hsol, rfl⟩ := List.mem_map.1 hw
    obtain ⟨fc, hfc, hsol_eq⟩ := List.mem_map.1 hsol
    obtain ⟨w', -, hw'_eq, hw'_orth, -⟩ := hsol_fc fc hfc
    have hw_vec : vecOf C.ρ (fun j => eZ (sol j)) = vecOf C.ρ w' := funext fun j => by
      have hce : vecOf C.ρ (fun j => eZ (sol j)) j = C.eF (sol j) := by simp [vecOf, C2Ctx.ρ, eZ]
      have hres_eq : List.foldl (c2FQRrefStep M.fqData M.a₀) (0, [],
          [fun j => (zvecEquivFin M.p M.dQ M.hp).symm (ffPolarBilin C.ops qMatQ u (stdBasisVecQ C.ops M.a₀ j))])
          (List.finRange M.a₀) = res := rfl
      change _ = sol at hsol_eq
      rw [hce, ← hsol_eq, hw'_eq j]; dsimp only
      rw [hres_eq, ← h1, ← h2]; by_cases hj : j = fc
      · subst hj; simp [C.he1]
      · simp only [beq_iff_eq, hj, ↓reduceIte]
        cases (List.range res.1).find? fun i =>
            res.2.1.getD i ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩ == j with
        | none => exact C.he0
        | some rowIdx =>
          dsimp only; rw [c2FQ_map_neg C.he0 C.heAdd, ← h3]; congr 1
          by_cases hr : rowIdx < res.2.2.length
          · rw [List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map]
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr),
              List.getD_eq_default _ _ (by simp; exact Nat.le_of_not_lt hr), C.he0]
    rw [← hrow_eq]
    have hrew : ∑ j : Fin M.a₀, C.eF (row j) * vecOf C.ρ (fun k => eZ (sol k)) j =
        ∑ j : Fin M.a₀, C.eF (row j) * vecOf C.ρ w' j :=
      Finset.sum_congr rfl fun j _ => by rw [hw_vec]
    rw [hrew, hrow_eq]; exact hw'_orth
  let fBasis : Fin freeCols.length → V := fun i => vecOf C.ρ ((hsol_fc freeCols[i.1] (List.getElem_mem i.2)).choose)
  have hfBasis_spec : ∀ i : Fin freeCols.length,
      (hsol_fc freeCols[i.1] (List.getElem_mem i.2)).choose ∈ basis ∧
      fBasis i ∈ kerU ∧ ∀ fc' ∈ freeCols, fBasis i fc' = if fc' = freeCols[i.1] then 1 else 0 := fun i =>
    let hs := (hsol_fc freeCols[i.1] (List.getElem_mem i.2)).choose_spec
    ⟨hs.1, (hker_eq _).2 hs.2.2.1, hs.2.2.2⟩
  have hli : LinearIndependent K fBasis := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have hev := congrFun hc (freeCols[i.1]'i.2)
    simp only [V, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have ht : ∀ j ∈ s, c j * fBasis j freeCols[i.1] = if j = i then c i else 0 := fun j _ => by
      rw [(hfBasis_spec j).2.2 freeCols[i.1] (List.getElem_mem i.2)]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : freeCols[i.1] ≠ freeCols[j.1] := fun h => hji ((List.nodup_iff_injective_getElem.1 hfc_nd h).symm)
        simp [hne, hji]
    rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hi] at hev; exact hev
  have hlen_rk : freeCols.length = Module.finrank K kerU := by
    have h1' := c2FQNullspace_length_eq_finrank_ker M.fqData C.eF C.he0 C.heAdd C.heMul C.heInv [row]
    simpa [c2FQNullspace, res, freeCols, kerU] using h1'
  have hspan_eq : Submodule.span K (Set.range fBasis) = kerU := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (hfBasis_spec i).2.1)) ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, hlen_rk]
  refine ⟨hmem_orth, fun v hv => ?_, ?_⟩
  · have hv_mem : v ∈ Submodule.span K (Set.range fBasis) := hspan_eq.symm ▸ (hker_eq v).2 hv
    exact Submodule.span_mono (s := Set.range fBasis) (t := vecOf C.ρ '' {w | w ∈ basis})
      (Set.range_subset_iff.2 fun i => ⟨_, (hfBasis_spec i).1, rfl⟩) hv_mem
  · calc basis.length = freeCols.length := by simp [basis, c2PerpBasisQ, c2FQNullspace, res, freeCols, row, qMatQ, eZ]
      _ = Module.finrank K kerU := hlen_rk
      _ ≤ Module.finrank K V := Submodule.finrank_le kerU
      _ = M.a₀ := Module.finrank_fin_fun K

end BasisOrth

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

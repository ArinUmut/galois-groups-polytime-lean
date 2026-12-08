import GaloisGroups.E2E.Primitive.WreathLift.Case2Sub2aBase

/-!
# Additive-Size SLP Substitution and Top-Block Polynomial Setup (`Case2Sub2aSubst`)

1. `substSLP`: DAG-preserving composition `z[topSLP]` keeping `size` additive in `∑ (base i).size`
   and `deg` bounded by `z.deg * (sup_i (base i).deg + 2)`.
2. `topPolySetupP`: computes `(topPoly, topApprox)` representing `topSLP : Fin l → SLP n`,
   together with `GoodInput topPoly topApprox ℓ_top` and `GalLab topPoly ℓ_top ≃ genGroup topGens`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators IntermediateField
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Additive-Size SLP Substitution (`substSLP`) -/

section SubstSLP

/-- Fold step prepending sanitized base circuits `base i` onto `(gates, baseRefs)`. -/
private def substPreStep {n : ℕ} (acc : List (SLPGate n) × List ℕ) (b : SLP n) :
    List (SLPGate n) × List ℕ :=
  let sb := slpSanitize b
  let off := acc.1.length
  let shifted := sb.gates.map (SLPGate.shift off)
  (acc.1 ++ shifted, acc.2 ++ [off + sb.gates.length - 1])

private def substRemapGate {l n : ℕ} (baseRefs : List ℕ) (L₀ : ℕ) : SLPGate l → SLPGate n
  | .const c => .const c
  | .var i => .add (baseRefs.getD i.1 0) 0
  | .add j k => .add (L₀ + j) (L₀ + k)
  | .sub j k => .sub (L₀ + j) (L₀ + k)
  | .mul j k => .mul (L₀ + j) (L₀ + k)

private def substPre {l n : ℕ} (base : Fin l → SLP n) : List (SLPGate n) × List ℕ :=
  (List.finRange l).foldl (fun acc i => substPreStep acc (base i)) ([.const 0], [])

/-- Substitute `base : Fin l → SLP n` into `z : SLP l`, preserving DAG structure so
`size` is additive in `∑ i, (base i).size` + `z.size`. Requires `z.WellFormed`. -/
def substSLP {l n : ℕ} (z : SLP l) (base : Fin l → SLP n) : SLP n :=
  if z.gates.isEmpty then ⟨[.const 0]⟩
  else
    let pre := substPre base
    let L₀ := pre.1.length
    ⟨pre.1 ++ z.gates.map (substRemapGate pre.2 L₀)⟩

private lemma slpScan_shift_eval {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (off : ℕ) (baseVs : List R) (hbase : baseVs.length = off) :
    ∀ (gs : List (SLPGate n)) (vs : List R)
      (_hwf : ∀ m (hm : m < gs.length), gs[m].refsLt (m + vs.length)),
      slpScan (fun acc g => g.eval x acc) (gs.map (SLPGate.shift off)) (baseVs ++ vs) =
        baseVs ++ slpScan (fun acc g => g.eval x acc) gs vs := by
  intro gs
  induction gs with
  | nil => intro vs _; simp [slpScan]
  | cons g gs ih =>
    intro vs hwf
    simp only [List.map_cons, slpScan_cons]
    have hg0 : g.refsLt vs.length := by simpa [List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
    have hgeval : (g.shift off).eval x (baseVs ++ vs) = g.eval x vs := by
      have hget : ∀ j, j < vs.length → (baseVs ++ vs).getD (j + off) 0 = vs.getD j 0 := by
        intro j hj
        rw [List.getD_eq_getElem _ _ (by simp [hbase]; omega), List.getD_eq_getElem _ _ hj,
          List.getElem_append_right (by omega)]
        simp [hbase]
      cases g with
      | const c => rfl
      | var i => rfl
      | add j k =>
        obtain ⟨hj, hk⟩ := hg0
        simp only [SLPGate.shift, SLPGate.eval]
        rw [hget j hj, hget k hk]
      | sub j k =>
        obtain ⟨hj, hk⟩ := hg0
        simp only [SLPGate.shift, SLPGate.eval]
        rw [hget j hj, hget k hk]
      | mul j k =>
        obtain ⟨hj, hk⟩ := hg0
        simp only [SLPGate.shift, SLPGate.eval]
        rw [hget j hj, hget k hk]
    rw [hgeval, List.append_assoc]
    apply ih (vs ++ [g.eval x vs])
    intro m hm
    have := hwf (m + 1) (by simp only [List.length_cons]; omega)
    rw [List.length_append, List.length_singleton]
    rwa [show m + (vs.length + 1) = (m + 1) + vs.length by omega]

theorem substSLP_wf {l n : ℕ} {z : SLP l} (hz : z.WellFormed) (base : Fin l → SLP n) :
    (substSLP z base).WellFormed := by
  have hne : z.gates.isEmpty = false := List.isEmpty_eq_false_iff.2 hz.1
  have hpre : ∀ (is : List (Fin l)) (acc : List (SLPGate n) × List ℕ),
      acc.1 ≠ [] →
      (∀ m (hm : m < acc.1.length), acc.1[m].refsLt m) →
      (∀ r ∈ acc.2, r < acc.1.length) →
      let out := is.foldl (fun a i => substPreStep a (base i)) acc
      out.1 ≠ [] ∧ (∀ m (hm : m < out.1.length), out.1[m].refsLt m) ∧
        (∀ r ∈ out.2, r < out.1.length) := by
    intro is
    induction is with
    | nil => intro acc ha hwf hr; exact ⟨ha, hwf, hr⟩
    | cons i tl ih =>
      intro acc ha hwf hr
      simp only [List.foldl_cons]
      have hsb := (slpSanitize_spec.{0} (base i)).1
      set acc' := substPreStep acc (base i)
      refine ih acc' ?_ ?_ ?_
      · simp [acc', substPreStep, ha]
      · intro m hm
        simp only [acc', substPreStep, List.length_append, List.length_map] at hm ⊢
        by_cases hm0 : m < acc.1.length
        · rw [List.getElem_append_left hm0]; exact hwf m hm0
        · rw [List.getElem_append_right (by omega), List.getElem_map]
          have hk : m - acc.1.length < (slpSanitize (base i)).gates.length := by omega
          have hrk := hsb.2 (m - acc.1.length) hk
          cases hg : (slpSanitize (base i)).gates[m - acc.1.length] with
          | const _ => simp [SLPGate.shift, SLPGate.refsLt]
          | var _ => simp [SLPGate.shift, SLPGate.refsLt]
          | add a b =>
            rw [hg] at hrk
            obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hrk
            simp only [SLPGate.shift, SLPGate.refsLt]; omega
          | sub a b =>
            rw [hg] at hrk
            obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hrk
            simp only [SLPGate.shift, SLPGate.refsLt]; omega
          | mul a b =>
            rw [hg] at hrk
            obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hrk
            simp only [SLPGate.shift, SLPGate.refsLt]; omega
      · intro r hr'
        simp only [acc', substPreStep, List.mem_append, List.mem_singleton, List.length_append,
          List.length_map] at hr' ⊢
        rcases hr' with hr'' | rfl
        · exact (hr r hr'').trans_le (Nat.le_add_right _ _)
        · have hsb_pos : 0 < (slpSanitize (base i)).gates.length := List.length_pos_iff.2 hsb.1
          omega
  have hpre0 := hpre (List.finRange l) ([.const 0], []) (by simp)
    (fun m hm => by simp at hm; subst hm; simp [SLPGate.refsLt]) (fun _ h => by simp at h)
  change (substPre base).1 ≠ [] ∧ _ at hpre0
  have hL0_pos : 0 < (substPre base).1.length := List.length_pos_iff.2 hpre0.1
  simp only [substSLP, hne, Bool.false_eq_true, ↓reduceIte]
  refine ⟨by simp [hz.1], fun m hm => ?_⟩
  simp only [List.length_append, List.length_map] at hm ⊢
  by_cases hm0 : m < (substPre base).1.length
  · rw [List.getElem_append_left hm0]; exact hpre0.2.1 m hm0
  · rw [List.getElem_append_right (Nat.le_of_not_lt hm0), List.getElem_map]
    have hk : m - (substPre base).1.length < z.gates.length := by omega
    have hzk := hz.2 (m - (substPre base).1.length) hk
    cases hg : z.gates[m - (substPre base).1.length] with
    | const _ => simp [substRemapGate, SLPGate.refsLt]
    | var i =>
      simp only [substRemapGate, SLPGate.refsLt]
      refine ⟨?_, by omega⟩
      rcases lt_or_ge i.1 (substPre base).2.length with hi | hi
      · rw [List.getD_eq_getElem _ _ hi]
        exact (hpre0.2.2 _ (List.getElem_mem hi)).trans_le (Nat.le_of_not_lt hm0)
      · rw [List.getD_eq_default _ _ hi]; omega
    | add a b =>
      rw [hg] at hzk
      obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hzk
      simp only [substRemapGate, SLPGate.refsLt]; omega
    | sub a b =>
      rw [hg] at hzk
      obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hzk
      simp only [substRemapGate, SLPGate.refsLt]; omega
    | mul a b =>
      rw [hg] at hzk
      obtain ⟨ha, hb⟩ := by simpa [SLPGate.refsLt] using hzk
      simp only [substRemapGate, SLPGate.refsLt]; omega

theorem substSLP_eval {l n : ℕ} {z : SLP l} (hz : z.WellFormed) (base : Fin l → SLP n)
    {R : Type*} [CommRing R] (x : Fin n → R) :
    (substSLP z base).eval x = z.eval (fun i => (base i).eval x) := by
  have hne : z.gates.isEmpty = false := List.isEmpty_eq_false_iff.2 hz.1
  have hpre : ∀ (is : List (Fin l)) (acc : List (SLPGate n) × List ℕ) (done : List (Fin l)),
      acc.2.length = done.length →
      (∀ idx (hi : idx < done.length), acc.2.getD idx 0 < acc.1.length ∧
        (slpScan (fun vs g => g.eval x vs) acc.1 []).getD (acc.2.getD idx 0) 0 =
          (base (done[idx])).eval x) →
      (slpScan (fun vs g => g.eval x vs) acc.1 []).getD 0 0 = 0 →
      acc.1 ≠ [] →
      let out := is.foldl (fun a i => substPreStep a (base i)) acc
      out.2.length = (done ++ is).length ∧
      (∀ idx (hi : idx < (done ++ is).length), out.2.getD idx 0 < out.1.length ∧
        (slpScan (fun vs g => g.eval x vs) out.1 []).getD (out.2.getD idx 0) 0 =
          (base ((done ++ is)[idx])).eval x) ∧
      (slpScan (fun vs g => g.eval x vs) out.1 []).getD 0 0 = 0 ∧
      out.1 ≠ [] := by
    intro is
    induction is with
    | nil =>
      intro acc done hlen hget h0 hne_acc
      simpa using ⟨hlen, hget, h0, hne_acc⟩
    | cons i tl ih =>
      intro acc done hlen hget h0 hne_acc
      simp only [List.foldl_cons]
      set sb := slpSanitize (base i)
      have hsb := slpSanitize_spec (base i)
      have hsb_wf := hsb.1
      have hsb_len : 0 < sb.gates.length := List.length_pos_iff.2 hsb_wf.1
      set acc' := substPreStep acc (base i)
      have hscan_len_acc : (slpScan (fun vs g => g.eval x vs) acc.1 []).length = acc.1.length := by
        simpa using length_slpScan (fun vs g => g.eval x vs) acc.1 []
      have hscan_len_sb : (slpScan (fun vs g => g.eval x vs) sb.gates []).length = sb.gates.length := by
        simpa using length_slpScan (fun vs g => g.eval x vs) sb.gates []
      have hscan_acc : slpScan (fun vs g => g.eval x vs) acc'.1 [] =
          slpScan (fun vs g => g.eval x vs) acc.1 [] ++ slpScan (fun vs g => g.eval x vs) sb.gates [] := by
        change slpScan (fun vs g => g.eval x vs)
          (acc.1 ++ sb.gates.map (SLPGate.shift acc.1.length)) [] = _
        rw [slpScan_append']
        have hwf_shift : ∀ m (hm : m < sb.gates.length), sb.gates[m].refsLt (m + ([] : List R).length) :=
          fun m hm => by simpa using hsb_wf.2 m hm
        have hse := slpScan_shift_eval x acc.1.length
          (slpScan (fun vs g => g.eval x vs) acc.1 []) hscan_len_acc sb.gates [] hwf_shift
        simpa using hse
      have hres_ih := ih acc' (done ++ [i]) (by simp [acc', substPreStep, hlen]) ?_ ?_
        (by simp [acc', substPreStep, hne_acc])
      · simpa [List.append_assoc] using hres_ih
      · intro idx hi
        simp only [List.length_append, List.length_singleton] at hi
        rw [hscan_acc]
        by_cases hi0 : idx < done.length
        · have hidx_acc : acc'.2.getD idx 0 = acc.2.getD idx 0 := by
            simp only [acc', substPreStep, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (hlen ▸ hi0)]
          have hlt0 := (hget idx hi0).1
          have hlt1 : acc'.2.getD idx 0 < acc'.1.length := by
            rw [hidx_acc]; simp only [acc', substPreStep, List.length_append, List.length_map]; omega
          refine ⟨hlt1, ?_⟩
          rw [hidx_acc, List.getD_eq_getElem _ _ (by rw [List.length_append, hscan_len_acc, hscan_len_sb]; omega),
            List.getElem_append_left (by rw [hscan_len_acc]; exact hlt0)]
          have heq0 := (hget idx hi0).2
          rw [List.getD_eq_getElem _ _ (by rw [hscan_len_acc]; exact hlt0)] at heq0
          rw [heq0, List.getElem_append_left hi0]
        · have hidx_eq : idx = done.length := by omega
          subst hidx_eq
          have hidx_acc : acc'.2.getD done.length 0 = acc.1.length + sb.gates.length - 1 := by
            simp only [acc', substPreStep, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_singleton]
            rfl
          have hlt1 : acc'.2.getD done.length 0 < acc'.1.length := by
            rw [hidx_acc]; simp only [acc', substPreStep, List.length_append, List.length_map]
            change acc.1.length + sb.gates.length - 1 < acc.1.length + sb.gates.length; omega
          refine ⟨hlt1, ?_⟩
          rw [hidx_acc, List.getD_eq_getElem _ _ (by rw [List.length_append, hscan_len_acc, hscan_len_sb]; omega),
            List.getElem_append_right (by rw [hscan_len_acc]; omega)]
          rw [show (slpScan (fun vs g => g.eval x vs) sb.gates [])[
                acc.1.length + sb.gates.length - 1 - (slpScan (fun vs g => g.eval x vs) acc.1 []).length]'(
                  by rw [hscan_len_sb]; omega) =
                (slpScan (fun vs g => g.eval x vs) sb.gates [])[sb.gates.length - 1]'(
                  by rw [hscan_len_sb]; omega) from by congr 1; omega]
          have hlast_sb : (slpScan (fun vs g => g.eval x vs) sb.gates [])[sb.gates.length - 1]'(by
              rw [hscan_len_sb]; omega) = sb.eval x := by
            change _ = (slpScan (fun vs g => g.eval x vs) sb.gates []).getLastD 0
            rw [getLastD_eq_getD, List.getD_eq_getElem _ _ (by rw [hscan_len_sb]; omega)]
            congr 1; omega
          rw [hlast_sb, hsb.2.1 x, List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
      · rw [hscan_acc]
        have hpos_acc : 0 < (slpScan (fun vs g => g.eval x vs) acc.1 []).length := by
          rw [hscan_len_acc]; exact List.length_pos_iff.2 hne_acc
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hpos_acc,
          ← List.getD_eq_getElem _ _ hpos_acc]
        exact h0
  have hpre0 := hpre (List.finRange l) ([.const 0], []) [] rfl (fun _ h => by simp at h)
    (by simp [slpScan, SLPGate.eval]) (by simp)
  simp only [List.nil_append] at hpre0
  change (substPre base).2.length = (List.finRange l).length ∧ _ at hpre0
  set L₀ := (substPre base).1.length
  set baseVs := slpScan (fun vs g => g.eval x vs) (substPre base).1 []
  have hbase_len : baseVs.length = L₀ := by simpa [baseVs] using length_slpScan _ (substPre base).1 []
  set y : Fin l → R := fun i => (base i).eval x
  have hz_len : (slpScan (fun vs g => g.eval y vs) z.gates []).length = z.gates.length := by
    simpa using length_slpScan _ z.gates []
  have hz_scan : ∀ (gs : List (SLPGate l)) (vsR vsZ : List R),
      (∀ m (hm : m < gs.length), gs[m].refsLt (m + vsZ.length)) →
      vsR = baseVs ++ vsZ →
      slpScan (fun vs g => g.eval x vs) (gs.map (substRemapGate (substPre base).2 L₀)) vsR =
        baseVs ++ slpScan (fun vs g => g.eval y vs) gs vsZ := by
    intro gs
    induction gs with
    | nil => intro vsR vsZ _ hR; subst hR; simp [slpScan]
    | cons g gs ih =>
      intro vsR vsZ hwf hR
      subst hR
      simp only [List.map_cons, slpScan_cons]
      have hg0 : g.refsLt vsZ.length := by simpa [List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
      have hget_off : ∀ j, j < vsZ.length →
          (baseVs ++ vsZ).getD (L₀ + j) 0 = vsZ.getD j 0 := by
        intro j hj
        rw [List.getD_eq_getElem _ _ (by simp [hbase_len, hj]), List.getD_eq_getElem _ _ hj,
          List.getElem_append_right (by omega)]
        simp [hbase_len]
      have hgeval : (substRemapGate (substPre base).2 L₀ g).eval x (baseVs ++ vsZ) = g.eval y vsZ := by
        cases g with
        | const c => rfl
        | var i =>
          simp only [substRemapGate, SLPGate.eval]
          have h0pos : 0 < baseVs.length := by
            rw [hbase_len]; exact List.length_pos_iff.2 hpre0.2.2.2
          have h0eq : (baseVs ++ vsZ).getD 0 0 = 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [h0pos]), List.getElem_append_left h0pos,
              ← List.getD_eq_getElem _ _ h0pos]
            exact hpre0.2.2.1
          have hil : i.1 < l := i.2
          have hlt : (substPre base).2.getD i.1 0 < L₀ := (hpre0.2.1 i.1 (by simp [hil])).1
          have heval : baseVs.getD ((substPre base).2.getD i.1 0) 0 =
              (base ((List.finRange l)[i.1]'(by simp [hil]))).eval x := (hpre0.2.1 i.1 (by simp [hil])).2
          have hfin : (List.finRange l)[i.1]'(by simp [hil]) = i := by simp
          rw [hfin] at heval
          have hrb : (baseVs ++ vsZ).getD ((substPre base).2.getD i.1 0) 0 =
              baseVs.getD ((substPre base).2.getD i.1 0) 0 := by
            rw [List.getD_eq_getElem (baseVs ++ vsZ) _ (by rw [List.length_append, hbase_len]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)),
              List.getD_eq_getElem baseVs _ (by rw [hbase_len]; exact hlt),
              List.getElem_append_left (by rw [hbase_len]; exact hlt)]
          rw [h0eq, hrb, heval, add_zero]
        | add a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.eval]
          rw [hget_off a ha, hget_off b hb]
        | sub a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.eval]
          rw [hget_off a ha, hget_off b hb]
        | mul a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.eval]
          rw [hget_off a ha, hget_off b hb]
      rw [hgeval, List.append_assoc]
      apply ih (baseVs ++ (vsZ ++ [g.eval y vsZ])) (vsZ ++ [g.eval y vsZ])
      · intro m hm
        have := hwf (m + 1) (by simp only [List.length_cons]; omega)
        rw [List.length_append, List.length_singleton]
        rwa [show m + (vsZ.length + 1) = (m + 1) + vsZ.length by omega]
      · rfl
  simp only [substSLP, hne, Bool.false_eq_true, ↓reduceIte]
  change (slpScan (fun vs g => g.eval x vs) ((substPre base).1 ++ z.gates.map (substRemapGate (substPre base).2 L₀)) []).getLastD 0 =
    (slpScan (fun vs g => g.eval y vs) z.gates []).getLastD 0
  rw [slpScan_append']
  have hwf_z : ∀ m (hm : m < z.gates.length), z.gates[m].refsLt (m + ([] : List R).length) :=
    fun m hm => by simpa using hz.2 m hm
  rw [hz_scan z.gates baseVs [] hwf_z (by simp)]
  set zVs := slpScan (fun vs g => g.eval y vs) z.gates []
  have hz_pos : 0 < zVs.length := by rw [hz_len]; exact List.length_pos_iff.2 hz.1
  rw [getLastD_eq_getD, getLastD_eq_getD, List.length_append,
    List.getD_eq_getElem (baseVs ++ zVs) _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem zVs _ (by omega),
    List.getElem_append_right (by omega)]
  congr 1; omega

theorem substSLP_size_le {l n : ℕ} {z : SLP l} (hz : z.WellFormed) (base : Fin l → SLP n)
    {B : ℕ} (hB : ∀ i, (base i).size ≤ B) :
    (substSLP z base).size ≤ l * (2 * B + 4) + 2 * z.size + 4 := by
  have hne : z.gates.isEmpty = false := List.isEmpty_eq_false_iff.2 hz.1
  have hconst_shift : ∀ (g : SLPGate n) (off : ℕ), (g.shift off).constBits = g.constBits := by
    intro g off; cases g <;> simp [SLPGate.shift, SLPGate.constBits]
  have hpre : ∀ (is : List (Fin l)) (acc : List (SLPGate n) × List ℕ),
      let out := is.foldl (fun a i => substPreStep a (base i)) acc
      out.1.length + (out.1.map SLPGate.constBits).sum ≤
        acc.1.length + (acc.1.map SLPGate.constBits).sum + is.length * (2 * B + 4) := by
    intro is
    induction is with
    | nil => intro acc; simp
    | cons i tl ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have hsb : (slpSanitize (base i)).size ≤ 2 * B + 4 :=
        (slpSanitize_spec.{0} (base i)).2.2.2.2.trans (by have := hB i; omega)
      set acc' := substPreStep acc (base i)
      have hstep : acc'.1.length + (acc'.1.map SLPGate.constBits).sum =
          acc.1.length + (acc.1.map SLPGate.constBits).sum + (slpSanitize (base i)).size := by
        simp only [acc', substPreStep, List.length_append, List.length_map, List.map_append,
          List.sum_append, List.map_map]
        have hsum : ((slpSanitize (base i)).gates.map (SLPGate.constBits ∘ SLPGate.shift acc.1.length)).sum =
            ((slpSanitize (base i)).gates.map SLPGate.constBits).sum := by
          congr 1; exact List.map_congr_left fun g _ => hconst_shift g acc.1.length
        dsimp only [SLP.size]
        rw [hsum]; ring
      refine (ih acc').trans ?_
      rw [hstep]
      have hmul : (tl.length + 1) * (2 * B + 4) = tl.length * (2 * B + 4) + (2 * B + 4) := by ring
      omega
  have hpre0 := hpre (List.finRange l) ([.const 0], [])
  simp only [List.length_finRange, List.length_singleton, List.map_singleton, List.sum_singleton,
    SLPGate.constBits, bitLen_zero] at hpre0
  change (substPre base).1.length + ((substPre base).1.map SLPGate.constBits).sum ≤ 1 + 1 + l * (2 * B + 4) at hpre0
  set L₀ := (substPre base).1.length
  have hconst_remap : ∀ (g : SLPGate l), (substRemapGate (n := n) (substPre base).2 L₀ g).constBits = g.constBits := by
    intro g; cases g <;> simp [substRemapGate, SLPGate.constBits]
  simp only [substSLP, hne, Bool.false_eq_true, ↓reduceIte]
  change ((substPre base).1 ++ z.gates.map (substRemapGate (n := n) (substPre base).2 L₀)).length +
      (((substPre base).1 ++ z.gates.map (substRemapGate (n := n) (substPre base).2 L₀)).map SLPGate.constBits).sum ≤ _
  rw [List.length_append, List.length_map, List.map_append, List.sum_append, List.map_map]
  have hrm : (z.gates.map (SLPGate.constBits ∘ substRemapGate (n := n) (substPre base).2 L₀)).sum =
      (z.gates.map SLPGate.constBits).sum := by
    congr 1; exact List.map_congr_left fun g _ => hconst_remap g
  rw [hrm]
  have hz_eq : z.gates.length + (z.gates.map SLPGate.constBits).sum = z.size := rfl
  omega

private lemma scan_deg_subst_pre {l n : ℕ} (is : List (Fin l)) (base : Fin l → SLP n) (B : ℕ)
    (hB : ∀ i, (base i).deg ≤ B) :
    ∀ (acc : List (SLPGate n) × List ℕ),
      (∀ d ∈ slpScan (fun es g => g.deg es) acc.1 [], d ≤ B + 2) →
      ∀ d ∈ slpScan (fun es g => g.deg es)
          ((is.foldl (fun a i => substPreStep a (base i)) acc).1) [],
        d ≤ B + 2 := by
  induction is with
  | nil => intro acc hd d hm; exact hd d hm
  | cons i tl ih =>
    intro acc hd
    apply ih (substPreStep acc (base i))
    have hsb := slpSanitize_spec.{0} (base i)
    have hsb_deg : (slpSanitize (base i)).deg ≤ B + 2 := hsb.2.2.2.1.trans (by have := hB i; omega)
    have hsb_all : ∀ d ∈ (slpSanitize (base i)).degs, d ≤ B + 2 := fun d hd_m => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hd_m
      have h1 : (slpSanitize (base i)).degs.getD idx 0 ≤ (slpSanitize (base i)).deg :=
        getD_le_foldr_max _ _
      rw [List.getD_eq_getElem _ _ hidx] at h1
      exact h1.trans hsb_deg
    have hscan_shift : ∀ (gs : List (SLPGate n)) (es₀ es : List ℕ) (off : ℕ),
        es₀.length = off →
        (∀ m (hm : m < gs.length), gs[m].refsLt (m + es.length)) →
        slpScan (fun e g => g.deg e) (gs.map (SLPGate.shift off)) (es₀ ++ es) =
          es₀ ++ slpScan (fun e g => g.deg e) gs es := by
      intro gs
      induction gs with
      | nil => intro es₀ es off _ _; simp [slpScan]
      | cons g gs' ihg =>
        intro es₀ es off hlen hwf
        simp only [List.map_cons, slpScan_cons]
        have hg0 : g.refsLt es.length := by simpa [List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
        have hget : ∀ j < es.length, (es₀ ++ es).getD (j + off) 0 = es.getD j 0 := by
          intro j hj
          rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getD_eq_getElem _ _ hj,
            List.getElem_append_right (by omega)]
          simp [hlen]
        have hdeq : (g.shift off).deg (es₀ ++ es) = g.deg es := by
          cases g with
          | const _ | var _ => rfl
          | add j k =>
            obtain ⟨hj, hk⟩ := hg0
            simp only [SLPGate.shift, SLPGate.deg]
            rw [hget j hj, hget k hk]
          | sub j k =>
            obtain ⟨hj, hk⟩ := hg0
            simp only [SLPGate.shift, SLPGate.deg]
            rw [hget j hj, hget k hk]
          | mul j k =>
            obtain ⟨hj, hk⟩ := hg0
            simp only [SLPGate.shift, SLPGate.deg]
            rw [hget j hj, hget k hk]
        rw [hdeq, List.append_assoc]
        apply ihg es₀ (es ++ [g.deg es]) off hlen
        intro m hm
        have := hwf (m + 1) (by simp only [List.length_cons]; omega)
        rw [List.length_append, List.length_singleton]
        rwa [show m + (es.length + 1) = (m + 1) + es.length by omega]
    intro d hm
    change d ∈ slpScan (fun e g => g.deg e)
      (acc.1 ++ (slpSanitize (base i)).gates.map (SLPGate.shift acc.1.length)) [] at hm
    rw [slpScan_append'] at hm
    have hlen_es : (slpScan (fun e g => g.deg e) acc.1 []).length = acc.1.length := by
      simpa using length_slpScan _ acc.1 []
    have hwf_sb : ∀ m (hm : m < (slpSanitize (base i)).gates.length),
        (slpSanitize (base i)).gates[m].refsLt (m + ([] : List ℕ).length) :=
      fun m hm => by simpa using hsb.1.2 m hm
    have hss := hscan_shift _ _ [] acc.1.length hlen_es hwf_sb
    simp only [List.append_nil] at hss
    rw [hss] at hm
    rcases List.mem_append.1 hm with h1 | h2
    · exact hd d h1
    · exact hsb_all d h2

theorem substSLP_deg_le {l n : ℕ} {z : SLP l} (hz : z.WellFormed) (base : Fin l → SLP n)
    {B : ℕ} (hB : ∀ i, (base i).deg ≤ B) :
    (substSLP z base).deg ≤ z.deg * (B + 3) := by
  have hne : z.gates.isEmpty = false := List.isEmpty_eq_false_iff.2 hz.1
  set D := B + 3
  set L₀ := (substPre base).1.length
  set es0 := slpScan (fun es g => g.deg es) (substPre base).1 []
  have hes0_len : es0.length = L₀ := by simpa [es0] using length_slpScan _ (substPre base).1 []
  have hes0_bd : ∀ d ∈ es0, d ≤ B + 2 := by
    apply scan_deg_subst_pre (List.finRange l) base B hB ([.const 0], [])
    intro d hd
    simp only [slpScan, SLPGate.deg, List.nil_append, List.mem_singleton] at hd
    subst hd; omega
  have hpre_refs : ∀ r ∈ (substPre base).2, r < L₀ := by
    have hfold : ∀ (is : List (Fin l)) (acc : List (SLPGate n) × List ℕ),
        (∀ r ∈ acc.2, r < acc.1.length) →
        ∀ r ∈ (is.foldl (fun a i => substPreStep a (base i)) acc).2,
          r < (is.foldl (fun a i => substPreStep a (base i)) acc).1.length := by
      intro is
      induction is with
      | nil => intro acc h; exact h
      | cons i tl ih =>
        intro acc h
        apply ih
        intro r hr
        simp only [substPreStep, List.mem_append, List.mem_singleton, List.length_append,
          List.length_map] at hr ⊢
        have hsb_pos : 0 < (slpSanitize (base i)).gates.length :=
          List.length_pos_iff.2 (slpSanitize_spec.{0} (base i)).1.1
        rcases hr with hr' | rfl
        · exact (h r hr').trans_le (Nat.le_add_right _ _)
        · omega
    exact hfold (List.finRange l) ([.const 0], []) (fun _ h => by simp at h)
  have hz_pos : ∀ (gs : List (SLPGate l)) (esZ : List ℕ),
      (∀ d ∈ esZ, 1 ≤ d) →
      (∀ m (hm : m < gs.length), gs[m].refsLt (m + esZ.length)) →
      ∀ d ∈ slpScan (fun es g => g.deg es) gs esZ, 1 ≤ d := by
    intro gs
    induction gs with
    | nil => intro esZ hpos _; exact hpos
    | cons g gs' ih =>
      intro esZ hpos hwf
      simp only [slpScan_cons]
      have hg0 : g.refsLt esZ.length := by simpa [List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
      have hgd : 1 ≤ g.deg esZ := by
        cases g with
        | const _ | var _ => simp [SLPGate.deg]
        | add _ _ | sub _ _ => simp [SLPGate.deg]
        | mul j k =>
          obtain ⟨hj, _⟩ := hg0
          have hj1 : 1 ≤ esZ.getD j 0 :=
            hpos _ (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj)
          simp only [SLPGate.deg]; omega
      apply ih (esZ ++ [g.deg esZ])
      · intro d hd; rcases List.mem_append.1 hd with h | h
        · exact hpos d h
        · simp only [List.mem_singleton] at h; omega
      · intro m hm
        have := hwf (m + 1) (by simp only [List.length_cons]; omega)
        rw [List.length_append, List.length_singleton]
        rwa [show m + (esZ.length + 1) = (m + 1) + esZ.length by omega]
  have hz_degs_pos : ∀ d ∈ z.degs, 1 ≤ d :=
    hz_pos z.gates [] (fun _ h => by simp at h) (fun m hm => by simpa using hz.2 m hm)
  have hz_deg_pos : 1 ≤ z.deg := by
    have hne_degs : z.degs ≠ [] := by
      intro he
      have := congrArg List.length he
      have hl : z.degs.length = z.gates.length := by simpa [SLP.degs] using length_slpScan _ z.gates []
      rw [hl] at this
      exact hz.1 (List.length_eq_zero_iff.1 this)
    obtain ⟨d0, hd0⟩ := List.exists_mem_of_ne_nil z.degs hne_degs
    obtain ⟨i0, hi0, rfl⟩ := List.mem_iff_getElem.1 hd0
    have h1 := getD_le_foldr_max z.degs i0
    rw [List.getD_eq_getElem _ _ hi0] at h1
    exact (hz_degs_pos _ (List.getElem_mem hi0)).trans h1
  have hz_scan : ∀ (gs : List (SLPGate l)) (esR esZ : List ℕ),
      (∀ m (hm : m < gs.length), gs[m].refsLt (m + esZ.length)) →
      esR.length = L₀ + esZ.length →
      (∀ j < L₀, esR.getD j 0 ≤ B + 2) →
      (∀ j < esZ.length, esR.getD (L₀ + j) 0 ≤ esZ.getD j 0 * D) →
      let outR := slpScan (fun es g => g.deg es) (gs.map (substRemapGate (n := n) (substPre base).2 L₀)) esR
      let outZ := slpScan (fun es g => g.deg es) gs esZ
      outR.length = L₀ + outZ.length ∧
      (∀ j < L₀, outR.getD j 0 ≤ B + 2) ∧
      (∀ j < outZ.length, outR.getD (L₀ + j) 0 ≤ outZ.getD j 0 * D) := by
    intro gs
    induction gs with
    | nil =>
      intro esR esZ _ hlen hlo hhi
      simpa [slpScan] using ⟨hlen, hlo, hhi⟩
    | cons g gs' ih =>
      intro esR esZ hwf hlen hlo hhi
      simp only [List.map_cons, slpScan_cons]
      have hg0 : g.refsLt esZ.length := by simpa [List.getElem_cons_zero] using hwf 0 (Nat.zero_lt_succ _)
      have hg_le : (substRemapGate (n := n) (substPre base).2 L₀ g).deg esR ≤ g.deg esZ * D := by
        cases g with
        | const _ => simp only [substRemapGate, SLPGate.deg]; omega
        | var i =>
          simp only [substRemapGate, SLPGate.deg]
          have hlt0 : (substPre base).2.getD i.1 0 < L₀ := by
            rcases lt_or_ge i.1 (substPre base).2.length with hi | hi
            · rw [List.getD_eq_getElem _ _ hi]; exact hpre_refs _ (List.getElem_mem hi)
            · rw [List.getD_eq_default _ _ hi]; exact List.length_pos_iff.2 (by
                have hne_pre : ∀ (is : List (Fin l)) (acc : List (SLPGate n) × List ℕ),
                    acc.1 ≠ [] → (is.foldl (fun a k => substPreStep a (base k)) acc).1 ≠ [] := by
                  intro is; induction is with
                  | nil => intro acc ha; exact ha
                  | cons _ _ ihp => intro acc ha; apply ihp; simp [substPreStep, ha]
                exact hne_pre (List.finRange l) ([.const 0], []) (by simp))
          have h1 := hlo ((substPre base).2.getD i.1 0) hlt0
          have h0 := hlo 0 (by omega)
          omega
        | add a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.deg]
          have ha' := hhi a ha
          have hb' := hhi b hb
          have hmax : max (esR.getD (L₀ + a) 0) (esR.getD (L₀ + b) 0) ≤
              max (esZ.getD a 0) (esZ.getD b 0) * D := by
            rw [max_le_iff]
            exact ⟨ha'.trans (Nat.mul_le_mul_right D (le_max_left _ _)),
              hb'.trans (Nat.mul_le_mul_right D (le_max_right _ _))⟩
          rw [Nat.add_mul, one_mul]
          omega
        | sub a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.deg]
          have ha' := hhi a ha
          have hb' := hhi b hb
          have hmax : max (esR.getD (L₀ + a) 0) (esR.getD (L₀ + b) 0) ≤
              max (esZ.getD a 0) (esZ.getD b 0) * D := by
            rw [max_le_iff]
            exact ⟨ha'.trans (Nat.mul_le_mul_right D (le_max_left _ _)),
              hb'.trans (Nat.mul_le_mul_right D (le_max_right _ _))⟩
          rw [Nat.add_mul, one_mul]
          omega
        | mul a b =>
          obtain ⟨ha, hb⟩ := hg0
          simp only [substRemapGate, SLPGate.deg]
          have ha' := hhi a ha
          have hb' := hhi b hb
          rw [Nat.add_mul]
          omega
      refine ih _ _ ?_ (by simp only [List.length_append, List.length_singleton, hlen]; omega) ?_ ?_
      · intro m hm
        have := hwf (m + 1) (by simp only [List.length_cons]; omega)
        rw [List.length_append, List.length_singleton]
        rwa [show m + (esZ.length + 1) = (m + 1) + esZ.length by omega]
      · intro j hj
        rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left (by omega)]
        rw [← List.getD_eq_getElem _ _ (by omega)]
        exact hlo j hj
      · intro j hj
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hj0 : j < esZ.length
        · rw [List.getD_eq_getElem (esR ++ _) _ (by rw [List.length_append, List.length_singleton, hlen]; omega),
            List.getElem_append_left (by rw [hlen]; omega),
            ← List.getD_eq_getElem esR _ (by rw [hlen]; omega),
            List.getD_eq_getElem (esZ ++ _) _ (by rw [List.length_append, List.length_singleton]; omega),
            List.getElem_append_left hj0, ← List.getD_eq_getElem esZ _ hj0]
          exact hhi j hj0
        · have hj_eq : j = esZ.length := by omega
          subst hj_eq
          have hlR : L₀ + esZ.length = esR.length := hlen.symm
          rw [hlR, List.getD_eq_getElem (esR ++ _) _ (by simp),
            List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          rw [List.getD_eq_getElem (esZ ++ _) _ (by simp),
            List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton]
          exact hg_le
  have hres := hz_scan z.gates es0 [] (fun m hm => by simpa using hz.2 m hm) (by simp [hes0_len])
    (fun j hj => hes0_bd _ (by rw [List.getD_eq_getElem _ _ (hes0_len.symm ▸ hj)]; exact List.getElem_mem _))
    (fun _ h => by simp at h)
  have hmax_le : ∀ (ls : List ℕ) (M : ℕ), (∀ d ∈ ls, d ≤ M) → ls.foldr max 0 ≤ M := by
    intro ls M h
    induction ls with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  simp only [substSLP, hne, Bool.false_eq_true, ↓reduceIte]
  change (slpScan (fun es g => g.deg es) ((substPre base).1 ++ z.gates.map (substRemapGate (n := n) (substPre base).2 L₀)) []).foldr max 0 ≤ _
  apply hmax_le
  intro d hd
  rw [slpScan_append'] at hd
  change d ∈ slpScan (fun es g => g.deg es) (z.gates.map (substRemapGate (n := n) (substPre base).2 L₀)) es0 at hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [hres.1] at hj
  by_cases hj0 : j < L₀
  · have h1 := hres.2.1 j hj0
    rw [List.getD_eq_getElem _ _ (by rw [hres.1]; omega)] at h1
    calc _ ≤ B + 2 := h1
      _ ≤ D := by dsimp only [D]; omega
      _ = 1 * D := (one_mul D).symm
      _ ≤ z.deg * D := Nat.mul_le_mul_right D hz_deg_pos
  · have hjk : j - L₀ < z.degs.length := by
      change j - L₀ < (slpScan (fun es g => g.deg es) z.gates []).length
      omega
    have h1 := hres.2.2 (j - L₀) hjk
    have heq : L₀ + (j - L₀) = j := by omega
    rw [heq, List.getD_eq_getElem _ _ (by rw [hres.1]; exact hj)] at h1
    change _ ≤ z.degs.getD (j - L₀) 0 * D at h1
    rw [List.getD_eq_getElem _ _ hjk] at h1
    have h2 : z.degs.getD (j - L₀) 0 ≤ z.deg := getD_le_foldr_max z.degs (j - L₀)
    rw [List.getD_eq_getElem _ _ hjk] at h2
    exact h1.trans (Nat.mul_le_mul_right D h2)

theorem substSLP_measure_le {l n : ℕ} {z : SLP l} (hz : z.WellFormed) (base : Fin l → SLP n)
    {B : ℕ} (hB : ∀ i, slpMeasure (base i) ≤ B) :
    slpMeasure (substSLP z base) ≤
      l * (2 * B + 4) + 2 * z.size + 4 + z.deg * (B + 3) := by
  have hB1 : ∀ i, (base i).size ≤ B := fun i => (Nat.le_add_right _ _).trans (hB i)
  have hB2 : ∀ i, (base i).deg ≤ B := fun i => (Nat.le_add_left _ _).trans (hB i)
  change (substSLP z base).size + (substSLP z base).deg ≤ _
  exact Nat.add_le_add (substSLP_size_le hz base hB1) (substSLP_deg_le hz base hB2)

end SubstSLP

/-! ## 2. Top-Block Polynomial Setup (`topPolySetupP`) -/

section TopPolySetup

/-- Build `(topPoly, topApprox)` representing the base block roots `topSLP : Fin l → SLP n`. -/
def topPolySetupP (f : ℤ[X]) (a : List (ℚ × ℚ)) (l : ℕ) (topSLP : Fin l → SLP f.natDegree) :
    GProg (ℤ[X] × List (ℚ × ℚ)) := do
  let opt ← labResP f a l topSLP
  match opt with
  | some p => pure p
  | none => pure (intPoly [1], [])

#assert_computable GaloisGroups.E2E.Primitive.topPolySetupP

theorem topPolySetupP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ}
    {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) :
    let res := (topPolySetupP f a l topSLP).run O
    let topPoly := res.1
    let topApprox := res.2
    ∃ (hdeg : topPoly.natDegree = l) (ℓ_top : Labelling topPoly),
      GoodInput topPoly topApprox ℓ_top ∧
      (∀ c : Fin l, (ℓ_top (finCongr hdeg.symm c) : ℂ) = slpVal ℓ (topSLP c)) ∧
      (GalLab topPoly ℓ_top).map (Equiv.permCongrHom (finCongr hdeg)).toMonoidHom = genGroup topGens := by
  have hstab : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((topSLP j).relabel π)) =
        Finset.univ.val.map fun j => slpVal ℓ (topSLP j) := by
    intro π hπ
    obtain ⟨w, -, hw, -⟩ := hc.hG_back π hπ
    have hcongr : (Finset.univ.val.map fun j => slpVal ℓ ((topSLP j).relabel π)) =
        Finset.univ.val.map fun j => slpVal ℓ (topSLP (w.right j)) :=
      Multiset.map_congr rfl fun j _ => hw j
    rw [hcongr]
    have hmap : Finset.univ.val.map (w.right : Fin l → Fin l) = Finset.univ.val :=
      congrArg Finset.val (Finset.map_univ_equiv w.right)
    rw [show (Finset.univ.val.map fun j => slpVal ℓ (topSLP (w.right j))) =
        (Finset.univ.val.map (w.right : Fin l → Fin l)).map (fun j => slpVal ℓ (topSLP j)) from
      (Multiset.map_map (fun j => slpVal ℓ (topSLP j)) (⇑w.right) Finset.univ.val).symm, hmap]
  have hlres := labRes_spec hO hc.hg l topSLP hstab
  have hsome : ((labResP f a l topSLP).run O).isSome = true := by
    cases hrun : (labResP f a l topSLP).run O with
    | none => exact False.elim ((hlres.1.1 hrun) hc.htop_inj)
    | some _ => rfl
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  rcases p with ⟨topPoly, topApprox⟩
  have hrun : (topPolySetupP f a l topSLP).run O = (topPoly, topApprox) := by
    simp [topPolySetupP, hp]
  rw [hrun]
  dsimp only
  obtain ⟨hH, happ⟩ := hlres.2 topPoly topApprox hp
  have hvL : ∀ c : Fin l, slpVal ℓ (topSLP c) ∈ rootField (fQ f) ℂ :=
    fun c => slpVal_mem_rootField ℓ (topSLP c)
  have horb : ∀ c : Fin l, ∃ φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ,
      (φ ⟨slpVal ℓ (topSLP ⟨0, hc.hl⟩), hvL ⟨0, hc.hl⟩⟩ : ℂ) = slpVal ℓ (topSLP c) := by
    intro c
    obtain ⟨π, hπ, hrw⟩ := Case2CoreHyp.top_conj_exists hc ⟨0, hc.hl⟩ c
    obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hperm_eq : permOfAut (fQ f) ℂ ℓ φ = π := by
      ext k : 1; apply ℓ.injective; exact Subtype.ext ((coe_permOfAut (fQ f) ℂ ℓ φ k).trans (hφ k))
    have hv1 : (⟨slpVal ℓ (topSLP ⟨0, hc.hl⟩), hvL ⟨0, hc.hl⟩⟩ : rootField (fQ f) ℂ) =
        MvPolynomial.aeval (labL ℓ) (topSLP ⟨0, hc.hl⟩).toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
    refine ⟨φ, ?_⟩
    rw [hv1, algEquiv_aeval_labL, hperm_eq, coe_aeval_labL,
      ← slpVal_relabel_eq_exprVal_rename, hrw]
  obtain ⟨hmon, hirr⟩ := irreducible_int_of_aut_orbit hc.hl (fun c => slpVal ℓ (topSLP c))
    hc.htop_inj hH hvL horb
  have hdeg : topPoly.natDegree = l := natDegree_of_prod hH
  let ℓ_top : Labelling topPoly := labelOfProd hc.htop_inj hH
  have hgood : GoodInput topPoly topApprox ℓ_top :=
    ⟨hmon, hirr, labelledBy_of_approx hc.htop_inj hH happ⟩
  have hval : ∀ c : Fin l, (ℓ_top (finCongr hdeg.symm c) : ℂ) = slpVal ℓ (topSLP c) := fun c => by
    rw [labelOfProd_apply]; congr 1
  have hRle : rootField (fQ topPoly) ℂ ≤ rootField (fQ f) ℂ := by
    rw [rootField, IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨i, hi⟩ := ℓ_top.surjective ⟨z, hz⟩
    have hzi : z = (ℓ_top i : ℂ) := (congrArg Subtype.val hi).symm
    rw [hzi, labelOfProd_apply]; exact hvL _
  refine ⟨hdeg, ℓ_top, hgood, hval, ?_⟩
  ext σ
  rw [Subgroup.mem_map, ← hc.hG_top, Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨ψ, hψ⟩ := (mem_galPermGroup_iff_adjoin (fQ topPoly) ℂ ℓ_top τ).1 hτ
    obtain ⟨φ, hφ⟩ := lift_aut_to_rootField (f := f) hRle ψ
    set π := permOfAut (fQ f) ℂ ℓ φ
    have hπ : π ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ φ
    obtain ⟨w, hwG, hπ_top, -⟩ := hc.hG_back π hπ
    refine ⟨w, hwG, ?_⟩
    ext c : 1
    change w.right c = Equiv.permCongr (finCongr hdeg) τ c
    simp only [Equiv.permCongr_apply]
    apply hc.htop_inj
    dsimp only
    rw [← hπ_top c]
    have hv1 : (⟨slpVal ℓ (topSLP c), hvL c⟩ : rootField (fQ f) ℂ) =
        MvPolynomial.aeval (labL ℓ) (topSLP c).toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
    have h1 : slpVal ℓ ((topSLP c).relabel π) = (φ ⟨slpVal ℓ (topSLP c), hvL c⟩ : ℂ) := by
      rw [hv1, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
    rw [h1]
    set i := finCongr hdeg.symm c
    have hi_eq : (ℓ_top i : ℂ) = slpVal ℓ (topSLP c) := hval c
    have hsub : (⟨slpVal ℓ (topSLP c), hvL c⟩ : rootField (fQ f) ℂ) =
        ⟨(ℓ_top i : ℂ), hRle (mem_rootField _ ℂ (ℓ_top i).2)⟩ := Subtype.ext hi_eq.symm
    have h2 : (φ ⟨(ℓ_top i : ℂ), hRle (mem_rootField _ ℂ (ℓ_top i).2)⟩ : ℂ) = (ℓ_top (τ i) : ℂ) :=
      (hφ ⟨ℓ_top i, mem_rootField _ ℂ (ℓ_top i).2⟩).trans (hψ i)
    have h3 : (ℓ_top (τ i) : ℂ) = slpVal ℓ (topSLP (finCongr hdeg (τ i))) :=
      labelOfProd_apply hc.htop_inj hH (τ i)
    exact ((congrArg (fun z : rootField (fQ f) ℂ => (φ z : ℂ)) hsub).trans h2).trans h3
  · rintro ⟨w, hwG, rfl⟩
    obtain ⟨π, hπ, hπ_top, -⟩ := hc.hG_forw w hwG
    obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hperm_eq : permOfAut (fQ f) ℂ ℓ φ = π := by
      ext k : 1; apply ℓ.injective; exact Subtype.ext ((coe_permOfAut (fQ f) ℂ ℓ φ k).trans (hφ k))
    set τ : Perm (Fin topPoly.natDegree) := Equiv.permCongr (finCongr hdeg.symm) w.right
    have hτ : τ ∈ GalLab topPoly ℓ_top := by
      refine galLab_mem_of_aut_action ℓ_top φ τ hRle fun i => ?_
      have hv1 : (⟨(ℓ_top i : ℂ), hRle (mem_rootField _ ℂ (ℓ_top i).2)⟩ : rootField (fQ f) ℂ) =
          MvPolynomial.aeval (labL ℓ) (topSLP (finCongr hdeg i)).toMvPolynomial := by
        apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal, labelOfProd_apply]
      rw [hv1, algEquiv_aeval_labL, hperm_eq, coe_aeval_labL,
        ← slpVal_relabel_eq_exprVal_rename, hπ_top (finCongr hdeg i), labelOfProd_apply]
      simp [τ, Equiv.permCongr_apply]
    exact ⟨τ, hτ, by ext c : 1; simp [τ, Equiv.permCongrHom_coe, Equiv.permCongr_apply]⟩

theorem cost_topPolySetupP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (l : ℕ) (topSLP : Fin l → SLP f.natDegree),
      (topPolySetupP f a l topSLP).cost O ≤
        K * (f.natDegree + inSize f a + l + ∑ c, slpMeasure (topSLP c) + 2) ^ K ∧
      polySize ((topPolySetupP f a l topSLP).run O).1 +
        approxListSize ((topPolySetupP f a l topSLP).run O).2 ≤
        K * (f.natDegree + inSize f a + l + ∑ c, slpMeasure (topSLP c) + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := labRes_cost hO hA
  refine ⟨Kl + 5, fun f a l topSLP => ?_⟩
  have hspec := hKl f a l topSLP
  set N := f.natDegree + inSize f a + l + ∑ c, slpMeasure (topSLP c) + 2
  have hN1 : 1 ≤ N := by omega
  simp only [topPolySetupP, Prog.cost_bind, Prog.run_bind]
  cases hopt : (labResP f a l topSLP).run O with
  | none =>
    simp only [Prog.cost_pure', add_zero, Prog.run_pure']
    have hc : (labResP f a l topSLP).cost O ≤ (Kl + 5) * N ^ (Kl + 5) :=
      hspec.2.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega)))
    refine ⟨hc, ?_⟩
    have hps : polySize (intPoly [1]) ≤ 4 := by
      have h1 := polySize_intPoly_le [1]
      simp [bitLen] at h1
      omega
    have hnil : approxListSize ([] : List (ℚ × ℚ)) = 1 := rfl
    have h4 : polySize (intPoly [1]) + approxListSize ([] : List (ℚ × ℚ)) ≤ Kl + 5 := by
      rw [hnil]; omega
    exact h4.trans (by
      calc Kl + 5 = (Kl + 5) * 1 := (mul_one _).symm
        _ ≤ (Kl + 5) * N ^ (Kl + 5) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega)))
  | some p =>
    simp only [Prog.cost_pure', add_zero, Prog.run_pure']
    have hsz := hspec.1 p.1 p.2 hopt
    exact ⟨hspec.2.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))),
      hsz.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega)))⟩

end TopPolySetup

end GaloisGroups.E2E.Primitive

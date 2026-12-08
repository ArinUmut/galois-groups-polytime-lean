import GaloisGroups.E2E.Primitive.WreathLift.Case2ChiefSeries
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreSLP
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Cameron.ProductAction

/-!
# Case 2 Wreath Fiber Alignment Helpers & Hypothesis (`Case2FiberAlignBase`)

Foundational building blocks for `Case2FiberAlign`:
1. `slpSanitize`: unconditional well-formedness & evaluation-preserving wrapper (`deg ≤ P.deg + 2`,
   `size ≤ 2 * P.size + 4`) requiring no `WellFormed` assumption on input SLPs.
2. `hornerListSLP`: Horner SLP accumulator via `slpAddConstMul` with exact `WellFormed`, `eval`,
   `relabel`, `deg`, and `size` bounds.
3. `permOfList`: `#assert_computable` list-to-permutation converter.
4. `Case2CoreHyp`: Case-2 wreath-lift hypothesis and derived Galois/transitivity/`SymPolyNFSpec`
   properties (`Nat.card (h₀.toK K₀).Gal = Nat.card H₀ ≤ baseCap`).
-/

set_option autoImplicit false
set_option maxErrors 500

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. `slpSanitize`, `hornerListSLP`, and `permOfList` -/

section FiberAlignUtils

private def sanStep {n : ℕ} (st : List (SLPGate n) × List (Option ℕ)) (g : SLPGate n) :
    List (SLPGate n) × List (Option ℕ) :=
  let idx := st.1.length
  let refs := st.2
  match g with
  | .const c => (st.1 ++ [.const c], refs ++ [some idx])
  | .var i => (st.1 ++ [.var i], refs ++ [some idx])
  | .add j k =>
    match refs.getD j none, refs.getD k none with
    | some j', some k' => (st.1 ++ [.add j' k'], refs ++ [some idx])
    | some j', none => (st.1 ++ [.add j' 0], refs ++ [some idx])
    | none, some k' => (st.1 ++ [.add 0 k'], refs ++ [some idx])
    | none, none => (st.1 ++ [.const 0], refs ++ [none])
  | .sub j k =>
    match refs.getD j none, refs.getD k none with
    | some j', some k' => (st.1 ++ [.sub j' k'], refs ++ [some idx])
    | some j', none => (st.1 ++ [.sub j' 0], refs ++ [some idx])
    | none, some k' => (st.1 ++ [.sub 0 k'], refs ++ [some idx])
    | none, none => (st.1 ++ [.const 0], refs ++ [none])
  | .mul j k =>
    match refs.getD j none, refs.getD k none with
    | some j', some k' => (st.1 ++ [.mul j' k'], refs ++ [some idx])
    | _, _ => (st.1 ++ [.const 0], refs ++ [none])

/-- Unconditional well-formed wrapper for any `P : SLP n`, preserving evaluation over every
`CommRing R` while satisfying `deg ≤ P.deg + 2` and `size ≤ 2 * P.size + 4`. -/
def slpSanitize {n : ℕ} (P : SLP n) : SLP n :=
  let res := P.gates.foldl sanStep ([.const 0], [])
  let lastRef := (res.2.getLastD none).getD 0
  ⟨res.1 ++ [.add lastRef 0]⟩

private lemma sanStep_len {n : ℕ} (st : List (SLPGate n) × List (Option ℕ)) (g : SLPGate n) :
    (sanStep st g).1.length = st.1.length + 1 ∧
    (sanStep st g).2.length = st.2.length + 1 := by
  cases g with
  | const _ | var _ => simp [sanStep]
  | add j k | sub j k =>
    simp only [sanStep]
    cases st.2.getD j none <;> cases st.2.getD k none <;> simp
  | mul j k =>
    simp only [sanStep]
    cases st.2.getD j none <;> cases st.2.getD k none <;> simp

private lemma sanStep_prefix {n : ℕ} (st : List (SLPGate n) × List (Option ℕ)) (g : SLPGate n) :
    ∃ g' o', (sanStep st g).1 = st.1 ++ [g'] ∧ (sanStep st g).2 = st.2 ++ [o'] := by
  cases g with
  | const _ | var _ => exact ⟨_, _, rfl, rfl⟩
  | add j k | sub j k =>
    simp only [sanStep]
    cases st.2.getD j none <;> cases st.2.getD k none <;> exact ⟨_, _, rfl, rfl⟩
  | mul j k =>
    simp only [sanStep]
    cases st.2.getD j none <;> cases st.2.getD k none <;> exact ⟨_, _, rfl, rfl⟩

private lemma slpScan_append_fa {n : ℕ} {α : Type*} (step : List α → SLPGate n → α) :
    ∀ (gs₁ gs₂ : List (SLPGate n)) (ws : List α),
      slpScan step (gs₁ ++ gs₂) ws = slpScan step gs₂ (slpScan step gs₁ ws)
  | [], gs₂, ws => rfl
  | g :: gs₁, gs₂, ws => by simp only [List.cons_append, slpScan_cons]; exact slpScan_append_fa step gs₁ gs₂ _

private lemma length_slpScan_eq_fa {n : ℕ} {α : Type*} (step : List α → SLPGate n → α) :
    ∀ (gs : List (SLPGate n)) (ws : List α),
      (slpScan step gs ws).length = ws.length + gs.length
  | [], ws => by simp [slpScan]
  | g :: gs, ws => by
    simp only [slpScan_cons, List.length_cons]
    rw [length_slpScan_eq_fa step gs _, List.length_append, List.length_singleton]; omega

private lemma slpScan_prefix_getD_fa {n : ℕ} {α : Type*} (dflt : α) (step : List α → SLPGate n → α)
    (gs₁ gs₂ : List (SLPGate n)) {k : ℕ} (hk : k < gs₁.length) :
    (slpScan step (gs₁ ++ gs₂) []).getD k dflt = (slpScan step gs₁ []).getD k dflt := by
  rw [slpScan_append_fa]
  have hlen : (slpScan step gs₁ []).length = gs₁.length := by
    simpa using length_slpScan_eq_fa step gs₁ []
  have hmono : ∀ (gs : List (SLPGate n)) (u : List α), k < u.length →
      (slpScan step gs u).getD k dflt = u.getD k dflt := by
    intro gs; induction gs with
    | nil => intro u _; rfl
    | cons g gs ih =>
      intro u hku
      simp only [slpScan_cons]
      rw [ih _ (by simpa using Nat.lt_succ_of_lt hku)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hku, List.getElem_append_left hku]
  exact hmono gs₂ _ (by omega)

private lemma append_singleton_inj {α : Type*} {xs : List α} {a b : α}
    (h : xs ++ [a] = xs ++ [b]) : a = b := by
  have h1 : [a] = [b] := List.append_inj_right h (by simp)
  injection h1

private lemma slpScan_snoc_getD {n : ℕ} {α : Type*} (dflt : α) (step : List α → SLPGate n → α)
    (gs : List (SLPGate n)) (g : SLPGate n) :
    (slpScan step (gs ++ [g]) []).getD gs.length dflt = step (slpScan step gs []) g := by
  rw [slpScan_append_fa, slpScan_cons, slpScan]
  have hl : (slpScan step gs []).length = gs.length := by
    simpa using length_slpScan_eq_fa step gs []
  rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_append_right (by omega)]
  simp [hl]

private lemma list_getLastD_eq_getD {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l generalizing d with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have h1 : (x :: y :: ys).getLastD d = (y :: ys).getLastD x := rfl
      rw [h1, ih x (by simp), List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
      rfl

private lemma mem_le_foldr_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.1 hx with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma slpSanitize_inv {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) :
    ∀ (gs : List (SLPGate n)),
      let res := gs.foldl sanStep ([.const 0], [])
      let vsOld := slpScan (fun vs g => g.eval x vs) gs []
      let esOld := slpScan (fun es g => g.deg es) gs []
      let vsNew := slpScan (fun vs g => g.eval x vs) res.1 []
      let esNew := slpScan (fun es g => g.deg es) res.1 []
      res.1.length = gs.length + 1 ∧ res.2.length = gs.length ∧
      (∀ m (hm : m < res.1.length), res.1[m].refsLt m) ∧
      (∀ j ∈ res.2, ∀ r, j = some r → r < res.1.length) ∧
      vsNew.getD 0 0 = 0 ∧ esNew.getD 0 0 = 1 ∧
      (∀ m < gs.length,
        (match res.2.getD m none with
         | some r => r < res.1.length ∧ vsNew.getD r 0 = vsOld.getD m 0 ∧
             esNew.getD r 0 ≤ esOld.getD m 0 ∧ 1 ≤ esOld.getD m 0
         | none => vsOld.getD m 0 = 0)) ∧
      (∀ r < res.1.length, esNew.getD r 0 = 1 ∨ ∃ m < gs.length, res.2.getD m none = some r) ∧
      (res.1.map SLPGate.constBits).sum ≤ (gs.map SLPGate.constBits).sum + gs.length + 1 := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, rfl, fun m hm => ?_, (fun j hj => by cases hj), ?_, ?_, (fun m hm => absurd hm (by simp)),
      (fun r hr => Or.inl (by
        simp only [List.foldl_nil, List.length_singleton] at hr
        have hr0 : r = 0 := by omega
        subst hr0; simp [slpScan, SLPGate.deg])),
      ?_⟩
    · have hm0 : m = 0 := by simp at hm; omega
      subst hm0; trivial
    · simp [slpScan, SLPGate.eval]
    · simp [slpScan, SLPGate.deg]
    · simp [SLPGate.constBits, bitLen]
  | append_singleton gs g ih =>
    obtain ⟨hl1, hl2, hwf, hbound, hv0, he0, hmatch, hsrc, hbits⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res₀ := gs.foldl sanStep ([.const 0], [])
    set res₁ := sanStep res₀ g
    have hstep_len := sanStep_len res₀ g
    change res₁.1.length = res₀.1.length + 1 ∧ res₁.2.length = res₀.2.length + 1 at hstep_len
    have hlen1 : res₁.1.length = res₀.1.length + 1 := hstep_len.1
    have hlen2 : res₁.2.length = res₀.2.length + 1 := hstep_len.2
    obtain ⟨g', o', hpre1, hpre2⟩ := sanStep_prefix res₀ g
    have hg_wf_new : g'.refsLt res₀.1.length := by
      have hget : ∀ i : ℕ, match res₀.2.getD i none with
          | some r => r < res₀.1.length
          | none => True := by
        intro i
        by_cases hi : i < res₀.2.length
        · have hm := List.getElem_mem hi
          rw [List.getD_eq_getElem _ _ hi]
          cases hr : res₀.2[i] with
          | none => trivial
          | some r => exact hbound (some r) (hr ▸ hm) r rfl
        · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; trivial
      have hpos0 : 0 < res₀.1.length := by omega
      cases g with
      | const c =>
        dsimp only [res₁, sanStep] at hpre1
        have h1 := append_singleton_inj hpre1; rw [← h1]; trivial
      | var i =>
        dsimp only [res₁, sanStep] at hpre1
        have h1 := append_singleton_inj hpre1; rw [← h1]; trivial
      | add j k | sub j k =>
        have hj := hget j; have hk := hget k
        dsimp only [res₁, sanStep] at hpre1
        cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
          rw [hjc, hkc] at hpre1 <;> (have h1 := append_singleton_inj hpre1; rw [← h1])
        · trivial
        · simp [SLPGate.refsLt]; rw [hkc] at hk; exact ⟨hpos0, hk⟩
        · simp [SLPGate.refsLt]; rw [hjc] at hj; exact ⟨hj, hpos0⟩
        · simp [SLPGate.refsLt]; rw [hjc] at hj; rw [hkc] at hk; exact ⟨hj, hk⟩
      | mul j k =>
        have hj := hget j; have hk := hget k
        dsimp only [res₁, sanStep] at hpre1
        cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
          rw [hjc, hkc] at hpre1 <;> (have h1 := append_singleton_inj hpre1; rw [← h1])
        · trivial
        · trivial
        · trivial
        · simp [SLPGate.refsLt]; rw [hjc] at hj; rw [hkc] at hk; exact ⟨hj, hk⟩
    have hwf₁ : ∀ m (hm : m < res₁.1.length), res₁.1[m].refsLt m := by
      intro m hm
      have hgetm : res₁.1[m] = res₁.1.getD m (.const 0) := (List.getD_eq_getElem _ _ hm).symm
      have hm' : m < (res₀.1 ++ [g']).length := hpre1 ▸ hm
      simp only [List.length_append, List.length_singleton] at hm'
      rw [hgetm, hpre1, List.getD_eq_getElem _ _ (by rw [← hpre1]; exact hm)]
      by_cases hm0 : m < res₀.1.length
      · rw [List.getElem_append_left hm0]; exact hwf m hm0
      · have heq : m = res₀.1.length := by omega
        subst heq; rw [List.getElem_append_right le_rfl, List.getElem_singleton]; exact hg_wf_new
    have ho_spec : (o' = none ∧ g' = .const 0) ∨ o' = some res₀.1.length := by
      cases g with
      | const _ | var _ =>
        dsimp only [res₁, sanStep] at hpre2
        exact Or.inr (append_singleton_inj hpre2).symm
      | add j k | sub j k =>
        dsimp only [res₁, sanStep] at hpre1 hpre2
        cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
          rw [hjc, hkc] at hpre1 hpre2 <;>
          exact (by rw [← append_singleton_inj hpre1, ← append_singleton_inj hpre2]; simp)
      | mul j k =>
        dsimp only [res₁, sanStep] at hpre1 hpre2
        cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
          rw [hjc, hkc] at hpre1 hpre2 <;>
          exact (by rw [← append_singleton_inj hpre1, ← append_singleton_inj hpre2]; simp)
    have hbound₁ : ∀ j ∈ res₁.2, ∀ r, j = some r → r < res₁.1.length := by
      intro x hx r hr
      rw [hpre2, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hbound x hx r hr).trans_le (by omega)
      · rcases ho_spec with ⟨hno, _⟩ | hsome
        · rw [hno] at hr; cases hr
        · rw [hsome] at hr; cases hr; omega
    have hvs0 : (slpScan (fun vs g => g.eval x vs) res₁.1 []).getD 0 0 = 0 := by
      rw [hpre1]
      exact (slpScan_prefix_getD_fa (0 : R) (fun vs g => g.eval x vs) res₀.1 [g']
        (by omega)).trans hv0
    have hes0 : (slpScan (fun es g => g.deg es) res₁.1 []).getD 0 0 = 1 := by
      rw [hpre1]
      exact (slpScan_prefix_getD_fa (0 : ℕ) (fun es g => g.deg es) res₀.1 [g']
        (by omega)).trans he0
    have hbits₁ : (res₁.1.map SLPGate.constBits).sum ≤
        ((gs ++ [g]).map SLPGate.constBits).sum + (gs ++ [g]).length + 1 := by
      rw [hpre1, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.length_append, List.length_singleton]
      simp only [List.map_singleton, List.sum_singleton]
      have hgb : g'.constBits ≤ g.constBits + 1 := by
        cases g with
        | const c =>
          dsimp only [res₁, sanStep] at hpre1
          rw [← append_singleton_inj hpre1]; omega
        | var i =>
          dsimp only [res₁, sanStep] at hpre1
          rw [← append_singleton_inj hpre1]; omega
        | add j k | sub j k =>
          dsimp only [res₁, sanStep] at hpre1
          cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
            rw [hjc, hkc] at hpre1 <;> rw [← append_singleton_inj hpre1] <;> simp [SLPGate.constBits, bitLen]
        | mul j k =>
          dsimp only [res₁, sanStep] at hpre1
          cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
            rw [hjc, hkc] at hpre1 <;> rw [← append_singleton_inj hpre1] <;> simp [SLPGate.constBits, bitLen]
      omega
    set vsOld₀ := slpScan (fun vs g => g.eval x vs) gs []
    set esOld₀ := slpScan (fun es g => g.deg es) gs []
    set vsNew₀ := slpScan (fun vs g => g.eval x vs) res₀.1 []
    set esNew₀ := slpScan (fun es g => g.deg es) res₀.1 []
    have hvo_len : vsOld₀.length = gs.length := by simpa [vsOld₀] using length_slpScan_eq_fa (fun vs g => g.eval x vs) gs []
    have heo_len : esOld₀.length = gs.length := by simpa [esOld₀] using length_slpScan_eq_fa (fun es g => g.deg es) gs []
    have hvn_len : vsNew₀.length = res₀.1.length := by simpa [vsNew₀] using length_slpScan_eq_fa (fun vs g => g.eval x vs) res₀.1 []
    have hen_len : esNew₀.length = res₀.1.length := by simpa [esNew₀] using length_slpScan_eq_fa (fun es g => g.deg es) res₀.1 []
    have hlen_gt : res₀.1.length < res₁.1.length := by rw [hlen1]; omega
    refine ⟨?_, ?_, hwf₁, hbound₁, hvs0, hes0, fun m hm => ?_, fun r hr => ?_, hbits₁⟩
    · rw [List.length_append, List.length_singleton, hlen1, hl1]
    · rw [List.length_append, List.length_singleton, hlen2, hl2]
    · simp only [List.length_append, List.length_singleton] at hm
      by_cases hm' : m < gs.length
      · have hm_pre := hmatch m hm'
        have hro : res₁.2.getD m none = res₀.2.getD m none := by
          rw [hpre2, List.getD_eq_getElem _ _ (by rw [← hpre2, hlen2]; omega),
            List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
        rw [hro]
        have hv_old : (slpScan (fun vs g => g.eval x vs) (gs ++ [g]) []).getD m 0 = vsOld₀.getD m 0 :=
          slpScan_prefix_getD_fa (0 : R) _ gs [g] hm'
        have he_old : (slpScan (fun es g => g.deg es) (gs ++ [g]) []).getD m 0 = esOld₀.getD m 0 :=
          slpScan_prefix_getD_fa (0 : ℕ) _ gs [g] hm'
        cases hr : res₀.2.getD m none with
        | none => rw [hr] at hm_pre; dsimp only at hm_pre; rw [hv_old]; exact hm_pre
        | some r =>
          rw [hr] at hm_pre; dsimp only at hm_pre
          have hv_new : (slpScan (fun vs g => g.eval x vs) res₁.1 []).getD r 0 = vsNew₀.getD r 0 := by
            rw [hpre1]; exact slpScan_prefix_getD_fa (0 : R) _ res₀.1 [g'] hm_pre.1
          have he_new : (slpScan (fun es g => g.deg es) res₁.1 []).getD r 0 = esNew₀.getD r 0 := by
            rw [hpre1]; exact slpScan_prefix_getD_fa (0 : ℕ) _ res₀.1 [g'] hm_pre.1
          refine ⟨hm_pre.1.trans hlen_gt, ?_, ?_, ?_⟩
          · rw [hv_new, hv_old]; exact hm_pre.2.1
          · rw [he_new, he_old]; exact hm_pre.2.2.1
          · rw [he_old]; exact hm_pre.2.2.2
      · have hm_eq : m = gs.length := by omega
        subst hm_eq
        have hvo_last : (slpScan (fun vs g => g.eval x vs) (gs ++ [g]) []).getD gs.length 0 = g.eval x vsOld₀ :=
          slpScan_snoc_getD (0 : R) (fun vs g => g.eval x vs) gs g
        have heo_last : (slpScan (fun es g => g.deg es) (gs ++ [g]) []).getD gs.length 0 = g.deg esOld₀ :=
          slpScan_snoc_getD (0 : ℕ) (fun es g => g.deg es) gs g
        have hvn_last : (slpScan (fun vs g => g.eval x vs) res₁.1 []).getD res₀.1.length 0 = g'.eval x vsNew₀ := by
          rw [hpre1]; exact slpScan_snoc_getD (0 : R) (fun vs g => g.eval x vs) res₀.1 g'
        have hen_last : (slpScan (fun es g => g.deg es) res₁.1 []).getD res₀.1.length 0 = g'.deg esNew₀ := by
          rw [hpre1]; exact slpScan_snoc_getD (0 : ℕ) (fun es g => g.deg es) res₀.1 g'
        have ho_last : res₁.2.getD gs.length none = o' := by
          rw [hpre2, List.getD_eq_getElem _ _ (by rw [← hpre2, hlen2]; omega),
            List.getElem_append_right (by omega)]
          simp [hl2]
        have hidx_val : ∀ idx : ℕ, (match res₀.2.getD idx none with
            | some r => vsNew₀.getD r 0 = vsOld₀.getD idx 0 ∧
                esNew₀.getD r 0 ≤ esOld₀.getD idx 0 ∧ 1 ≤ esOld₀.getD idx 0
            | none => vsOld₀.getD idx 0 = 0) := by
          intro idx
          by_cases hidx : idx < gs.length
          · have hm := hmatch idx hidx
            cases hri : res₀.2.getD idx none with
            | none => rw [hri] at hm; exact hm
            | some r => rw [hri] at hm; exact hm.2
          · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        rw [ho_last]
        cases g with
        | const c =>
          dsimp only [res₁, sanStep] at hpre1 hpre2
          have hg' := (append_singleton_inj hpre1).symm
          have ho' := (append_singleton_inj hpre2).symm
          rw [ho']; refine ⟨hlen_gt, ?_, ?_, ?_⟩
          · rw [hvn_last, hvo_last, hg']; rfl
          · rw [hen_last, heo_last, hg']; simp [SLPGate.deg]
          · rw [heo_last]; simp [SLPGate.deg]
        | var i =>
          dsimp only [res₁, sanStep] at hpre1 hpre2
          have hg' := (append_singleton_inj hpre1).symm
          have ho' := (append_singleton_inj hpre2).symm
          rw [ho']; refine ⟨hlen_gt, ?_, ?_, ?_⟩
          · rw [hvn_last, hvo_last, hg']; rfl
          · rw [hen_last, heo_last, hg']; simp [SLPGate.deg]
          · rw [heo_last]; simp [SLPGate.deg]
        | add j k =>
          have hj := hidx_val j; have hk := hidx_val k
          dsimp only [res₁, sanStep] at hpre1 hpre2
          cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
            (rw [hjc] at hpre1 hpre2 hj; rw [hkc] at hpre1 hpre2 hk
             dsimp only at hj hk
             have h1 := append_singleton_inj hpre1; have h2 := append_singleton_inj hpre2
             rw [← h1] at hvn_last hen_last; rw [← h2])
          · rw [hvo_last]; dsimp only [SLPGate.eval]; rw [hj, hk, add_zero]
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hv0, hj, hk.1, zero_add]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; rw [he0]; have := hk.2.1; have := hk.2.2; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hv0, hj.1, hk, add_zero]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; rw [he0]; have := hj.2.1; have := hj.2.2; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hj.1, hk.1]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; have := hj.2.1; have := hk.2.1; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
        | sub j k =>
          have hj := hidx_val j; have hk := hidx_val k
          dsimp only [res₁, sanStep] at hpre1 hpre2
          cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
            (rw [hjc] at hpre1 hpre2 hj; rw [hkc] at hpre1 hpre2 hk
             dsimp only at hj hk
             have h1 := append_singleton_inj hpre1; have h2 := append_singleton_inj hpre2
             rw [← h1] at hvn_last hen_last; rw [← h2])
          · rw [hvo_last]; dsimp only [SLPGate.eval]; rw [hj, hk, sub_zero]
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hv0, hj, hk.1]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; rw [he0]; have := hk.2.1; have := hk.2.2; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hv0, hj.1, hk]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; rw [he0]; have := hj.2.1; have := hj.2.2; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hj.1, hk.1]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; have := hj.2.1; have := hk.2.1; omega
            · rw [heo_last]; simp only [SLPGate.deg]; omega
        | mul j k =>
          have hj := hidx_val j; have hk := hidx_val k
          dsimp only [res₁, sanStep] at hpre1 hpre2
          cases hjc : res₀.2.getD j none <;> cases hkc : res₀.2.getD k none <;>
            (rw [hjc] at hpre1 hpre2 hj; rw [hkc] at hpre1 hpre2 hk
             dsimp only at hj hk
             have h1 := append_singleton_inj hpre1; have h2 := append_singleton_inj hpre2
             rw [← h1] at hvn_last hen_last; rw [← h2])
          · rw [hvo_last]; dsimp only [SLPGate.eval]; rw [hj, zero_mul]
          · rw [hvo_last]; dsimp only [SLPGate.eval]; rw [hj, zero_mul]
          · rw [hvo_last]; dsimp only [SLPGate.eval]; rw [hk, mul_zero]
          · refine ⟨hlen_gt, ?_, ?_, ?_⟩
            · rw [hvn_last, hvo_last]; dsimp only [SLPGate.eval]; rw [hj.1, hk.1]
            · rw [hen_last, heo_last]; simp only [SLPGate.deg]; have := hj.2.1; have := hk.2.1; omega
            · rw [heo_last]; simp only [SLPGate.deg]; have := hj.2.2; have := hk.2.2; omega
    · by_cases hr0 : r < res₀.1.length
      · have he_new : (slpScan (fun es g => g.deg es) res₁.1 []).getD r 0 = esNew₀.getD r 0 := by
          rw [hpre1]
          exact slpScan_prefix_getD_fa (0 : ℕ) _ res₀.1 [g'] hr0
        rcases hsrc r hr0 with heq1 | ⟨m, hm, hrm⟩
        · exact Or.inl (he_new.trans heq1)
        · refine Or.inr ⟨m, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
          rw [hpre2, List.getD_eq_getElem _ _ (by rw [← hpre2, hlen2]; omega),
            List.getElem_append_left (by omega)]
          rw [List.getD_eq_getElem _ _ (by omega)] at hrm
          exact hrm
      · have hr_eq : r = res₀.1.length := by rw [hlen1] at hr; omega
        subst hr_eq
        rcases ho_spec with ⟨-, hgeq⟩ | ho_eq
        · left
          rw [hpre1]
          have hs := slpScan_snoc_getD (0 : ℕ) (fun es g => g.deg es) res₀.1 g'
          rw [hs, hgeq]; rfl
        · right
          refine ⟨gs.length, by simp, ?_⟩
          rw [hpre2, List.getD_eq_getElem _ _ (by rw [← hpre2, hlen2]; omega),
            List.getElem_append_right (by omega)]
          simp [hl2, ho_eq]

theorem slpSanitize_spec {n : ℕ} (P : SLP n) :
    (slpSanitize P).WellFormed ∧
    (∀ {R : Type*} [CommRing R] (x : Fin n → R), (slpSanitize P).eval x = P.eval x) ∧
    (slpSanitize P).gates.length = P.gates.length + 2 ∧
    (slpSanitize P).deg ≤ P.deg + 2 ∧
    (slpSanitize P).size ≤ 2 * P.size + 4 := by
  have h0 := slpSanitize_inv (x := (0 : Fin n → ℤ)) P.gates
  obtain ⟨hl1, hl2, hwf, hbound, -, he0, hmatch0, hsrc0, hbits⟩ := h0
  set res := P.gates.foldl sanStep ([.const 0], [])
  set lastRef := (res.2.getLastD none).getD 0
  have hlast_lt : lastRef < res.1.length := by
    dsimp only [lastRef]
    rcases eq_or_ne res.2 [] with hemp | hne
    · rw [hemp]; simp; omega
    · rw [list_getLastD_eq_getD res.2 none hne]
      have hlen_pos : 0 < res.2.length := List.length_pos_iff.2 hne
      have hmem : res.2.getD (res.2.length - 1) none ∈ res.2 := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem (by omega)
      cases hr : res.2.getD (res.2.length - 1) none with
      | none => simp; omega
      | some r => exact hbound _ (hr ▸ hmem) r rfl
  refine ⟨⟨by simp [slpSanitize], fun m hm => ?_⟩, ?_, ?_, ?_, ?_⟩
  · change m < (res.1 ++ [SLPGate.add lastRef 0]).length at hm
    simp only [List.length_append, List.length_singleton] at hm
    change ((res.1 ++ [SLPGate.add lastRef 0])[m]).refsLt m
    by_cases hm' : m < res.1.length
    · rw [List.getElem_append_left hm']; exact hwf m hm'
    · have heq : m = res.1.length := by omega
      subst heq; rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨hlast_lt, by omega⟩
  · intro R _ x
    obtain ⟨_, _, -, -, hv0, -, hmatch_x, -, -⟩ := slpSanitize_inv x P.gates
    have hv0' : (slpScan (fun vs g => g.eval x vs) res.1 []).getD 0 0 = 0 := hv0
    change (slpScan (fun vs g => g.eval x vs) (res.1 ++ [.add lastRef 0]) []).getLastD 0 =
      (slpScan (fun vs g => g.eval x vs) P.gates []).getLastD 0
    rw [slpScan_append_fa, slpScan_cons, slpScan]
    have hlast_val : (slpScan (fun vs g => g.eval x vs) res.1 [] ++
        [SLPGate.eval x (slpScan (fun vs g => g.eval x vs) res.1 []) (.add lastRef 0)]).getLastD 0 =
        (slpScan (fun vs g => g.eval x vs) res.1 []).getD lastRef 0 := by
      rw [List.getLastD_concat]
      have hev : SLPGate.eval x (slpScan (fun vs g => g.eval x vs) res.1 []) (.add lastRef 0) =
          (slpScan (fun vs g => g.eval x vs) res.1 []).getD lastRef 0 +
            (slpScan (fun vs g => g.eval x vs) res.1 []).getD 0 0 := rfl
      rw [hev, hv0', add_zero]
    rw [hlast_val]
    rcases eq_or_ne P.gates [] with hg_empty | hne_P
    · have hres2 : res.2 = [] := List.eq_nil_of_length_eq_zero (by simpa [hg_empty] using hl2)
      dsimp only [lastRef]
      rw [hres2, List.getLastD_nil, Option.getD_none, hv0', hg_empty]
      simp [slpScan]
    · have hpos : 0 < P.gates.length := List.length_pos_iff.2 hne_P
      have hvo_len : (slpScan (fun vs g => g.eval x vs) P.gates []).length = P.gates.length := by
        simpa using length_slpScan_eq_fa (fun vs g => g.eval x vs) P.gates []
      have hpm := hmatch_x (P.gates.length - 1) (by omega)
      have hlast2 : res.2.getLastD none = res.2.getD (P.gates.length - 1) none := by
        have hne2 : res.2 ≠ [] := List.ne_nil_of_length_pos (by omega)
        rw [list_getLastD_eq_getD res.2 none hne2, hl2]
      have hlast_old : (slpScan (fun vs g => g.eval x vs) P.gates []).getLastD 0 =
          (slpScan (fun vs g => g.eval x vs) P.gates []).getD (P.gates.length - 1) 0 := by
        have hne_o : slpScan (fun vs g => g.eval x vs) P.gates [] ≠ [] :=
          List.ne_nil_of_length_pos (by omega)
        rw [list_getLastD_eq_getD _ 0 hne_o, hvo_len]
      rw [hlast_old]; dsimp only [lastRef]; rw [hlast2]
      cases hget : res.2.getD (P.gates.length - 1) none with
      | none => rw [hget] at hpm; dsimp only at hpm; rw [Option.getD_none, hv0', hpm]
      | some r => rw [hget] at hpm; exact hpm.2.1
  · change (res.1 ++ [SLPGate.add lastRef 0]).length = P.gates.length + 2
    rw [List.length_append, List.length_singleton, hl1]
  · simp only [slpSanitize, SLP.deg, SLP.degs]
    rw [slpScan_append_fa, slpScan_cons, slpScan]
    set esNew := slpScan (fun es g => g.deg es) res.1 []
    set esOld := slpScan (fun es g => g.deg es) P.gates []
    have hes_len : esNew.length = res.1.length := by
      simpa [esNew] using length_slpScan_eq_fa (fun es g => g.deg es) res.1 []
    have heo_len : esOld.length = P.gates.length := by
      simpa [esOld] using length_slpScan_eq_fa (fun es g => g.deg es) P.gates []
    have hPdeg : P.deg = esOld.foldr max 0 := rfl
    have hfold_le : ∀ (l : List ℕ) (B : ℕ), (∀ d ∈ l, d ≤ B) → l.foldr max 0 ≤ B := by
      intro l B hl; induction l with
      | nil => simp
      | cons a t ih => simp only [List.foldr_cons]; exact max_le (hl a List.mem_cons_self) (ih fun d hd => hl d (List.mem_cons_of_mem a hd))
    have hall_le : ∀ r < res.1.length, esNew.getD r 0 ≤ esOld.foldr max 0 + 1 := fun r hr => by
      rcases hsrc0 r hr with h1 | ⟨m, hm, hrm⟩
      · omega
      · have hpm := hmatch0 m hm
        rw [hrm] at hpm
        have hm_deg : esOld.getD m 0 ≤ esOld.foldr max 0 := by
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact mem_le_foldr_max (List.getElem_mem (by omega))
        have := hpm.2.2.1; rw [← hPdeg]; omega
    apply hfold_le
    intro d hd
    rw [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hd
      have hk' : k < res.1.length := by rwa [← hes_len]
      have := hall_le k hk'
      rw [List.getD_eq_getElem _ _ hk] at this
      exact this.trans (by omega)
    · change max (esNew.getD lastRef 0) (esNew.getD 0 0) + 1 ≤ esOld.foldr max 0 + 2
      have h1 := hall_le lastRef hlast_lt
      have h2 : esNew.getD 0 0 = 1 := he0
      omega
  · change (res.1 ++ [SLPGate.add lastRef 0]).length +
        ((res.1 ++ [SLPGate.add lastRef 0]).map SLPGate.constBits).sum ≤ 2 * P.size + 4
    rw [List.length_append, List.length_singleton, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    have hadd_b : (SLPGate.add lastRef 0 : SLPGate n).constBits = 0 := rfl
    have hPsize : P.size = P.gates.length + (P.gates.map SLPGate.constBits).sum := rfl
    omega

/-- Horner-ordered linear combination `∑_{k} t^k · E_k` using `slpAddConstMul`. -/
def hornerListSLP {n : ℕ} (t : ℤ) : List (SLP n) → SLP n
  | [] => ⟨[.const 0]⟩
  | E :: Es => slpAddConstMul E (hornerListSLP t Es) t

theorem hornerListSLP_wf {n : ℕ} (t : ℤ) :
    ∀ {Es : List (SLP n)}, (∀ E ∈ Es, E.WellFormed) → (hornerListSLP t Es).WellFormed
  | [], _ => ⟨by simp [hornerListSLP], fun m hm => by
    have hm0 : m = 0 := by simp [hornerListSLP] at hm; omega
    subst hm0; trivial⟩
  | E :: Es, hW =>
    (slpAddConstMul_spec.{0} (hW E List.mem_cons_self)
      (hornerListSLP_wf t fun E' hE' => hW E' (List.mem_cons_of_mem E hE')) t).1

theorem hornerListSLP_eval {n : ℕ} (t : ℤ) {R : Type*} [CommRing R] (x : Fin n → R) :
    ∀ {Es : List (SLP n)}, (∀ E ∈ Es, E.WellFormed) →
      (hornerListSLP t Es).eval x = ∑ k : Fin Es.length, (t : R) ^ k.1 * Es[k].eval x
  | [], _ => by simp [hornerListSLP, SLP.eval, SLP.values, slpScan, SLPGate.eval]
  | E :: Es, hW => by
    have hspec := slpAddConstMul_spec (hW E List.mem_cons_self)
      (hornerListSLP_wf t fun E' hE' => hW E' (List.mem_cons_of_mem E hE')) t
    rw [hornerListSLP, hspec.2.1 x,
      hornerListSLP_eval t x (fun E' hE' => hW E' (List.mem_cons_of_mem E hE'))]
    rw [show ∑ k : Fin (E :: Es).length, (t : R) ^ k.1 * (E :: Es)[k].eval x =
        ((t : R) ^ (0 : Fin (Es.length + 1)).1 * E.eval x) +
          ∑ k : Fin Es.length, (t : R) ^ (k.succ).1 * Es[k].eval x from by
      have hs := Fin.sum_univ_succ
        (fun k : Fin (Es.length + 1) => (t : R) ^ k.1 * (E :: Es)[k.1].eval x)
      simpa only [List.length_cons, Fin.val_zero, Fin.getElem_fin, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ] using hs]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring

theorem hornerListSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) (t : ℤ)
    (π : Perm (Fin f.natDegree)) {Es : List (SLP f.natDegree)} (hW : ∀ E ∈ Es, E.WellFormed) :
    slpVal ℓ ((hornerListSLP t Es).relabel π) =
      ∑ k : Fin Es.length, (t : ℂ) ^ k.1 * slpVal ℓ (Es[k].relabel π) := by
  simp only [slpVal, SLP.eval_relabel]
  exact hornerListSLP_eval t (fun i => (ℓ (π i) : ℂ)) hW

theorem hornerListSLP_bounds {n : ℕ} (t : ℤ) :
    ∀ {Es : List (SLP n)}, (∀ E ∈ Es, E.WellFormed) →
      (hornerListSLP t Es).gates.length ≤ (Es.map (·.gates.length)).sum + 3 * Es.length + 1 ∧
      (hornerListSLP t Es).deg ≤ (Es.map SLP.deg).foldr max 0 + 2 * Es.length + 1 ∧
      (hornerListSLP t Es).size ≤ (Es.map SLP.size).sum + (bitLen t + 3) * Es.length + 2
  | [], _ => ⟨by simp [hornerListSLP], by simp [hornerListSLP, SLP.deg, SLP.degs, slpScan, SLPGate.deg],
    by simp [hornerListSLP, SLP.size, SLPGate.constBits, bitLen]⟩
  | E :: Es, hW => by
    have ih := hornerListSLP_bounds t (fun E' hE' => hW E' (List.mem_cons_of_mem E hE'))
    have hspec := slpAddConstMul_spec.{0} (hW E List.mem_cons_self)
      (hornerListSLP_wf t fun E' hE' => hW E' (List.mem_cons_of_mem E hE')) t
    refine ⟨?_, ?_, ?_⟩
    · rw [hornerListSLP, hspec.2.2.1]; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    · rw [hornerListSLP]
      have h1 := hspec.2.2.2.1
      simp only [List.map_cons, List.foldr_cons, List.length_cons]
      omega
    · rw [hornerListSLP, hspec.2.2.2.2]; simp only [List.map_cons, List.sum_cons, List.length_cons]; nlinarith

/-- Sanitized Horner linear combination over arbitrary (possibly non-well-formed) input SLPs. -/
def hornerSanSLP {n : ℕ} (t : ℤ) (Es : List (SLP n)) : SLP n :=
  hornerListSLP t (Es.map slpSanitize)

theorem hornerSanSLP_wf {n : ℕ} (t : ℤ) (Es : List (SLP n)) : (hornerSanSLP t Es).WellFormed :=
  hornerListSLP_wf t fun E hE => by
    obtain ⟨E₀, -, rfl⟩ := List.mem_map.1 hE; exact (slpSanitize_spec.{0} E₀).1

theorem hornerSanSLP_eval {n : ℕ} (t : ℤ) {R : Type*} [CommRing R] (x : Fin n → R)
    (Es : List (SLP n)) :
    (hornerSanSLP t Es).eval x = ∑ k : Fin Es.length, (t : R) ^ k.1 * Es[k].eval x := by
  have h1 := hornerListSLP_eval t x (Es := Es.map slpSanitize) fun E hE => by
    obtain ⟨E₀, -, rfl⟩ := List.mem_map.1 hE; exact (slpSanitize_spec.{0} E₀).1
  rw [hornerSanSLP, h1]
  have hlen : (Es.map slpSanitize).length = Es.length := by simp
  refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun k _ => ?_
  have hlt : k.1 < Es.length := by rw [← hlen]; exact k.isLt
  have hk := (slpSanitize_spec (Es[k.1]'hlt)).2.1 x
  simp only [finCongr_apply, Fin.getElem_fin, List.getElem_map]
  rw [hk]; rfl

theorem hornerSanSLP_relabel {f : ℤ[X]} (ℓ : Labelling f) (t : ℤ)
    (π : Perm (Fin f.natDegree)) (Es : List (SLP f.natDegree)) :
    slpVal ℓ ((hornerSanSLP t Es).relabel π) =
      ∑ k : Fin Es.length, (t : ℂ) ^ k.1 * slpVal ℓ (Es[k].relabel π) := by
  simp only [slpVal, SLP.eval_relabel]
  exact hornerSanSLP_eval t (fun i => (ℓ (π i) : ℂ)) Es

theorem hornerSanSLP_measure_le {n : ℕ} (t : ℤ) (Es : List (SLP n)) :
    slpMeasure (hornerSanSLP t Es) ≤
      (Es.map slpMeasure).sum + 2 * (Es.map SLP.size).sum + (bitLen t + 9) * Es.length + 5 := by
  have hb := hornerListSLP_bounds t (Es := Es.map slpSanitize) fun E hE => by
    obtain ⟨E₀, -, rfl⟩ := List.mem_map.1 hE; exact (slpSanitize_spec.{0} E₀).1
  have hdeg_fold : ((Es.map slpSanitize).map SLP.deg).foldr max 0 ≤ (Es.map slpMeasure).sum + 2 := by
    have hfold : ∀ (l : List ℕ) (B : ℕ), (∀ d ∈ l, d ≤ B) → l.foldr max 0 ≤ B := by
      intro l B hl; induction l with
      | nil => simp
      | cons a rest ih => simp only [List.foldr_cons]; exact max_le (hl a List.mem_cons_self) (ih fun d hd => hl d (List.mem_cons_of_mem a hd))
    apply hfold; intro d hd
    rw [List.map_map, List.mem_map] at hd
    obtain ⟨E₀, hE₀, rfl⟩ := hd
    have h1 : (slpSanitize E₀).deg ≤ E₀.deg + 2 := (slpSanitize_spec.{0} E₀).2.2.2.1
    have h2 : E₀.deg ≤ slpMeasure E₀ := by simp [slpMeasure]
    have h3 : slpMeasure E₀ ≤ (Es.map slpMeasure).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hE₀)
    change (slpSanitize E₀).deg ≤ (Es.map slpMeasure).sum + 2
    omega
  have hsz_sum : ((Es.map slpSanitize).map SLP.size).sum ≤ 2 * (Es.map SLP.size).sum + 4 * Es.length := by
    clear hb hdeg_fold
    induction Es with
    | nil => simp
    | cons E Es ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := (slpSanitize_spec.{0} E).2.2.2.2
      omega
  change (hornerSanSLP t Es).size + (hornerSanSLP t Es).deg ≤
    (Es.map slpMeasure).sum + 2 * (Es.map SLP.size).sum + (bitLen t + 9) * Es.length + 5
  rw [List.length_map] at hb
  have hd : (hornerSanSLP t Es).deg ≤ (Es.map slpMeasure).sum + 2 * Es.length + 3 :=
    hb.2.1.trans (by omega)
  have hmul : (bitLen t + 7) * Es.length + 2 * Es.length = (bitLen t + 9) * Es.length := by ring
  have hs : (hornerSanSLP t Es).size ≤
      2 * (Es.map SLP.size).sum + (bitLen t + 7) * Es.length + 2 := by
    have h1 : (hornerSanSLP t Es).size ≤ ((Es.map slpSanitize).map SLP.size).sum + (bitLen t + 3) * Es.length + 2 := hb.2.2
    have h2 : (bitLen t + 3) * Es.length + 4 * Es.length = (bitLen t + 7) * Es.length := by ring
    omega
  omega

/-- Computable list-to-permutation converter on `Fin m`. -/
def permOfList (m : ℕ) (idxs : List ℕ) : Option (Perm (Fin m)) :=
  if hm : m = 0 then
    if idxs.length = 0 then
      some ⟨fun x => absurd x.isLt (by omega), fun y => absurd y.isLt (by omega),
        fun x => absurd x.isLt (by omega), fun y => absurd y.isLt (by omega)⟩
    else none
  else
    if _hlen : idxs.length = m then
      let x0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      let fwd : Array (Fin m) := Array.ofFn fun i : Fin m =>
        ⟨idxs.getD i.1 0 % m, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩
      let inv : Array (Fin m) := Array.ofFn fun y : Fin m =>
        ((List.finRange m).find? fun x : Fin m => fwd[x.1]'(by simp [fwd]) == y).getD y
      let okL := (List.finRange m).all fun x : Fin m => inv.getD (fwd[x.1]'(by simp [fwd])).1 x0 == x
      let okR := (List.finRange m).all fun y : Fin m => fwd.getD (inv[y.1]'(by simp [inv])).1 x0 == y
      if h : okL = true ∧ okR = true then
        some ⟨fun x => fwd[x.1]'(by simp [fwd]), fun y => inv[y.1]'(by simp [inv]),
          fun x => by
            have := List.all_eq_true.1 h.1 x (List.mem_finRange x)
            simp only [beq_iff_eq, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show (fwd[x.1]'(by simp [fwd])).1 < inv.size by simp [inv]),
              Option.getD_some] at this
            exact this,
          fun y => by
            have := List.all_eq_true.1 h.2 y (List.mem_finRange y)
            simp only [beq_iff_eq, Array.getD_eq_getD_getElem?,
              Array.getElem?_eq_getElem (show (inv[y.1]'(by simp [inv])).1 < fwd.size by simp [fwd]),
              Option.getD_some] at this
            exact this⟩
      else none
    else none

#assert_computable GaloisGroups.E2E.Primitive.permOfList

private lemma find?_eq_some_of_unique {α : Type*} (p : α → Bool) {l : List α} {y₀ : α}
    (hmem : y₀ ∈ l) (huniq : ∀ x ∈ l, p x = true ↔ x = y₀) : l.find? p = some y₀ := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    simp only [List.find?_cons]
    by_cases hpa : p a = true
    · rw [hpa]; exact congrArg some ((huniq a List.mem_cons_self).1 hpa)
    · have hpa' : p a = false := Bool.eq_false_iff.2 hpa
      rw [hpa']
      rcases List.mem_cons.1 hmem with rfl | hy
      · exact absurd ((huniq y₀ List.mem_cons_self).2 rfl) hpa
      · exact ih hy fun x hx => huniq x (List.mem_cons_of_mem a hx)

theorem permOfList_eq_of_fn {m : ℕ} (hm : 0 < m) (π : Perm (Fin m)) (idxs : List ℕ)
    (hlen : idxs.length = m) (hfn : ∀ r : Fin m, idxs.getD r.1 0 = (π r).1) :
    permOfList m idxs = some π := by
  have hm0 : m ≠ 0 := by omega
  unfold permOfList
  rw [dite_eq_right hm0, dite_eq_left hlen]
  dsimp only
  set x0 : Fin m := ⟨0, hm⟩
  set fwd : Array (Fin m) := Array.ofFn fun i : Fin m => ⟨idxs.getD i.1 0 % m, Nat.mod_lt _ hm⟩
  have hfwd : ∀ i : Fin m, fwd[i.1]'(by simp [fwd]) = π i := fun i => by
    apply Fin.ext
    simp only [fwd, Array.getElem_ofFn, hfn i, Nat.mod_eq_of_lt (π i).isLt]
  set inv : Array (Fin m) := Array.ofFn fun y : Fin m =>
    ((List.finRange m).find? fun x : Fin m => fwd[x.1]'(by simp [fwd]) == y).getD y
  have hfind : ∀ y : Fin m,
      (List.finRange m).find? (fun x : Fin m => fwd[x.1]'(by simp [fwd]) == y) = some (π⁻¹ y) := fun y =>
    find?_eq_some_of_unique _ (List.mem_finRange (π⁻¹ y)) fun x _ => by
      simp only [beq_iff_eq, hfwd x]
      exact ⟨fun h => by rw [← h]; exact (Equiv.symm_apply_apply π x).symm,
        fun h => by rw [h]; exact Equiv.apply_symm_apply π y⟩
  have hinv : ∀ y : Fin m, inv[y.1]'(by simp [inv]) = π⁻¹ y := fun y => by
    simp only [inv, Array.getElem_ofFn, hfind y, Option.getD_some]
  have hokL : ((List.finRange m).all fun x : Fin m => inv.getD (fwd[x.1]'(by simp [fwd])).1 x0 == x) = true := by
    rw [List.all_eq_true]; intro x _
    have hlt : (fwd[x.1]'(by simp [fwd])).1 < inv.size := by simp [inv]
    simp only [beq_iff_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hinv, hfwd x]; simp
  have hokR : ((List.finRange m).all fun y : Fin m => fwd.getD (inv[y.1]'(by simp [inv])).1 x0 == y) = true := by
    rw [List.all_eq_true]; intro y _
    have hlt : (inv[y.1]'(by simp [inv])).1 < fwd.size := by simp [fwd]
    simp only [beq_iff_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hfwd, hinv y]; simp
  rw [dite_eq_left ⟨hokL, hokR⟩]
  congr 1; apply Equiv.ext; intro x
  exact hfwd x

end FiberAlignUtils

/-! ## 2. `Case2CoreHyp` and Derived Galois / `SymPolyNFSpec` Properties -/

section Case2CoreHypSec

/-- Abstract Case-2 wreath-lift hypothesis satisfied uniformly by `PA` (`B = 1`),
`case2QuotInvLiftP` (`M / B` quotient), and `SingleExp` Case 2.
Cross-block disjointness of `coordSLP` is NOT required (`hcoord_inj` only requires per-block
injectivity on `Fin m`). -/
structure Case2CoreHyp {f : ℤ[X]} (a : List (ℚ × ℚ)) (ℓ : Labelling f)
    {l m : ℕ} (topSLP : Fin l → SLP f.natDegree) (coordSLP : Fin l → Fin m → SLP f.natDegree)
    (baseNF : Fin l → NFData) (topGens : List (Perm (Fin l))) (baseCap : ℕ)
    (G : Subgroup (Wr m l)) : Prop where
  hg : GoodInput f a ℓ
  hl : 0 < l
  hm : 0 < m
  hcap : 1 ≤ baseCap
  htop_inj : Function.Injective fun c => slpVal ℓ (topSLP c)
  hcoord_inj : ∀ c, Function.Injective fun j => slpVal ℓ (coordSLP c j)
  hbase_valid : ∀ c, (baseNF c).Valid
  hbase_gen : ∀ c, (baseNF c).gen = slpVal ℓ (topSLP c)
  hbase_deg : ∀ c, (baseNF c).μ.natDegree = l
  hbase_roots : ∀ c c' : Fin l, slpVal ℓ (topSLP c') ∈ (fQ (baseNF c).μ).rootSet ℂ
  hG_top : G.map SemidirectProduct.rightHom = genGroup topGens
  hG_card : Nat.card ((G.subgroupOf (Wr.stabCoord ⟨0, hl⟩)).map (Wr.compAt ⟨0, hl⟩)) ≤ baseCap
  hG_forw : ∀ w ∈ G, ∃ π ∈ GalLab f ℓ,
    (∀ c, slpVal ℓ ((topSLP c).relabel π) = slpVal ℓ (topSLP (w.right c))) ∧
    (∀ c j, slpVal ℓ ((coordSLP c j).relabel π) =
      slpVal ℓ (coordSLP (w.right c) (w.left (w.right c) j)))
  hG_back : ∀ π ∈ GalLab f ℓ, ∃ w ∈ G,
    (∀ c, slpVal ℓ ((topSLP c).relabel π) = slpVal ℓ (topSLP (w.right c))) ∧
    (∀ c j, slpVal ℓ ((coordSLP c j).relabel π) =
      slpVal ℓ (coordSLP (w.right c) (w.left (w.right c) j)))

theorem slpVal_mem_rootField {f : ℤ[X]} (ℓ : Labelling f) (P : SLP f.natDegree) :
    slpVal ℓ P ∈ rootField (fQ f) ℂ := by
  rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ P.toMvPolynomial

theorem aut_apply_slpVal {f : ℤ[X]} (ℓ : Labelling f) {π : Perm (Fin f.natDegree)}
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ)
    (hφ : ∀ i : Fin f.natDegree, (φ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (π i))
    (P : SLP f.natDegree) :
    (φ ⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩ : ℂ) = slpVal ℓ (P.relabel π) := by
  have hpi : permOfAut (fQ f) ℂ ℓ φ = π := by
    apply Equiv.Perm.ext; intro i
    apply ℓ.injective; apply Subtype.ext
    exact (coe_permOfAut (fQ f) ℂ ℓ φ i).trans (hφ i)
  have hx : (⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩ : rootField (fQ f) ℂ) =
      MvPolynomial.aeval (labL ℓ) P.toMvPolynomial := by
    apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]
  rw [hx, algEquiv_aeval_labL, coe_aeval_labL, hpi, ← slpVal_relabel_eq_exprVal_rename]

/-- Pair list `[(topSLP c₀, [coordSLP c₀ 0, ...]), ...]` for interpolating `h₀ ∈ K₀[X]`. -/
def alignConjPairs {n l m : ℕ} (topSLP : Fin l → SLP n) (coordSLP : Fin l → Fin m → SLP n)
    (c₀ : Fin l) : List (SLP n × List (SLP n)) :=
  let mkPair : Fin l → SLP n × List (SLP n) := fun c =>
    (topSLP c, (List.finRange m).map (coordSLP c))
  let others := (List.finRange l).filter fun c => decide (c ≠ c₀)
  mkPair c₀ :: others.map mkPair

private theorem conj_in_rootField {L : IntermediateField ℚ ℂ} [Normal ℚ L]
    {x : ℂ} (hxL : x ∈ L) (_hxint : IsIntegral ℚ x) {y : ℂ} (hy : aeval y (minpoly ℚ x) = 0) :
    ∃ σ : L ≃ₐ[ℚ] L, (σ ⟨x, hxL⟩ : ℂ) = y := by
  have hn : Normal ℚ L := inferInstance
  let xL : L := ⟨x, hxL⟩
  have hmx : minpoly ℚ xL = minpoly ℚ x := IntermediateField.minpoly_eq xL
  have hyL : y ∈ L := by
    have hy' : y ∈ (minpoly ℚ xL).rootSet ℂ := by
      rw [mem_rootSet]; exact ⟨minpoly.ne_zero (hn.isIntegral xL), by rw [hmx]; exact hy⟩
    rw [← (hn.splits xL).image_rootSet_of_map_ne_zero (IntermediateField.val L)
      (map_ne_zero (minpoly.ne_zero (hn.isIntegral xL)))] at hy'
    obtain ⟨w, -, hw⟩ := hy'
    exact hw ▸ w.2
  let yL : L := ⟨y, hyL⟩
  have hyL' : aeval yL (minpoly ℚ xL) = 0 := by
    apply Subtype.val_injective; rw [← IntermediateField.aeval_coe, hmx]; exact hy
  obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero (hn.isIntegral xL) hyL').symm.exists_algEquiv
  exact ⟨σ, congrArg Subtype.val hσ⟩

private theorem perm_of_aut_rootField {f : ℤ[X]} (ℓ : Labelling f)
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ) :
    ∃ π ∈ GalLab f ℓ, ∀ i : Fin f.natDegree,
      (φ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (π i) :=
  ⟨permOfAut (fQ f) ℂ ℓ φ, permOfAut_mem (fQ f) ℂ ℓ φ,
    fun i => (coe_permOfAut (fQ f) ℂ ℓ φ i).symm⟩

theorem Case2CoreHyp.top_conj_exists {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) (c₀ c : Fin l) :
    ∃ π ∈ GalLab f ℓ, slpVal ℓ ((topSLP c₀).relabel π) = slpVal ℓ (topSLP c) := by
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hV := hc.hbase_valid c₀
  have hirrK : Irreducible (fQ (baseNF c₀).μ) := irreducible_map_rat hV.1.isPrimitive hV.2.1
  have hmonK : (fQ (baseNF c₀).μ).Monic := hV.1.map (Int.castRingHom ℚ)
  have hgen0 : aeval (slpVal ℓ (topSLP c₀)) (fQ (baseNF c₀).μ) = 0 := by
    rw [← hc.hbase_gen c₀]
    exact (mem_rootSet_of_ne hmonK.ne_zero).1 ((baseNF c₀).gen_isRoot hV)
  have hxint : IsIntegral ℚ (slpVal ℓ (topSLP c₀)) :=
    (slpVal_isIntegral hc.hg.1 ℓ (topSLP c₀)).tower_top
  have hm_eq : minpoly ℚ (slpVal ℓ (topSLP c₀)) = fQ (baseNF c₀).μ :=
    (minpoly.eq_of_irreducible_of_monic hirrK hgen0 hmonK).symm
  have hroot_c : aeval (slpVal ℓ (topSLP c)) (minpoly ℚ (slpVal ℓ (topSLP c₀))) = 0 := by
    rw [hm_eq]; exact (mem_rootSet_of_ne hmonK.ne_zero).1 (hc.hbase_roots c₀ c)
  obtain ⟨φ, hφ⟩ := conj_in_rootField (slpVal_mem_rootField ℓ (topSLP c₀)) hxint hroot_c
  obtain ⟨π, hπmem, hπ_eq⟩ := perm_of_aut_rootField ℓ φ
  exact ⟨π, hπmem, (aut_apply_slpVal ℓ φ hπ_eq (topSLP c₀)).symm.trans hφ⟩

theorem Case2CoreHyp.top_trans {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) (c₀ c : Fin l) :
    ∃ w ∈ G, w.right c₀ = c := by
  obtain ⟨π, hπ, hrel⟩ := hc.top_conj_exists c₀ c
  obtain ⟨w, hw, htop, -⟩ := hc.hG_back π hπ
  exact ⟨w, hw, hc.htop_inj ((htop c₀).symm.trans hrel)⟩

theorem Case2CoreHyp.symPolyNFSpec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G) :
    let c₀ : Fin l := ⟨0, hc.hl⟩
    SymPolyNFSpec f a ℓ (baseNF c₀) (alignConjPairs topSLP coordSLP c₀) := by
  intro c₀
  set others := (List.finRange l).filter fun c => decide (c ≠ c₀)
  set mkPair : Fin l → SLP f.natDegree × List (SLP f.natDegree) := fun c =>
    (topSLP c, (List.finRange m).map (coordSLP c))
  have hfiber_mset : ∀ (π : Perm (Fin f.natDegree)) (_ : π ∈ GalLab f ℓ) (c' : Fin l),
      slpVal ℓ ((topSLP c₀).relabel π) = slpVal ℓ (topSLP c') →
      (((mkPair c').2.map (slpVal ℓ) : List ℂ) : Multiset ℂ) =
        (((mkPair c₀).2.map fun Q => slpVal ℓ (Q.relabel π) : List ℂ) : Multiset ℂ) := by
    intro π hπ c' hcc'
    obtain ⟨w, -, hw_top, hw_coord⟩ := hc.hG_back π hπ
    have hwc : w.right c₀ = c' := hc.htop_inj ((hw_top c₀).symm.trans hcc')
    have hfun : ((fun Q => slpVal ℓ (Q.relabel π)) ∘ coordSLP c₀) =
        (fun x => slpVal ℓ (coordSLP c' (w.left c' x))) := funext fun x => by
      simp only [Function.comp_apply]; rw [hw_coord c₀ x, hwc]
    simp only [mkPair, List.map_map]
    rw [hfun]
    have hms_bij : ∀ (σ : Perm (Fin m)) (g : Fin m → ℂ),
        (((List.finRange m).map g : List ℂ) : Multiset ℂ) =
          (((List.finRange m).map (fun x => g (σ x)) : List ℂ) : Multiset ℂ) := by
      intro σ g
      have huniv : ((List.finRange m : List (Fin m)) : Multiset (Fin m)) =
          (Finset.univ : Finset (Fin m)).val := by
        apply Multiset.ext.2; intro a
        simp [List.count_finRange]
      change Multiset.map g (List.finRange m : List (Fin m)) =
        Multiset.map (fun x => g (σ x)) (List.finRange m : List (Fin m))
      rw [huniv]
      have hm : (Finset.univ : Finset (Fin m)).val = (Finset.univ : Finset (Fin m)).val.map σ :=
        (congrArg Finset.val (Finset.map_univ_equiv σ)).symm
      conv_lhs => rw [hm, Multiset.map_map]
      rfl
    exact hms_bij (w.left c') (fun x => slpVal ℓ (coordSLP c' x))
  have hothers_nd : (c₀ :: others).Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [others], (List.nodup_finRange l).filter _⟩
  have hothers_len : (c₀ :: others).length = l := by
    have hsub : (c₀ :: others).toFinset = Finset.univ := by
      ext c'; simp only [List.mem_toFinset, List.mem_cons, others, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_univ, iff_true]
      tauto
    rw [← List.toFinset_card_of_nodup hothers_nd, hsub]; simp
  refine ⟨hc.hg, hc.hbase_valid c₀, ?_, mkPair c₀, List.mem_cons_self .., rfl, (hc.hbase_gen c₀).symm,
      ?_, ?_, ?_, ?_, ?_⟩
  · change (mkPair c₀ :: others.map mkPair).length = (baseNF c₀).μ.natDegree
    simp only [List.length_cons, List.length_map, hc.hbase_deg c₀]
    simpa using hothers_len
  · intro π hπ hfix
    exact (hfiber_mset π hπ c₀ (hfix.trans (hc.hbase_gen c₀))).symm
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · rfl
    · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'
      simp [mkPair]
  · have hmap : ((alignConjPairs topSLP coordSLP c₀).map fun p => slpVal ℓ p.1) =
        (c₀ :: others).map fun c' => slpVal ℓ (topSLP c') := by
      dsimp only [alignConjPairs, mkPair]; rw [List.map_cons, List.map_map]; rfl
    rw [hmap]
    exact hothers_nd.map hc.htop_inj
  · intro p hp
    have hex : ∃ c' : Fin l, p = mkPair c' := by
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨c₀, rfl⟩
      · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'; exact ⟨c', rfl⟩
    obtain ⟨c', rfl⟩ := hex
    exact hc.hbase_roots c₀ c'
  · intro p hp
    have hex : ∃ c' : Fin l, p = mkPair c' := by
      rcases List.mem_cons.1 hp with rfl | hp'
      · exact ⟨c₀, rfl⟩
      · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hp'; exact ⟨c', rfl⟩
    obtain ⟨c', rfl⟩ := hex
    obtain ⟨π, hπ, hrel⟩ := hc.top_conj_exists c₀ c'
    exact ⟨π, hπ, hrel, hfiber_mset π hπ c' hrel⟩

private theorem lift_aut_case2_Q {R L : IntermediateField ℚ ℂ} [Normal ℚ L]
    (hRL : R ≤ L) (ψ : R ≃ₐ[ℚ] R) :
    ∃ χ : L ≃ₐ[ℚ] L, ∀ x : R, (χ ⟨x.1, hRL x.2⟩ : ℂ) = (ψ x : ℂ) := by
  let R' : IntermediateField ℚ L := R.comap L.val
  let eR : R' ≃ₐ[ℚ] R :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hRL x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let ψ' : R' ≃ₐ[ℚ] R' := (eR.trans ψ).trans eR.symm
  refine ⟨ψ'.liftNormal L, fun x => ?_⟩
  exact congrArg (fun z : L => (z : ℂ)) (ψ'.liftNormal_commutes L (eR.symm x))

private theorem lift_rel_aut_case2 {K L : IntermediateField ℚ ℂ} [Normal ℚ L]
    {R : IntermediateField K ℂ}
    (hRL : R.restrictScalars ℚ ≤ L) (ψ : R ≃ₐ[K] R) :
    ∃ χ : L ≃ₐ[ℚ] L, ∀ x : R, (χ ⟨x.1, hRL x.2⟩ : ℂ) = (ψ x : ℂ) := by
  let ψQ : R.restrictScalars ℚ ≃ₐ[ℚ] R.restrictScalars ℚ :=
    { toFun := fun x => ψ x
      invFun := fun x => ψ.symm x
      left_inv := fun x => ψ.symm_apply_apply x
      right_inv := fun x => ψ.apply_symm_apply x
      map_mul' := fun x y => ψ.map_mul x y
      map_add' := fun x y => ψ.map_add x y
      commutes' := fun q => by
        change ψ (algebraMap K R (algebraMap ℚ K q)) = algebraMap K R (algebraMap ℚ K q)
        exact ψ.commutes (algebraMap ℚ K q) }
  exact lift_aut_case2_Q hRL ψQ

private theorem adjoin_fix_of_gen {α : ℂ} {L : IntermediateField ℚ ℂ}
    (hKL : IntermediateField.adjoin ℚ {α} ≤ L) (χ : L ≃ₐ[ℚ] L)
    (hgen : (χ ⟨α, hKL (subset_adjoin ℚ _ (Set.mem_singleton α))⟩ : ℂ) = α) :
    ∀ c : IntermediateField.adjoin ℚ {α}, (χ ⟨(c : ℂ), hKL c.2⟩ : ℂ) = (c : ℂ) := by
  let K := IntermediateField.adjoin ℚ ({α} : Set ℂ)
  let g₁ : K →ₐ[ℚ] ℂ := L.val.comp (χ.toAlgHom.comp (IntermediateField.inclusion hKL))
  have heq : g₁ = K.val := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro x (hx : x = α)
    subst hx
    exact hgen
  intro c
  exact congrArg (fun f : K →ₐ[ℚ] ℂ => f c) heq

private theorem restrict_aut_of_fix_K0 {K L : IntermediateField ℚ ℂ}
    {R : IntermediateField K ℂ} [Normal K R]
    (hKL : K ≤ L) (hRL : R.restrictScalars ℚ ≤ L)
    (χ : L ≃ₐ[ℚ] L) (hχ_K : ∀ c : K, (χ ⟨(c : ℂ), hKL c.2⟩ : ℂ) = (c : ℂ)) :
    ∃ ψ : R ≃ₐ[K] R, ∀ x : R, (ψ x : ℂ) = (χ ⟨(x : ℂ), hRL x.2⟩ : ℂ) := by
  let ψ₀ : R →ₐ[K] ℂ :=
    { toRingHom := (L.val.comp (χ.toAlgHom.comp (IntermediateField.inclusion hRL))).toRingHom
      commutes' := fun c => hχ_K c }
  have hψ₀_range : ψ₀.fieldRange = R := AlgHom.fieldRange_of_normal ψ₀
  exact ⟨ψ₀.equivFieldRange.trans (IntermediateField.equivOfEq hψ₀_range), fun _ => rfl⟩

theorem Case2CoreHyp.galPermGroup_h0_eq {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {l m : ℕ} {topSLP : Fin l → SLP f.natDegree} {coordSLP : Fin l → Fin m → SLP f.natDegree}
    {baseNF : Fin l → NFData} {topGens : List (Perm (Fin l))} {baseCap : ℕ} {G : Subgroup (Wr m l)}
    (hc : Case2CoreHyp a ℓ topSLP coordSLP baseNF topGens baseCap G)
    {h₀ : NFPoly} (hh0 : h₀.toC (baseNF ⟨0, hc.hl⟩) =
      ∏ j : Fin m, (X - C (slpVal ℓ (coordSLP ⟨0, hc.hl⟩ j)))) :
    let c₀ : Fin l := ⟨0, hc.hl⟩
    let K₀ := baseNF c₀
    ∃ e₀ : Fin m ≃ (h₀.toK K₀).rootSet ℂ,
      (∀ j : Fin m, (e₀ j : ℂ) = slpVal ℓ (coordSLP c₀ j)) ∧
      galPermGroup (h₀.toK K₀) ℂ e₀ = (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) ∧
      Nat.card (h₀.toK K₀).Gal ≤ baseCap := by
  classical
  intro c₀ K₀
  have hV0 := hc.hbase_valid c₀
  have hmonK0 : (h₀.toK K₀).Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap K₀.field ℂ), NFPoly.map_toK, hh0]
    exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hsepK0 : (h₀.toK K₀).Separable :=
    (Polynomial.separable_map (algebraMap K₀.field ℂ)).1 (by
      rw [NFPoly.map_toK, hh0]
      exact Polynomial.separable_prod_X_sub_C_iff.2 (hc.hcoord_inj c₀))
  have hroots : ∀ z : ℂ, z ∈ (h₀.toK K₀).rootSet ℂ ↔ ∃ j : Fin m, z = slpVal ℓ (coordSLP c₀ j) := by
    intro z
    rw [mem_rootSet_of_ne hmonK0.ne_zero, aeval_def, eval₂_eq_eval_map, NFPoly.map_toK, hh0,
      eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨fun ⟨j, _, hj⟩ => ⟨j, by simpa [sub_eq_zero] using hj⟩,
      fun ⟨j, hj⟩ => ⟨j, Finset.mem_univ _, by rw [hj, eval_sub, eval_X, eval_C]; dsimp only [c₀]; exact sub_self _⟩⟩
  let f0 : Fin m → (h₀.toK K₀).rootSet ℂ := fun j =>
    ⟨slpVal ℓ (coordSLP c₀ j), (hroots _).2 ⟨j, rfl⟩⟩
  have hf0_inj : Function.Injective f0 := fun j₁ j₂ h =>
    hc.hcoord_inj c₀ (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin m) = Fintype.card ((h₀.toK K₀).rootSet ℂ) := by
    have hd : (h₀.toK K₀).natDegree = m := by
      have h1 : ((h₀.toK K₀).map (algebraMap K₀.field ℂ)).natDegree = (h₀.toK K₀).natDegree :=
        Polynomial.natDegree_map_eq_of_injective (RingHom.injective _) _
      rw [← h1, NFPoly.map_toK, hh0, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simp
    rw [Fintype.card_fin, ← hd, Polynomial.card_rootSet_eq_natDegree hsepK0 (IsAlgClosed.splits _)]
  let e₀ : Fin m ≃ (h₀.toK K₀).rootSet ℂ :=
    Equiv.ofBijective f0 ((Fintype.bijective_iff_injective_and_card f0).2 ⟨hf0_inj, hcard⟩)
  have he₀ : ∀ j : Fin m, (e₀ j : ℂ) = slpVal ℓ (coordSLP c₀ j) := fun _ => rfl
  have : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have : Fact (((h₀.toK K₀).map (algebraMap K₀.field ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hK0_sub_L : K₀.field ≤ rootField (fQ f) ℂ := by
    change IntermediateField.adjoin ℚ {K₀.gen} ≤ rootField (fQ f) ℂ
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff, hc.hbase_gen c₀]
    exact slpVal_mem_rootField ℓ (topSLP c₀)
  have hR0_sub_L : (rootField (h₀.toK K₀) ℂ).restrictScalars ℚ ≤ rootField (fQ f) ℂ := by
    rw [restrictScalars_rootField_eq, IntermediateField.adjoin_le_iff]
    rintro x (rfl | hx)
    · rw [hc.hbase_gen c₀]; exact slpVal_mem_rootField ℓ (topSLP c₀)
    · obtain ⟨j, rfl⟩ := (hroots x).1 hx; exact slpVal_mem_rootField ℓ (coordSLP c₀ j)
  have hgal_eq : galPermGroup (h₀.toK K₀) ℂ e₀ = (G.subgroupOf (Wr.stabCoord c₀)).map (Wr.compAt c₀) := by
    ext σ
    rw [mem_galPermGroup_iff_adjoin, Subgroup.mem_map]
    constructor
    · rintro ⟨ψ, hψ⟩
      obtain ⟨χ, hχ_on⟩ := lift_rel_aut_case2 hR0_sub_L ψ
      have hχ_fix : (χ ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ : ℂ) =
          slpVal ℓ (topSLP c₀) := by
        let xK0 : rootField (h₀.toK K₀) ℂ :=
          algebraMap K₀.field (rootField (h₀.toK K₀) ℂ)
            ⟨K₀.gen, subset_adjoin ℚ _ (Set.mem_singleton _)⟩
        have hs : (⟨(xK0 : ℂ), hR0_sub_L xK0.2⟩ : rootField (fQ f) ℂ) =
            ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ :=
          Subtype.ext (hc.hbase_gen c₀)
        have hfixψ : (ψ xK0 : ℂ) = K₀.gen := by rw [ψ.commutes]; rfl
        rw [← hs, hχ_on xK0, hfixψ, hc.hbase_gen c₀]
      have hχ_fib : ∀ j : Fin m, (χ ⟨slpVal ℓ (coordSLP c₀ j), slpVal_mem_rootField ℓ (coordSLP c₀ j)⟩ : ℂ) =
          slpVal ℓ (coordSLP c₀ (σ j)) := fun j => by
        let xj : rootField (h₀.toK K₀) ℂ := ⟨(e₀ j : ℂ), mem_rootField (h₀.toK K₀) ℂ (e₀ j).2⟩
        have hs : (⟨(xj : ℂ), hR0_sub_L xj.2⟩ : rootField (fQ f) ℂ) =
            ⟨slpVal ℓ (coordSLP c₀ j), slpVal_mem_rootField ℓ (coordSLP c₀ j)⟩ :=
          Subtype.ext (he₀ j)
        rw [← hs, hχ_on xj]
        exact (hψ j).trans (he₀ (σ j))
      obtain ⟨π, hπ, hπ_eq⟩ := perm_of_aut_rootField ℓ χ
      obtain ⟨w, hw, hw_top, hw_coord⟩ := hc.hG_back π hπ
      have hwc : w.right c₀ = c₀ := hc.htop_inj (by
        dsimp only; rw [← hw_top c₀, ← aut_apply_slpVal ℓ χ hπ_eq (topSLP c₀), hχ_fix])
      have hwleft : w.left c₀ = σ := by
        apply Equiv.Perm.ext; intro j
        have h1 : slpVal ℓ (coordSLP c₀ (w.left c₀ j)) = slpVal ℓ (coordSLP c₀ (σ j)) := by
          have := hw_coord c₀ j
          rw [hwc] at this
          rw [← this, ← aut_apply_slpVal ℓ χ hπ_eq (coordSLP c₀ j), hχ_fib j]
        exact hc.hcoord_inj c₀ h1
      exact ⟨⟨w, hwc⟩, hw, hwleft⟩
    · rintro ⟨⟨w, hwc⟩, hw, hwleft⟩
      change w.left c₀ = σ at hwleft
      obtain ⟨π, hπ, hw_top, hw_coord⟩ := hc.hG_forw w hw
      obtain ⟨χ, hχ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
      have hχ_top : (χ ⟨K₀.gen, hK0_sub_L (subset_adjoin ℚ _ (Set.mem_singleton _))⟩ : ℂ) = K₀.gen := by
        have hs : (⟨K₀.gen, hK0_sub_L (subset_adjoin ℚ _ (Set.mem_singleton _))⟩ : rootField (fQ f) ℂ) =
            ⟨slpVal ℓ (topSLP c₀), slpVal_mem_rootField ℓ (topSLP c₀)⟩ :=
          Subtype.ext (hc.hbase_gen c₀)
        rw [hs, aut_apply_slpVal ℓ χ hχ (topSLP c₀), hw_top c₀, hwc, ← hc.hbase_gen c₀]
      obtain ⟨ψ, hψ⟩ := restrict_aut_of_fix_K0 hK0_sub_L hR0_sub_L χ (adjoin_fix_of_gen hK0_sub_L χ hχ_top)
      refine ⟨ψ, fun j => ?_⟩
      let xj : rootField (h₀.toK K₀) ℂ := ⟨(e₀ j : ℂ), mem_rootField (h₀.toK K₀) ℂ (e₀ j).2⟩
      have h1 : (⟨(xj : ℂ), hR0_sub_L xj.2⟩ : rootField (fQ f) ℂ) =
          ⟨slpVal ℓ (coordSLP c₀ j), slpVal_mem_rootField ℓ (coordSLP c₀ j)⟩ :=
        Subtype.ext (he₀ j)
      change (ψ xj : ℂ) = e₀ (σ j)
      rw [hψ xj, h1, aut_apply_slpVal ℓ χ hχ (coordSLP c₀ j), hw_coord c₀ j, hwc, hwleft, he₀ (σ j)]
  refine ⟨e₀, he₀, hgal_eq, ?_⟩
  have hcard_eq : Nat.card (h₀.toK K₀).Gal = Nat.card (galPermGroup (h₀.toK K₀) ℂ e₀) :=
    (Nat.card_congr (galPermGroupEquiv (h₀.toK K₀) ℂ e₀).symm.toEquiv).symm
  rw [hcard_eq, hgal_eq]
  exact hc.hG_card

end Case2CoreHypSec

end GaloisGroups.E2E.Primitive

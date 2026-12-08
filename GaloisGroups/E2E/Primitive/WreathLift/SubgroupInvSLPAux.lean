import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.NormalChain
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsConj
import GaloisGroups.E2E.Primitive.WreathLift.AltAuto6

/-!
# Solvable Residual, `S_m` Conjugacy Finder, and `A_m → S_m` Quotient Lifter (`SubgroupInvSLPAux`)

Supporting primitives and structural theorems for `SubgroupInvSLP`:
1. `perfCorePtsP` + `_spec` + `cost_perfCorePtsP`: computable solvable residual `H^∞` on `Perm (Fin r)`.
2. `findConjPermSymP` + `_sound` + `_complete` + `cost_findConjPermSymP`: find `u ∈ S_m` conjugating
   `aList` to `bList` in `poly(m, |aList|)` when `genGroup aList = A_m` (`5 ≤ m`).
3. `aut_alternating_conj_symm`: every automorphism of `alternatingGroup (Fin m)` (`5 ≤ m`) takes
   conjugation by any `τ : Perm (Fin m)` to conjugation by some `σ : Perm (Fin m)` (all `m ≥ 5`,
   including `m = 5` and `m = 6`, CFSG-free via `AltAuto` and `AltAuto6`).
4. `SymQuotCand` and `liftAltQuotToSymP` + `_sound` + `_complete` + `cost_liftAltQuotToSymP`:
   lift an `A_m`-quotient of `G ◁ H` (`G ≤ H ≤ Perm (Fin r)`) to an `S_m`-or-`A_m`-quotient
   `H →* Perm (Fin m)` whenever `H` acts on `G / ker` by `S_m`-conjugation.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.SimpleQuotients
open scoped commutatorElement

/-! ## 1. Solvable Residual (`perfCorePtsP`) -/

section PerfCore

private lemma succ_le_two_pow_two_mul_add_one (r : ℕ) : r + 1 ≤ 2 ^ (2 * r + 1) := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 from by ring, pow_add]
      ring
    rw [hpow]
    omega

private lemma factorial_le_two_pow_sq (r : ℕ) : r.factorial ≤ 2 ^ (r * r) := by
  induction r with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.factorial_succ]
    have h1 := succ_le_two_pow_two_mul_add_one k
    have hexp : (2 * k + 1) + k * k = (k + 1) * (k + 1) := by ring
    calc (k + 1) * k.factorial
        ≤ 2 ^ (2 * k + 1) * 2 ^ (k * k) := Nat.mul_le_mul h1 ih
      _ = 2 ^ ((2 * k + 1) + k * k) := (pow_add 2 _ _).symm
      _ = 2 ^ ((k + 1) * (k + 1)) := by rw [hexp]

private lemma getLastD_eq_getLast_idx {α : Type*} (l : List α) (a : α) (hne : l ≠ []) :
    l.getLastD a = l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) := by
  induction l generalizing a with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      have hlen : (x :: y :: ys).length - 1 = (y :: ys).length - 1 + 1 := by
        simp
      have heq := ih a hne'
      simp only [List.getLastD_cons] at heq ⊢
      rw [heq]
      have hidx : (y :: ys).length - 1 + 1 < (x :: y :: ys).length := by omega
      have hget := List.getElem_cons_succ x (y :: ys) ((y :: ys).length - 1) hidx
      exact Eq.trans (by simp [List.length_cons]) hget.symm

private lemma derivedSeries_le_chain_last {r : ℕ} {hGens reds : List (Perm (Fin r))}
    {dc : List (List (Perm (Fin r)))}
    (hne : dc ≠ []) (hhead : dc.head? = some reds) (hreds_eq : genGroup reds = genGroup hGens)
    (hstep : ∀ i : ℕ, (hi : i + 1 < dc.length) →
      genGroup (dc[i + 1]'hi) ≤ genGroup (dc[i]'(by omega)) ∧
      genGroup (dc[i + 1]'hi) = ⁅genGroup (dc[i]'(by omega)), genGroup (dc[i]'(by omega))⁆) :
    ∃ k : ℕ, Subgroup.derivedSeries (genGroup hGens) k ≤
      (genGroup (dc.getLastD reds)).subgroupOf (genGroup hGens) := by
  have hlen_pos : 0 < dc.length := List.length_pos_of_ne_nil hne
  refine ⟨dc.length - 1, ?_⟩
  have hind : ∀ i : ℕ, (hi : i < dc.length) →
      Subgroup.derivedSeries (genGroup hGens) i ≤
        (genGroup (dc[i]'hi)).subgroupOf (genGroup hGens) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : dc[0]'hi = reds := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
        exact Option.some.inj hhead
      intro x _
      show x.1 ∈ genGroup (dc[0]'hi)
      rw [h0, hreds_eq]
      exact x.2
    | succ k ih =>
      intro hi
      have hk : k < dc.length := Nat.lt_of_succ_lt hi
      have hdk := ih hk
      have heq_next := (hstep k hi).2
      rw [Subgroup.derivedSeries_succ, Subgroup.commutator_le]
      intro a ha b hb
      change (a * b * a⁻¹ * b⁻¹ : genGroup hGens).1 ∈ genGroup (dc[k + 1]'hi)
      rw [heq_next]
      have ha' : a.1 ∈ genGroup (dc[k]'hk) := hdk ha
      have hb' : b.1 ∈ genGroup (dc[k]'hk) := hdk hb
      change a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ ⁅genGroup (dc[k]'hk), genGroup (dc[k]'hk)⁆
      exact Subgroup.commutator_mem_commutator ha' hb'
  rw [getLastD_eq_getLast_idx dc reds hne]
  exact hind (dc.length - 1) (Nat.sub_lt hlen_pos Nat.one_pos)

private lemma perfect_le_chain_last {r : ℕ} {hGens reds : List (Perm (Fin r))}
    {dc : List (List (Perm (Fin r)))}
    (hne : dc ≠ []) (hhead : dc.head? = some reds) (hreds_eq : genGroup reds = genGroup hGens)
    (hstep : ∀ i : ℕ, (hi : i + 1 < dc.length) →
      genGroup (dc[i + 1]'hi) ≤ genGroup (dc[i]'(by omega)) ∧
      genGroup (dc[i + 1]'hi) = ⁅genGroup (dc[i]'(by omega)), genGroup (dc[i]'(by omega))⁆)
    {P : Subgroup (Perm (Fin r))} (hPH : P ≤ genGroup hGens) (hPperf : ⁅P, P⁆ = P) :
    P ≤ genGroup (dc.getLastD reds) := by
  have hlen_pos : 0 < dc.length := List.length_pos_of_ne_nil hne
  have hind : ∀ i : ℕ, (hi : i < dc.length) → P ≤ genGroup (dc[i]'hi) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h0 : dc[0]'hi = reds := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at hhead
        exact Option.some.inj hhead
      rw [h0, hreds_eq]
      exact hPH
    | succ k ih =>
      intro hi
      have hk : k < dc.length := Nat.lt_of_succ_lt hi
      have hP_k : P ≤ genGroup (dc[k]'hk) := ih hk
      have heq_next := (hstep k hi).2
      rw [heq_next, ← hPperf]
      exact Subgroup.commutator_mono hP_k hP_k
  rw [getLastD_eq_getLast_idx dc reds hne]
  exact hind (dc.length - 1) (Nat.sub_lt hlen_pos Nat.one_pos)

/-- Compute generators of the solvable residual `H^∞` of `H = ⟨hGens⟩ ≤ Perm (Fin r)`. -/
def perfCorePtsP (r : ℕ) (hGens : List (Perm (Fin r))) : GProg (List (Perm (Fin r))) := do
  let reds ← simsReduceP hGens
  let dc ← derivedChainAuxP r (r * r + 1) reds
  simsReduceP (dc.getLastD reds)

#assert_computable GaloisGroups.E2E.Primitive.perfCorePtsP

theorem perfCorePtsP_spec (O : GOracle) (r : ℕ) (hGens : List (Perm (Fin r))) :
    let res := (perfCorePtsP r hGens).run O
    res.length ≤ r * r ∧
    genGroup res ≤ genGroup hGens ∧
    (∀ h ∈ genGroup hGens, ∀ g ∈ genGroup res, h * g * h⁻¹ ∈ genGroup res) ∧
    ⁅genGroup res, genGroup res⁆ = genGroup res ∧
    (∃ k : ℕ, Subgroup.derivedSeries (genGroup hGens) k ≤ (genGroup res).subgroupOf (genGroup hGens)) ∧
    ∀ P : Subgroup (Perm (Fin r)), P ≤ genGroup hGens → ⁅P, P⁆ = P → P ≤ genGroup res := by
  intro res
  set reds := (simsReduceP hGens).run O
  set dc := (derivedChainAuxP r (r * r + 1) reds).run O
  have hreds_spec := simsReduceP_spec O hGens
  have hreds_eq : genGroup reds = genGroup hGens := hreds_spec.1
  have hle_self : genGroup reds ≤ genGroup hGens := hreds_eq.le
  have hnorm_self : ∀ a ∈ genGroup hGens, ∀ g ∈ genGroup reds, a * g * a⁻¹ ∈ genGroup reds := by
    intro a ha g hg
    rw [hreds_eq] at hg ⊢
    exact (genGroup hGens).mul_mem ((genGroup hGens).mul_mem ha hg) ((genGroup hGens).inv_mem ha)
  have hdc_spec := derivedChainAuxP_spec O r (r * r + 1) hGens reds hle_self hnorm_self
  have hres_spec := simsReduceP_spec O (dc.getLastD reds)
  have hres_eq : genGroup res = genGroup (dc.getLastD reds) := by
    dsimp only [res, perfCorePtsP]
    simp only [Prog.run_bind]
    exact hres_spec.1
  have hres_len : res.length ≤ r * r := by
    dsimp only [res, perfCorePtsP]
    simp only [Prog.run_bind]
    exact hres_spec.2
  have hlast_mem : dc.getLastD reds ∈ dc := by
    rw [getLastD_eq_getLast_idx dc reds hdc_spec.1]
    exact List.getElem_mem _
  have hlast_spec := hdc_spec.2.2.1 _ hlast_mem
  have hcard_lt : Nat.card (genGroup reds) < 2 ^ (r * r + 1) := by
    have hcard_le : Nat.card (genGroup reds) ≤ Nat.card (Perm (Fin r)) :=
      (Subgroup.card_le_of_le (le_top : genGroup reds ≤ ⊤)).trans_eq Subgroup.card_top
    have hperm : Nat.card (Perm (Fin r)) = r.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have hpow : r.factorial < 2 ^ (r * r + 1) := by
      have h1 := factorial_le_two_pow_sq r
      have h2 : 0 < 2 ^ (r * r) := Nat.pow_pos (by omega)
      rw [pow_succ]
      omega
    omega
  have hperf : ⁅genGroup res, genGroup res⁆ = genGroup res := by
    rw [hres_eq]
    exact hdc_spec.2.2.2.2 hcard_lt
  refine ⟨hres_len, ?_, ?_, hperf, ?_, ?_⟩
  · rw [hres_eq]; exact hlast_spec.2.1
  · intro h hh g hg
    rw [hres_eq] at hg ⊢
    exact hlast_spec.2.2 h hh g hg
  · obtain ⟨k, hk⟩ := derivedSeries_le_chain_last hdc_spec.1 hdc_spec.2.1 hreds_eq hdc_spec.2.2.2.1
    refine ⟨k, fun x hx => ?_⟩
    show x.1 ∈ genGroup res
    rw [hres_eq]
    exact hk hx
  · intro P hPH hPperf
    rw [hres_eq]
    exact perfect_le_chain_last hdc_spec.1 hdc_spec.2.1 hreds_eq hdc_spec.2.2.2.1 hPH hPperf

theorem cost_perfCorePtsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (r : ℕ) (hGens : List (Perm (Fin r))),
      (perfCorePtsP r hGens).cost O ≤ K * (r + hGens.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kd, hKd⟩ := derivedChainAuxP_cost hO
  let K := Ks + Kd * 2 ^ Kd + Ks * 2 ^ Ks + 2 * max Kd Ks + 4
  refine ⟨K, fun r hGens => ?_⟩
  set X : ℕ := r + hGens.length + 2
  have hX2 : 2 ≤ X := by dsimp only [X]; omega
  have hX1 : 1 ≤ X := by omega
  set reds := (simsReduceP hGens).run O
  have hreds_len : reds.length ≤ r * r := (simsReduceP_spec O hGens).2
  set dc := (derivedChainAuxP r (r * r + 1) reds).run O
  have hdc_spec := derivedChainAuxP_spec O r (r * r + 1) reds reds le_rfl (fun a ha g hg =>
    (genGroup reds).mul_mem ((genGroup reds).mul_mem ha hg) ((genGroup reds).inv_mem ha))
  have hlast_mem : dc.getLastD reds ∈ dc := by
    rw [getLastD_eq_getLast_idx dc reds hdc_spec.1]
    exact List.getElem_mem _
  have hlast_len : (dc.getLastD reds).length ≤ r * r := by
    have h1 := (hdc_spec.2.2.1 _ hlast_mem).1
    omega
  have hrx : r + 2 ≤ X := by dsimp only [X]; omega
  have hr2 : r * r + 4 ≤ X * X := by nlinarith
  have hr_sq : r + 2 ≤ X * X := by nlinarith
  have hc1 : (simsReduceP hGens).cost O ≤ Ks * X ^ K :=
    (hKs r hGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by dsimp only [K]; omega)))
  have hc2 : (derivedChainAuxP r (r * r + 1) reds).cost O ≤ (Kd * 2 ^ Kd) * X ^ K := by
    have hfuel : r * r + 1 + 1 ≤ X * X := by omega
    have harg : r + reds.length + 2 ≤ 2 * (X * X) := by omega
    have hKd_pow : 2 + 2 * Kd ≤ K := by dsimp only [K]; omega
    calc (derivedChainAuxP r (r * r + 1) reds).cost O
        ≤ Kd * (r * r + 1 + 1) * (r + reds.length + 2) ^ Kd := hKd r (r * r + 1) reds
      _ ≤ Kd * (X * X) * (2 * (X * X)) ^ Kd := by gcongr
      _ = (Kd * 2 ^ Kd) * X ^ (2 + 2 * Kd) := by rw [mul_pow, ← sq, ← pow_mul]; ring
      _ ≤ (Kd * 2 ^ Kd) * X ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKd_pow)
  have hc3 : (simsReduceP (dc.getLastD reds)).cost O ≤ (Ks * 2 ^ Ks) * X ^ K := by
    have harg : r + (dc.getLastD reds).length + 2 ≤ 2 * (X * X) := by omega
    have hKs_pow : 2 * Ks ≤ K := by dsimp only [K]; omega
    calc (simsReduceP (dc.getLastD reds)).cost O
        ≤ Ks * (r + (dc.getLastD reds).length + 2) ^ Ks := hKs r _
      _ ≤ Ks * (2 * (X * X)) ^ Ks := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (Ks * 2 ^ Ks) * X ^ (2 * Ks) := by rw [mul_pow, ← sq, ← pow_mul]; ring
      _ ≤ (Ks * 2 ^ Ks) * X ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hKs_pow)
  dsimp only [perfCorePtsP]
  rw [Prog.cost_bind, Prog.cost_bind]
  have hsum := Nat.add_le_add hc1 (Nat.add_le_add hc2 hc3)
  have hcoef : Ks + Kd * 2 ^ Kd + Ks * 2 ^ Ks ≤ K := by dsimp only [K]; omega
  calc _ ≤ (Ks + Kd * 2 ^ Kd + Ks * 2 ^ Ks) * X ^ K := by nlinarith
    _ ≤ K * X ^ K := Nat.mul_le_mul_right _ hcoef

end PerfCore

/-! ## 2. Symmetric Conjugator Finder (`findConjPermSymP`) -/

section ConjFinderSym

/-- Find `u : Perm (Fin m)` conjugating `aList` to `bList` in `poly(m, |aList|)` when
`⟨aList⟩ = alternatingGroup (Fin m)` (`5 ≤ m`). -/
def findConjPermSymP (m : ℕ) (aList bList : List (Perm (Fin m))) :
    GProg (Option (Perm (Fin m))) := do
  if hm : 5 ≤ m then
    match (← findConjPermAltP m aList bList) with
    | some u => pure (some u)
    | none =>
      let t : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      match (← findConjPermAltP m (aList.map fun a => t * a * t) bList) with
      | some v => pure (some (v * t))
      | none => pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.findConjPermSymP

theorem findConjPermSymP_sound (O : GOracle) {m : ℕ} {aList bList : List (Perm (Fin m))}
    {u : Perm (Fin m)} (hres : (findConjPermSymP m aList bList).run O = some u) :
    5 ≤ m ∧ aList.length = bList.length ∧ ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2 := by
  dsimp only [findConjPermSymP] at hres
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm, Prog.run_bind] at hres
    cases h1 : (findConjPermAltP m aList bList).run O with
    | some w =>
      rw [h1] at hres
      simp only [Prog.run_pure', Option.some.injEq] at hres
      subst hres
      have hs := findConjPermAltP_sound O h1
      exact ⟨hm, hs.2.1, hs.2.2.2⟩
    | none =>
      rw [h1] at hres
      dsimp only at hres
      rw [Prog.run_bind] at hres
      let t : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      cases h2 : (findConjPermAltP m (aList.map fun a => t * a * t) bList).run O with
      | none =>
        rw [h2] at hres
        simp only [Prog.run_pure'] at hres
        cases hres
      | some v =>
        rw [h2] at hres
        simp only [Prog.run_pure', Option.some.injEq] at hres
        subst hres
        have hs := findConjPermAltP_sound O h2
        have hlen : aList.length = bList.length := by simpa [List.length_map] using hs.2.1
        refine ⟨hm, hlen, fun pr hpr => ?_⟩
        obtain ⟨i, hi, hpr_eq⟩ := List.mem_iff_getElem.1 hpr
        have hi_a : i < aList.length := by simp [List.length_zip] at hi; omega
        have hi_b : i < bList.length := by omega
        have hpr_zip : (t * aList[i] * t, bList[i]) ∈
            List.zip (aList.map fun a => t * a * t) bList := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩
        have hconj := hs.2.2.2 _ hpr_zip
        have htinv : t⁻¹ = t := Equiv.swap_inv _ _
        have hpr' : pr = (aList[i], bList[i]) := by
          rw [← hpr_eq, List.getElem_zip]
        rw [hpr']
        dsimp only at hconj ⊢
        calc (v * t) * aList[i] * (v * t)⁻¹
            = v * t * aList[i] * (t⁻¹ * v⁻¹) := by group
          _ = v * (t * aList[i] * t) * v⁻¹ := by rw [htinv]; group
          _ = bList[i] := hconj
  · rw [dite_eq_right hm, Prog.run_pure'] at hres
    cases hres

theorem findConjPermSymP_complete (O : GOracle) {m : ℕ} (hm : 5 ≤ m)
    {aList bList : List (Perm (Fin m))} (hlen : aList.length = bList.length)
    (hAlt : genGroup aList = alternatingGroup (Fin m)) {u : Perm (Fin m)}
    (hconj : ∀ pr ∈ List.zip aList bList, u * pr.1 * u⁻¹ = pr.2) :
    (findConjPermSymP m aList bList).run O = some u := by
  dsimp only [findConjPermSymP]
  rw [dite_eq_left hm, Prog.run_bind]
  by_cases hu : u ∈ alternatingGroup (Fin m)
  · have h1 := findConjPermAltP_complete O hm hlen hAlt hu hconj
    rw [h1, Prog.run_pure']
  · have h1_none : (findConjPermAltP m aList bList).run O = none := by
      cases h1 : (findConjPermAltP m aList bList).run O with
      | none => rfl
      | some w =>
        exfalso
        have hs := findConjPermAltP_sound O h1
        have hcomm : ∀ a ∈ alternatingGroup (Fin m), (u⁻¹ * w) * a = a * (u⁻¹ * w) := by
          intro a ha
          rw [← hAlt] at ha
          unfold genGroup at ha
          induction ha using Subgroup.closure_induction with
          | mem x hx =>
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
            have hpr : (aList[i], bList[i]'(hlen ▸ hi)) ∈ List.zip aList bList := by
              rw [List.mem_iff_getElem]
              exact ⟨i, by simp [List.length_zip, ← hlen, hi], by simp [List.getElem_zip]⟩
            have hc1 := hconj _ hpr
            have hc2 := hs.2.2.2 _ hpr
            dsimp only at hc1 hc2
            calc (u⁻¹ * w) * aList[i] = u⁻¹ * (w * aList[i] * w⁻¹) * w := by group
              _ = u⁻¹ * (u * aList[i] * u⁻¹) * w := by rw [hc2, hc1]
              _ = aList[i] * (u⁻¹ * w) := by group
          | one => simp
          | mul x y _ _ ihx ihy =>
            calc (u⁻¹ * w) * (x * y) = ((u⁻¹ * w) * x) * y := by group
              _ = (x * (u⁻¹ * w)) * y := by rw [ihx]
              _ = x * ((u⁻¹ * w) * y) := by group
              _ = x * (y * (u⁻¹ * w)) := by rw [ihy]
              _ = (x * y) * (u⁻¹ * w) := by group
          | inv x _ ihx =>
            have heq := congrArg (fun z => x⁻¹ * z * x⁻¹) ihx
            simpa [mul_assoc] using heq.symm
        have htriv := centralizer_alternating_trivial (by rw [Fintype.card_fin]; omega) hcomm
        have hwu : w = u := by
          calc w = u * (u⁻¹ * w) := by group
            _ = u := by rw [htriv, mul_one]
        exact hu (hwu ▸ hs.2.2.1)
    rw [h1_none]
    dsimp only
    rw [Prog.run_bind]
    let t : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    let v : Perm (Fin m) := u * t
    have hne01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have htsign : Equiv.Perm.sign t = -1 := Perm.sign_swap hne01
    have husign : Equiv.Perm.sign u = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign u) with h | h
      · exact absurd (Equiv.Perm.mem_alternatingGroup.2 h) hu
      · exact h
    have hv_alt : v ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, husign, htsign]
      decide
    have hmap_alt : genGroup (aList.map fun a => t * a * t) = alternatingGroup (Fin m) := by
      have ht_mem_alt : ∀ a : Perm (Fin m), t * a * t ∈ alternatingGroup (Fin m) ↔
          a ∈ alternatingGroup (Fin m) := fun a => by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.mem_alternatingGroup,
          map_mul, map_mul, htsign]
        rcases Int.units_eq_one_or (Equiv.Perm.sign a) with ha | ha <;> simp [ha]
      apply le_antisymm
      · rw [genGroup_le_iff]
        intro x hx
        rcases List.mem_map.1 hx with ⟨a, ha, rfl⟩
        have ha_alt : a ∈ alternatingGroup (Fin m) := hAlt ▸ mem_genGroup_of_mem ha
        exact (ht_mem_alt a).2 ha_alt
      · intro x hx
        have htx : t * x * t ∈ genGroup aList := by
          rw [hAlt]
          exact (ht_mem_alt x).2 hx
        have hx_eq : x = t * (t * x * t) * t := by
          have ht2 : t * t = 1 := Equiv.swap_mul_self _ _
          calc x = (t * t) * x * (t * t) := by rw [ht2, one_mul, mul_one]
            _ = t * (t * x * t) * t := by group
        have hmem_conj : ∀ y : Perm (Fin m), y ∈ genGroup aList →
            t * y * t ∈ genGroup (aList.map fun a => t * a * t) := by
          intro y hy
          unfold genGroup at hy ⊢
          induction hy using Subgroup.closure_induction with
          | mem a ha => exact Subgroup.subset_closure (List.mem_map_of_mem (f := fun a => t * a * t) ha)
          | one =>
            have ht2 : t * 1 * t = 1 := by simp [t, Equiv.swap_mul_self]
            rw [ht2]
            exact Subgroup.one_mem _
          | mul a b _ _ iha ihb =>
            have hmul : t * (a * b) * t = (t * a * t) * (t * b * t) := by
              have ht2 : t * t = 1 := Equiv.swap_mul_self _ _
              calc t * (a * b) * t = t * a * 1 * b * t := by group
                _ = t * a * (t * t) * b * t := by rw [ht2]
                _ = (t * a * t) * (t * b * t) := by group
            rw [hmul]
            exact Subgroup.mul_mem _ iha ihb
          | inv a _ iha =>
            have hinv : t * a⁻¹ * t = (t * a * t)⁻¹ := by
              have htinv : t⁻¹ = t := Equiv.swap_inv _ _
              calc t * a⁻¹ * t = (t⁻¹ * a * t⁻¹)⁻¹ := by group
                _ = (t * a * t)⁻¹ := by rw [htinv]
            rw [hinv]
            exact Subgroup.inv_mem _ iha
        rw [hx_eq]
        exact hmem_conj (t * x * t) htx
    have hconj' : ∀ pr ∈ List.zip (aList.map fun a => t * a * t) bList,
        v * pr.1 * v⁻¹ = pr.2 := by
      intro pr hpr
      obtain ⟨i, hi, hpr_eq⟩ := List.mem_iff_getElem.1 hpr
      have hi_a : i < aList.length := by simp [List.length_zip] at hi; omega
      have hpr0 : (aList[i], bList[i]'(hlen ▸ hi_a)) ∈ List.zip aList bList := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [List.length_zip, ← hlen, hi_a], by simp [List.getElem_zip]⟩
      have hc0 := hconj _ hpr0
      have htinv : t⁻¹ = t := Equiv.swap_inv _ _
      have ht2 : t * t = 1 := Equiv.swap_mul_self _ _
      have hpr' : pr = (t * aList[i] * t, bList[i]'(hlen ▸ hi_a)) := by
        rw [← hpr_eq, List.getElem_zip]; simp
      rw [hpr']
      dsimp only at hc0 ⊢
      calc v * (t * aList[i] * t) * v⁻¹
          = (u * t) * (t * aList[i] * t) * (t⁻¹ * u⁻¹) := by dsimp only [v]; group
        _ = u * (t * t) * aList[i] * (t * t) * u⁻¹ := by rw [htinv]; group
        _ = u * aList[i] * u⁻¹ := by rw [ht2, mul_one, mul_one]
        _ = bList[i]'(hlen ▸ hi_a) := hc0
    have h2 := findConjPermAltP_complete O hm (by simpa [List.length_map] using hlen)
      hmap_alt hv_alt hconj'
    rw [h2, Prog.run_pure']
    have hvt : v * t = u := by
      dsimp only [v]
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [hvt]

theorem cost_findConjPermSymP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (m : ℕ) (aList bList : List (Perm (Fin m))),
      (findConjPermSymP m aList bList).cost O ≤
        K * (m + aList.length + bList.length + 2) ^ K := by
  obtain ⟨Ka, hKa⟩ := cost_findConjPermP hO
  refine ⟨2 * Ka + 2, fun m aList bList => ?_⟩
  dsimp only [findConjPermSymP]
  by_cases hm : 5 ≤ m
  · rw [dite_eq_left hm, Prog.cost_bind]
    set X : ℕ := m + aList.length + bList.length + 2
    have hX1 : 1 ≤ X := by dsimp only [X]; omega
    have h1 : (findConjPermAltP m aList bList).cost O ≤ Ka * X ^ Ka := by
      simpa [findConjPermP, SimpleTarget.qDeg, X] using hKa (.alt m) [] aList bList
    have h2 : (match (findConjPermAltP m aList bList).run O with
        | some u => (pure (some u) : GProg (Option (Perm (Fin m))))
        | none => do
          let t : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
          match (← findConjPermAltP m (aList.map fun a => t * a * t) bList) with
          | some v => pure (some (v * t))
          | none => pure none).cost O ≤ Ka * X ^ Ka := by
      cases (findConjPermAltP m aList bList).run O with
      | some _ => rw [Prog.cost_pure']; exact Nat.zero_le _
      | none =>
        dsimp only
        rw [Prog.cost_bind]
        let t : Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        have hinner : (findConjPermAltP m (aList.map fun a => t * a * t) bList).cost O ≤
            Ka * X ^ Ka := by
          simpa [findConjPermP, SimpleTarget.qDeg, List.length_map, X] using
            hKa (.alt m) [] (aList.map fun a => t * a * t) bList
        have htail : (match (findConjPermAltP m (aList.map fun a => t * a * t) bList).run O with
            | some v => (pure (some (v * t)) : GProg (Option (Perm (Fin m))))
            | none => (pure none : GProg (Option (Perm (Fin m))))).cost O = 0 := by
          cases (findConjPermAltP m (aList.map fun a => t * a * t) bList).run O <;>
            simp [Prog.cost_pure']
        rw [htail, add_zero]
        exact hinner
    calc _ ≤ Ka * X ^ Ka + Ka * X ^ Ka := Nat.add_le_add h1 h2
      _ = (2 * Ka) * X ^ Ka := by ring
      _ ≤ (2 * Ka + 2) * X ^ (2 * Ka + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 (by omega))
  · rw [dite_eq_right hm, Prog.cost_pure']; exact Nat.zero_le _

end ConjFinderSym

/-! ## 3. Automorphisms of `A_m` Preserve `S_m`-Conjugation (`aut_alternating_conj_symm`) -/

section AutAltSymm

private lemma conj_mem_alt {m : ℕ} (τ : Perm (Fin m)) (a : alternatingGroup (Fin m)) :
    τ * a.1 * τ⁻¹ ∈ alternatingGroup (Fin m) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
    Equiv.Perm.mem_alternatingGroup.1 a.2]
  simp

private def altConjEquiv {m : ℕ} (τ : Perm (Fin m)) :
    alternatingGroup (Fin m) ≃* alternatingGroup (Fin m) where
  toFun a := ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩
  invFun a := ⟨τ⁻¹ * a.1 * τ, by simpa using conj_mem_alt τ⁻¹ a⟩
  left_inv a := Subtype.ext (by group)
  right_inv a := Subtype.ext (by group)
  map_mul' a b := Subtype.ext (by
    change τ * (a.1 * b.1) * τ⁻¹ = (τ * a.1 * τ⁻¹) * (τ * b.1 * τ⁻¹); group)

private lemma aut_fixing_pointStab_eq_conj {m : ℕ} (hm : 3 ≤ m)
    (Θ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m))
    (hfix : (altPointStab m ⟨0, by omega⟩).map Θ.toMonoidHom = altPointStab m ⟨0, by omega⟩) :
    ∃ σ : Perm (Fin m), ∀ a : alternatingGroup (Fin m), (Θ a).1 = σ * a.1 * σ⁻¹ := by
  classical
  let z0 : Fin m := ⟨0, by omega⟩
  let pick : Fin m → alternatingGroup (Fin m) := fun x =>
    let h := alt_trans_pair hm z0 x
    ⟨h.choose, h.choose_spec.1⟩
  have hpick : ∀ x : Fin m, (pick x).1 z0 = x := fun x =>
    (alt_trans_pair hm z0 x).choose_spec.2
  let f : Fin m → Fin m := fun x => (Θ (pick x)).1 z0
  have hact : ∀ (a : alternatingGroup (Fin m)) (x : Fin m), (Θ a).1 (f x) = f (a.1 x) := by
    intro a x
    have hmem : (pick (a.1 x))⁻¹ * (a * pick x) ∈ altPointStab m z0 := by
      rw [mem_altPointStab]
      change ((pick (a.1 x)).1⁻¹ * (a.1 * (pick x).1)) z0 = z0
      rw [Perm.mul_apply, Perm.mul_apply, hpick x]
      exact (pick (a.1 x)).1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hpick])
    have himg : Θ ((pick (a.1 x))⁻¹ * (a * pick x)) ∈ altPointStab m z0 := by
      rw [← hfix]
      exact ⟨_, hmem, rfl⟩
    rw [mem_altPointStab, map_mul, map_mul, map_inv] at himg
    change ((Θ (pick (a.1 x))).1⁻¹ * ((Θ a).1 * (Θ (pick x)).1)) z0 = z0 at himg
    rw [Perm.mul_apply, Perm.mul_apply] at himg
    have heq := congrArg (Θ (pick (a.1 x))).1 himg
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply] at heq
    exact heq
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have himg : Θ ((pick y)⁻¹ * pick x) ∈ altPointStab m z0 := by
      rw [mem_altPointStab, map_mul, map_inv]
      change ((Θ (pick y)).1⁻¹ * (Θ (pick x)).1) z0 = z0
      rw [Perm.mul_apply]
      exact (Θ (pick y)).1.injective (by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        exact hxy)
    rw [← hfix] at himg
    rcases himg with ⟨s, hs, hsq⟩
    have hps : (pick y)⁻¹ * pick x = s := Θ.injective hsq.symm
    have hmem : (pick y)⁻¹ * pick x ∈ altPointStab m z0 := hps ▸ hs
    rw [mem_altPointStab] at hmem
    change ((pick y).1⁻¹ * (pick x).1) z0 = z0 at hmem
    rw [Perm.mul_apply, hpick x] at hmem
    have hy := congrArg (pick y).1 hmem
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hpick y] at hy
    exact hy
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.1 hf_inj
  let σ : Perm (Fin m) := Equiv.ofBijective f hf_bij
  refine ⟨σ, fun a => Equiv.Perm.ext fun y => ?_⟩
  have hσ_y : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
  have hact' := hact a (σ⁻¹ y)
  change (Θ a).1 (σ (σ⁻¹ y)) = σ (a.1 (σ⁻¹ y)) at hact'
  rw [hσ_y] at hact'
  rw [hact']
  rfl

private lemma index_map_equiv {G : Type*} [Group G] (H : Subgroup G) (e : G ≃* G) :
    (H.map e.toMonoidHom).index = H.index := by
  let f : G ⧸ H → G ⧸ H.map e.toMonoidHom :=
    Quotient.lift (fun g => QuotientGroup.mk (e g)) fun g₁ g₂ hr => by
      replace hr : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.1 hr
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      refine ⟨g₁⁻¹ * g₂, hr, ?_⟩
      simp [map_mul, map_inv]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
      induction q₂ using Quotient.inductionOn' with | _ g₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have hq : (e g₁)⁻¹ * e g₂ ∈ H.map e.toMonoidHom := QuotientGroup.eq.1 h
      rcases hq with ⟨k, hk, hk_eq⟩
      have h1 : e (g₁⁻¹ * g₂) = e k := by rw [map_mul, map_inv]; exact hk_eq.symm
      rw [e.injective h1]
      exact hk
    · induction q using Quotient.inductionOn' with | _ g =>
      refine ⟨QuotientGroup.mk (e.symm g), ?_⟩
      change QuotientGroup.mk (e (e.symm g)) = QuotientGroup.mk g
      rw [e.apply_symm_apply]
  exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm

private lemma altPointStab_map_altConjEquiv {m : ℕ} (τ : Perm (Fin m)) (x₀ : Fin m) :
    (altPointStab m x₀).map (altConjEquiv τ).toMonoidHom = altPointStab m (τ x₀) := by
  ext a
  simp only [Subgroup.mem_map, mem_altPointStab]
  constructor
  · rintro ⟨b, hb, rfl⟩
    change (τ * b.1 * τ⁻¹) (τ x₀) = τ x₀
    have hinv : τ⁻¹ (τ x₀) = x₀ := by simp [← Perm.mul_apply]
    rw [Perm.mul_apply, Perm.mul_apply, hinv, hb]
  · intro ha
    refine ⟨(altConjEquiv τ⁻¹) a, ?_, Subtype.ext (by simp [altConjEquiv]; group)⟩
    change (τ⁻¹ * a.1 * τ) x₀ = x₀
    have hinv : τ⁻¹ (τ x₀) = x₀ := by simp [← Perm.mul_apply]
    rw [Perm.mul_apply, Perm.mul_apply, ha, hinv]

theorem aut_alternating_conj_symm {m : ℕ} (hm : 5 ≤ m)
    (Φ : alternatingGroup (Fin m) ≃* alternatingGroup (Fin m)) (τ : Perm (Fin m)) :
    ∃ σ : Perm (Fin m), ∀ a : alternatingGroup (Fin m),
      (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1 = σ * (Φ a).1 * σ⁻¹ := by
  by_cases hm7 : 7 ≤ m
  · obtain ⟨π, hπ⟩ := aut_alternating_eq_conj_ge_seven hm7 Φ
    refine ⟨π * τ * π⁻¹, fun a => ?_⟩
    rw [hπ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩, hπ a]
    group
  · have hm56 : m = 5 ∨ m = 6 := by omega
    rcases hm56 with rfl | rfl
    · let Ψ : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5) :=
        (Φ.symm.trans (altConjEquiv τ)).trans Φ
      have hidx : ((altPointStab 5 ⟨0, by decide⟩).map Ψ.toMonoidHom).index = 5 := by
        rw [index_map_equiv]
        exact card_altPointStab (by decide) ⟨0, by decide⟩
      obtain ⟨x₀, hx₀⟩ := alt_sub_index_five_pointStab _ hidx
      obtain ⟨g, hg⟩ := altPointStab_conj (by decide : 3 ≤ 5) x₀
      let Θ : alternatingGroup (Fin 5) ≃* alternatingGroup (Fin 5) :=
        Ψ.trans (MulAut.conj g)
      have hfix : (altPointStab 5 ⟨0, by decide⟩).map Θ.toMonoidHom =
          altPointStab 5 ⟨0, by decide⟩ := by
        have hcomp : Θ.toMonoidHom = (MulAut.conj g).toMonoidHom.comp Ψ.toMonoidHom := rfl
        rw [hcomp, ← Subgroup.map_map, hx₀, hg]
      obtain ⟨π, hπ⟩ := aut_fixing_pointStab_eq_conj (by decide : 3 ≤ 5) Θ hfix
      refine ⟨g.1⁻¹ * π, fun a => ?_⟩
      have hΘ : (Θ (Φ a)).1 = g.1 * (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1 * g.1⁻¹ := by
        simp [Θ, Ψ, altConjEquiv]
      have hπ_a := hπ (Φ a)
      rw [hΘ] at hπ_a
      calc (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1
          = g.1⁻¹ * (g.1 * (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1 * g.1⁻¹) * g.1 := by group
        _ = g.1⁻¹ * (π * (Φ a).1 * π⁻¹) * g.1 := by rw [hπ_a]
        _ = (g.1⁻¹ * π) * (Φ a).1 * (g.1⁻¹ * π)⁻¹ := by group
    · by_cases hτ : τ ∈ alternatingGroup (Fin 6)
      · refine ⟨(Φ ⟨τ, hτ⟩).1, fun a => ?_⟩
        have heq : (⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩ : alternatingGroup (Fin 6)) =
            ⟨τ, hτ⟩ * a * ⟨τ, hτ⟩⁻¹ := Subtype.ext rfl
        rw [heq, map_mul, map_mul, map_inv]
        rfl
      · let S₀ := altPointStab 6 ⟨0, by decide⟩
        have hidx_pre : (S₀.map Φ.symm.toMonoidHom).index = 6 := by
          rw [index_map_equiv]
          exact card_altPointStab (by decide) ⟨0, by decide⟩
        rcases alt_index_six_sub_classified _ hidx_pre with ⟨x₀, hx₀⟩ | ⟨u, hu⟩
        · obtain ⟨b, hbA, hbx⟩ := alt_trans_pair (by decide : 3 ≤ 6) x₀ (τ x₀)
          let c := altConjEquiv τ
          have hc_eq : (S₀.map Φ.symm.toMonoidHom).map c.toMonoidHom =
              (S₀.map Φ.symm.toMonoidHom).map (altConjEquiv b).toMonoidHom := by
            rw [hx₀]
            exact (altPointStab_map_altConjEquiv τ x₀).trans
              (by rw [← hbx]; exact (altPointStab_map_altConjEquiv b x₀).symm)
          let Ψ : alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 6) :=
            (Φ.symm.trans c).trans Φ
          let fb : alternatingGroup (Fin 6) := Φ ⟨b, hbA⟩
          have hΨ_img : S₀.map Ψ.toMonoidHom = S₀.map (MulAut.conj fb).toMonoidHom := by
            have h1 : Ψ.toMonoidHom = Φ.toMonoidHom.comp (c.toMonoidHom.comp Φ.symm.toMonoidHom) := rfl
            rw [h1, ← Subgroup.map_map, ← Subgroup.map_map, hc_eq, Subgroup.map_map]
            ext y
            simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
              Function.comp_apply, MulAut.conj_apply]
            constructor
            · rintro ⟨s, ⟨x, hx, rfl⟩, rfl⟩
              have heq_b : altConjEquiv b (Φ.symm x) = ⟨b, hbA⟩ * Φ.symm x * ⟨b, hbA⟩⁻¹ := rfl
              rw [heq_b, map_mul, map_mul, map_inv, Φ.apply_symm_apply]
              exact ⟨x, hx, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              refine ⟨Φ.symm x, ⟨x, hx, rfl⟩, ?_⟩
              have heq_b : altConjEquiv b (Φ.symm x) = ⟨b, hbA⟩ * Φ.symm x * ⟨b, hbA⟩⁻¹ := rfl
              rw [heq_b, map_mul, map_mul, map_inv, Φ.apply_symm_apply]
          let Θ : alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 6) :=
            Ψ.trans (MulAut.conj fb⁻¹)
          have hfix : S₀.map Θ.toMonoidHom = S₀ := by
            have h1 : Θ.toMonoidHom = (MulAut.conj fb⁻¹).toMonoidHom.comp Ψ.toMonoidHom := rfl
            rw [h1, ← Subgroup.map_map, hΨ_img, Subgroup.map_map]
            ext y
            simp only [Subgroup.mem_map, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
              Function.comp_apply, MulAut.conj_apply]
            exact ⟨fun ⟨s, hs, h⟩ => by
              have hsy : s = y := by simpa [mul_assoc] using h
              simpa [← hsy] using hs,
              fun hy => ⟨y, hy, by group⟩⟩
          obtain ⟨π, hπ⟩ := aut_fixing_pointStab_eq_conj (by decide : 3 ≤ 6) Θ hfix
          refine ⟨fb.1 * π, fun a => ?_⟩
          have hΘ : (Θ (Φ a)).1 = fb.1⁻¹ * (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1 * fb.1 := by
            simp [Θ, Ψ, c, altConjEquiv]
          have hπ_a := hπ (Φ a)
          rw [hΘ] at hπ_a
          calc (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1
              = fb.1 * (fb.1⁻¹ * (Φ ⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩).1 * fb.1) * fb.1⁻¹ := by group
            _ = fb.1 * (π * (Φ a).1 * π⁻¹) * fb.1⁻¹ := by rw [hπ_a]
            _ = (fb.1 * π) * (Φ a).1 * (fb.1 * π)⁻¹ := by group
        · let t : Perm (Fin 6) := u.1⁻¹ * tPGL_6 * u.1
          have htsign : Equiv.Perm.sign t = -1 := by
            dsimp only [t]
            rw [map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.1 u.2, tPGL_6_sign]
            decide
          have hτsign : Equiv.Perm.sign τ = -1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
            · exact absurd (Equiv.Perm.mem_alternatingGroup.2 h) hτ
            · exact h
          have hb_alt : τ * t⁻¹ ∈ alternatingGroup (Fin 6) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hτsign, htsign]
            decide
          let b : alternatingGroup (Fin 6) := ⟨τ * t⁻¹, hb_alt⟩
          let U := S₀.map Φ.symm.toMonoidHom
          have hU_t : U.map (altConjEquiv t).toMonoidHom = U := by
            have hu_iff : ∀ x : alternatingGroup (Fin 6), x ∈ U ↔ u.1 * x.1 * u.1⁻¹ ∈ psl25Perm := by
              intro x
              constructor
              · intro hx
                have hmem : (MulAut.conj u) x ∈ U.map (MulAut.conj u).toMonoidHom := ⟨x, hx, rfl⟩
                rw [hu] at hmem
                exact hmem
              · intro hx
                have hmem : (⟨u.1 * x.1 * u.1⁻¹, conj_mem_alt u.1 x⟩ : alternatingGroup (Fin 6)) ∈
                    psl25Alt := hx
                rw [← hu] at hmem
                rcases hmem with ⟨y, hy, hyu⟩
                have hxy : y = x := by
                  have := congrArg Subtype.val hyu
                  change u.1 * y.1 * u.1⁻¹ = u.1 * x.1 * u.1⁻¹ at this
                  exact Subtype.ext (by
                    calc y.1 = u.1⁻¹ * (u.1 * y.1 * u.1⁻¹) * u.1 := by group
                      _ = u.1⁻¹ * (u.1 * x.1 * u.1⁻¹) * u.1 := by rw [this]
                      _ = x.1 := by group)
                exact hxy ▸ hy
            have ht_iff : ∀ x : alternatingGroup (Fin 6),
                (altConjEquiv t) x ∈ U ↔ x ∈ U := fun x => by
              rw [hu_iff, hu_iff]
              have hconj_eq : u.1 * ((altConjEquiv t) x).1 * u.1⁻¹ =
                  tPGL_6 * (u.1 * x.1 * u.1⁻¹) * tPGL_6⁻¹ := by
                change u.1 * (t * x.1 * t⁻¹) * u.1⁻¹ = _
                dsimp only [t]
                group
              rw [hconj_eq]
              exact (Subgroup.mem_normalizer_iff.1 tPGL_6_mem_normalizer_psl25 (u.1 * x.1 * u.1⁻¹)).symm
            ext y
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact (ht_iff x).2 hx
            · intro hy
              refine ⟨(altConjEquiv t⁻¹) y, ?_, Subtype.ext (by simp [altConjEquiv]; group)⟩
              have htmp := (ht_iff ((altConjEquiv t⁻¹) y)).1
              have hinv_id : (altConjEquiv t) ((altConjEquiv t⁻¹) y) = y :=
                Subtype.ext (by change t * (t⁻¹ * y.1 * t) * t⁻¹ = y.1; group)
              rw [hinv_id] at htmp
              exact htmp hy
          let Ψ : alternatingGroup (Fin 6) ≃* alternatingGroup (Fin 6) :=
            (Φ.symm.trans (altConjEquiv t)).trans Φ
          have hfix : S₀.map Ψ.toMonoidHom = S₀ := by
            have h1 : Ψ.toMonoidHom = Φ.toMonoidHom.comp ((altConjEquiv t).toMonoidHom.comp Φ.symm.toMonoidHom) := rfl
            rw [h1, ← Subgroup.map_map, ← Subgroup.map_map]
            change (U.map (altConjEquiv t).toMonoidHom).map Φ.toMonoidHom = S₀
            rw [hU_t]
            ext y
            simp only [U, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
            exact ⟨fun ⟨z, ⟨s, hs, hzs⟩, hzy⟩ => by
              have : s = y := by rw [← hzy, ← hzs, Φ.apply_symm_apply]
              simpa [this] using hs,
              fun hy => ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩⟩
          obtain ⟨π, hπ⟩ := aut_fixing_pointStab_eq_conj (by decide : 3 ≤ 6) Ψ hfix
          refine ⟨(Φ b).1 * π, fun a => ?_⟩
          have hdecomp : (⟨τ * a.1 * τ⁻¹, conj_mem_alt τ a⟩ : alternatingGroup (Fin 6)) =
              b * (altConjEquiv t a) * b⁻¹ := by
            apply Subtype.ext
            change τ * a.1 * τ⁻¹ = (τ * t⁻¹) * (t * a.1 * t⁻¹) * (τ * t⁻¹)⁻¹
            group
          rw [hdecomp, map_mul, map_mul, map_inv]
          have hΨ_a : (Φ (altConjEquiv t a)).1 = (Ψ (Φ a)).1 := by
            simp [Ψ]
          have hπ_a := hπ (Φ a)
          change (Φ b).1 * (Φ (altConjEquiv t a)).1 * (Φ b).1⁻¹ = _
          rw [hΨ_a, hπ_a]
          group

end AutAltSymm


end GaloisGroups.E2E.Primitive

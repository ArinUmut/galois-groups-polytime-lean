import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.CertifySocle
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase

/-!
# Target Isomorphism & Simplicity Checkers for `SimpleQuotients` (`Full_B_Algorithm.md` Lemma 2.1(2))

This module implements:
1. `SimpleTarget`, `SimpleQuotCand`, `MatchesTarget`, `SimpleQuotCand.Valid`.
2. `leftCosetsList` and `leftCosetPerm`: left-regular representation of `G / C` (`C ◁ G`).
3. `altGen1`, `altGen2` (`(0, 1, 2)` and `m`-cycle / `(m - 1)`-cycle via `finRotate`) with
   exact generation `genGroup [altGen1 m, altGen2 m] = alternatingGroup (Fin m)` for `5 ≤ m`.
4. `findAltIsoP`: unconditional CFSG-free test `Q ≅ A_m` (`2^{O(d)}` via `groupOrderP` +
   `allGroupEltsP` in `Q × A_m`).
5. `isNonabelianSimpleRegularP`: direct `poly(B)` nonabelian simplicity test for a regular
   permutation group of order `B ≥ 60`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Quotient Targets and Candidate Structures -/

section Targets

/-- Quotient target for `findSimpleQuotientsP`: either explicit isomorphism to `A_m` (`m ≥ 5`)
or any nonabelian simple quotient of cardinality `B ≥ 60`. -/
inductive SimpleTarget
  | alt (m : ℕ)
  | order (B : ℕ)
  deriving DecidableEq, Repr

/-- Permutation degree of the target representation (`m` for `A_m`, `B` for regular `|Q| = B`). -/
@[reducible] def SimpleTarget.qDeg : SimpleTarget → ℕ
  | .alt m => m
  | .order B => B

/-- Output candidate for a nonabelian simple quotient `G / ⟨kerGens⟩` matching `target`,
accompanied by diagonal generators `{(g, ρ(g))}` in `Perm (Fin (r + target.qDeg))`. -/
structure SimpleQuotCand (r : ℕ) (target : SimpleTarget) where
  kerGens : List (Perm (Fin r))
  diagGens : List (Perm (Fin (r + target.qDeg)))

/-- Predicate that `Q : Subgroup (Perm (Fin target.qDeg))` represents `target`. -/
def MatchesTarget (target : SimpleTarget) (Q : Subgroup (Perm (Fin target.qDeg))) : Prop :=
  match target with
  | .alt m => 5 ≤ m ∧ Q = alternatingGroup (Fin m)
  | .order B =>
    60 ≤ B ∧ Nat.card Q = B ∧
    IsSimpleGroup Q ∧
    (⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ : Subgroup Q) = ⊤ ∧
    ∀ g ∈ Q, ∀ x : Fin B, g x = x → g = 1

/-- Validity specification for a `SimpleQuotCand r target` on `G = genGroup gGens`. -/
def SimpleQuotCand.Valid {r : ℕ} {target : SimpleTarget}
    (gGens : List (Perm (Fin r))) (cand : SimpleQuotCand r target) : Prop :=
  cand.kerGens.length ≤ r * r ∧
  genGroup cand.kerGens ≤ genGroup gGens ∧
  (∀ g ∈ genGroup gGens, ∀ k ∈ genGroup cand.kerGens, g * k * g⁻¹ ∈ genGroup cand.kerGens) ∧
  (∀ p ∈ cand.diagGens, PairStableElt r target.qDeg p) ∧
  genGroup (cand.diagGens.map (fstPerm r target.qDeg)) = genGroup gGens ∧
  (∀ p ∈ genGroup cand.diagGens, fstPerm r target.qDeg p = 1 → sndPerm r target.qDeg p = 1) ∧
  (∀ k ∈ cand.kerGens, pairPerm k 1 ∈ genGroup cand.diagGens) ∧
  (∀ g ∈ genGroup gGens, ∃ q : Perm (Fin target.qDeg),
    pairPerm g q ∈ genGroup cand.diagGens ∧ (q = 1 ↔ g ∈ genGroup cand.kerGens)) ∧
  MatchesTarget target (genGroup (cand.diagGens.map (sndPerm r target.qDeg)))

end Targets

/-! ## 2. Regular Left-Coset Action of `G / C` (`C ◁ G`) -/

section LeftCosets

/-- Build distinct left-coset representatives of `C` (`cElts`) from `gElts`, starting from `[1]`. -/
def buildCosetsAux {d : ℕ} (cElts : List (Perm (Fin d))) :
    List (Perm (Fin d)) → List (Perm (Fin d)) → List (Perm (Fin d))
  | [], acc => acc
  | g :: gs, acc =>
    if acc.any (fun c => cElts.contains (normPerm (c⁻¹ * g))) then
      buildCosetsAux cElts gs acc
    else
      buildCosetsAux cElts gs (acc ++ [g])

/-- Left-coset representatives of `C` (`cElts`) in `G` (`gElts`), with `1` at index `0`. -/
def leftCosetsList {d : ℕ} (cElts gElts : List (Perm (Fin d))) : List (Perm (Fin d)) :=
  buildCosetsAux cElts gElts [1]

/-- Find index `j` of coset `c_j C = g c_i C`. -/
def leftCosetIdx {d : ℕ} (cElts : List (Perm (Fin d))) (cosets : List (Perm (Fin d)))
    (g : Perm (Fin d)) (i : Fin cosets.length) : Fin cosets.length :=
  let tgt := normPerm (g * cosets[i])
  match (List.finRange cosets.length).find? fun j =>
      decide (cElts.contains (normPerm (cosets[j]⁻¹ * tgt))) with
  | none => i
  | some j => j

/-- Left-regular permutation on `Fin cosets.length` induced by `g` acting on left cosets of `C ◁ G`. -/
def leftCosetPerm {d : ℕ} (cElts : List (Perm (Fin d))) (cosets : List (Perm (Fin d)))
    (g : Perm (Fin d)) : Perm (Fin cosets.length) :=
  let f : Fin cosets.length → Fin cosets.length := leftCosetIdx cElts cosets g
  let invF : Fin cosets.length → Fin cosets.length := leftCosetIdx cElts cosets g⁻¹
  if h : (∀ i, invF (f i) = i) ∧ (∀ j, f (invF j) = j) then
    ⟨f, invF, h.1, h.2⟩
  else 1

private lemma buildCosetsAux_pos_eq {d : ℕ} (cElts : List (Perm (Fin d)))
    (g : Perm (Fin d)) (rem acc : List (Perm (Fin d)))
    (hhit : (acc.any fun c => cElts.contains (normPerm (c⁻¹ * g))) = true) :
    buildCosetsAux cElts (g :: rem) acc = buildCosetsAux cElts rem acc := by
  dsimp only [buildCosetsAux]
  rw [ite_eq_left hhit]

private lemma buildCosetsAux_neg_eq {d : ℕ} (cElts : List (Perm (Fin d)))
    (g : Perm (Fin d)) (rem acc : List (Perm (Fin d)))
    (hhit : (acc.any fun c => cElts.contains (normPerm (c⁻¹ * g))) ≠ true) :
    buildCosetsAux cElts (g :: rem) acc = buildCosetsAux cElts rem (acc ++ [g]) := by
  dsimp only [buildCosetsAux]
  rw [ite_eq_right hhit]

private lemma buildCosetsAux_spec_aux {d : ℕ} {C G : Subgroup (Perm (Fin d))} {cElts : List (Perm (Fin d))}
    (hcElts : ∀ x : Perm (Fin d), x ∈ cElts ↔ x ∈ C) :
    ∀ (rem acc : List (Perm (Fin d))),
      (∀ g ∈ rem, g ∈ G) →
      (∀ c ∈ acc, c ∈ G) →
      (∀ i j : Fin acc.length, i ≠ j → acc[i]⁻¹ * acc[j] ∉ C) →
      (∀ c ∈ buildCosetsAux cElts rem acc, c ∈ G) ∧
      (∀ i j : Fin (buildCosetsAux cElts rem acc).length, i ≠ j →
        (buildCosetsAux cElts rem acc)[i]⁻¹ * (buildCosetsAux cElts rem acc)[j] ∉ C) ∧
      (∀ g ∈ rem, ∃ c ∈ buildCosetsAux cElts rem acc, c⁻¹ * g ∈ C) ∧
      (∀ c ∈ acc, c ∈ buildCosetsAux cElts rem acc) := by
  intro rem
  induction rem with
  | nil =>
    intro acc _ haccG haccDisj
    exact ⟨haccG, haccDisj, fun _ h => absurd h List.not_mem_nil, fun c hc => hc⟩
  | cons g rem ih =>
    intro acc hgSub haccG haccDisj
    have hgSub_tail : ∀ x ∈ rem, x ∈ G := fun x hx => hgSub x (List.mem_cons_of_mem _ hx)
    have htrans : ∀ (l₁ l₂ : List (Perm (Fin d))), l₁ = l₂ →
        ((∀ c ∈ l₂, c ∈ G) ∧
         (∀ i j : Fin l₂.length, i ≠ j → l₂[i]⁻¹ * l₂[j] ∉ C) ∧
         (∀ x ∈ g :: rem, ∃ c ∈ l₂, c⁻¹ * x ∈ C) ∧
         (∀ c ∈ acc, c ∈ l₂)) →
        ((∀ c ∈ l₁, c ∈ G) ∧
         (∀ i j : Fin l₁.length, i ≠ j → l₁[i]⁻¹ * l₁[j] ∉ C) ∧
         (∀ x ∈ g :: rem, ∃ c ∈ l₁, c⁻¹ * x ∈ C) ∧
         (∀ c ∈ acc, c ∈ l₁)) := fun _ _ h hp => by subst h; exact hp
    by_cases hhit : (acc.any fun c => cElts.contains (normPerm (c⁻¹ * g))) = true
    · obtain ⟨hresG, hresDisj, hcov, hmem⟩ := ih acc hgSub_tail haccG haccDisj
      refine htrans _ _ (buildCosetsAux_pos_eq cElts g rem acc hhit) ?_
      refine ⟨hresG, hresDisj, fun x hx => ?_, hmem⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, normPerm_eq] at hhit
        obtain ⟨c, hcacc, hcC⟩ := hhit
        exact ⟨c, hmem c hcacc, (hcElts _).1 hcC⟩
      · exact hcov x hx
    · have hgG : g ∈ G := hgSub g List.mem_cons_self
      have haccG' : ∀ c ∈ acc ++ [g], c ∈ G := by
        intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact haccG c hc
        · simp only [List.mem_singleton] at hc; subst hc; exact hgG
      have hnotC : ∀ c ∈ acc, c⁻¹ * g ∉ C := by
        intro c hc hC
        apply hhit
        simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, normPerm_eq]
        exact ⟨c, hc, (hcElts _).2 hC⟩
      have haccDisj' : ∀ i j : Fin (acc ++ [g]).length, i ≠ j →
          (acc ++ [g])[i]⁻¹ * (acc ++ [g])[j] ∉ C := by
        intro i j hij hC
        by_cases hi : i.1 < acc.length <;> by_cases hj : j.1 < acc.length
        · have hij' : (⟨i.1, hi⟩ : Fin acc.length) ≠ ⟨j.1, hj⟩ := by
            intro h; apply hij; exact Fin.ext (by simpa using congrArg Fin.val h)
          have hget : (acc ++ [g])[i]⁻¹ * (acc ++ [g])[j] = acc[i.1]⁻¹ * acc[j.1] := by
            simp [List.getElem_append_left, hi, hj]
          exact haccDisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij' (hget ▸ hC)
        · have hj_eq : j.1 = acc.length := by
            have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          have hget : (acc ++ [g])[i]⁻¹ * (acc ++ [g])[j] = acc[i.1]⁻¹ * g := by
            simp [List.getElem_append_left, List.getElem_append_right, hi, hj_eq]
          exact hnotC acc[i.1] (List.getElem_mem _) (hget ▸ hC)
        · have hi_eq : i.1 = acc.length := by
            have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          have hget : (acc ++ [g])[i]⁻¹ * (acc ++ [g])[j] = g⁻¹ * acc[j.1] := by
            simp [List.getElem_append_left, List.getElem_append_right, hj, hi_eq]
          have hinv : acc[j.1]⁻¹ * g ∈ C := by
            have heq : acc[j.1]⁻¹ * g = (g⁻¹ * acc[j.1])⁻¹ := by group
            rw [heq]; exact C.inv_mem (hget ▸ hC)
          exact hnotC acc[j.1] (List.getElem_mem _) hinv
        · have hi_eq : i.1 = acc.length := by
            have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          have hj_eq : j.1 = acc.length := by
            have := j.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          exact hij (Fin.ext (hi_eq.trans hj_eq.symm))
      obtain ⟨hresG, hresDisj, hcov, hmem⟩ := ih (acc ++ [g]) hgSub_tail haccG' haccDisj'
      refine htrans _ _ (buildCosetsAux_neg_eq cElts g rem acc hhit) ?_
      refine ⟨hresG, hresDisj, fun x hx => ?_, fun c hc => hmem c (List.mem_append_left _ hc)⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨x, hmem x (List.mem_append_right _ List.mem_cons_self), by simp⟩
      · exact hcov x hx

theorem buildCosetsAux_spec {d : ℕ} {C G : Subgroup (Perm (Fin d))} {cElts gElts : List (Perm (Fin d))}
    (hcElts : ∀ x : Perm (Fin d), x ∈ cElts ↔ x ∈ C)
    (_hgSub : ∀ g ∈ gElts, g ∈ G) :
    ∀ (rem acc : List (Perm (Fin d))),
      (∀ g ∈ rem, g ∈ G) →
      (∀ c ∈ acc, c ∈ G) →
      (∀ i j : Fin acc.length, i ≠ j → acc[i]⁻¹ * acc[j] ∉ C) →
      let res := buildCosetsAux cElts rem acc
      (∀ c ∈ res, c ∈ G) ∧
      (∀ i j : Fin res.length, i ≠ j → res[i]⁻¹ * res[j] ∉ C) ∧
      (∀ g ∈ rem, ∃ c ∈ res, c⁻¹ * g ∈ C) ∧
      (∀ c ∈ acc, c ∈ res) :=
  fun rem acc hrem hacc hdisj => buildCosetsAux_spec_aux hcElts rem acc hrem hacc hdisj

theorem leftCosetsList_spec {d : ℕ} {C G : Subgroup (Perm (Fin d))} {cElts gElts : List (Perm (Fin d))}
    (hcElts : ∀ x : Perm (Fin d), x ∈ cElts ↔ x ∈ C)
    (hgElts : ∀ g : Perm (Fin d), g ∈ gElts ↔ g ∈ G)
    (hCG : C ≤ G) :
    let cosets := leftCosetsList cElts gElts
    0 < cosets.length ∧
    cosets[0]? = some 1 ∧
    (∀ c ∈ cosets, c ∈ G) ∧
    (∀ i j : Fin cosets.length, i ≠ j → cosets[i]⁻¹ * cosets[j] ∉ C) ∧
    (∀ g ∈ G, ∃ c ∈ cosets, c⁻¹ * g ∈ C) ∧
    cosets.length * Nat.card C = Nat.card G := by
  intro cosets
  have hspec := buildCosetsAux_spec hcElts (fun g hg => (hgElts g).1 hg) gElts [1]
    (fun g hg => (hgElts g).1 hg)
    (fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact G.one_mem)
    (fun i j hij => by
      have hi : i.1 = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
      have hj : j.1 = 0 := by have := j.isLt; simp only [List.length_singleton] at this; omega
      exact absurd (Fin.ext (hi.trans hj.symm)) hij)
  obtain ⟨hcosG, hcosDisj, hcov, h1mem⟩ := hspec
  have h1 : (1 : Perm (Fin d)) ∈ cosets := h1mem 1 List.mem_cons_self
  have hpos : 0 < cosets.length := List.length_pos_of_mem h1
  have hhead_aux : ∀ (rem acc : List (Perm (Fin d))), acc.head? = some 1 →
      (buildCosetsAux cElts rem acc).head? = some 1 := by
    intro rem
    induction rem with
    | nil => intro acc ha; exact ha
    | cons g rem ih =>
      intro acc ha
      simp only [buildCosetsAux]
      split_ifs
      · exact ih acc ha
      · exact ih (acc ++ [g]) (by
          cases acc with
          | nil => cases ha
          | cons a as => simpa using ha)
  have hhead : cosets[0]? = some 1 := by
    have hhd := hhead_aux gElts [1] rfl
    change cosets.head? = some 1 at hhd
    cases hcl : cosets with
    | nil => simp [hcl] at hhd
    | cons a l => simpa [hcl] using hhd
  have hcovG : ∀ g ∈ G, ∃ c ∈ cosets, c⁻¹ * g ∈ C := fun g hg => hcov g ((hgElts g).2 hg)
  let mapCoset : Fin cosets.length → G ⧸ C.subgroupOf G := fun i =>
    QuotientGroup.mk ⟨cosets[i], hcosG cosets[i] (List.getElem_mem _)⟩
  have hbij : Function.Bijective mapCoset := by
    constructor
    · intro i j heq
      by_contra hij
      rw [QuotientGroup.eq] at heq
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, InvMemClass.coe_inv] at heq
      exact hcosDisj i j hij heq
    · rintro ⟨g⟩
      obtain ⟨c, hc, hcC⟩ := hcovG g.1 g.2
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      refine ⟨⟨i, hi⟩, ?_⟩
      change QuotientGroup.mk (⟨cosets[i], _⟩ : G) = QuotientGroup.mk g
      rw [QuotientGroup.eq]
      simpa [Subgroup.mem_subgroupOf] using hcC
  have hcardQ : Nat.card (G ⧸ C.subgroupOf G) = cosets.length := by
    rw [← Nat.card_congr (Equiv.ofBijective mapCoset hbij), Nat.card_fin]
  have hmul : cosets.length * Nat.card C = Nat.card G := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (C.subgroupOf G)
    have h2 : Nat.card (C.subgroupOf G) = Nat.card C := by
      have e := Subgroup.subgroupOfEquivOfLe hCG
      exact Nat.card_congr e.toEquiv
    rw [hcardQ, h2] at h1
    exact h1.symm
  exact ⟨hpos, hhead, hcosG, hcosDisj, hcovG, hmul⟩

theorem leftCosetPerm_spec {d : ℕ} {C G : Subgroup (Perm (Fin d))} {cElts : List (Perm (Fin d))}
    {cosets : List (Perm (Fin d))}
    (hcElts : ∀ x : Perm (Fin d), x ∈ cElts ↔ x ∈ C)
    (hNorm : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C)
    (hcosG : ∀ c ∈ cosets, c ∈ G)
    (hcosDisj : ∀ i j : Fin cosets.length, i ≠ j → cosets[i]⁻¹ * cosets[j] ∉ C)
    (hcov : ∀ g ∈ G, ∃ c ∈ cosets, c⁻¹ * g ∈ C) :
    (∀ g ∈ G, ∀ i : Fin cosets.length,
      (cosets[leftCosetPerm cElts cosets g i])⁻¹ * (g * cosets[i]) ∈ C) ∧
    (∀ g₁ ∈ G, ∀ g₂ ∈ G,
      leftCosetPerm cElts cosets (g₁ * g₂) =
        leftCosetPerm cElts cosets g₁ * leftCosetPerm cElts cosets g₂) ∧
    (∀ g ∈ G, (leftCosetPerm cElts cosets g = 1 ↔ g ∈ C)) ∧
    (∀ hpos : 0 < cosets.length, cosets[0]? = some 1 →
      ∀ g ∈ G, leftCosetPerm cElts cosets g ⟨0, hpos⟩ = ⟨0, hpos⟩ ↔ g ∈ C) := by
  have hidx_spec : ∀ {g : Perm (Fin d)} (hg : g ∈ G) (i : Fin cosets.length),
      (cosets[leftCosetIdx cElts cosets g i])⁻¹ * (g * cosets[i]) ∈ C := by
    intro g hg i
    have hmem : g * cosets[i] ∈ G := G.mul_mem hg (hcosG _ (List.getElem_mem _))
    obtain ⟨c, hc, hcC⟩ := hcov (g * cosets[i]) hmem
    obtain ⟨j₀, hj₀, rfl⟩ := List.mem_iff_getElem.1 hc
    cases hfind : (List.finRange cosets.length).find? fun j =>
        decide (cElts.contains (normPerm (cosets[j]⁻¹ * normPerm (g * cosets[i])))) with
    | none =>
      have := List.find?_eq_none.1 hfind ⟨j₀, hj₀⟩ (List.mem_finRange _)
      simp only [decide_eq_true_eq, List.contains_eq_mem, normPerm_eq] at this
      exact absurd ((hcElts _).2 hcC) this
    | some j =>
      have hfj := List.find?_some hfind
      simp only [decide_eq_true_eq, List.contains_eq_mem, normPerm_eq] at hfj
      have hidx_eq : leftCosetIdx cElts cosets g i = j := by
        unfold leftCosetIdx
        dsimp only
        rw [hfind]
      exact (show ∀ (a b : Fin cosets.length), a = b →
        (cosets[b])⁻¹ * (g * cosets[i]) ∈ C →
        (cosets[a])⁻¹ * (g * cosets[i]) ∈ C from fun a b hab h => by subst hab; exact h)
        _ _ hidx_eq ((hcElts _).1 hfj)
  have huniq : ∀ {x : Perm (Fin d)} {i j : Fin cosets.length},
      (cosets[i])⁻¹ * x ∈ C → (cosets[j])⁻¹ * x ∈ C → i = j := by
    intro x i j hi hj
    by_contra hij
    have hmul : cosets[i]⁻¹ * cosets[j] ∈ C := by
      have heq : cosets[i]⁻¹ * cosets[j] = (cosets[i]⁻¹ * x) * (cosets[j]⁻¹ * x)⁻¹ := by group
      rw [heq]; exact C.mul_mem hi (C.inv_mem hj)
    exact hcosDisj i j hij hmul
  have hperm_ok : ∀ {g : Perm (Fin d)} (hg : g ∈ G),
      (∀ i, leftCosetIdx cElts cosets g⁻¹ (leftCosetIdx cElts cosets g i) = i) ∧
      (∀ j, leftCosetIdx cElts cosets g (leftCosetIdx cElts cosets g⁻¹ j) = j) := by
    intro g hg
    constructor
    · intro i
      have h1 := hidx_spec hg i
      have h2 := hidx_spec (G.inv_mem hg) (leftCosetIdx cElts cosets g i)
      have h3 : cosets[leftCosetIdx cElts cosets g⁻¹ (leftCosetIdx cElts cosets g i)]⁻¹ * cosets[i] ∈ C := by
        have heq : cosets[leftCosetIdx cElts cosets g⁻¹ (leftCosetIdx cElts cosets g i)]⁻¹ * cosets[i] =
            (cosets[leftCosetIdx cElts cosets g⁻¹ (leftCosetIdx cElts cosets g i)]⁻¹ *
              (g⁻¹ * cosets[leftCosetIdx cElts cosets g i])) *
            ((cosets[leftCosetIdx cElts cosets g i])⁻¹ * (g * cosets[i])) := by
          group
        rw [heq]; exact C.mul_mem h2 h1
      by_contra hne
      exact hcosDisj _ i hne h3
    · intro j
      have h1 := hidx_spec (G.inv_mem hg) j
      have h2 := hidx_spec hg (leftCosetIdx cElts cosets g⁻¹ j)
      have h3 : cosets[leftCosetIdx cElts cosets g (leftCosetIdx cElts cosets g⁻¹ j)]⁻¹ * cosets[j] ∈ C := by
        have heq : cosets[leftCosetIdx cElts cosets g (leftCosetIdx cElts cosets g⁻¹ j)]⁻¹ * cosets[j] =
            (cosets[leftCosetIdx cElts cosets g (leftCosetIdx cElts cosets g⁻¹ j)]⁻¹ *
              (g * cosets[leftCosetIdx cElts cosets g⁻¹ j])) *
            ((cosets[leftCosetIdx cElts cosets g⁻¹ j])⁻¹ * (g⁻¹ * cosets[j])) := by
          group
        rw [heq]; exact C.mul_mem h2 h1
      by_contra hne
      exact hcosDisj _ j hne h3
  have happly : ∀ {g : Perm (Fin d)} (hg : g ∈ G) (i : Fin cosets.length),
      leftCosetPerm cElts cosets g i = leftCosetIdx cElts cosets g i := by
    intro g hg i
    unfold leftCosetPerm
    rw [dite_eq_left (hperm_ok hg)]
    rfl
  refine ⟨fun g hg i => ?_, ?_, ?_, ?_⟩
  · have hidx := hidx_spec hg i
    have happ := happly hg i
    exact (show ∀ (a b : Fin cosets.length), a = b →
      (cosets[b])⁻¹ * (g * cosets[i]) ∈ C →
      (cosets[a])⁻¹ * (g * cosets[i]) ∈ C from fun a b hab h => by subst hab; exact h)
      _ _ happ hidx
  · intro g₁ hg₁ g₂ hg₂
    ext i
    rw [Perm.mul_apply, happly (G.mul_mem hg₁ hg₂) i, happly hg₂ i, happly hg₁ _]
    have h12 := hidx_spec (G.mul_mem hg₁ hg₂) i
    have h2 := hidx_spec hg₂ i
    have h1 := hidx_spec hg₁ (leftCosetIdx cElts cosets g₂ i)
    have hchain : cosets[leftCosetIdx cElts cosets g₁ (leftCosetIdx cElts cosets g₂ i)]⁻¹ *
        ((g₁ * g₂) * cosets[i]) ∈ C := by
      have heq : cosets[leftCosetIdx cElts cosets g₁ (leftCosetIdx cElts cosets g₂ i)]⁻¹ *
          ((g₁ * g₂) * cosets[i]) =
          (cosets[leftCosetIdx cElts cosets g₁ (leftCosetIdx cElts cosets g₂ i)]⁻¹ *
            (g₁ * cosets[leftCosetIdx cElts cosets g₂ i])) *
          (cosets[leftCosetIdx cElts cosets g₂ i]⁻¹ * (g₂ * cosets[i])) := by
        group
      rw [heq]; exact C.mul_mem h1 h2
    exact congrArg Fin.val (huniq h12 hchain)
  · intro g hg
    constructor
    · intro h1
      have hpos : 0 < cosets.length := by
        obtain ⟨c, hc, _⟩ := hcov 1 G.one_mem
        exact List.length_pos_of_mem hc
      let i0 : Fin cosets.length := ⟨0, hpos⟩
      have hi0 := congrArg (fun p : Perm (Fin cosets.length) => p i0) h1
      rw [Perm.one_apply, happly hg i0] at hi0
      have hC := hidx_spec hg i0
      have hC' : (cosets[i0])⁻¹ * (g * cosets[i0]) ∈ C :=
        (show ∀ (a b : Fin cosets.length), a = b →
          (cosets[b])⁻¹ * (g * cosets[i0]) ∈ C →
          (cosets[a])⁻¹ * (g * cosets[i0]) ∈ C from fun a b hab h => by subst hab; exact h)
          i0 _ hi0.symm hC
      have hc0 := hcosG cosets[0] (List.getElem_mem _)
      have hconj : cosets[0] * (cosets[0]⁻¹ * (g * cosets[0])) * cosets[0]⁻¹ ∈ C :=
        hNorm cosets[0] hc0 _ hC'
      simpa using hconj
    · intro hgC
      ext i
      rw [Perm.one_apply, happly hg i]
      have h1 := hidx_spec hg i
      have hiG := hcosG cosets[i] (List.getElem_mem _)
      have h2 : cosets[i]⁻¹ * (g * cosets[i]) ∈ C := by
        have hconj := hNorm cosets[i]⁻¹ (G.inv_mem hiG) g hgC
        simpa [mul_assoc] using hconj
      exact congrArg Fin.val (huniq h1 h2)
  · intro hpos h0 g hg
    have h0eq : cosets[0] = 1 := by
      rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at h0
      exact h0
    constructor
    · intro heq
      have hC := hidx_spec hg ⟨0, hpos⟩
      have hi0' : leftCosetIdx cElts cosets g ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
        rw [← happly hg ⟨0, hpos⟩]; exact heq
      have hC' : (cosets[0]'hpos)⁻¹ * (g * (cosets[0]'hpos)) ∈ C :=
        (show ∀ (a b : Fin cosets.length), a = b →
          (cosets[b.1]'b.isLt)⁻¹ * (g * (cosets[0]'hpos)) ∈ C →
          (cosets[a.1]'a.isLt)⁻¹ * (g * (cosets[0]'hpos)) ∈ C from fun a b hab h => by
            subst hab; exact h) ⟨0, hpos⟩ _ hi0'.symm hC
      simpa [h0eq] using hC'
    · intro hgC
      rw [happly hg ⟨0, hpos⟩]
      have h1 := hidx_spec hg ⟨0, hpos⟩
      have h2 : cosets[0]⁻¹ * (g * cosets[0]) ∈ C := by simpa [h0eq] using hgC
      exact huniq h1 h2

end LeftCosets

/-! ## 3. Explicit 2-Generation of `A_m` (`m ≥ 5`) and `findAltIsoP` -/

section Alt2Gen

/-- Explicit 3-cycle `(0, 1, 2)` generating `A_m` alongside `altGen2 m` for `5 ≤ m`. -/
def altGen1 (m : ℕ) : Perm (Fin m) :=
  if hm : 3 ≤ m then
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩
  else 1

/-- Explicit `m`-cycle `(0, 1, ..., m - 1)` (odd `m`) or `(1, 2, ..., m - 1)` (even `m`) in `A_m`. -/
def altGen2 (m : ℕ) : Perm (Fin m) :=
  if hm : 3 ≤ m then
    if m % 2 = 1 then
      finRotate m
    else
      finRotate m * Equiv.swap ⟨0, by omega⟩ ⟨m - 1, by omega⟩
  else 1

theorem altGen1_mem_alt {m : ℕ} (hm : 5 ≤ m) : altGen1 m ∈ alternatingGroup (Fin m) := by
  have hm3 : 3 ≤ m := by omega
  simp only [altGen1, hm3, ↓reduceDIte, Equiv.Perm.mem_alternatingGroup, Perm.sign_mul,
    Perm.sign_swap (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩),
    Perm.sign_swap (by simp [Fin.ext_iff] : (⟨0, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩)]
  decide

theorem altGen2_mem_alt {m : ℕ} (hm : 5 ≤ m) : altGen2 m ∈ alternatingGroup (Fin m) := by
  have hm3 : 3 ≤ m := by omega
  simp only [altGen2, hm3, ↓reduceDIte]
  rw [Equiv.Perm.mem_alternatingGroup]
  split_ifs with hodd
  · rw [sign_finRotate m]
    have hev : Even (m - 1) := by
      rcases Nat.even_or_odd (m - 1) with he | ho
      · exact he
      · exfalso; obtain ⟨k, hk⟩ := ho; omega
    exact hev.neg_one_pow
  · have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    rw [Perm.sign_mul, sign_finRotate m, Perm.sign_swap hne]
    have hev : Even m := Nat.even_iff.2 (by omega)
    have hpow : ((-1 : ℤˣ) ^ (m - 1)) * (-1) = (-1 : ℤˣ) ^ m := by
      calc ((-1 : ℤˣ) ^ (m - 1)) * (-1)
          = (-1 : ℤˣ) ^ ((m - 1) + 1) := by rw [pow_succ]
        _ = (-1 : ℤˣ) ^ m := by congr 1; omega
    rw [hpow, hev.neg_one_pow]

private def c3 {m : ℕ} (a b c : Fin m) : Perm (Fin m) :=
  Equiv.swap a b * Equiv.swap a c

private lemma conj_swap_eq {m : ℕ} (g : Perm (Fin m)) (a b : Fin m) :
    g * Equiv.swap a b * g⁻¹ = Equiv.swap (g a) (g b) := by
  ext x
  have ha : (g⁻¹ x = a) ↔ (x = g a) := by
    constructor <;> intro h
    · rw [← h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    · rw [h, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  have hb : (g⁻¹ x = b) ↔ (x = g b) := by
    constructor <;> intro h
    · rw [← h, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
    · rw [h, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  simp only [Perm.mul_apply, Equiv.swap_apply_def, ha, hb]
  split_ifs <;> simp

private lemma c3_conj {m : ℕ} (g : Perm (Fin m)) (a b c : Fin m) :
    g * c3 a b c * g⁻¹ = c3 (g a) (g b) (g c) := by
  unfold c3
  have h1 : g * (Equiv.swap a b * Equiv.swap a c) * g⁻¹ =
      (g * Equiv.swap a b * g⁻¹) * (g * Equiv.swap a c * g⁻¹) := by group
  rw [h1, conj_swap_eq, conj_swap_eq]

private lemma c3_inv {m : ℕ} (a b c : Fin m) : (c3 a b c)⁻¹ = c3 a c b := by
  unfold c3
  simp [mul_inv_rev, Equiv.swap_inv]

private lemma c3_zero_trans {m : ℕ} (z a b c : Fin m) :
    c3 z a b * c3 z b c = c3 z a c := by
  unfold c3
  calc (Equiv.swap z a * Equiv.swap z b) * (Equiv.swap z b * Equiv.swap z c)
      = Equiv.swap z a * ((Equiv.swap z b * Equiv.swap z b) * Equiv.swap z c) := by group
    _ = Equiv.swap z a * Equiv.swap z c := by rw [Equiv.swap_mul_self, one_mul]

private lemma c3_apply_ne {m : ℕ} {a b c x : Fin m} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    c3 a b c x = x := by
  unfold c3
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

private lemma c3_apply_fst {m : ℕ} {a b c : Fin m} (hac : a ≠ c) (hbc : b ≠ c) :
    c3 a b c a = c := by
  unfold c3
  rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma c3_apply_snd {m : ℕ} {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) :
    c3 a b c b = a := by
  unfold c3
  rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right]

private lemma c3_apply_thd {m : ℕ} (a b c : Fin m) :
    c3 a b c c = b := by
  unfold c3
  rw [Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]

private lemma c3_from_zero {m : ℕ} {z a b c : Fin m}
    (haz : a ≠ z) (hbz : b ≠ z) (hcz : c ≠ z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 a c b = c3 z a c * c3 z b a := by
  ext x
  rw [Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa
    have hL : c3 x c b x = b := c3_apply_fst hab hbc.symm
    have hR1 : c3 z b x x = b := c3_apply_thd z b x
    have hR2 : c3 z x c b = b := c3_apply_ne hbz hab.symm hbc
    rw [hL, hR1, hR2]
  · by_cases hxb : x = b
    · subst hxb
      rw [c3_apply_thd, c3_apply_snd hbz.symm hab.symm, c3_apply_fst hcz.symm hac]
    · by_cases hxc : x = c
      · subst hxc
        rw [c3_apply_snd hac hbc.symm, c3_apply_ne hcz hbc.symm hac.symm, c3_apply_thd]
      · by_cases hxz : x = z
        · subst hxz
          have hL : c3 a c b x = x := c3_apply_ne haz.symm hcz.symm hbz.symm
          have hR1 : c3 x b a x = a := c3_apply_fst haz.symm hab.symm
          have hR2 : c3 x a c a = x := c3_apply_snd haz.symm hac
          rw [hL, hR1, hR2]
        · rw [c3_apply_ne hxa hxc hxb, c3_apply_ne hxz hxb hxa, c3_apply_ne hxz hxa hxc]

private lemma c3_cyc1 {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 b c a = c3 a b c := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    rw [c3_apply_thd, c3_apply_fst hac hbc]
  · by_cases hxb : x = b
    · subst hxb
      rw [c3_apply_fst hab.symm hac.symm, c3_apply_snd hab hbc]
    · by_cases hxc : x = c
      · subst hxc
        rw [c3_apply_snd hbc hac.symm, c3_apply_thd]
      · rw [c3_apply_ne hxb hxc hxa, c3_apply_ne hxa hxb hxc]

private lemma c3_cyc2 {m : ℕ} (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c3 c a b = c3 a b c :=
  (c3_cyc1 b c a hbc hab.symm hac.symm).trans (c3_cyc1 a b c hab hac hbc)

private lemma swap_prod_mem_of_even_len {m : ℕ} (H : Subgroup (Perm (Fin m)))
    (hmem : ∀ a b : Perm (Fin m), Equiv.Perm.IsSwap a → Equiv.Perm.IsSwap b → a * b ∈ H) :
    ∀ (n : ℕ) (l : List (Perm (Fin m))),
      (∀ g ∈ l, Equiv.Perm.IsSwap g) → l.length = 2 * n → l.prod ∈ H
  | 0, l, _, hn => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact H.one_mem
  | n + 1, l, hl, hn => by
    rw [Nat.mul_succ] at hn
    obtain ⟨a, l, rfl⟩ := l.exists_of_length_succ hn
    have hn' : l.length = 2 * n + 1 := by simp only [List.length_cons] at hn; omega
    obtain ⟨b, l, rfl⟩ := l.exists_of_length_succ hn'
    have hn'' : l.length = 2 * n := by simp only [List.length_cons] at hn'; omega
    rw [List.prod_cons, List.prod_cons, ← mul_assoc]
    exact H.mul_mem
      (hmem a b (hl a List.mem_cons_self) (hl b (List.mem_cons_of_mem _ List.mem_cons_self)))
      (swap_prod_mem_of_even_len H hmem n l
        (fun g hg => hl g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))) hn'')

private lemma swap_mul_swap_in_c3_closure {m : ℕ} (H : Subgroup (Perm (Fin m)))
    (hc3 : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → c3 a b c ∈ H) :
    alternatingGroup (Fin m) ≤ H := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have hmem : ∀ a b : Perm (Fin m), Equiv.Perm.IsSwap a → Equiv.Perm.IsSwap b → a * b ∈ H := by
    rintro a b ⟨w, x, hwx, rfl⟩ ⟨y, z, hyz, rfl⟩
    rcases eq_or_ne w y with rfl | hwy
    · rcases eq_or_ne x z with rfl | hxz
      · rw [Equiv.swap_mul_self]; exact H.one_mem
      · simpa [c3] using hc3 w x z hwx hyz hxz
    · rcases eq_or_ne w z with rfl | hwz
      · rcases eq_or_ne x y with rfl | hxy
        · rw [Equiv.swap_comm x w, Equiv.swap_mul_self]; exact H.one_mem
        · rw [Equiv.swap_comm y w]
          simpa [c3] using hc3 w x y hwx hyz.symm hxy
      · rcases eq_or_ne x y with rfl | hxy
        · rw [Equiv.swap_comm w x]
          simpa [c3] using hc3 x w z hwx.symm hyz hwz
        · rcases eq_or_ne x z with rfl | hxz
          · rw [Equiv.swap_comm w x, Equiv.swap_comm y x]
            simpa [c3] using hc3 x w y hwx.symm hyz.symm hwy
          · have heq : Equiv.swap w x * Equiv.swap y z =
                c3 w x y * c3 y w z := by
              unfold c3
              calc Equiv.swap w x * Equiv.swap y z
                  = Equiv.swap w x * ((Equiv.swap w y * Equiv.swap w y) * Equiv.swap y z) := by
                      rw [Equiv.swap_mul_self, one_mul]
                _ = (Equiv.swap w x * Equiv.swap w y) * (Equiv.swap y w * Equiv.swap y z) := by
                      rw [Equiv.swap_comm y w]; group
            rw [heq]
            exact H.mul_mem (hc3 w x y hwx hwy hxy) (hc3 y w z hwy.symm hyz hwz)
  obtain ⟨l, rfl, hl⟩ := Equiv.Perm.truncSwapFactors σ
  obtain ⟨n, hn⟩ := (Equiv.Perm.prod_list_swap_mem_alternatingGroup_iff_even_length hl).1
    hσ.mem_alternatingGroup
  rw [← two_mul] at hn
  exact swap_prod_mem_of_even_len H hmem n l hl hn

private lemma finRotate_apply_lt {m k : ℕ} (hm : 2 ≤ m) (hk : k + 1 < m) :
    finRotate m ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  cases m with
  | zero => omega
  | succ n =>
    simpa using finRotate_of_lt (n := n) (k := k) (by omega)

private lemma altGen2_even_apply {m k : ℕ} (hm : 5 ≤ m) (heven : m % 2 ≠ 1) :
    altGen2 m ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
    ∀ (_hk1 : 1 ≤ k) (hk2 : k + 1 < m), altGen2 m ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
  have hm3 : 3 ≤ m := by omega
  constructor
  · simp only [altGen2, hm3, ↓reduceDIte, heven, ↓reduceIte, Perm.mul_apply, Equiv.swap_apply_left]
    cases m with
    | zero => omega
    | succ n =>
      simpa [Nat.succ_sub_one] using finRotate_last' (n := n)
  · intro hk1 hk2
    simp only [altGen2, hm3, ↓reduceDIte, heven, ↓reduceIte, Perm.mul_apply]
    have hs : Equiv.swap (⟨0, by omega⟩ : Fin m) ⟨m - 1, by omega⟩ ⟨k, by omega⟩ = ⟨k, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
    rw [hs]
    exact finRotate_apply_lt (by omega) hk2

theorem genGroup_altGen_eq {m : ℕ} (hm : 5 ≤ m) :
    genGroup [altGen1 m, altGen2 m] = alternatingGroup (Fin m) := by
  apply le_antisymm
  · rw [genGroup_le_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact altGen1_mem_alt hm
    · exact altGen2_mem_alt hm
  · set H := genGroup [altGen1 m, altGen2 m]
    have h1H : altGen1 m ∈ H := mem_genGroup_of_mem List.mem_cons_self
    have h2H : altGen2 m ∈ H := mem_genGroup_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
    have h012 : c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H := by
      simpa [altGen1, show 3 ≤ m by omega, c3] using h1H
    -- First show `c3 0 1 ⟨k, hk⟩ ∈ H` for all `2 ≤ k < m`
    have h01k : ∀ k : ℕ, (hk : k < m) → 2 ≤ k →
        c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨k, hk⟩ ∈ H := by
      by_cases hodd : m % 2 = 1
      · -- Odd `m`: `altGen2 m = finRotate m`
        have hrot_step : ∀ j : ℕ, (hj : j + 2 < m) →
            c3 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, hj⟩ ∈ H := by
          intro j
          induction j with
          | zero => intro _; exact h012
          | succ j ih =>
            intro hj
            have hconj : altGen2 m * c3 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ * (altGen2 m)⁻¹ ∈ H :=
              H.mul_mem (H.mul_mem h2H (ih (by omega))) (H.inv_mem h2H)
            rw [c3_conj] at hconj
            have ha : altGen2 m ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ := by
              simp only [altGen2, show 3 ≤ m by omega, ↓reduceDIte, hodd, ↓reduceIte]
              exact finRotate_apply_lt (by omega) (by omega)
            have hb : altGen2 m ⟨j + 1, by omega⟩ = ⟨j + 2, by omega⟩ := by
              simp only [altGen2, show 3 ≤ m by omega, ↓reduceDIte, hodd, ↓reduceIte]
              exact finRotate_apply_lt (by omega) (by omega)
            have hc : altGen2 m ⟨j + 2, by omega⟩ = ⟨j + 3, hj⟩ := by
              simp only [altGen2, show 3 ≤ m by omega, ↓reduceDIte, hodd, ↓reduceIte]
              exact finRotate_apply_lt (by omega) hj
            rwa [ha, hb, hc] at hconj
        have h013 : c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨3, by omega⟩ ∈ H := by
          have hd1 := hrot_step 1 (by omega)
          have hconj : c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ *
              c3 ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ *
              (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩)⁻¹ ∈ H :=
            H.mul_mem (H.mul_mem h012 hd1) (H.inv_mem h012)
          rw [c3_conj] at hconj
          have h10 : c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
            c3_apply_snd (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          have h21 : c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨2, by omega⟩ = ⟨1, by omega⟩ :=
            c3_apply_thd _ _ _
          have h33 : c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
            c3_apply_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          rwa [h10, h21, h33] at hconj
        intro k hk hk2
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk1 : k = 1
          · subst hk1; exact h012
          · by_cases hk2' : k = 2
            · subst hk2'; exact h013
            · have hk3 : 3 ≤ k := by omega
              have ihk := ih (by omega) (by omega)
              have hd := hrot_step (k - 1) (by omega)
              have hd' : c3 ⟨k - 1, by omega⟩ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∈ H := by
                have hk1_eq : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
                have hk2_eq : (⟨k - 1 + 2, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext (by simp; omega)
                rwa [hk1_eq, hk2_eq] at hd
              have hd_inv : c3 ⟨k - 1, by omega⟩ ⟨k + 1, hk⟩ ⟨k, by omega⟩ ∈ H := by
                have := H.inv_mem hd'
                rwa [c3_inv] at this
              have hconj : c3 ⟨k - 1, by omega⟩ ⟨k + 1, hk⟩ ⟨k, by omega⟩ *
                  c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨k, by omega⟩ *
                  (c3 ⟨k - 1, by omega⟩ ⟨k + 1, hk⟩ ⟨k, by omega⟩)⁻¹ ∈ H :=
                H.mul_mem (H.mul_mem hd_inv ihk) (H.inv_mem hd_inv)
              rw [c3_conj] at hconj
              have g0 : c3 (⟨k - 1, by omega⟩ : Fin m) ⟨k + 1, hk⟩ ⟨k, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
                c3_apply_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              have g1 : c3 (⟨k - 1, by omega⟩ : Fin m) ⟨k + 1, hk⟩ ⟨k, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
                c3_apply_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
                  (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
              have gk : c3 (⟨k - 1, by omega⟩ : Fin m) ⟨k + 1, hk⟩ ⟨k, by omega⟩ ⟨k, by omega⟩ = ⟨k + 1, hk⟩ :=
                c3_apply_thd _ _ _
              rwa [g0, g1, gk] at hconj
      · -- Even `m`: `altGen2 m` fixes `0` and rotates `1..m-1`
        have hstep : ∀ j : ℕ, (hj : j + 2 < m) →
            c3 (⟨0, by omega⟩ : Fin m) ⟨j + 1, by omega⟩ ⟨j + 2, hj⟩ ∈ H := by
          intro j
          induction j with
          | zero => intro _; exact h012
          | succ j ih =>
            intro hj
            have hconj : altGen2 m * c3 ⟨0, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, by omega⟩ * (altGen2 m)⁻¹ ∈ H :=
              H.mul_mem (H.mul_mem h2H (ih (by omega))) (H.inv_mem h2H)
            rw [c3_conj] at hconj
            have h0 := (altGen2_even_apply (k := 0) hm hodd).1
            have ha := (altGen2_even_apply (k := j + 1) hm hodd).2 (by omega) (by omega)
            have hb := (altGen2_even_apply (k := j + 2) hm hodd).2 (by omega) hj
            rwa [h0, ha, hb] at hconj
        intro k hk hk2
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk1 : k = 1
          · subst hk1; exact h012
          · have hk2' : 2 ≤ k := by omega
            have hprev := ih (by omega) hk2'
            have hnxt := hstep (k - 1) (by omega)
            have heq_idx : (⟨k - 1 + 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
            have heq_idx2 : (⟨k - 1 + 2, by omega⟩ : Fin m) = ⟨k + 1, hk⟩ := Fin.ext (by simp; omega)
            rw [heq_idx, heq_idx2] at hnxt
            have hmul := H.mul_mem hprev hnxt
            rwa [c3_zero_trans] at hmul
    have h0x : ∀ a : Fin m, a ≠ ⟨0, by omega⟩ → a ≠ ⟨1, by omega⟩ →
        c3 (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ a ∈ H := by
      intro a ha0 ha1
      exact h01k a.1 a.isLt (by
        have h0 : a.1 ≠ 0 := fun h => ha0 (Fin.ext h)
        have h1 : a.1 ≠ 1 := fun h => ha1 (Fin.ext h)
        omega)
    have h0ab : ∀ a b : Fin m, a ≠ ⟨0, by omega⟩ → b ≠ ⟨0, by omega⟩ → a ≠ b →
        c3 (⟨0, by omega⟩ : Fin m) a b ∈ H := by
      intro a b ha0 hb0 hab
      by_cases ha1 : a = ⟨1, by omega⟩
      · subst ha1; exact h0x b hb0 hab.symm
      · by_cases hb1 : b = ⟨1, by omega⟩
        · subst hb1; rw [← c3_inv]; exact H.inv_mem (h0x a ha0 ha1)
        · have ha_inv : c3 (⟨0, by omega⟩ : Fin m) a ⟨1, by omega⟩ ∈ H := by
            rw [← c3_inv]; exact H.inv_mem (h0x a ha0 ha1)
          have h := H.mul_mem ha_inv (h0x b hb0 hb1)
          rwa [c3_zero_trans] at h
    exact swap_mul_swap_in_c3_closure H fun a b c hab hac hbc => by
      by_cases ha0 : a = ⟨0, by omega⟩
      · subst ha0; exact h0ab b c hab.symm hac.symm hbc
      · by_cases hb0 : b = ⟨0, by omega⟩
        · subst hb0; rw [← c3_cyc1 a ⟨0, by omega⟩ c hab hac hbc]
          exact h0ab c a hbc.symm ha0 hac.symm
        · by_cases hc0 : c = ⟨0, by omega⟩
          · subst hc0; rw [← c3_cyc2 a b ⟨0, by omega⟩ hab hac hbc]
            exact h0ab a b ha0 hb0 hab
          · rw [c3_from_zero ha0 hc0 hb0 hac hab hbc.symm]
            exact H.mul_mem (h0ab a b ha0 hb0 hab) (h0ab c a hc0 ha0 hac.symm)

theorem two_mul_card_alternatingGroup_fin {m : ℕ} (hm : 2 ≤ m) :
    2 * Nat.card (alternatingGroup (Fin m)) = m.factorial := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_fin]

theorem card_alternatingGroup_fin {m : ℕ} (hm : 2 ≤ m) :
    Nat.card (alternatingGroup (Fin m)) = m.factorial / 2 :=
  Nat.eq_div_of_mul_eq_right two_ne_zero (two_mul_card_alternatingGroup_fin hm)

end Alt2Gen

/-! ## 4. Alternating Quotient Recognition (`findAltIsoP`) -/

section FindAltIso

private lemma foldl_option_step_some {α β : Type*} (f : α → Option β) (l : List α)
    (init : Option β) (res : β)
    (h : l.foldl (fun acc x => Option.elim acc (f x) some) init = some res) :
    init = some res ∨ (init = none ∧ ∃ x ∈ l, f x = some res) := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil] at h; exact Or.inl h
  | cons a l ih =>
    simp only [List.foldl_cons] at h
    cases init with
    | some r =>
      obtain h1 | ⟨h2, _⟩ := ih (some r) h
      · exact Or.inl h1
      · cases h2
    | none =>
      dsimp only [Option.elim] at h
      cases hfa : f a with
      | some r =>
        rw [hfa] at h
        obtain h1 | ⟨h2, _⟩ := ih (some r) h
        · exact Or.inr ⟨rfl, a, List.mem_cons_self, by rw [hfa, ← h1]⟩
        · cases h2
      | none =>
        rw [hfa] at h
        obtain h1 | ⟨_, x, hx, hfx⟩ := ih none h
        · cases h1
        · exact Or.inr ⟨rfl, x, List.mem_cons_of_mem _ hx, hfx⟩

private lemma foldl_option_step_isSome {α β : Type*} (f : α → Option β) (l : List α)
    (x : α) (hx : x ∈ l) {b : β} (hfx : f x = some b) :
    (l.foldl (fun acc y => Option.elim acc (f y) some) none).isSome = true := by
  have hkeep : ∀ (rem : List α) (r : β),
      (rem.foldl (fun acc y => Option.elim acc (f y) some) (some r)).isSome = true := by
    intro rem
    induction rem with
    | nil => intro r; rfl
    | cons a rem ih => intro r; simpa [List.foldl_cons] using ih r
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons a l ih =>
    simp only [List.foldl_cons, Option.elim]
    cases hfa : f a with
    | some r => exact hkeep l r
    | none =>
      rcases List.mem_cons.1 hx with rfl | hx'
      · rw [hfa] at hfx; cases hfx
      · exact ih hx'

private lemma surjective_card_eq_ker_bot {G H : Type*} [Group G] [Group H] [Finite G]
    (f : G →* H) (hsurj : Function.Surjective f) (hcard : Nat.card G = Nat.card H) :
    f.ker = ⊥ := by
  have e : (G ⧸ f.ker) ≃* H := QuotientGroup.quotientKerEquivOfSurjective f hsurj
  have hq : Nat.card (G ⧸ f.ker) = Nat.card H := Nat.card_congr e.toEquiv
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [hq] at hlag
  have hpos : 0 < Nat.card H := by rw [← hcard]; exact Nat.card_pos
  have hker : Nat.card f.ker = 1 := by
    nlinarith
  exact Subgroup.card_eq_one.1 hker

/-- Test whether `Q = ⟨qGens⟩ ≤ Perm (Fin q)` is isomorphic to `A_m` (`5 ≤ m`) when
`|Q| ≤ cap`, returning diagonal generators `[(p₁, altGen1 m), (p₂, altGen2 m)]` in
`Perm (Fin (q + m))` representing the graph of an isomorphism `Q ≃* A_m`.

Uncharged local steps: `groupOrderP`, `allGroupEltsP`, pair enumeration, and pair checks. -/
def findAltIsoP (q : ℕ) (qGens : List (Perm (Fin q))) (m cap : ℕ) :
    GProg (Option (List (Perm (Fin (q + m))))) := do
  if _ : 5 ≤ m then
    let ord ← groupOrderP q qGens
    if _ : 2 * ord = m.factorial ∧ ord ≤ cap then
      let elts ← allGroupEltsP q qGens cap
      let pairs := elts.flatMap fun p1 => elts.map fun p2 => (p1, p2)
      pairs.foldlM (fun acc (p1, p2) =>
        match acc with
        | some res => pure (some res)
        | none => do
          let q1Ord ← groupOrderP q [p1, p2]
          if q1Ord ≠ ord then pure none
          else
            let dGens := [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]
            let dOrd ← groupOrderP (q + m) dGens
            if dOrd = ord then pure (some dGens) else pure none) none
    else pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.findAltIsoP

theorem findAltIsoP_sound (O : GOracle) {q m cap : ℕ} {qGens : List (Perm (Fin q))}
    {diagGens : List (Perm (Fin (q + m)))}
    (hres : (findAltIsoP q qGens m cap).run O = some diagGens) :
    5 ≤ m ∧
    diagGens.length = 2 ∧
    (∀ p ∈ diagGens, PairStableElt q m p) ∧
    genGroup (diagGens.map (fstPerm q m)) = genGroup qGens ∧
    genGroup (diagGens.map (sndPerm q m)) = alternatingGroup (Fin m) ∧
    (∀ p ∈ genGroup diagGens, fstPerm q m p = 1 → sndPerm q m p = 1) ∧
    (∀ p ∈ genGroup diagGens, sndPerm q m p = 1 → fstPerm q m p = 1) ∧
    (∀ g ∈ genGroup qGens, ∃ a ∈ alternatingGroup (Fin m),
      pairPerm g a ∈ genGroup diagGens) := by
  dsimp only [findAltIsoP] at hres
  split_ifs at hres with hm
  · simp only [Prog.run_bind, run_groupOrderP] at hres
    split_ifs at hres with hord
    · rw [Prog.run_bind, run_foldlM] at hres
      set ord := Nat.card (genGroup qGens)
      have hord_pos : 0 < ord := Nat.card_pos
      have hcap1 : 1 ≤ cap := by omega
      have helts := allGroupEltsP_spec O qGens hcap1 hord.2
      let step : Perm (Fin q) × Perm (Fin q) → Option (List (Perm (Fin (q + m)))) :=
        fun (p1, p2) =>
          if Nat.card (genGroup [p1, p2]) ≠ ord then none
          else
            let dGens := [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]
            if Nat.card (genGroup dGens) = ord then some dGens else none
      have hstep_run : ∀ (s : Option (List (Perm (Fin (q + m))))) (x : Perm (Fin q) × Perm (Fin q)),
          Prog.run O (match s with
            | some res => pure (some res)
            | none => do
              let q1Ord ← groupOrderP q [x.1, x.2]
              if q1Ord ≠ ord then pure none
              else do
                let dOrd ← groupOrderP (q + m) [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]
                if dOrd = ord then pure (some [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)])
                else pure none) =
          Option.elim s (step x) some := by
        intro s x
        cases s with
        | some r => simp
        | none =>
          simp only [Option.elim, step, Prog.run_bind, run_groupOrderP]
          by_cases hq1 : Nat.card (genGroup [x.1, x.2]) ≠ ord
          · rw [ite_eq_left hq1, ite_eq_left hq1, Prog.run_pure']
          · rw [ite_eq_right hq1, ite_eq_right hq1, Prog.run_bind, run_groupOrderP]
            by_cases hdo : Nat.card (genGroup [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]) = ord
            · rw [ite_eq_left hdo, ite_eq_left hdo, Prog.run_pure']
            · rw [ite_eq_right hdo, ite_eq_right hdo, Prog.run_pure']
      let pairs : List (Perm (Fin q) × Perm (Fin q)) :=
        (Prog.run O (allGroupEltsP q qGens cap)).flatMap fun p1 =>
          (Prog.run O (allGroupEltsP q qGens cap)).map fun p2 => (p1, p2)
      have hfold : pairs.foldl
          (fun acc x => Option.elim acc (step x) some) none = some diagGens := by
        have hcongr : ∀ (l : List (Perm (Fin q) × Perm (Fin q))) (init : Option (List (Perm (Fin (q + m))))),
            l.foldl (fun s x => Prog.run O (match s with
              | some res => pure (some res)
              | none => do
                let q1Ord ← groupOrderP q [x.1, x.2]
                if q1Ord ≠ ord then pure none
                else do
                  let dOrd ← groupOrderP (q + m) [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]
                  if dOrd = ord then pure (some [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)])
                  else pure none)) init =
            l.foldl (fun acc x => Option.elim acc (step x) some) init := by
          intro l
          induction l with
          | nil => intro init; rfl
          | cons a l ih => intro init; rw [List.foldl_cons, List.foldl_cons, hstep_run, ih]
        rw [← hcongr]
        exact hres
      rcases foldl_option_step_some step pairs none diagGens hfold with hnone | ⟨_, ⟨p1', p2'⟩, hpairs, hstep⟩
      · cases hnone
      · dsimp only [pairs] at hpairs
        simp only [List.mem_flatMap, List.mem_map] at hpairs
        obtain ⟨p1, hp1_mem, p2, hp2_mem, hp_eq⟩ := hpairs
        have hp1_eq : p1 = p1' := congrArg Prod.fst hp_eq
        have hp2_eq : p2 = p2' := congrArg Prod.snd hp_eq
        rw [hp1_eq] at hp1_mem
        rw [hp2_eq] at hp2_mem
        dsimp only [step] at hstep
        split_ifs at hstep with hq1 hdo
        cases hstep
        have hp1Q : p1' ∈ genGroup qGens := (helts.2.2.2 p1').1 hp1_mem
        have hp2Q : p2' ∈ genGroup qGens := (helts.2.2.2 p2').1 hp2_mem
        have hsub12 : genGroup [p1', p2'] ≤ genGroup qGens := by
          rw [genGroup_le_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro g (rfl | rfl)
          · exact hp1Q
          · exact hp2Q
        have hcard12 : Nat.card (genGroup [p1', p2']) = ord := by omega
        have h12_eq : genGroup [p1', p2'] = genGroup qGens :=
          Subgroup.eq_of_le_of_card_ge hsub12 (by omega)
        have hstab_gens : ∀ p ∈ [pairPerm p1' (altGen1 m), pairPerm p2' (altGen2 m)],
            PairStableElt q m p := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro p (rfl | rfl)
          · intro i; simp
          · intro i; simp
        have hstabD : ∀ p ∈ genGroup [pairPerm p1' (altGen1 m), pairPerm p2' (altGen2 m)],
            PairStableElt q m p := pairStableElt_genGroup hstab_gens
        have hfst_map : [pairPerm p1' (altGen1 m), pairPerm p2' (altGen2 m)].map (fstPerm q m) =
            [p1', p2'] := by simp [fstPerm_pairPerm]
        have hsnd_map : [pairPerm p1' (altGen1 m), pairPerm p2' (altGen2 m)].map (sndPerm q m) =
            [altGen1 m, altGen2 m] := by simp [sndPerm_pairPerm]
        have halt : genGroup [altGen1 m, altGen2 m] = alternatingGroup (Fin m) :=
          genGroup_altGen_eq hm
        let D := genGroup [pairPerm p1' (altGen1 m), pairPerm p2' (altGen2 m)]
        have hcov_fst : ∀ g ∈ genGroup qGens, ∃ p ∈ D, fstPerm q m p = g := by
          intro g hg
          rw [← h12_eq] at hg
          unfold genGroup at hg
          induction hg using Subgroup.closure_induction with
          | mem x hx =>
            rcases List.mem_cons.1 hx with hx1 | hx
            · rw [hx1]
              exact ⟨pairPerm p1' (altGen1 m), mem_genGroup_of_mem List.mem_cons_self, fstPerm_pairPerm _ _⟩
            · rcases List.mem_singleton.1 hx with hx2
              rw [hx2]
              exact ⟨pairPerm p2' (altGen2 m),
                mem_genGroup_of_mem (List.mem_cons_of_mem _ List.mem_cons_self), fstPerm_pairPerm _ _⟩
          | one => exact ⟨1, D.one_mem, fstPerm_one q m⟩
          | mul x y _ _ ihx ihy =>
            obtain ⟨px, hpxD, rfl⟩ := ihx
            obtain ⟨py, hpyD, rfl⟩ := ihy
            exact ⟨px * py, D.mul_mem hpxD hpyD, fstPerm_mul (hstabD px hpxD) (hstabD py hpyD)⟩
          | inv x _ ihx =>
            obtain ⟨px, hpxD, rfl⟩ := ihx
            exact ⟨px⁻¹, D.inv_mem hpxD, fstPerm_inv (hstabD px hpxD)⟩
        have hcov_snd : ∀ a ∈ alternatingGroup (Fin m), ∃ p ∈ D, sndPerm q m p = a := by
          intro a ha
          rw [← halt] at ha
          unfold genGroup at ha
          induction ha using Subgroup.closure_induction with
          | mem x hx =>
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ⟨pairPerm p1' (altGen1 m), mem_genGroup_of_mem List.mem_cons_self, sndPerm_pairPerm _ _⟩
            · rcases List.mem_singleton.1 hx with rfl
              exact ⟨pairPerm p2' (altGen2 m),
                mem_genGroup_of_mem (List.mem_cons_of_mem _ List.mem_cons_self), sndPerm_pairPerm _ _⟩
          | one => exact ⟨1, D.one_mem, sndPerm_one q m⟩
          | mul x y _ _ ihx ihy =>
            obtain ⟨px, hpxD, rfl⟩ := ihx
            obtain ⟨py, hpyD, rfl⟩ := ihy
            exact ⟨px * py, D.mul_mem hpxD hpyD, sndPerm_mul (hstabD px hpxD) (hstabD py hpyD)⟩
          | inv x _ ihx =>
            obtain ⟨px, hpxD, rfl⟩ := ihx
            exact ⟨px⁻¹, D.inv_mem hpxD, sndPerm_inv (hstabD px hpxD)⟩
        have hfst_inQ : ∀ p ∈ D, fstPerm q m p ∈ genGroup qGens := by
          intro p hp
          unfold D genGroup at hp
          induction hp using Subgroup.closure_induction with
          | mem x hx =>
            rcases List.mem_cons.1 hx with rfl | hx
            · simpa [fstPerm_pairPerm] using hp1Q
            · rcases List.mem_singleton.1 hx with rfl
              simpa [fstPerm_pairPerm] using hp2Q
          | one => rw [fstPerm_one]; exact (genGroup qGens).one_mem
          | mul x y hxD hyD ihx ihy =>
            rw [fstPerm_mul (hstabD x hxD) (hstabD y hyD)]
            exact (genGroup qGens).mul_mem ihx ihy
          | inv x hxD ihx =>
            rw [fstPerm_inv (hstabD x hxD)]
            exact (genGroup qGens).inv_mem ihx
        have hsnd_inA : ∀ p ∈ D, sndPerm q m p ∈ alternatingGroup (Fin m) := by
          intro p hp
          unfold D genGroup at hp
          induction hp using Subgroup.closure_induction with
          | mem x hx =>
            rcases List.mem_cons.1 hx with rfl | hx
            · simpa [sndPerm_pairPerm] using altGen1_mem_alt hm
            · rcases List.mem_singleton.1 hx with rfl
              simpa [sndPerm_pairPerm] using altGen2_mem_alt hm
          | one => rw [sndPerm_one]; exact (alternatingGroup (Fin m)).one_mem
          | mul x y hxD hyD ihx ihy =>
            rw [sndPerm_mul (hstabD x hxD) (hstabD y hyD)]
            exact (alternatingGroup (Fin m)).mul_mem ihx ihy
          | inv x hxD ihx =>
            rw [sndPerm_inv (hstabD x hxD)]
            exact (alternatingGroup (Fin m)).inv_mem ihx
        let fstHom : D →* genGroup qGens :=
          { toFun := fun p => ⟨fstPerm q m p.1, hfst_inQ p.1 p.2⟩
            map_one' := Subtype.ext (fstPerm_one q m)
            map_mul' := fun x y => Subtype.ext (fstPerm_mul (hstabD x.1 x.2) (hstabD y.1 y.2)) }
        let sndHom : D →* alternatingGroup (Fin m) :=
          { toFun := fun p => ⟨sndPerm q m p.1, hsnd_inA p.1 p.2⟩
            map_one' := Subtype.ext (sndPerm_one q m)
            map_mul' := fun x y => Subtype.ext (sndPerm_mul (hstabD x.1 x.2) (hstabD y.1 y.2)) }
        have hfst_surj : Function.Surjective fstHom := by
          rintro ⟨g, hg⟩
          obtain ⟨p, hpD, rfl⟩ := hcov_fst g hg
          exact ⟨⟨p, hpD⟩, rfl⟩
        have hsnd_surj : Function.Surjective sndHom := by
          rintro ⟨a, ha⟩
          obtain ⟨p, hpD, rfl⟩ := hcov_snd a ha
          exact ⟨⟨p, hpD⟩, rfl⟩
        have hker_fst := surjective_card_eq_ker_bot fstHom hfst_surj hdo
        have hcardA : Nat.card (alternatingGroup (Fin m)) = ord := by
          have h2 := two_mul_card_alternatingGroup_fin (m := m) (by omega)
          omega
        have hker_snd := surjective_card_eq_ker_bot sndHom hsnd_surj (hdo.trans hcardA.symm)
        refine ⟨hm, rfl, hstab_gens, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hfst_map, h12_eq]
        · rw [hsnd_map, halt]
        · intro p hpD hfst1
          have hker : (⟨p, hpD⟩ : D) ∈ fstHom.ker := Subtype.ext hfst1
          rw [hker_fst, Subgroup.mem_bot] at hker
          have hp1 : p = 1 := congrArg Subtype.val hker
          rw [hp1, sndPerm_one]
        · intro p hpD hsnd1
          have hker : (⟨p, hpD⟩ : D) ∈ sndHom.ker := Subtype.ext hsnd1
          rw [hker_snd, Subgroup.mem_bot] at hker
          have hp1 : p = 1 := congrArg Subtype.val hker
          rw [hp1, fstPerm_one]
        · intro g hg
          obtain ⟨p, hpD, hpg⟩ := hcov_fst g hg
          refine ⟨sndPerm q m p, hsnd_inA p hpD, ?_⟩
          rwa [← hpg, pairPerm_fst_snd_eq (hstabD p hpD)]
    · simp at hres
  · simp at hres

theorem findAltIsoP_complete (O : GOracle) {q m cap : ℕ} (hm : 5 ≤ m)
    {qGens : List (Perm (Fin q))}
    (hcap : Nat.card (genGroup qGens) ≤ cap)
    (hiso : Nonempty (genGroup qGens ≃* alternatingGroup (Fin m))) :
    ((findAltIsoP q qGens m cap).run O).isSome = true := by
  obtain ⟨e⟩ := hiso
  have hm2 : 2 ≤ m := by omega
  have hcard_eq : Nat.card (genGroup qGens) = Nat.card (alternatingGroup (Fin m)) :=
    Nat.card_congr e.toEquiv
  have h2ord : 2 * Nat.card (genGroup qGens) = m.factorial := by
    rw [hcard_eq, two_mul_card_alternatingGroup_fin hm2]
  dsimp only [findAltIsoP]
  rw [dite_eq_left hm]
  simp only [Prog.run_bind, run_groupOrderP]
  rw [dite_eq_left ⟨h2ord, hcap⟩]
  rw [Prog.run_bind, run_foldlM]
  have hcap1 : 1 ≤ cap := by
    have hpos : 0 < Nat.card (genGroup qGens) := Nat.card_pos
    omega
  have helts := allGroupEltsP_spec O qGens hcap1 hcap
  let p1 : Perm (Fin q) := (e.symm ⟨altGen1 m, altGen1_mem_alt hm⟩).1
  let p2 : Perm (Fin q) := (e.symm ⟨altGen2 m, altGen2_mem_alt hm⟩).1
  have hp1_mem : p1 ∈ (allGroupEltsP q qGens cap).run O :=
    (helts.2.2.2 p1).2 (e.symm ⟨altGen1 m, altGen1_mem_alt hm⟩).2
  have hp2_mem : p2 ∈ (allGroupEltsP q qGens cap).run O :=
    (helts.2.2.2 p2).2 (e.symm ⟨altGen2 m, altGen2_mem_alt hm⟩).2
  have hmem_pairs : (p1, p2) ∈ ((allGroupEltsP q qGens cap).run O |>.flatMap fun x1 =>
      (allGroupEltsP q qGens cap).run O |>.map fun x2 => (x1, x2)) := by
    rw [List.mem_flatMap]
    exact ⟨p1, hp1_mem, List.mem_map.2 ⟨p2, hp2_mem, rfl⟩⟩
  have h12_eq : genGroup [p1, p2] = genGroup qGens := by
    apply le_antisymm
    · rw [genGroup_le_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl)
      · exact (e.symm _).2
      · exact (e.symm _).2
    · intro g hg
      have ha : (e ⟨g, hg⟩).1 ∈ genGroup [altGen1 m, altGen2 m] := by
        rw [genGroup_altGen_eq hm]
        exact (e ⟨g, hg⟩).2
      have hin : ∀ a : Perm (Fin m), ∀ haA : a ∈ alternatingGroup (Fin m),
          (e.symm ⟨a, haA⟩).1 ∈ genGroup [p1, p2] := by
        intro a haA
        rw [← genGroup_altGen_eq hm] at haA
        unfold genGroup at haA
        induction haA using Subgroup.closure_induction with
        | mem x hx =>
          rcases List.mem_cons.1 hx with rfl | hx
          · exact mem_genGroup_of_mem List.mem_cons_self
          · rcases List.mem_singleton.1 hx with rfl
            exact mem_genGroup_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
        | one =>
          have h1 : (⟨1, (alternatingGroup (Fin m)).one_mem⟩ : alternatingGroup (Fin m)) = 1 := rfl
          simp [h1, (genGroup [p1, p2]).one_mem]
        | mul x y hxA hyA ihx ihy =>
          have hxA' : x ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
          have hyA' : y ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
          have hmul : (⟨x * y, (alternatingGroup (Fin m)).mul_mem hxA' hyA'⟩ : alternatingGroup (Fin m)) =
              ⟨x, hxA'⟩ * ⟨y, hyA'⟩ := rfl
          rw [hmul, map_mul]
          exact (genGroup [p1, p2]).mul_mem (ihx hxA') (ihy hyA')
        | inv x hxA ihx =>
          have hxA' : x ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
          have hinv : (⟨x⁻¹, (alternatingGroup (Fin m)).inv_mem hxA'⟩ : alternatingGroup (Fin m)) =
              (⟨x, hxA'⟩ : alternatingGroup (Fin m))⁻¹ := rfl
          rw [hinv, map_inv]
          exact (genGroup [p1, p2]).inv_mem (ihx hxA')
      have heq := hin (e ⟨g, hg⟩).1 (e ⟨g, hg⟩).2
      simpa using heq
  let dGens := [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]
  have hd_mem : ∀ x : Perm (Fin q), ∀ hx : x ∈ genGroup qGens,
      pairPerm x (e ⟨x, hx⟩).1 ∈ genGroup dGens := by
    intro x hx
    have hin : ∀ a : Perm (Fin m), ∀ haA : a ∈ alternatingGroup (Fin m),
        pairPerm (e.symm ⟨a, haA⟩).1 a ∈ genGroup dGens := by
      intro a haA
      rw [← genGroup_altGen_eq hm] at haA
      unfold genGroup at haA
      induction haA using Subgroup.closure_induction with
      | mem z hz =>
        rcases List.mem_cons.1 hz with rfl | hz
        · exact mem_genGroup_of_mem List.mem_cons_self
        · rcases List.mem_singleton.1 hz with rfl
          exact mem_genGroup_of_mem (List.mem_cons_of_mem _ List.mem_cons_self)
      | one =>
        have h1 : (⟨1, (alternatingGroup (Fin m)).one_mem⟩ : alternatingGroup (Fin m)) = 1 := rfl
        simp [h1, pairPerm_one, (genGroup dGens).one_mem]
      | mul z₁ z₂ hz₁ hz₂ ih₁ ih₂ =>
        have hz₁' : z₁ ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
        have hz₂' : z₂ ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
        have hmul : (⟨z₁ * z₂, (alternatingGroup (Fin m)).mul_mem hz₁' hz₂'⟩ : alternatingGroup (Fin m)) =
            ⟨z₁, hz₁'⟩ * ⟨z₂, hz₂'⟩ := rfl
        rw [hmul, map_mul]
        change pairPerm ((e.symm ⟨z₁, hz₁'⟩).1 * (e.symm ⟨z₂, hz₂'⟩).1) (z₁ * z₂) ∈ genGroup dGens
        rw [pairPerm_mul]
        exact (genGroup dGens).mul_mem (ih₁ hz₁') (ih₂ hz₂')
      | inv z hz ih =>
        have hz' : z ∈ alternatingGroup (Fin m) := by rwa [← genGroup_altGen_eq hm]
        have hinv : (⟨z⁻¹, (alternatingGroup (Fin m)).inv_mem hz'⟩ : alternatingGroup (Fin m)) =
            (⟨z, hz'⟩ : alternatingGroup (Fin m))⁻¹ := rfl
        rw [hinv, map_inv]
        change pairPerm ((e.symm ⟨z, hz'⟩).1⁻¹) z⁻¹ ∈ genGroup dGens
        rw [pairPerm_inv]
        exact (genGroup dGens).inv_mem (ih hz')
    simpa using hin (e ⟨x, hx⟩).1 (e ⟨x, hx⟩).2
  have hd_graph : ∀ p ∈ genGroup dGens,
      ∃ x : Perm (Fin q), ∃ hx : x ∈ genGroup qGens, p = pairPerm x (e ⟨x, hx⟩).1 := by
    intro p hp
    unfold genGroup at hp
    induction hp using Subgroup.closure_induction with
    | mem z hz =>
      rcases List.mem_cons.1 hz with rfl | hz
      · refine ⟨p1, (e.symm _).2, ?_⟩
        simp [p1]
      · rcases List.mem_singleton.1 hz with rfl
        refine ⟨p2, (e.symm _).2, ?_⟩
        simp [p2]
    | one =>
      refine ⟨1, (genGroup qGens).one_mem, ?_⟩
      have h1 : (⟨1, (genGroup qGens).one_mem⟩ : genGroup qGens) = 1 := rfl
      simp [h1, pairPerm_one]
    | mul z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁, rfl⟩ := ih₁
      obtain ⟨x₂, hx₂, rfl⟩ := ih₂
      refine ⟨x₁ * x₂, (genGroup qGens).mul_mem hx₁ hx₂, ?_⟩
      have hmul : (⟨x₁ * x₂, (genGroup qGens).mul_mem hx₁ hx₂⟩ : genGroup qGens) =
          ⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩ := rfl
      rw [hmul, map_mul]
      change pairPerm x₁ (e ⟨x₁, hx₁⟩).1 * pairPerm x₂ (e ⟨x₂, hx₂⟩).1 =
        pairPerm (x₁ * x₂) ((e ⟨x₁, hx₁⟩).1 * (e ⟨x₂, hx₂⟩).1)
      exact (pairPerm_mul _ _ _ _).symm
    | inv z _ ih =>
      obtain ⟨x, hx, rfl⟩ := ih
      refine ⟨x⁻¹, (genGroup qGens).inv_mem hx, ?_⟩
      have hinv : (⟨x⁻¹, (genGroup qGens).inv_mem hx⟩ : genGroup qGens) = (⟨x, hx⟩ : genGroup qGens)⁻¹ := rfl
      rw [hinv, map_inv]
      change (pairPerm x (e ⟨x, hx⟩).1)⁻¹ = pairPerm x⁻¹ (e ⟨x, hx⟩).1⁻¹
      exact (pairPerm_inv _ _).symm
  have hd_card : Nat.card (genGroup dGens) = Nat.card (genGroup qGens) := by
    refine Nat.card_congr ?_
    refine
      { toFun := fun p => ⟨fstPerm q m p.1, ?_⟩
        invFun := fun g => ⟨pairPerm g.1 (e g).1, hd_mem g.1 g.2⟩
        left_inv := fun p => Subtype.ext ?_
        right_inv := fun g => Subtype.ext (fstPerm_pairPerm _ _) }
    · obtain ⟨x, hx, hpx⟩ := hd_graph p.1 p.2
      rw [hpx, fstPerm_pairPerm]
      exact hx
    · obtain ⟨x, hx, heq⟩ := hd_graph p.1 p.2
      have hfst : fstPerm q m p.1 = x := by rw [heq, fstPerm_pairPerm]
      have hsub : (⟨fstPerm q m p.1, by rw [hfst]; exact hx⟩ : genGroup qGens) = ⟨x, hx⟩ :=
        Subtype.ext hfst
      exact (congrArg (fun g : genGroup qGens => pairPerm g.1 (e g).1) hsub).trans heq.symm
  let step : Perm (Fin q) × Perm (Fin q) → Option (List (Perm (Fin (q + m)))) :=
    fun (x1, x2) =>
      if Nat.card (genGroup [x1, x2]) ≠ Nat.card (genGroup qGens) then none
      else
        let dg := [pairPerm x1 (altGen1 m), pairPerm x2 (altGen2 m)]
        if Nat.card (genGroup dg) = Nat.card (genGroup qGens) then some dg else none
  have hstep_run : ∀ (s : Option (List (Perm (Fin (q + m))))) (x : Perm (Fin q) × Perm (Fin q)),
      Prog.run O (match s with
        | some res => pure (some res)
        | none => do
          let q1Ord ← groupOrderP q [x.1, x.2]
          if q1Ord ≠ Nat.card (genGroup qGens) then pure none
          else do
            let dOrd ← groupOrderP (q + m) [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]
            if dOrd = Nat.card (genGroup qGens) then pure (some [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)])
            else pure none) =
      Option.elim s (step x) some := by
    intro s x
    cases s with
    | some r => simp
    | none =>
      simp only [Option.elim, step, Prog.run_bind, run_groupOrderP]
      by_cases hq1 : Nat.card (genGroup [x.1, x.2]) ≠ Nat.card (genGroup qGens)
      · rw [ite_eq_left hq1, ite_eq_left hq1, Prog.run_pure']
      · rw [ite_eq_right hq1, ite_eq_right hq1, Prog.run_bind, run_groupOrderP]
        by_cases hdo : Nat.card (genGroup [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]) =
            Nat.card (genGroup qGens)
        · rw [ite_eq_left hdo, ite_eq_left hdo, Prog.run_pure']
        · rw [ite_eq_right hdo, ite_eq_right hdo, Prog.run_pure']
  let pairs : List (Perm (Fin q) × Perm (Fin q)) :=
    (Prog.run O (allGroupEltsP q qGens cap)).flatMap fun p1 =>
      (Prog.run O (allGroupEltsP q qGens cap)).map fun p2 => (p1, p2)
  have hfold_is : (List.foldl (fun acc x => Option.elim acc (step x) some)
      none pairs).isSome = true := by
    refine foldl_option_step_isSome step pairs (p1, p2) hmem_pairs (b := dGens) ?_
    dsimp only [step]
    rw [ite_eq_right (by rw [h12_eq]; exact not_not.2 rfl), ite_eq_left hd_card]
  have hcongr : ∀ (l : List (Perm (Fin q) × Perm (Fin q))) (init : Option (List (Perm (Fin (q + m))))),
      l.foldl (fun s x => Prog.run O (match s with
        | some res => pure (some res)
        | none => do
          let q1Ord ← groupOrderP q [x.1, x.2]
          if q1Ord ≠ Nat.card (genGroup qGens) then pure none
          else do
            let dOrd ← groupOrderP (q + m) [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)]
            if dOrd = Nat.card (genGroup qGens) then pure (some [pairPerm x.1 (altGen1 m), pairPerm x.2 (altGen2 m)])
            else pure none)) init =
      l.foldl (fun acc x => Option.elim acc (step x) some) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a l ih => intro init; rw [List.foldl_cons, List.foldl_cons, hstep_run, ih]
  rw [hcongr pairs none]
  exact hfold_is

theorem cost_findAltIsoP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (q : ℕ) (qGens : List (Perm (Fin q))) (m cap : ℕ),
      (findAltIsoP q qGens m cap).cost O ≤ K * (cap + q + m + qGens.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ka, hKa⟩ := cost_allGroupEltsP hO
  let F : ℕ → ℕ := fun X =>
    Ko * (X + 2) ^ Ko + (Ka * (X + 2) ^ Ka +
      (X + 2) * (X + 2) * (Ko * (X + 2) ^ Ko + Ko * (2 * (X + 2)) ^ Ko))
  have hF : PolyB F :=
    polyB_add (polyB_mul (polyB_const Ko) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ko))
      (polyB_add (polyB_mul (polyB_const Ka) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ka))
        (polyB_mul (polyB_mul (polyB_add polyB_id (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))
          (polyB_add (polyB_mul (polyB_const Ko) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ko))
            (polyB_mul (polyB_const Ko)
              (polyB_pow (polyB_mul (polyB_const 2) (polyB_add polyB_id (polyB_const 2))) Ko)))))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun q qGens m cap => ?_⟩
  set N0 := cap + q + m + qGens.length
  set N := N0 + 2
  have hN1 : 1 ≤ N := by omega
  dsimp only [findAltIsoP]
  split_ifs with hm
  · simp only [Prog.cost_bind, run_groupOrderP]
    by_cases hord : 2 * Nat.card (genGroup qGens) = m.factorial ∧ Nat.card (genGroup qGens) ≤ cap
    · rw [dite_eq_left hord]
      simp only [Prog.cost_bind]
      have h1 : (groupOrderP q qGens).cost O ≤ Ko * N ^ Ko :=
        (hKo q qGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have h2 : (allGroupEltsP q qGens cap).cost O ≤ Ka * N ^ Ka :=
        (hKa q qGens cap).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      have hord_pos : 0 < Nat.card (genGroup qGens) := Nat.card_pos
      have helts := allGroupEltsP_spec O qGens (by omega) hord.2
      have hlen_elts : ((allGroupEltsP q qGens cap).run O).length ≤ N := by
        have := helts.2.2.1; omega
      let body : Option (List (Perm (Fin (q + m)))) → Perm (Fin q) × Perm (Fin q) →
          GProg (Option (List (Perm (Fin (q + m))))) := fun acc (p1, p2) =>
        match acc with
        | some res => pure (some res)
        | none => do
          let q1Ord ← groupOrderP q [p1, p2]
          if q1Ord ≠ Nat.card (genGroup qGens) then pure none
          else
            let dGens := [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]
            let dOrd ← groupOrderP (q + m) dGens
            if dOrd = Nat.card (genGroup qGens) then pure (some dGens) else pure none
      have hbody : ∀ (acc : Option (List (Perm (Fin (q + m))))) (pr : Perm (Fin q) × Perm (Fin q)),
          pr ∈ ((allGroupEltsP q qGens cap).run O |>.flatMap fun p1 =>
            (allGroupEltsP q qGens cap).run O |>.map fun p2 => (p1, p2)) →
          (body acc pr).cost O ≤ Ko * N ^ Ko + Ko * (2 * N) ^ Ko := by
        intro acc pr _
        cases acc with
        | some res => simp [body]
        | none =>
          rcases pr with ⟨p1, p2⟩
          simp only [body, Prog.cost_bind, run_groupOrderP]
          have ha : (groupOrderP q [p1, p2]).cost O ≤ Ko * N ^ Ko :=
            (hKo q [p1, p2]).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _))
          have hb : (if Nat.card (genGroup [p1, p2]) ≠ Nat.card (genGroup qGens) then pure none
              else do
                let dOrd ← groupOrderP (q + m) [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]
                if dOrd = Nat.card (genGroup qGens) then
                  pure (some [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)])
                else pure none).cost O ≤ Ko * (2 * N) ^ Ko := by
            split_ifs
            · simp
            · simp only [Prog.cost_bind, run_groupOrderP]
              have hlen_dg : ([pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)] :
                  List (Perm (Fin (q + m)))).length = 2 := rfl
              have hc : (groupOrderP (q + m)
                  [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]).cost O ≤ Ko * (2 * N) ^ Ko :=
                (hKo (q + m) [pairPerm p1 (altGen1 m), pairPerm p2 (altGen2 m)]).trans
                  (Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left (by rw [hlen_dg]; omega) Ko))
              split_ifs <;> simp <;> exact hc
          exact Nat.add_le_add ha hb
      have hfold := Prog.cost_foldlM_le O body _ none hbody
      have hplen : ((allGroupEltsP q qGens cap).run O |>.flatMap fun p1 =>
          (allGroupEltsP q qGens cap).run O |>.map fun p2 => (p1, p2)).length ≤ N * N := by
        have hlen_aux : ∀ l₁ l₂ : List (Perm (Fin q)),
            (l₁.flatMap fun p1 => l₂.map fun p2 => (p1, p2)).length = l₁.length * l₂.length := by
          intro l₁ l₂
          induction l₁ with
          | nil => simp
          | cons a l₁ ih => simp [ih, List.length_map, List.length_append]; ring
        rw [hlen_aux]
        exact Nat.mul_le_mul hlen_elts hlen_elts
      have h3 := hfold.trans (Nat.mul_le_mul_right _ hplen)
      exact (Nat.add_le_add h1 (Nat.add_le_add h2 h3)).trans (hK N0)
    · rw [dite_eq_right hord]
      simp only [Prog.cost_pure', add_zero]
      exact ((hKo q qGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))).trans
        ((by dsimp only [F, N, N0]; omega : Ko * N ^ Ko ≤ F N0).trans (hK N0))
  · simp only [Prog.cost_pure']; omega

end FindAltIso

end GaloisGroups.E2E.Primitive.SimpleQuotients

import GaloisGroups.E2E.Primitive.CartProdCore.CoordTowerBase

set_option autoImplicit false

/-!
# Coordinate-Field Tower & Intra-Block Orbit Recovery (`CartProdCore.CoordTower`)

Re-exports `CartProdCore.CoordTowerBase` (`CoordTowerData`, `buildCoordTowerBaseP`) and adds:
1. Filtered resolvent-orbit engine (`resFactorOrbitsP`, `filterFinOrbs`, `firstSomeOrbitsFilterP`).
2. Intra-block coordinate-tuple and root-anchored orbit recovery (`paCoordTupleOrbP`,
   `paAnchoredPointOrbP`, `IntraBlockOrbData`, `paIntraBlockOrbP`).
-/

namespace GaloisGroups.E2E.Primitive.CartProdCore

open Polynomial Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ## Section 1: Computable Definitions -/

section ComputableDefs

/-- Orbit partition of `Fin N` from `resFactorWithOrbitsP`. -/
def resFactorOrbitsP (H : ℤ[X]) (b : List (ℚ × ℚ)) (N : ℕ) : GProg (List (List (Fin N))) := do
  let res ← resFactorWithOrbitsP H b N
  pure (res.map Prod.snd)

/-- Filter index orbits through `elem`, `keep`, `proj`, discarding empty lists. -/
def filterFinOrbs {N : ℕ} {α β : Type} (elem : Fin N → α) (keep : α → Bool) (proj : α → β)
    (orbs : List (List (Fin N))) : List (List β) :=
  (orbs.map fun B => B.filterMap fun idx =>
    let a := elem idx; if keep a then some (proj a) else none).filter fun l => !l.isEmpty

/-- Shared resolvent-search + factor-orbit extraction + fiber-filtering engine.
Uncharged local steps: filtering orbits (charged via `stepsLinP`). -/
def firstSomeOrbitsFilterP {α γ β : Type} (f : ℤ[X]) (a : List (ℚ × ℚ)) (N stepBudget : ℕ)
    (cands : List α) (E : α → Fin N → SLP f.natDegree)
    (elem : Fin N → γ) (keep : γ → Bool) (proj : γ → β) : GProg (Option (List (List β))) := do
  match ← firstSomeLabResP f a N stepBudget cands E with
  | none => pure none
  | some (_, R, b) => do
    let orbs ← resFactorOrbitsP R b N
    stepsLinP ((orbs.map List.length).sum + orbs.length + 1)
    pure (some (filterFinOrbs elem keep proj orbs))

def coordTupleEnum (l m k : ℕ) : List (Fin l × (Fin k ↪ Fin m)) :=
  (List.finRange l).flatMap fun c => (Core.tupleList k m).map fun p => (c, p)

def coordTupleE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (k lam : ℕ)
    (cp : Fin cand.l × (Fin k ↪ Fin cand.m)) : SExpr n :=
  SExpr.sumE ((List.finRange k).map fun j =>
    SExpr.mul (.const ((lam : ℤ) ^ j.1)) (coordFiberE cand c₀ cp.1 (cp.2 j)))

def coordTupleSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (k lam : ℕ)
    (cp : Fin cand.l × (Fin k ↪ Fin cand.m)) : SLP n :=
  (coordTupleE cand c₀ k lam cp).toSLP

/-- Compute `H_c`-orbits on `Fin k ↪ Fin cand.m` (for fixed `k ≥ 1`) given a separating `c₀`. -/
def paCoordTupleOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (c : Fin cand.l) (k : ℕ) : GProg (Option (List (List (Fin k ↪ Fin cand.m)))) :=
  let Ω := coordTupleEnum cand.l cand.m k
  firstSomeOrbitsFilterP f a Ω.length (Ω.length * (k + 1) * (f.natDegree + 1) + 1)
    ((List.range (Ω.length ^ 2 * k + 1)).map fun r : ℕ => r + 1)
    (fun lam idx => coordTupleSLP cand c₀ k lam (Ω.get idx))
    Ω.get (fun cp => decide (cp.1 = c)) Prod.snd

def coordAnchEnum {n : ℕ} (cand : CartProdCand n) :
    Fin (n * (cand.l * cand.m)) ≃ Fin n × (Fin cand.l × Fin cand.m) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) (coordBlockEnum cand))

def coordAnchE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ)
    (zq : Fin n × (Fin cand.l × Fin cand.m)) : SExpr n :=
  SExpr.add (.var zq.1) (SExpr.mul (.const (lam : ℤ)) (coordFiberE cand c₀ zq.2.1 zq.2.2))

def coordAnchSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ)
    (zq : Fin n × (Fin cand.l × Fin cand.m)) : SLP n :=
  (coordAnchE cand c₀ lam zq).toSLP

/-- Compute orbits on `Fin cand.m` of `(G_{z₀} ∩ G_{B_c})|_{Fin m}`. -/
def paAnchoredPointOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (c : Fin cand.l) (z₀ : Fin f.natDegree) : GProg (Option (List (List (Fin cand.m)))) :=
  let N := f.natDegree * (cand.l * cand.m)
  firstSomeOrbitsFilterP f a N (N * (f.natDegree + 1) + 1)
    ((List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1)
    (fun lam idx => coordAnchSLP cand c₀ lam (coordAnchEnum cand idx))
    (coordAnchEnum cand) (fun zq => decide (zq.1 = z₀ ∧ zq.2.1 = c)) (fun zq => zq.2.2)

/-- Complete intra-block orbit recovery data on coordinate `c` anchored at `z₀`. -/
structure IntraBlockOrbData (n : ℕ) (cand : CartProdCand n) (c : Fin cand.l) (z₀ : Fin n) where
  c₀ : ℤ
  pointOrbs : List (List (Fin cand.m))
  pairOrbs : List (List (Fin 2 ↪ Fin cand.m))
  orbitalGraphs : List GraphData
  pointStabOrbs : List (List (Fin cand.m))
  anchoredPointOrbs : List (List (Fin cand.m))

/-- **Intra-block coordinate-tuple orbit recovery (`paIntraBlockOrbP`).**
Uncharged local steps: mapping point orbits, filtering stabilizer orbits, and building
`symOrbitalGraph` (charged via `stepsLinP`). -/
def paIntraBlockOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree)
    (c : Fin cand.l) (z₀ : Fin f.natDegree) :
    GProg (Option (IntraBlockOrbData f.natDegree cand c z₀)) := do
  match ← findFiberResP f a cand with
  | none => pure none
  | some (c₀, _, _) =>
    match ← paCoordTupleOrbP f a cand c₀ c 1 with
    | none => pure none
    | some pt1Orbs =>
      match ← paCoordTupleOrbP f a cand c₀ c 2 with
      | none => pure none
      | some pairOrbs => do
        let x₀ : Fin cand.m := cand.coord z₀ c
        let reps := pairOrbs.filterMap List.head?
        stepsLinP (reps.length * (cand.m * cand.m + 1) + (pairOrbs.map List.length).sum +
          pairOrbs.length + (pt1Orbs.map List.length).sum + pt1Orbs.length + 1)
        let pointOrbs := pt1Orbs.map fun B => B.map fun e => e 0
        let orbitalGraphs := reps.map (symOrbitalGraph pairOrbs)
        let stabRest := (pairOrbs.map fun B => B.filterMap fun p =>
          if p 0 = x₀ then some (p 1) else none).filter fun B => !B.isEmpty
        match ← paAnchoredPointOrbP f a cand c₀ c z₀ with
        | none => pure none
        | some anchoredPointOrbs =>
          pure (some ⟨c₀, pointOrbs, pairOrbs, orbitalGraphs, [x₀] :: stabRest, anchoredPointOrbs⟩)

section ComputabilityChecks
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.resFactorOrbitsP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.filterFinOrbs
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.firstSomeOrbitsFilterP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordTupleEnum
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordTupleE
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordTupleSLP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.paCoordTupleOrbP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordAnchEnum
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordAnchE
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.coordAnchSLP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.paAnchoredPointOrbP
#assert_computable GaloisGroups.E2E.Primitive.CartProdCore.paIntraBlockOrbP
end ComputabilityChecks

end ComputableDefs

/-! ## Section 2: Filtered Orbit Engine & Intra-Block Orbit Proofs -/

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section FilteredOrbitEngine

variable {O : GOracle}

/-- Root-anchored component stabilizer `(G_{z₀} ∩ G_{B_c})|_{Fin m} ≤ Sym(Fin m)`. -/
def coordAnchoredGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c : Fin cand.l) (z₀ : Fin n) : Subgroup (Perm (Fin cand.m)) where
  carrier := {σ | ∃ w : Wr cand.m cand.l,
    cand.wrToPerm w ∈ G ∧ cand.wrToPerm w z₀ = z₀ ∧ w.right c = c ∧ w.left c = σ}
  one_mem' := ⟨1, by simp [G.one_mem]⟩
  mul_mem' := by
    rintro _ _ ⟨w₁, hG₁, hz₁, hc₁, rfl⟩ ⟨w₂, hG₂, hz₂, hc₂, rfl⟩
    refine ⟨w₁ * w₂, by rw [map_mul]; exact G.mul_mem hG₁ hG₂,
      by rw [map_mul, Perm.mul_apply, hz₂, hz₁], by simp [hc₁, hc₂], ?_⟩
    have hinv : w₁.right⁻¹ c = c := Perm.inv_eq_iff_eq.2 hc₁.symm
    ext x; simp [Wr.mul_left_apply, hinv]
  inv_mem' := by
    rintro _ ⟨w, hG, hz, hc, rfl⟩
    have hrc : w⁻¹.right c = c := by rw [SemidirectProduct.inv_right, Perm.inv_eq_iff_eq]; exact hc.symm
    have hmul1 : (w⁻¹ * w).left c = 1 := by rw [inv_mul_cancel]; rfl
    rw [Wr.mul_left_apply, SemidirectProduct.inv_right, inv_inv, hc] at hmul1
    refine ⟨w⁻¹, by rw [map_inv]; exact G.inv_mem hG,
      by rw [map_inv, Perm.inv_eq_iff_eq]; exact hz.symm, hrc, eq_inv_of_mul_eq_one_left hmul1⟩

theorem mem_coordAnchoredGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n)))
    (c : Fin cand.l) (z₀ : Fin n) (σ : Perm (Fin cand.m)) :
    σ ∈ coordAnchoredGroup cand G c z₀ ↔
      ∃ w : Wr cand.m cand.l,
        cand.wrToPerm w ∈ G ∧ cand.wrToPerm w z₀ = z₀ ∧ w.right c = c ∧ w.left c = σ := Iff.rfl

theorem lin_sep_exists {α : Type*} [DecidableEq α] (Ω : List α) (k : ℕ) (v : α → Fin k → ℂ)
    (hsep : ∀ a ∈ Ω, ∀ b ∈ Ω, a ≠ b → ∃ j : Fin k, v a j ≠ v b j) :
    ∃ lam ∈ (List.range (Ω.length ^ 2 * k + 1)).map (fun r : ℕ => r + 1),
      ∀ a ∈ Ω, ∀ b ∈ Ω,
        (∑ j : Fin k, (lam : ℂ) ^ j.1 * v a j) = (∑ j : Fin k, (lam : ℂ) ^ j.1 * v b j) → a = b := by
  classical
  let pairs := (Ω.flatMap fun a => Ω.map fun b => (a, b)).filter fun p => decide (p.1 ≠ p.2)
  let polyOf : α × α → ℂ[X] := fun p => ∑ j : Fin k, C (v p.1 j - v p.2 j) * X ^ j.1
  have hne0 : ∀ p ∈ pairs, polyOf p ≠ 0 := by
    intro p hp h0
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hp
    obtain ⟨⟨a, ha, b, hb, rfl⟩, hne⟩ := hp; obtain ⟨j₀, hj₀⟩ := hsep a ha b hb hne
    have hc := congrArg (fun q : ℂ[X] => q.coeff j₀.1) h0
    simp only [polyOf, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · rw [Polynomial.coeff_C_mul_X_pow] at hc; simp only [↓reduceIte] at hc; exact hj₀ (sub_eq_zero.1 hc)
    · intro j _ hj; rw [Polynomial.coeff_C_mul_X_pow]; exact ite_eq_right (fun h => absurd (Fin.ext h.symm) hj)
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  let bad : Finset ℂ := pairs.toFinset.biUnion fun p => (polyOf p).roots.toFinset
  have hbad : bad.card ≤ Ω.length ^ 2 * k := by
    have hdeg : ∀ p ∈ pairs, (polyOf p).natDegree ≤ k := fun p _ =>
      (natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt j.2))
    calc bad.card ≤ ∑ p ∈ pairs.toFinset, ((polyOf p).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs.toFinset, k := Finset.sum_le_sum fun p hp =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg p (List.mem_toFinset.1 hp)))
      _ = pairs.toFinset.card * k := by simp
      _ ≤ pairs.length * k := Nat.mul_le_mul_right k (List.toFinset_card_le _)
      _ ≤ (Ω.length * Ω.length) * k := Nat.mul_le_mul_right k ((List.length_filter_le _ _).trans (by simp [List.length_flatMap]))
      _ = Ω.length ^ 2 * k := by ring
  obtain ⟨lam, hlam, hlam_bad⟩ := exists_nat_not_mem_finset _ bad hbad
  refine ⟨lam, hlam, fun a ha b hb heq => ?_⟩
  by_contra hne
  have hmem : (a, b) ∈ pairs := by
    simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨a, ha, b, hb, rfl⟩, hne⟩
  have hroot : (lam : ℂ) ∈ (polyOf (a, b)).roots := by
    rw [mem_roots (hne0 _ hmem), IsRoot]
    change evalRingHom (lam : ℂ) (∑ j : Fin k, C (v a j - v b j) * X ^ j.1) = 0; rw [map_sum]
    have : ∑ j : Fin k, (v a j - v b j) * (lam : ℂ) ^ j.1 =
        (∑ j : Fin k, (lam : ℂ) ^ j.1 * v a j) - ∑ j : Fin k, (lam : ℂ) ^ j.1 * v b j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [this, heq]
  exact hlam_bad (Finset.mem_biUnion.2 ⟨(a, b), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)

theorem resFactorOrbitsP_spec (hO : Level0Spec O)
    {f : ℤ[X]} {ℓ : Labelling f} {N : ℕ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (E : Fin N → SLP f.natDegree) (act : Perm (Fin f.natDegree) → Fin N → Fin N)
    (heq : Core.Equivariant ℓ act fun j => (E j).toMvPolynomial)
    (hinj : Function.Injective fun j : Fin N => slpVal ℓ (E j))
    (hH : H.map (Int.castRingHom ℂ) = ∏ j : Fin N, (X - C (slpVal ℓ (E j))))
    (hb : ApproxLabels b fun j : Fin N => slpVal ℓ (E j)) :
    let orbs := (resFactorOrbitsP H b N).run O
    (∀ B ∈ orbs, B.Nodup) ∧ (∀ x : Fin N, ∃ B ∈ orbs, x ∈ B) ∧
    (∀ B ∈ orbs, ∀ x ∈ B, ∀ y : Fin N, y ∈ B ↔ ∃ π ∈ GalLab f ℓ, act π x = y) := by
  obtain ⟨h1, h2, -, h4⟩ := resFactorWithOrbitsP_spec hO E act heq hinj hH hb
  have hrun : (resFactorOrbitsP H b N).run O = ((resFactorWithOrbitsP H b N).run O).map Prod.snd := by
    simp [resFactorOrbitsP]
  refine ⟨fun B hB => ?_, fun x => ?_, fun B hB x hx y => ?_⟩
  · rw [hrun] at hB; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB; exact (h1 p hp).2.2.2.1
  · obtain ⟨p, hp, hxp⟩ := h2 x; exact ⟨p.2, hrun ▸ List.mem_map.2 ⟨p, hp, rfl⟩, hxp⟩
  · rw [hrun] at hB; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hB; exact h4 p hp x hx y

theorem filterFinOrbs_spec {N : ℕ} {α β : Type} {elem : Fin N → α} {keep : α → Bool} {proj : α → β}
    {orbs : List (List (Fin N))} {Rel : α → α → Prop} {Relβ : β → β → Prop}
    (hNd : ∀ B ∈ orbs, B.Nodup) (hCov : ∀ i : Fin N, ∃ B ∈ orbs, i ∈ B)
    (hMem : ∀ B ∈ orbs, ∀ i ∈ B, ∀ j : Fin N, j ∈ B ↔ Rel (elem i) (elem j))
    (hFiber : ∀ b : β, ∃ i : Fin N, keep (elem i) = true ∧ proj (elem i) = b)
    (hProjInj : ∀ i j : Fin N, keep (elem i) = true → keep (elem j) = true → proj (elem i) = proj (elem j) → i = j)
    (hRelIff : ∀ i j : Fin N, keep (elem i) = true → keep (elem j) = true →
      (Rel (elem i) (elem j) ↔ Relβ (proj (elem i)) (proj (elem j)))) :
    let res := filterFinOrbs elem keep proj orbs
    (∀ o ∈ res, o ≠ [] ∧ o.Nodup) ∧ (∀ b : β, ∃ o ∈ res, b ∈ o) ∧
    (∀ b₁ b₂ : β, (∃ o ∈ res, b₁ ∈ o ∧ b₂ ∈ o) ↔ Relβ b₁ b₂) := by
  let fMap : Fin N → Option β := fun idx => if keep (elem idx) then some (proj (elem idx)) else none
  have hf : ∀ i b, fMap i = some b ↔ keep (elem i) = true ∧ proj (elem i) = b := fun i b => by
    dsimp only [fMap]; cases keep (elem i) <;> simp
  refine ⟨fun o ho => ?_, fun b => ?_, fun b₁ b₂ => ⟨?_, ?_⟩⟩
  · obtain ⟨hm, hne⟩ := List.mem_filter.1 ho; obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hm
    exact ⟨fun h => by rw [h] at hne; simp at hne,
      (hNd B hB).filterMap fun i j b hi hj =>
        hProjInj i j ((hf i b).1 hi).1 ((hf j b).1 hj).1 (((hf i b).1 hi).2.trans ((hf j b).1 hj).2.symm)⟩
  · obtain ⟨i, hki, hpi⟩ := hFiber b; obtain ⟨B, hB, hiB⟩ := hCov i
    have hb : b ∈ B.filterMap fMap := List.mem_filterMap.2 ⟨i, hiB, (hf i b).2 ⟨hki, hpi⟩⟩
    exact ⟨B.filterMap fMap, List.mem_filter.2 ⟨List.mem_map.2 ⟨B, hB, rfl⟩,
      by cases h : B.filterMap fMap with | nil => rw [h] at hb; cases hb | cons _ _ => rfl⟩, hb⟩
  · rintro ⟨o, ho, hb₁, hb₂⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.1 (List.mem_filter.1 ho).1
    obtain ⟨i, hiB, hi⟩ := List.mem_filterMap.1 hb₁; obtain ⟨j, hjB, hj⟩ := List.mem_filterMap.1 hb₂
    rw [← ((hf i b₁).1 hi).2, ← ((hf j b₂).1 hj).2]
    exact (hRelIff i j ((hf i b₁).1 hi).1 ((hf j b₂).1 hj).1).1 ((hMem B hB i hiB j).1 hjB)
  · intro hrel
    obtain ⟨i, hki, hpi⟩ := hFiber b₁; obtain ⟨j, hkj, hpj⟩ := hFiber b₂; obtain ⟨B, hB, hiB⟩ := hCov i
    have hjB : j ∈ B := (hMem B hB i hiB j).2 ((hRelIff i j hki hkj).2 (by rw [hpi, hpj]; exact hrel))
    have hb₁ : b₁ ∈ B.filterMap fMap := List.mem_filterMap.2 ⟨i, hiB, (hf i b₁).2 ⟨hki, hpi⟩⟩
    have hb₂ : b₂ ∈ B.filterMap fMap := List.mem_filterMap.2 ⟨j, hjB, (hf j b₂).2 ⟨hkj, hpj⟩⟩
    exact ⟨B.filterMap fMap, List.mem_filter.2 ⟨List.mem_map.2 ⟨B, hB, rfl⟩,
      by cases h : B.filterMap fMap with | nil => rw [h] at hb₁; cases hb₁ | cons _ _ => rfl⟩, hb₁, hb₂⟩

theorem firstSomeOrbitsFilterP_sound (hO : Level0Spec O) {α γ β : Type}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {N stepBudget : ℕ} {cands : List α} {E : α → Fin N → SLP f.natDegree}
    {elem : Fin N → γ} {keep : γ → Bool} {proj : γ → β}
    {act : Perm (Fin f.natDegree) → Fin N → Fin N} {Rel : γ → γ → Prop} {Relβ : β → β → Prop}
    (hstab : ∀ x ∈ cands, ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((E x j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E x j))
    (heq : ∀ x ∈ cands, Core.Equivariant ℓ act fun j => (E x j).toMvPolynomial)
    (hActRel : ∀ i j : Fin N, (∃ π ∈ GalLab f ℓ, act π i = j) ↔ Rel (elem i) (elem j))
    (hFiber : ∀ b : β, ∃ i : Fin N, keep (elem i) = true ∧ proj (elem i) = b)
    (hProjInj : ∀ i j : Fin N, keep (elem i) = true → keep (elem j) = true → proj (elem i) = proj (elem j) → i = j)
    (hRelIff : ∀ i j : Fin N, keep (elem i) = true → keep (elem j) = true →
      (Rel (elem i) (elem j) ↔ Relβ (proj (elem i)) (proj (elem j))))
    {res : List (List β)}
    (hrun : (firstSomeOrbitsFilterP f a N stepBudget cands E elem keep proj).run O = some res) :
    (∀ o ∈ res, o ≠ [] ∧ o.Nodup) ∧ (∀ b : β, ∃ o ∈ res, b ∈ o) ∧
    (∀ b₁ b₂ : β, (∃ o ∈ res, b₁ ∈ o ∧ b₂ ∈ o) ↔ Relβ b₁ b₂) := by
  unfold firstSomeOrbitsFilterP at hrun; rw [Prog.run_bind] at hrun
  cases hres : (firstSomeLabResP f a N stepBudget cands E).run O with
  | none => rw [hres] at hrun; simp at hrun
  | some triple =>
    rcases triple with ⟨x, R, b⟩
    rw [hres] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
    obtain ⟨hx, hinj, hR, hb⟩ := firstSomeLabResP_sound hO hg hstab hres
    obtain ⟨hNd, hCov, hMem⟩ := resFactorOrbitsP_spec hO (E x) act (heq x hx) hinj hR hb
    exact filterFinOrbs_spec hNd hCov (fun B hB i hi j => (hMem B hB i hi j).trans (hActRel i j)) hFiber hProjInj hRelIff

theorem firstSomeOrbitsFilterP_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {Bc BN Bs Bm : ℕ → ℕ} (hBc : PolyB Bc) (hBN : PolyB BN) (hBs : PolyB Bs) (hBm : PolyB Bm) :
    ∃ K : ℕ, ∀ {α γ β : Type} (f : ℤ[X]) (a : List (ℚ × ℚ)) (N stepBudget : ℕ)
      (cands : List α) (E : α → Fin N → SLP f.natDegree)
      (elem : Fin N → γ) (keep : γ → Bool) (proj : γ → β),
      let X := inSize f a
      cands.length ≤ Bc X → N ≤ BN X → stepBudget ≤ Bs X →
      (∀ x ∈ cands, ∀ j : Fin N, slpMeasure (E x j) ≤ Bm X) →
      (firstSomeOrbitsFilterP f a N stepBudget cands E elem keep proj).cost O ≤ cbd K X ∧
      (∀ orbs, (firstSomeOrbitsFilterP f a N stepBudget cands E elem keep proj).run O = some orbs →
        (orbs.map List.length).sum + orbs.length ≤ cbd K X) := by
  obtain ⟨K1, hK1⟩ := firstSomeLabResP_cost hO hA hBc hBN hBs hBm
  obtain ⟨Kfac, hKfac⟩ := resFactorWithOrbitsP_cost hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let Fb : ℕ → ℕ := fun X => cbd Kfac (cbd K1 X)
  let G : ℕ → ℕ := fun X => cbd K1 X + Fb X + (Fb X + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB G := by dsimp only [G, Fb]; polyB_auto
  obtain ⟨K, hK⟩ := hG; refine ⟨K, fun {α γ β} f a N stepBudget cands E elem keep proj hcl hN hs hm => ?_⟩
  set X := inSize f a with hX; have hGX : G X ≤ cbd K X := hK X
  obtain ⟨hc1, hout1⟩ := hK1 f a N stepBudget cands E hcl hN hs hm
  rw [← hX] at hc1 hout1
  unfold firstSomeOrbitsFilterP
  cases hres : (firstSomeLabResP f a N stepBudget cands E).run O with
  | none =>
    refine ⟨?_, fun _ h => by rw [Prog.run_bind, hres] at h; simp at h⟩
    rw [Prog.cost_bind, hres]; dsimp only; simp only [Prog.cost_pure', add_zero]
    exact hc1.trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX)
  | some triple =>
    rcases triple with ⟨x, R, b⟩
    have hRsz := hout1 x R b hres; obtain ⟨hfc0, hfo0⟩ := hKfac R b N
    have hfc : (resFactorOrbitsP R b N).cost O ≤ Fb X := by
      simp only [resFactorOrbitsP, Prog.cost_bind, Prog.cost_pure', add_zero]; exact hfc0.trans (cbd_mono hRsz)
    have hfo : let orbs := (resFactorOrbitsP R b N).run O; (orbs.map List.length).sum + orbs.length ≤ Fb X := by
      have h1 := hfo0.trans (cbd_mono hRsz)
      simp only [resFactorOrbitsP, Prog.run_bind, Prog.run_pure', List.map_map, List.length_map]
      dsimp only [Function.comp_def, Fb] at h1 ⊢; omega
    constructor
    · rw [Prog.cost_bind, hres]; dsimp only; simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have hst := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀)
        (show (((resFactorOrbitsP R b N).run O).map List.length).sum + ((resFactorOrbitsP R b N).run O).length + 1 ≤ Fb X + 1 by omega))
      exact (by dsimp only [G]; omega : _ ≤ G X).trans hGX
    · intro orbs horbs
      rw [Prog.run_bind, hres] at horbs; dsimp only at horbs
      simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at horbs; subst horbs
      set raw := (resFactorOrbitsP R b N).run O
      have hlen_f : (filterFinOrbs elem keep proj raw).length ≤ raw.length := (List.length_filter_le _ _).trans (by simp)
      have hsum_f : ((filterFinOrbs elem keep proj raw).map List.length).sum ≤ (raw.map List.length).sum := by
        unfold filterFinOrbs
        have h1 : ∀ (L : List (List β)) (p : List β → Bool), ((L.filter p).map List.length).sum ≤ (L.map List.length).sum :=
          fun L p => by induction L with | nil => simp | cons y ys ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p y <;> simp <;> omega
        refine (h1 _ _).trans ?_; rw [List.map_map]
        exact sum_map_le_of_forall raw _ _ fun B _ => List.length_filterMap_le _ _
      exact (by dsimp only [G]; omega : _ ≤ G X).trans hGX

end FilteredOrbitEngine

/-! ## Section 3: Intra-Block Coordinate-Tuple & Anchored Orbit Proofs -/

section IntraBlockOrbitProofs

variable {O : GOracle}

theorem mem_coordTupleEnum {l m k : ℕ} (cp : Fin l × (Fin k ↪ Fin m)) : cp ∈ coordTupleEnum l m k := by
  simp only [coordTupleEnum, List.mem_flatMap, List.mem_map]
  exact ⟨cp.1, List.mem_finRange _, cp.2, Core.mem_tupleList cp.2, rfl⟩

theorem nodup_coordTupleEnum (l m k : ℕ) : (coordTupleEnum l m k).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => (Core.nodup_tupleList k m).map fun _ _ h => (Prod.ext_iff.1 h).2,
    (List.nodup_finRange l).pairwise_of_forall_ne fun c₁ _ c₂ _ hne x hx₁ hx₂ => ?_⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx₁; obtain ⟨_, -, heq⟩ := List.mem_map.1 hx₂
  exact hne (Prod.ext_iff.1 heq).1.symm

theorem length_coordTupleEnum_le (l m k : ℕ) : (coordTupleEnum l m k).length ≤ l * m ^ k := by
  simp only [coordTupleEnum, List.length_flatMap, List.length_map]
  have htl : (Core.tupleList k m).length ≤ m ^ k := by
    rw [Core.length_tupleList]; exact (Fintype.card_le_of_injective DFunLike.coe DFunLike.coe_injective).trans (by simp)
  exact (SExpr.sum_map_le (List.finRange l) _ (m ^ k) fun _ _ => htl).trans (by rw [List.length_finRange])

theorem slpVal_coordTupleSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (k lam : ℕ) (cp : Fin cand.l × (Fin k ↪ Fin cand.m)) :
    slpVal ℓ (coordTupleSLP cand c₀ k lam cp) =
      ∑ j : Fin k, (lam : ℂ) ^ j.1 * slpVal ℓ (coordFiberSLP cand c₀ cp.1 (cp.2 j)) := by
  unfold coordTupleSLP coordTupleE slpVal
  rw [SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map, sum_univ_eq_sum_finRange]
  exact congrArg List.sum (List.map_congr_left fun j _ => by simp [SExpr.eval, coordFiberSLP, SExpr.eval_toSLP])

theorem slpVal_relabel_coordTupleSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (k lam : ℕ) (w : Wr cand.m cand.l) (cp : Fin cand.l × (Fin k ↪ Fin cand.m)) :
    slpVal ℓ ((coordTupleSLP cand c₀ k lam cp).relabel (cand.wrToPerm w)) =
      slpVal ℓ (coordTupleSLP cand c₀ k lam (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding)) := by
  have h1 : slpVal ℓ ((coordTupleSLP cand c₀ k lam cp).relabel (cand.wrToPerm w)) =
      ∑ j : Fin k, (lam : ℂ) ^ j.1 * slpVal ℓ ((coordFiberSLP cand c₀ cp.1 (cp.2 j)).relabel (cand.wrToPerm w)) := by
    unfold coordTupleSLP coordTupleE slpVal
    rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_sumE, List.map_map, sum_univ_eq_sum_finRange]
    exact congrArg List.sum (List.map_congr_left fun j _ => by simp [SExpr.eval, coordFiberSLP, eval_relabel_eq, SExpr.eval_toSLP])
  rw [h1, slpVal_coordTupleSLP]; exact Finset.sum_congr rfl fun j _ => by rw [slpVal_relabel_coordFiberSLP]; rfl

theorem slpVal_coordAnchSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (lam : ℕ) (zq : Fin f.natDegree × (Fin cand.l × Fin cand.m)) :
    slpVal ℓ (coordAnchSLP cand c₀ lam zq) = (ℓ zq.1 : ℂ) + (lam : ℂ) * slpVal ℓ (coordFiberSLP cand c₀ zq.2.1 zq.2.2) := by
  unfold coordAnchSLP coordAnchE coordFiberSLP slpVal; simp [SExpr.eval_toSLP, SExpr.eval]

theorem slpVal_relabel_coordAnchSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (lam : ℕ) (w : Wr cand.m cand.l) (zq : Fin f.natDegree × (Fin cand.l × Fin cand.m)) :
    slpVal ℓ ((coordAnchSLP cand c₀ lam zq).relabel (cand.wrToPerm w)) =
      slpVal ℓ (coordAnchSLP cand c₀ lam (cand.wrToPerm w zq.1, (w.right zq.2.1, w.left (w.right zq.2.1) zq.2.2))) := by
  unfold coordAnchSLP coordAnchE slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP]; simp only [SExpr.eval, Int.cast_natCast]
  have hf := slpVal_relabel_coordFiberSLP ℓ cand c₀ w zq.2.1 zq.2.2
  unfold coordFiberSLP slpVal at hf; rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP] at hf; rw [hf]

private def wrTuplePerm {l m k : ℕ} (w : Wr m l) : Perm (Fin (coordTupleEnum l m k).length) :=
  let Ω := coordTupleEnum l m k
  let e : Fin Ω.length ≃ Fin l × (Fin k ↪ Fin m) :=
    Equiv.ofBijective Ω.get ⟨fun _ _ h => (nodup_coordTupleEnum l m k).get_inj_iff.1 h,
      fun x => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum x); exact ⟨⟨i, hi⟩, rfl⟩⟩
  let act : Perm (Fin l × (Fin k ↪ Fin m)) :=
    { toFun := fun cp => (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding)
      invFun := fun cp => (w.right⁻¹ cp.1, cp.2.trans (w.left cp.1)⁻¹.toEmbedding)
      left_inv := fun ⟨c, p⟩ => Prod.ext (show (w.right⁻¹ * w.right) c = c by rw [inv_mul_cancel]; rfl) (by ext j; simp)
      right_inv := fun ⟨c, p⟩ => Prod.ext (show (w.right * w.right⁻¹) c = c by rw [mul_inv_cancel]; rfl) (by ext j; simp) }
  e.trans (act.trans e.symm)

private theorem coordTuple_get_wrTuplePerm {l m k : ℕ} (w : Wr m l) (i : Fin (coordTupleEnum l m k).length) :
    (coordTupleEnum l m k).get (wrTuplePerm w i) =
      (w.right ((coordTupleEnum l m k).get i).1,
        ((coordTupleEnum l m k).get i).2.trans (w.left (w.right ((coordTupleEnum l m k).get i).1)).toEmbedding) := by
  let Ω := coordTupleEnum l m k
  let e : Fin Ω.length ≃ Fin l × (Fin k ↪ Fin m) :=
    Equiv.ofBijective Ω.get ⟨fun _ _ h => (nodup_coordTupleEnum l m k).get_inj_iff.1 h,
      fun x => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum x); exact ⟨⟨i, hi⟩, rfl⟩⟩
  exact e.apply_symm_apply _

private theorem coordTuple_stable {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (c₀ : ℤ) (k lam : ℕ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun idx : Fin (coordTupleEnum cand.l cand.m k).length =>
        slpVal ℓ ((coordTupleSLP cand c₀ k lam ((coordTupleEnum cand.l cand.m k).get idx)).relabel π)) =
      Finset.univ.val.map fun idx : Fin (coordTupleEnum cand.l cand.m k).length =>
        slpVal ℓ (coordTupleSLP cand c₀ k lam ((coordTupleEnum cand.l cand.m k).get idx)) := by
  intro π hπ; set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
  have hfun : (fun idx => slpVal ℓ ((coordTupleSLP cand c₀ k lam ((coordTupleEnum cand.l cand.m k).get idx)).relabel π)) =
      (fun idx => slpVal ℓ (coordTupleSLP cand c₀ k lam ((coordTupleEnum cand.l cand.m k).get idx))) ∘ wrTuplePerm w :=
    funext fun idx => by rw [← hw, slpVal_relabel_coordTupleSLP, Function.comp_apply, coordTuple_get_wrTuplePerm]
  rw [hfun, univ_map_eq_finRange_map, univ_map_eq_finRange_map, multiset_map_comp_perm]

theorem paCoordTupleOrbP_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} {c : Fin cand.l} {k : ℕ} {orbs : List (List (Fin k ↪ Fin cand.m))}
    (hrun : (paCoordTupleOrbP f a cand c₀ c k).run O = some orbs) :
    (∀ B ∈ orbs, B ≠ [] ∧ B.Nodup) ∧ (∀ p : Fin k ↪ Fin cand.m, ∃ B ∈ orbs, p ∈ B) ∧
    (∀ p q : Fin k ↪ Fin cand.m,
      (∃ B ∈ orbs, p ∈ B ∧ q ∈ B) ↔ ∃ σ ∈ coordCompGroup cand (GalLab f ℓ) c, p.trans σ.toEmbedding = q) := by
  classical
  have hndΩ := nodup_coordTupleEnum cand.l cand.m k
  let act : Perm (Fin f.natDegree) → Fin (coordTupleEnum cand.l cand.m k).length → Fin (coordTupleEnum cand.l cand.m k).length :=
    fun π i => if hπ : π ∈ GalLab f ℓ then wrTuplePerm (wrOfMem hle hπ) i else i
  refine firstSomeOrbitsFilterP_sound hO hg (act := act)
    (Rel := fun cp₁ cp₂ => ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      w.right cp₁.1 = cp₂.1 ∧ cp₁.2.trans (w.left cp₂.1).toEmbedding = cp₂.2)
    (fun lam _ => coordTuple_stable ℓ cand hle c₀ k lam)
    (fun lam _ π hπ i => by
      rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal,
        show act π i = wrTuplePerm (wrOfMem hle hπ) i from dite_eq_left hπ]
      set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
      rw [← hw, slpVal_relabel_coordTupleSLP, coordTuple_get_wrTuplePerm])
    (fun i j => ⟨fun ⟨π, hπ, hact⟩ => by
        rw [show act π i = wrTuplePerm (wrOfMem hle hπ) i from dite_eq_left hπ] at hact
        have hg := congrArg (coordTupleEnum cand.l cand.m k).get hact
        rw [coordTuple_get_wrTuplePerm] at hg
        have h1 := (Prod.ext_iff.1 hg).1; have h2 := (Prod.ext_iff.1 hg).2
        refine ⟨wrOfMem hle hπ, by rw [wrToPerm_wrOfMem hle]; exact hπ, h1, ?_⟩
        rw [← h1]; exact h2,
      fun ⟨w, hw, hrc, hpq⟩ => ⟨cand.wrToPerm w, hw, by
        rw [show act (cand.wrToPerm w) i = wrTuplePerm (wrOfMem hle hw) i from dite_eq_left hw, wrOfMem_eq hle hw]
        refine hndΩ.get_inj_iff.1 ?_
        rw [coordTuple_get_wrTuplePerm]; exact Prod.ext hrc (by rw [hrc]; exact hpq)⟩⟩)
    (fun p => by
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum (c, p))
      exact ⟨⟨i, hi⟩, by simp [hget], by simp [hget]⟩)
    (fun i j hi hj hpq => by
      simp only [decide_eq_true_eq] at hi hj
      exact hndΩ.get_inj_iff.1 (Prod.ext (hi.trans hj.symm) hpq))
    (fun i j hi hj => by
      simp only [decide_eq_true_eq] at hi hj
      exact ⟨fun ⟨w, hw, hrc, hpq⟩ => by
          rw [hi, hj] at hrc; rw [hj] at hpq
          exact ⟨w.left c, (mem_coordCompGroup cand _ c _).2 ⟨w, hw, hrc, rfl⟩, hpq⟩,
        fun ⟨σ, hσ, hpq⟩ => by
          obtain ⟨w, hw, hrc, rfl⟩ := (mem_coordCompGroup cand _ c σ).1 hσ
          exact ⟨w, hw, by rw [hi, hj, hrc], by rw [hj]; exact hpq⟩⟩)
    hrun

theorem paCoordTupleOrbP_complete (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} (hc₀ : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (c : Fin cand.l) {k : ℕ} (hk : 1 ≤ k) :
    ∃ orbs, (paCoordTupleOrbP f a cand c₀ c k).run O = some orbs := by
  set Ω := coordTupleEnum cand.l cand.m k
  obtain ⟨lam, hlam, hinjΩ⟩ := lin_sep_exists Ω k (fun cp j => slpVal ℓ (coordFiberSLP cand c₀ cp.1 (cp.2 j)))
    fun a _ b _ hne => by
      by_cases hc : a.1 = b.1
      · have hex : ∃ j : Fin k, a.2 j ≠ b.2 j := by
          by_contra hall; push Not at hall; exact hne (Prod.ext hc (DFunLike.ext _ _ hall))
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, fun h => hj (congrArg (Prod.snd : Fin cand.l × Fin cand.m → Fin cand.m)
          (hc₀ (a₁ := (a.1, a.2 j)) (a₂ := (b.1, b.2 j)) h))⟩
      · refine ⟨⟨0, by omega⟩, fun h => hc ?_⟩
        have hp : (a.1, a.2 ⟨0, by omega⟩) = (b.1, b.2 ⟨0, by omega⟩) :=
          hc₀ (a₁ := (a.1, a.2 ⟨0, by omega⟩)) (a₂ := (b.1, b.2 ⟨0, by omega⟩)) h
        exact congrArg (Prod.fst : Fin cand.l × Fin cand.m → Fin cand.l) hp
  have hinj : Function.Injective fun idx : Fin Ω.length => slpVal ℓ (coordTupleSLP cand c₀ k lam (Ω.get idx)) := fun i j hij => by
    dsimp only at hij
    rw [slpVal_coordTupleSLP, slpVal_coordTupleSLP] at hij
    exact (nodup_coordTupleEnum cand.l cand.m k).get_inj_iff.1 (hinjΩ (Ω.get i) (List.get_mem _ _) (Ω.get j) (List.get_mem _ _) hij)
  obtain ⟨_, _, _, hres⟩ := firstSomeLabResP_complete hO hg
    (stepBudget := Ω.length * (k + 1) * (f.natDegree + 1) + 1)
    (E := fun lam idx => coordTupleSLP cand c₀ k lam (Ω.get idx)) hlam (coordTuple_stable ℓ cand hle c₀ k lam) hinj
  unfold paCoordTupleOrbP firstSomeOrbitsFilterP
  rw [Prog.run_bind, hres]; dsimp only; rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']; exact ⟨_, rfl⟩

theorem paCoordTupleOrbP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (k : ℕ) {B0 : ℕ → ℕ} (hB0 : PolyB B0) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (c₀ : ℤ) (c : Fin cand.l),
      bitLen c₀ ≤ B0 (inSize f a) →
      (paCoordTupleOrbP f a cand c₀ c k).cost O ≤ cbd K (inSize f a) ∧
      ∀ orbs, (paCoordTupleOrbP f a cand c₀ c k).run O = some orbs →
        (orbs.map List.length).sum + orbs.length ≤ cbd K (inSize f a) := by
  let BN : ℕ → ℕ := fun X => X ^ (k + 1)
  let Bc : ℕ → ℕ := fun X => (BN X) ^ 2 * k + 1
  let Bs : ℕ → ℕ := fun X => BN X * (k + 1) * (X + 1) + 1
  let Bm : ℕ → ℕ := fun X => k * (X * (B0 X + 7) + (Bc X) ^ k + 13) + 5
  obtain ⟨K, hK⟩ := firstSomeOrbitsFilterP_cost hO hA (Bc := Bc) (BN := BN) (Bs := Bs) (Bm := Bm)
    (by dsimp only [Bc, BN]; polyB_auto) (by dsimp only [BN]; polyB_auto)
    (by dsimp only [Bs, BN]; polyB_auto) (by dsimp only [Bm, Bc, BN]; polyB_auto)
  refine ⟨K, fun f a cand c₀ c hc₀ => ?_⟩
  set X := inSize f a with hX; set Ω := coordTupleEnum cand.l cand.m k
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hl : cand.l ≤ X := (cartProdCand_mul_le cand).2.1.trans hdeg
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans hdeg
  have hN : Ω.length ≤ BN X := (length_coordTupleEnum_le _ _ _).trans <| by
    have := Nat.mul_le_mul hl (Nat.pow_le_pow_left hm_le k)
    have : X * X ^ k = X ^ (k + 1) := by ring
    dsimp only [BN]; omega
  have hcl : Ω.length ^ 2 * k + 1 ≤ Bc X := by
    have := Nat.mul_le_mul_right k (Nat.pow_le_pow_left hN 2); dsimp only [Bc]; omega
  exact hK f a Ω.length (Ω.length * (k + 1) * (f.natDegree + 1) + 1)
    ((List.range (Ω.length ^ 2 * k + 1)).map fun r : ℕ => r + 1)
    (fun lam idx => coordTupleSLP cand c₀ k lam (Ω.get idx))
    Ω.get (fun cp => decide (cp.1 = c)) Prod.snd
    (by rw [List.length_map, List.length_range, ← hX]; exact hcl)
    (by rw [← hX]; exact hN)
    (by rw [← hX]; have := Nat.mul_le_mul (Nat.mul_le_mul_right (k + 1) hN) (Nat.add_le_add_right hdeg 1); dsimp only [Bs]; omega)
    fun lam hlam idx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hlam; rw [List.mem_range] at hr
      unfold slpMeasure coordTupleSLP coordTupleE
      set L := (List.finRange k).map fun j =>
        SExpr.mul (.const (((r + 1 : ℕ) : ℤ) ^ j.1)) (coordFiberE cand c₀ (Ω.get idx).1 ((Ω.get idx).2 j))
      have hsz := SExpr.size_toSLP (SExpr.sumE L); have hdg := SExpr.deg_toSLP_le (SExpr.sumE L)
      rw [hsz, SExpr.nodes_sumE, SExpr.cbits_sumE]
      have h1 := SExpr.sum_map_le L (fun e => e.nodes + 1) (X * 4 + 4) fun e he => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
        have := (coordFiberE_bounds cand c₀ (Ω.get idx).1 ((Ω.get idx).2 j)).1; simp only [SExpr.nodes]; omega
      have h2 := SExpr.sum_map_le L SExpr.cbits ((Bc X) ^ k + 2 + X * B0 X + 2) fun e he => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
        have hb := (coordFiberE_bounds cand c₀ (Ω.get idx).1 ((Ω.get idx).2 j)).2.1
        have hbl : bitLen (((r + 1 : ℕ) : ℤ) ^ j.1) ≤ (Bc X) ^ k + 2 :=
          (bitLen_le_natAbs_add_two _).trans <| by
            rw [Int.natAbs_pow, Int.natAbs_natCast]
            have hp := (Nat.pow_le_pow_left (show r + 1 ≤ Bc X by omega) j.1).trans
              (Nat.pow_le_pow_right (by dsimp only [Bc]; omega) (Nat.le_of_lt j.2))
            omega
        have := Nat.mul_le_mul hdeg hc₀; simp only [SExpr.cbits]; omega
      have h3 : (SExpr.sumE L).tdeg ≤ X * 2 + 2 + L.length + 1 := SExpr.tdeg_sumE_le L (X * 2 + 2) fun e he => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
        have := (coordFiberE_bounds cand c₀ (Ω.get idx).1 ((Ω.get idx).2 j)).2.2; simp only [SExpr.tdeg]; omega
      have hLlen : L.length = k := by simp [L]
      rw [hLlen] at h1 h2 h3
      cases k with
      | zero =>
        have hLnil : L = [] := List.eq_nil_of_length_eq_zero hLlen
        rw [hLnil] at h1 h2 hdg ⊢
        simp only [List.map_nil, List.sum_nil, SExpr.sumE, SExpr.tdeg] at hdg ⊢
        rw [← hX]; dsimp only [Bm]; omega
      | succ k' =>
        have hmul : (k' + 1) * (X * (B0 X + 7) + (Bc X) ^ (k' + 1) + 13) =
            (k' + 1) * (X * 4 + 4) + (k' + 1) * ((Bc X) ^ (k' + 1) + 2 + X * B0 X + 2) + (k' + 1) * (X * 3 + 5) := by ring
        have h3a : (k' + 1) * (X * 3 + 5) = k' * (X * 3 + 5) + X * 3 + 5 := by ring
        have h3b : k' ≤ k' * (X * 3 + 5) := Nat.le_mul_of_pos_right _ (by omega)
        rw [← hX]; dsimp only [Bm]; omega

private theorem coordAnch_stable {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) (c₀ : ℤ) (lam : ℕ) :
    ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun idx : Fin (f.natDegree * (cand.l * cand.m)) =>
        slpVal ℓ ((coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)).relabel π)) =
      Finset.univ.val.map fun idx : Fin (f.natDegree * (cand.l * cand.m)) =>
        slpVal ℓ (coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)) := by
  intro π hπ; set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
  let e : Perm (Fin (f.natDegree * (cand.l * cand.m))) :=
    (coordAnchEnum cand).trans
      ((Equiv.prodCongr (cand.wrToPerm w) (wrBlockPerm w)).trans (coordAnchEnum cand).symm)
  have hfun : (fun idx => slpVal ℓ ((coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)).relabel π)) =
      (fun idx => slpVal ℓ (coordAnchSLP cand c₀ lam (coordAnchEnum cand idx))) ∘ e :=
    funext fun idx => by rw [← hw, slpVal_relabel_coordAnchSLP]; simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, wrBlockPerm]; rfl
  rw [hfun, univ_map_eq_finRange_map, univ_map_eq_finRange_map, multiset_map_comp_perm]

theorem paAnchoredPointOrbP_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} {c : Fin cand.l} {z₀ : Fin f.natDegree} {orbs : List (List (Fin cand.m))}
    (hrun : (paAnchoredPointOrbP f a cand c₀ c z₀).run O = some orbs) :
    (∀ B ∈ orbs, B ≠ [] ∧ B.Nodup) ∧ (∀ x : Fin cand.m, ∃ B ∈ orbs, x ∈ B) ∧
    (∀ x y : Fin cand.m, (∃ B ∈ orbs, x ∈ B ∧ y ∈ B) ↔ ∃ σ ∈ coordAnchoredGroup cand (GalLab f ℓ) c z₀, σ x = y) := by
  classical
  set N := f.natDegree * (cand.l * cand.m)
  let act : Perm (Fin f.natDegree) → Fin N → Fin N := fun π i =>
    if hπ : π ∈ GalLab f ℓ then
      (coordAnchEnum cand).symm (π (coordAnchEnum cand i).1, Wr.blockAct (wrOfMem hle hπ) (coordAnchEnum cand i).2) else i
  refine firstSomeOrbitsFilterP_sound hO hg (act := act)
    (Rel := fun p q => ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      cand.wrToPerm w p.1 = q.1 ∧ w.right p.2.1 = q.2.1 ∧ w.left q.2.1 p.2.2 = q.2.2)
    (fun lam _ => coordAnch_stable ℓ cand hle c₀ lam)
    (fun lam _ π hπ i => by
      rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal,
        show act π i = (coordAnchEnum cand).symm (π (coordAnchEnum cand i).1, Wr.blockAct (wrOfMem hle hπ) (coordAnchEnum cand i).2) from dite_eq_left hπ,
        Equiv.apply_symm_apply]
      set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
      rw [← hw, slpVal_relabel_coordAnchSLP]; rfl)
    (fun i j => ⟨fun ⟨π, hπ, hact⟩ => by
        rw [show act π i = (coordAnchEnum cand).symm (π (coordAnchEnum cand i).1, Wr.blockAct (wrOfMem hle hπ) (coordAnchEnum cand i).2) from dite_eq_left hπ] at hact
        have hg := (Equiv.symm_apply_eq _).1 hact; dsimp only [Wr.blockAct] at hg
        set w := wrOfMem hle hπ; have hw : cand.wrToPerm w = π := wrToPerm_wrOfMem hle hπ
        have h1 := (Prod.ext_iff.1 hg).1; have h2 := (Prod.ext_iff.1 (Prod.ext_iff.1 hg).2).1; have h3 := (Prod.ext_iff.1 (Prod.ext_iff.1 hg).2).2
        refine ⟨w, hw ▸ hπ, by rw [hw]; exact h1, h2, ?_⟩
        rw [← h2]; exact h3,
      fun ⟨w, hw, hz, hrc, hx⟩ => ⟨cand.wrToPerm w, hw, by
        rw [show act (cand.wrToPerm w) i = (coordAnchEnum cand).symm (cand.wrToPerm w (coordAnchEnum cand i).1, Wr.blockAct (wrOfMem hle hw) (coordAnchEnum cand i).2) from dite_eq_left hw,
          wrOfMem_eq hle hw]
        refine (Equiv.symm_apply_eq _).2 (Prod.ext hz (Prod.ext hrc ?_))
        dsimp only [Wr.blockAct]; rw [hrc]; exact hx⟩⟩)
    (fun x => ⟨(coordAnchEnum cand).symm (z₀, (c, x)), by simp, by simp⟩)
    (fun i j hi hj hx => by
      simp only [decide_eq_true_eq] at hi hj
      exact (coordAnchEnum cand).injective (Prod.ext (hi.1.trans hj.1.symm) (Prod.ext (hi.2.trans hj.2.symm) hx)))
    (fun i j hi hj => by
      simp only [decide_eq_true_eq] at hi hj
      exact ⟨fun ⟨w, hw, hz, hrc, hx⟩ => by
          rw [hi.1, hj.1] at hz; rw [hi.2, hj.2] at hrc; rw [hj.2] at hx
          exact ⟨w.left c, (mem_coordAnchoredGroup cand (GalLab f ℓ) c z₀ _).2 ⟨w, hw, hz, hrc, rfl⟩, hx⟩,
        fun ⟨σ, hσ, hx⟩ => by
          obtain ⟨w, hw, hz, hrc, rfl⟩ := (mem_coordAnchoredGroup cand (GalLab f ℓ) c z₀ σ).1 hσ
          exact ⟨w, hw, by rw [hi.1, hj.1, hz], by rw [hi.2, hj.2, hrc], by rw [hj.2, hx]⟩⟩)
    hrun

theorem paAnchoredPointOrbP_complete (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} (hc₀ : Function.Injective fun p : Fin cand.l × Fin cand.m => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2))
    (c : Fin cand.l) (z₀ : Fin f.natDegree) :
    ∃ orbs, (paAnchoredPointOrbP f a cand c₀ c z₀).run O = some orbs := by
  set N := f.natDegree * (cand.l * cand.m)
  let θ : Fin cand.l × Fin cand.m → ℂ := fun p => slpVal ℓ (coordFiberSLP cand c₀ p.1 p.2)
  let v : Fin N → Fin 2 → ℂ := fun idx j =>
    let zq := coordAnchEnum cand idx; if j.1 = 0 then (ℓ zq.1 : ℂ) else θ zq.2
  obtain ⟨lam, hlam, hinjΩ⟩ := lin_sep_exists (List.finRange N) 2 v fun i _ j _ hne => by
    by_cases h1 : (coordAnchEnum cand i).1 = (coordAnchEnum cand j).1
    · refine ⟨⟨1, by omega⟩, fun h => hne ((coordAnchEnum cand).injective (Prod.ext h1 ?_))⟩
      dsimp only [v, θ] at h; exact hc₀ (a₁ := (coordAnchEnum cand i).2) (a₂ := (coordAnchEnum cand j).2) h
    · refine ⟨⟨0, by omega⟩, fun h => h1 (ℓ.injective (Subtype.ext ?_))⟩
      dsimp only [v] at h; exact h
  rw [List.length_finRange] at hlam
  have hv : ∀ idx : Fin N, ∑ j : Fin 2, (lam : ℂ) ^ j.1 * v idx j =
      slpVal ℓ (coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)) := fun idx => by
    rw [Fin.sum_univ_two, slpVal_coordAnchSLP]; simp [v, θ]
  have hinj : Function.Injective fun idx : Fin N => slpVal ℓ (coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)) :=
    fun i j hij => hinjΩ i (List.mem_finRange i) j (List.mem_finRange j) ((hv i).trans (hij.trans (hv j).symm))
  obtain ⟨_, _, _, hres⟩ := firstSomeLabResP_complete hO hg
    (stepBudget := N * (f.natDegree + 1) + 1)
    (E := fun lam idx => coordAnchSLP cand c₀ lam (coordAnchEnum cand idx)) hlam (coordAnch_stable ℓ cand hle c₀ lam) hinj
  unfold paAnchoredPointOrbP firstSomeOrbitsFilterP
  rw [Prog.run_bind, hres]; dsimp only; rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']; exact ⟨_, rfl⟩

theorem paAnchoredPointOrbP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B0 : ℕ → ℕ} (hB0 : PolyB B0) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (c₀ : ℤ) (c : Fin cand.l) (z₀ : Fin f.natDegree),
      bitLen c₀ ≤ B0 (inSize f a) →
      (paAnchoredPointOrbP f a cand c₀ c z₀).cost O ≤ cbd K (inSize f a) := by
  let BN : ℕ → ℕ := fun X => X ^ 2
  let Bc : ℕ → ℕ := fun X => (BN X) ^ 2 * 2 + 1
  let Bs : ℕ → ℕ := fun X => BN X * (X + 1) + 1
  let Bm : ℕ → ℕ := fun X => X * (B0 X + 7) + Bc X + 12
  obtain ⟨K, hK⟩ := firstSomeOrbitsFilterP_cost hO hA (Bc := Bc) (BN := BN) (Bs := Bs) (Bm := Bm)
    (by dsimp only [Bc, BN]; polyB_auto) (by dsimp only [BN]; polyB_auto)
    (by dsimp only [Bs, BN]; polyB_auto) (by dsimp only [Bm, Bc, BN]; polyB_auto)
  refine ⟨K, fun f a cand c₀ c z₀ hc₀ => ?_⟩
  set X := inSize f a with hX; set N := f.natDegree * (cand.l * cand.m)
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hlm : cand.l * cand.m ≤ X := (cartProdCand_mul_le cand).1.trans hdeg
  have hN : N ≤ BN X := by have := Nat.mul_le_mul hdeg hlm; dsimp only [BN]; rw [sq]; exact this
  have hcl : N ^ 2 * 2 + 1 ≤ Bc X := by have := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hN 2); dsimp only [Bc]; omega
  exact (hK f a N (N * (f.natDegree + 1) + 1)
    ((List.range (N ^ 2 * 2 + 1)).map fun r : ℕ => r + 1)
    (fun lam idx => coordAnchSLP cand c₀ lam (coordAnchEnum cand idx))
    (coordAnchEnum cand) (fun zq => decide (zq.1 = z₀ ∧ zq.2.1 = c)) (fun zq => zq.2.2)
    (by rw [List.length_map, List.length_range, ← hX]; exact hcl)
    (by rw [← hX]; exact hN)
    (by rw [← hX]; have := Nat.mul_le_mul hN (Nat.add_le_add_right hdeg 1); dsimp only [Bs]; omega)
    fun lam hlam idx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hlam; rw [List.mem_range] at hr
      have hbl : bitLen ((r + 1 : ℕ) : ℤ) ≤ Bc X + 2 :=
        (bitLen_le_natAbs_add_two _).trans (by rw [Int.natAbs_natCast]; omega)
      obtain ⟨hn, hc, hd⟩ := coordFiberE_bounds cand c₀ (coordAnchEnum cand idx).2.1 (coordAnchEnum cand idx).2.2
      unfold slpMeasure coordAnchSLP coordAnchE
      have hsz := SExpr.size_toSLP (SExpr.add (.var (coordAnchEnum cand idx).1)
        (SExpr.mul (.const ((r + 1 : ℕ) : ℤ)) (coordFiberE cand c₀ (coordAnchEnum cand idx).2.1 (coordAnchEnum cand idx).2.2)))
      have hdg := SExpr.deg_toSLP_le (SExpr.add (.var (coordAnchEnum cand idx).1)
        (SExpr.mul (.const ((r + 1 : ℕ) : ℤ)) (coordFiberE cand c₀ (coordAnchEnum cand idx).2.1 (coordAnchEnum cand idx).2.2)))
      simp only [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at hsz hdg
      have := Nat.mul_le_mul hdeg hc₀
      have : X * (B0 X + 7) = X * B0 X + X * 7 := by ring
      rw [← hX]; dsimp only [Bm]; omega).1

private def mkSingEmb {m : ℕ} (x : Fin m) : Fin 1 ↪ Fin m := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩

private def mkPairEmb {m : ℕ} {a b : Fin m} (h : a ≠ b) : Fin 2 ↪ Fin m :=
  ⟨fun i => if i = 0 then a else b, fun i j hij => by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h
    · exact absurd hij.symm h
    · rfl⟩

/-- Symmetrized 2-orbital graph specification for a single pair `p₀` (matches `SDGraphSpec`). -/
def SymOrbitalSpec {m : ℕ} (H : Subgroup (Perm (Fin m))) (p₀ : Fin 2 ↪ Fin m) (Γ : GraphData) : Prop :=
  ∃ hN : Γ.N = m,
    (∀ i j : Fin Γ.N, Γ.adj i j = Γ.adj j i) ∧ (∀ i : Fin Γ.N, Γ.adj i i = false) ∧
    (∀ σ ∈ H, ∀ i j : Fin m,
      Γ.adj (finCongr hN.symm (σ i)) (finCongr hN.symm (σ j)) = Γ.adj (finCongr hN.symm i) (finCongr hN.symm j)) ∧
    (∀ i j : Fin m, Γ.adj (finCongr hN.symm i) (finCongr hN.symm j) = true ↔
      (∃ σ ∈ H, σ (p₀ 0) = i ∧ σ (p₀ 1) = j) ∨ (∃ σ ∈ H, σ (p₀ 0) = j ∧ σ (p₀ 1) = i))

/-- Specification of `IntraBlockOrbData` returned by `paIntraBlockOrbP`. -/
structure IntraBlockOrbSpec {f : ℤ[X]} (ℓ : Labelling f) {cand : CartProdCand f.natDegree}
    {c : Fin cand.l} {z₀ : Fin f.natDegree} (d : IntraBlockOrbData f.natDegree cand c z₀) : Prop where
  pointOrbs_cov : ∀ x : Fin cand.m, ∃ B ∈ d.pointOrbs, x ∈ B
  pointOrbs_iff : ∀ x y : Fin cand.m, (∃ B ∈ d.pointOrbs, x ∈ B ∧ y ∈ B) ↔ ∃ σ ∈ coordCompGroup cand (GalLab f ℓ) c, σ x = y
  pairOrbs_cov : ∀ p : Fin 2 ↪ Fin cand.m, ∃ B ∈ d.pairOrbs, p ∈ B
  pairOrbs_iff : ∀ p q : Fin 2 ↪ Fin cand.m, (∃ B ∈ d.pairOrbs, p ∈ B ∧ q ∈ B) ↔ ∃ σ ∈ coordCompGroup cand (GalLab f ℓ) c, p.trans σ.toEmbedding = q
  orbitalGraphs_sound : ∀ Γ ∈ d.orbitalGraphs, ∃ p₀ : Fin 2 ↪ Fin cand.m, SymOrbitalSpec (coordCompGroup cand (GalLab f ℓ) c) p₀ Γ
  orbitalGraphs_complete : ∀ p₀ : Fin 2 ↪ Fin cand.m, ∃ Γ ∈ d.orbitalGraphs, SymOrbitalSpec (coordCompGroup cand (GalLab f ℓ) c) p₀ Γ
  pointStabOrbs_cov : ∀ y : Fin cand.m, ∃ B ∈ d.pointStabOrbs, y ∈ B
  pointStabOrbs_iff : ∀ y₁ y₂ : Fin cand.m, (∃ B ∈ d.pointStabOrbs, y₁ ∈ B ∧ y₂ ∈ B) ↔
    ∃ σ ∈ coordCompGroup cand (GalLab f ℓ) c, σ (cand.coord z₀ c) = cand.coord z₀ c ∧ σ y₁ = y₂
  anchoredPointOrbs_cov : ∀ x : Fin cand.m, ∃ B ∈ d.anchoredPointOrbs, x ∈ B
  anchoredPointOrbs_iff : ∀ x y : Fin cand.m, (∃ B ∈ d.anchoredPointOrbs, x ∈ B ∧ y ∈ B) ↔
    ∃ σ ∈ coordAnchoredGroup cand (GalLab f ℓ) c z₀, σ x = y

/-- **Soundness of `paIntraBlockOrbP`**. -/
theorem paIntraBlockOrbP_sound (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c : Fin cand.l} {z₀ : Fin f.natDegree} {d : IntraBlockOrbData f.natDegree cand c z₀}
    (hrun : (paIntraBlockOrbP f a cand c z₀).run O = some d) :
    IntraBlockOrbSpec ℓ d := by
  classical
  unfold paIntraBlockOrbP at hrun; rw [Prog.run_bind] at hrun
  cases hfib : (findFiberResP f a cand).run O with
  | none => rw [hfib] at hrun; simp at hrun
  | some fib =>
    rcases fib with ⟨c₀, blockPoly, blockApprox⟩; rw [hfib] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
    cases hpt1 : (paCoordTupleOrbP f a cand c₀ c 1).run O with
    | none => rw [hpt1] at hrun; simp at hrun
    | some pt1Orbs =>
      rw [hpt1] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
      cases hpair : (paCoordTupleOrbP f a cand c₀ c 2).run O with
      | none => rw [hpair] at hrun; simp at hrun
      | some pairOrbs =>
        rw [hpair] at hrun; simp only [Prog.run_bind] at hrun
        cases hanch : (paAnchoredPointOrbP f a cand c₀ c z₀).run O with
        | none => rw [hanch] at hrun; simp at hrun
        | some anchoredPointOrbs =>
          rw [hanch] at hrun; simp only [Prog.run_pure', Option.some.injEq] at hrun; subst hrun
          obtain ⟨-, hPt1Cov, hPt1Orb⟩ := paCoordTupleOrbP_sound hO hg hle hpt1
          obtain ⟨hPairNe, hPairCov, hPairOrb⟩ := paCoordTupleOrbP_sound hO hg hle hpair
          obtain ⟨-, hAnchCov, hAnchOrb⟩ := paAnchoredPointOrbP_sound hO hg hle hanch
          have hPtCov : ∀ x : Fin cand.m, ∃ B ∈ pt1Orbs.map (fun B => B.map fun e => e 0), x ∈ B := fun x => by
            obtain ⟨B, hB, hxB⟩ := hPt1Cov (mkSingEmb x)
            exact ⟨B.map fun e => e 0, List.mem_map.2 ⟨B, hB, rfl⟩, List.mem_map.2 ⟨mkSingEmb x, hxB, rfl⟩⟩
          have hPtOrb : ∀ x y : Fin cand.m,
              (∃ B ∈ pt1Orbs.map (fun B => B.map fun e => e 0), x ∈ B ∧ y ∈ B) ↔ ∃ σ ∈ coordCompGroup cand (GalLab f ℓ) c, σ x = y := fun x y => by
            refine ⟨fun ⟨B, hB, hx, hy⟩ => ?_, fun ⟨σ, hσ, hxy⟩ => ?_⟩
            · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.1 hB
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
              obtain ⟨σ, hσ, hσeq⟩ := (hPt1Orb p q).1 ⟨B₀, hB₀, hp, hq⟩
              exact ⟨σ, hσ, congrArg (fun e : Fin 1 ↪ Fin cand.m => e 0) hσeq⟩
            · obtain ⟨B₀, hB₀, hp, hq⟩ := (hPt1Orb (mkSingEmb x) (mkSingEmb y)).2
                ⟨σ, hσ, by apply DFunLike.ext; intro i; rw [Subsingleton.elim i 0]; exact hxy⟩
              exact ⟨B₀.map fun e => e 0, List.mem_map.2 ⟨B₀, hB₀, rfl⟩,
                List.mem_map.2 ⟨mkSingEmb x, hp, rfl⟩, List.mem_map.2 ⟨mkSingEmb y, hq, rfl⟩⟩
          have hGraph_single : ∀ p₀ : Fin 2 ↪ Fin cand.m, SymOrbitalSpec (coordCompGroup cand (GalLab f ℓ) c) p₀ (symOrbitalGraph pairOrbs p₀) := by
            intro p₀; have hs := symOrbitalGraph_adj_symm pairOrbs p₀; have hi := symOrbitalGraph_adj_irrefl pairOrbs p₀
            have htg : ∀ i j : Fin (symOrbitalGraph pairOrbs p₀).N,
                (symOrbitalGraph pairOrbs p₀).adj i j = true ↔ (symOrbitalGraph pairOrbs p₀).toGraph.Adj i j := fun i j => by
              simp only [GraphData.toGraph]
              constructor
              · intro h; refine ⟨(fun heq => by subst heq; rw [hi] at h; cases h), Or.inl h⟩
              · rintro ⟨-, h | h⟩
                · exact h
                · rw [hs]; exact h
            refine ⟨symOrbitalGraph_N pairOrbs p₀, hs, hi, fun σ hσ i j => Bool.eq_iff_iff.2 <| by
                rw [htg, htg]; exact symOrbitalGraph_invariant hPairOrb p₀ σ hσ i j,
              fun i j => (htg _ _).trans (symOrbitalGraph_adj_iff hPairOrb p₀ i j)⟩
          have hGraphsC : ∀ p₀, ∃ Γ ∈ (pairOrbs.filterMap List.head?).map (symOrbitalGraph pairOrbs),
              SymOrbitalSpec (coordCompGroup cand (GalLab f ℓ) c) p₀ Γ := fun p₀ => by
            obtain ⟨B, hB, hp₀B⟩ := hPairCov p₀; obtain ⟨r, rs, hBcons⟩ := List.exists_cons_of_ne_nil (hPairNe B hB).1
            obtain ⟨τ, hτ, hτeq⟩ := (hPairOrb r p₀).1 ⟨B, hB, by rw [hBcons]; exact List.mem_cons_self, hp₀B⟩
            obtain ⟨hN, h1, h2, h3, h4⟩ := hGraph_single r
            refine ⟨symOrbitalGraph pairOrbs r, List.mem_map.2 ⟨r, List.mem_filterMap.2 ⟨B, hB, by simp [hBcons]⟩, rfl⟩,
              hN, h1, h2, h3, fun i j => (h4 i j).trans ?_⟩
            have h0 : τ (r 0) = p₀ 0 := congrArg (fun e : Fin 2 ↪ Fin cand.m => e 0) hτeq
            have h1' : τ (r 1) = p₀ 1 := congrArg (fun e : Fin 2 ↪ Fin cand.m => e 1) hτeq
            exact ⟨fun h => h.elim (fun ⟨σ, hσ, s0, s1⟩ => Or.inl ⟨σ * τ⁻¹, Subgroup.mul_mem _ hσ (Subgroup.inv_mem _ hτ), by simp [← h0, s0], by simp [← h1', s1]⟩)
                (fun ⟨σ, hσ, s0, s1⟩ => Or.inr ⟨σ * τ⁻¹, Subgroup.mul_mem _ hσ (Subgroup.inv_mem _ hτ), by simp [← h0, s0], by simp [← h1', s1]⟩),
              fun h => h.elim (fun ⟨σ, hσ, s0, s1⟩ => Or.inl ⟨σ * τ, Subgroup.mul_mem _ hσ hτ, by simp [h0, s0], by simp [h1', s1]⟩)
                (fun ⟨σ, hσ, s0, s1⟩ => Or.inr ⟨σ * τ, Subgroup.mul_mem _ hσ hτ, by simp [h0, s0], by simp [h1', s1]⟩)⟩
          set x₀ := cand.coord z₀ c
          have hmk0 : ∀ {a b : Fin cand.m} (h : a ≠ b), mkPairEmb h 0 = a := fun _ => rfl
          have hmk1 : ∀ {a b : Fin cand.m} (h : a ≠ b), mkPairEmb h 1 = b := fun _ => rfl
          refine ⟨hPtCov, hPtOrb, hPairCov, hPairOrb,
            fun Γ hΓ => by obtain ⟨p₀, -, rfl⟩ := List.mem_map.1 hΓ; exact ⟨p₀, hGraph_single p₀⟩, hGraphsC,
            fun y => ?_, fun y₁ y₂ => ⟨?_, ?_⟩, hAnchCov, hAnchOrb⟩
          · by_cases hy : y = x₀
            · subst hy; exact ⟨[x₀], List.mem_cons_self, List.mem_singleton_self _⟩
            · obtain ⟨B, hB, hpB⟩ := hPairCov (mkPairEmb (Ne.symm hy))
              let Bf := B.filterMap fun q => if q 0 = x₀ then some (q 1) else none
              have hyBf : y ∈ Bf := List.mem_filterMap.2 ⟨mkPairEmb (Ne.symm hy), hpB, by simp [hmk0, hmk1]⟩
              exact ⟨Bf, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨B, hB, rfl⟩,
                by cases hBf : Bf with | nil => rw [hBf] at hyBf; cases hyBf | cons _ _ => rfl⟩), hyBf⟩
          · rintro ⟨B, hB, hy₁, hy₂⟩
            rcases List.mem_cons.1 hB with rfl | hB'
            · rw [List.mem_singleton] at hy₁ hy₂; subst hy₁; subst hy₂; exact ⟨1, Subgroup.one_mem _, rfl, rfl⟩
            · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hB').1
              obtain ⟨p, hp, hpy₁⟩ := List.mem_filterMap.1 hy₁; obtain ⟨q, hq, hqy₂⟩ := List.mem_filterMap.1 hy₂
              split_ifs at hpy₁ with hp0; split_ifs at hqy₂ with hq0
              obtain ⟨σ, hσ, hσeq⟩ := (hPairOrb p q).1 ⟨B₀, hB₀, hp, hq⟩
              exact ⟨σ, hσ, by simpa [hp0, hq0] using congrArg (fun e : Fin 2 ↪ Fin cand.m => e 0) hσeq,
                by simpa [Option.some.inj hpy₁, Option.some.inj hqy₂] using congrArg (fun e : Fin 2 ↪ Fin cand.m => e 1) hσeq⟩
          · rintro ⟨σ, hσ, hσ0, hσ1⟩
            by_cases hy₁ : y₁ = x₀
            · subst hy₁; have hy₂ : y₂ = x₀ := by rw [← hσ1, hσ0]
              subst hy₂; exact ⟨[x₀], List.mem_cons_self, List.mem_singleton_self _, List.mem_singleton_self _⟩
            · have hy₂ : y₂ ≠ x₀ := fun h => hy₁ (σ.injective (hσ1.trans (h.trans hσ0.symm)))
              have hpq : (mkPairEmb (Ne.symm hy₁)).trans σ.toEmbedding = mkPairEmb (Ne.symm hy₂) := by
                apply DFunLike.ext; intro i; fin_cases i
                · exact hσ0
                · exact hσ1
              obtain ⟨B, hB, hpB, hqB⟩ := (hPairOrb _ _).2 ⟨σ, hσ, hpq⟩
              let Bf := B.filterMap fun r => if r 0 = x₀ then some (r 1) else none
              have hy₁Bf : y₁ ∈ Bf := List.mem_filterMap.2 ⟨mkPairEmb (Ne.symm hy₁), hpB, by simp [hmk0, hmk1]⟩
              have hy₂Bf : y₂ ∈ Bf := List.mem_filterMap.2 ⟨mkPairEmb (Ne.symm hy₂), hqB, by simp [hmk0, hmk1]⟩
              exact ⟨Bf, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨B, hB, rfl⟩,
                by cases hBf : Bf with | nil => rw [hBf] at hy₁Bf; cases hy₁Bf | cons _ _ => rfl⟩), hy₁Bf, hy₂Bf⟩

/-- **Completeness of `paIntraBlockOrbP`**. -/
theorem paIntraBlockOrbP_complete (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (cand : CartProdCand f.natDegree) (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (c : Fin cand.l) (z₀ : Fin f.natDegree) :
    ∃ d, (paIntraBlockOrbP f a cand c z₀).run O = some d := by
  obtain ⟨c₀, _, _, hfib⟩ := findFiberResP_complete hO hg cand hle
  obtain ⟨hθ_inj, -, -⟩ := findFiberResP_sound hO hg cand hle hfib
  obtain ⟨pt1, hpt1⟩ := paCoordTupleOrbP_complete hO hg hle hθ_inj c (k := 1) (by omega)
  obtain ⟨pair, hpair⟩ := paCoordTupleOrbP_complete hO hg hle hθ_inj c (k := 2) (by omega)
  obtain ⟨anch, hanch⟩ := paAnchoredPointOrbP_complete hO hg hle hθ_inj c z₀
  unfold paIntraBlockOrbP
  rw [Prog.run_bind, hfib]; dsimp only; rw [Prog.run_bind, hpt1]; dsimp only
  rw [Prog.run_bind, hpair]; dsimp only; rw [Prog.run_bind, Prog.run_bind, hanch]
  exact ⟨_, rfl⟩

/-- **Polynomial cost bound for `paIntraBlockOrbP`**. -/
theorem paIntraBlockOrbP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree) (c : Fin cand.l) (z₀ : Fin f.natDegree),
      (paIntraBlockOrbP f a cand c z₀).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfib, hKfib⟩ := findFiberResP_cost hO hA
  let B0 : ℕ → ℕ := fun X => X ^ 3 + 3
  have hB0 : PolyB B0 := by dsimp only [B0]; polyB_auto
  obtain ⟨Kpt1, hKpt1⟩ := paCoordTupleOrbP_cost hO hA 1 hB0
  obtain ⟨Kpair, hKpair⟩ := paCoordTupleOrbP_cost hO hA 2 hB0
  obtain ⟨Kanch, hKanch⟩ := paAnchoredPointOrbP_cost hO hA hB0
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let P1 : ℕ → ℕ := fun X => cbd Kpt1 X
  let P2 : ℕ → ℕ := fun X => cbd Kpair X
  let St : ℕ → ℕ := fun X => (P2 X * (X * X + 1) + P2 X + P1 X + 1) * (K₀ * 3 ^ K₀)
  let G : ℕ → ℕ := fun X => cbd Kfib X + P1 X + P2 X + St X + cbd Kanch X
  have hG : PolyB G := by dsimp only [G, St, P2, P1]; polyB_auto
  obtain ⟨K, hK⟩ := hG; refine ⟨K, fun f a cand c z₀ => ?_⟩
  set X := inSize f a with hX; have hGX : G X ≤ cbd K X := hK X
  have hm_le : cand.m ≤ X := (cartProdCand_mul_le cand).2.2.trans ((natDegree_le_polySize f).trans (by simp [X, inSize]))
  obtain ⟨hfib_c, hfib_out⟩ := hKfib f a cand
  rw [← hX] at hfib_c hfib_out
  unfold paIntraBlockOrbP; rw [Prog.cost_bind]
  cases hfib : (findFiberResP f a cand).run O with
  | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact hfib_c.trans ((by dsimp only [G]; omega : _ ≤ G X).trans hGX)
  | some fib =>
    rcases fib with ⟨c₀, blockPoly, blockApprox⟩; dsimp only; rw [Prog.cost_bind]
    have hc₀_bl : bitLen c₀ ≤ B0 X := (bitLen_le_natAbs_add_two c₀).trans (by have := (hfib_out c₀ blockPoly blockApprox hfib).1; dsimp only [B0]; omega)
    obtain ⟨hpt1_c, hpt1_out⟩ := hKpt1 f a cand c₀ c (by rw [← hX]; exact hc₀_bl)
    obtain ⟨hpair_c, hpair_out⟩ := hKpair f a cand c₀ c (by rw [← hX]; exact hc₀_bl)
    have hanch_c := hKanch f a cand c₀ c z₀ (by rw [← hX]; exact hc₀_bl)
    rw [← hX] at hpt1_c hpt1_out hpair_c hpair_out hanch_c
    cases hpt1 : (paCoordTupleOrbP f a cand c₀ c 1).run O with
    | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G, P1]; omega : _ ≤ G X).trans hGX
    | some pt1Orbs =>
      dsimp only; rw [Prog.cost_bind]; have hp1 := hpt1_out pt1Orbs hpt1
      cases hpair : (paCoordTupleOrbP f a cand c₀ c 2).run O with
      | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G, P1, P2]; omega : _ ≤ G X).trans hGX
      | some pairOrbs =>
        dsimp only; rw [Prog.cost_bind, Prog.cost_bind]; have hp2 := hpair_out pairOrbs hpair
        have hst : (stepsLinP ((pairOrbs.filterMap List.head?).length * (cand.m * cand.m + 1) +
            (pairOrbs.map List.length).sum + pairOrbs.length + (pt1Orbs.map List.length).sum + pt1Orbs.length + 1)).cost O ≤ St X :=
          (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ (by
            have hreps : (pairOrbs.filterMap List.head?).length ≤ P2 X := (List.length_filterMap_le _ _).trans (by dsimp only [P2]; omega)
            have := Nat.mul_le_mul hreps (show cand.m * cand.m + 1 ≤ X * X + 1 by have := Nat.mul_le_mul hm_le hm_le; omega)
            dsimp only [P1, P2] at *; omega))
        cases hanch : (paAnchoredPointOrbP f a cand c₀ c z₀).run O with
        | none => dsimp only; simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G, P1, P2]; omega : _ ≤ G X).trans hGX
        | some _ => dsimp only; simp only [Prog.cost_pure', add_zero]; exact (by dsimp only [G, P1, P2]; omega : _ ≤ G X).trans hGX

end IntraBlockOrbitProofs

end Proofs

end GaloisGroups.E2E.Primitive.CartProdCore

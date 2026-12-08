import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvRec
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsRec
import GaloisGroups.E2E.Primitive.WreathLift.CosetBFS
import GaloisGroups.E2E.Primitive.WreathLift.Case2Sub2aHelpers

/-!
# Case 2 nonabelian layer: the `I₀`/`I₁` orbit decision (`Sub2bOrbit`)

Blueprint `blueprint_wreathlift.md` §3.4, module 12, step (B1).

The nonabelian layer has index set `I = [l] × [e]`, encoded as `Fin (l * e)` by
`finProdFinEquiv`. Given generators of the induced action on `I`, this module computes

* the `P̄`-orbits on `I` (`computeOrbitsP`) and their representatives (`orbitRepsP`);
* the split of `I` into the orbits whose representative satisfies a decidable test (`I₀`) and
  those whose representative does not (`I₁`) (`orbitSplitByP`).

It also assembles the invariant `z_M` from `normalSubgroupInvSLPP` (`orbitInvariantsP`) and the
linear-factor test for `g_{c,a}` over a number field from `askFactorNF` and `nfIsDegOne`
(`hasLinearFactorP`). The linear-factor test is identified with the existence of a root in the
number field (`hasLinearFactorP_true_iff_root`).

Main results: `orbitRepsP_spec`, `orbitSplitByP_spec`, `orbitInvariantsP_spec`,
`hasLinearFactorP_spec`, `hasLinearFactorP_true_iff_root`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.SimpleQuotients

/-! ## 1. The layer index set -/

/-- Index set `[l] × [e]` of the nonabelian layer: `l` blocks and `e` simple factors per block. -/
abbrev LayerIndex (l e : ℕ) := Fin l × Fin e

/-- Encoding of the layer index set as `Fin (l * e)`, the form on which the orbit routines run. -/
def layerIndexEquiv (l e : ℕ) : LayerIndex l e ≃ Fin (l * e) := finProdFinEquiv

/-- Pair of a block and a factor index, as a position of `Fin (l * e)`. -/
def layerIndexOfPair (l e : ℕ) (p : LayerIndex l e) : Fin (l * e) := layerIndexEquiv l e p

/-- Block and factor index represented by a position of `Fin (l * e)`. -/
def layerPairOfIndex (l e : ℕ) (i : Fin (l * e)) : LayerIndex l e := (layerIndexEquiv l e).symm i

@[simp]
theorem layerPairOfIndex_layerIndexOfPair (l e : ℕ) (p : LayerIndex l e) :
    layerPairOfIndex l e (layerIndexOfPair l e p) = p := by
  simp [layerPairOfIndex, layerIndexOfPair, layerIndexEquiv]

@[simp]
theorem layerIndexOfPair_layerPairOfIndex (l e : ℕ) (i : Fin (l * e)) :
    layerIndexOfPair l e (layerPairOfIndex l e i) = i := by
  simp only [layerPairOfIndex, layerIndexOfPair, layerIndexEquiv]
  exact Equiv.apply_symm_apply finProdFinEquiv i

/-! ## 2. Orbit representatives -/

/-- Representatives of the `⟨gens⟩`-orbits on `Fin d`: the head of every orbit of
`computeOrbitsP`. -/
def orbitRepsP (d : ℕ) (gens : List (Perm (Fin d))) : GProg (List (Fin d)) := do
  let orbs ← computeOrbitsP d gens
  pure (orbs.filterMap fun o => o.head?)

#assert_computable GaloisGroups.E2E.Primitive.orbitRepsP

private lemma head?_mem_of_ne_nil {α : Type*} {l : List α} (hne : l ≠ []) {r : α}
    (hr : l.head? = some r) : r ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hr
    subst hr
    exact List.mem_cons_self

private lemma length_filterMap_head? {d : ℕ} :
    ∀ {l : List (List (Fin d))}, (∀ o ∈ l, o ≠ []) →
      (l.filterMap fun o => o.head?).length = l.length
  | [], _ => rfl
  | a :: t, hne => by
    have ha : a ≠ [] := hne a (List.mem_cons_self)
    have ht : ∀ o ∈ t, o ≠ [] := fun o ho => hne o (List.mem_cons_of_mem _ ho)
    cases a with
    | nil => exact absurd rfl ha
    | cons x xs => simp [length_filterMap_head? ht]

private lemma nodup_filterMap_head? {d : ℕ} :
    ∀ {l : List (List (Fin d))}, l.Pairwise List.Disjoint →
      (∀ o ∈ l, o ≠ []) → (l.filterMap fun o => o.head?).Nodup
  | [], _, _ => by simp
  | a :: t, hdisj, hne => by
    have ha : a ≠ [] := hne a (List.mem_cons_self)
    have ht : ∀ o ∈ t, o ≠ [] := fun o ho => hne o (List.mem_cons_of_mem _ ho)
    have hdisj_t : t.Pairwise List.Disjoint := hdisj.of_cons
    have ih := nodup_filterMap_head? hdisj_t ht
    cases a with
    | nil => exact absurd rfl ha
    | cons x xs =>
      simp only [List.filterMap_cons, List.head?_cons]
      rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hx
      obtain ⟨o, ho, hhead⟩ := List.mem_filterMap.1 hx
      have hdisj_ao : List.Disjoint (x :: xs) o := (List.pairwise_cons.1 hdisj).1 o ho
      have hx_a : x ∈ (x :: xs) := List.mem_cons_self
      have hx_o : x ∈ o := head?_mem_of_ne_nil (ht o ho) hhead
      exact hdisj_ao hx_a hx_o

/-- Correctness of `orbitRepsP`: the representatives are the heads of the orbit partition, they
are distinct, and every point is in the orbit of one of them. -/
theorem orbitRepsP_spec (O : GOracle) {d : ℕ} (hd : 1 ≤ d) (gens : List (Perm (Fin d))) :
    let orbs := (computeOrbitsP d gens).run O
    let reps := (orbitRepsP d gens).run O
    reps.length = orbs.length ∧
    (∀ r ∈ reps, ∃ o ∈ orbs, o.head? = some r) ∧
    (∀ o ∈ orbs, ∃ r, o.head? = some r ∧ r ∈ reps) ∧
    reps.Nodup ∧
    (∀ x : Fin d, ∃ r ∈ reps, ∃ g ∈ genGroup gens, g r = x) := by
  dsimp only
  rw [show (orbitRepsP d gens).run O =
      ((computeOrbitsP d gens).run O).filterMap (fun o => o.head?) from by
    simp [orbitRepsP]]
  set orbs := (computeOrbitsP d gens).run O
  set reps := orbs.filterMap (fun o => o.head?)
  have hspec := computeOrbitsP_spec (O := O) hd gens
  have horbs_ne : ∀ o ∈ orbs, o ≠ [] := fun o ho => (hspec.2.1 o ho).1
  have hdisj : orbs.Pairwise List.Disjoint := hspec.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact length_filterMap_head? horbs_ne
  · intro r hr
    obtain ⟨o, ho, hhead⟩ := List.mem_filterMap.1 hr
    exact ⟨o, ho, hhead⟩
  · intro o ho
    cases o with
    | nil => exact absurd rfl (horbs_ne [] ho)
    | cons r t => exact ⟨r, by simp, List.mem_filterMap.2 ⟨r :: t, ho, by simp⟩⟩
  · exact nodup_filterMap_head? hdisj horbs_ne
  · intro x
    obtain ⟨o, ho, hxo⟩ := hspec.2.2.2.1 x
    cases o with
    | nil => exact absurd rfl (horbs_ne [] ho)
    | cons r t =>
      have hrmem : r ∈ reps := List.mem_filterMap.2 ⟨r :: t, ho, by simp⟩
      have hxr : x ∈ (r :: t) := hxo
      have hrr : r ∈ (r :: t) := List.mem_cons_self
      obtain ⟨g, hg, hgr⟩ := (hspec.2.1 (r :: t) ho).2.2.2 r x hrr hxr
      exact ⟨r, hrmem, g, hg, hgr⟩

/-! ## 3. The `I₀`/`I₁` split -/

/-- The Boolean tag of an orbit: the result of `test` on the head of the orbit, and `false` for
the empty orbit (which never occurs in `computeOrbitsP`). -/
private def orbitTagOf {d : ℕ} (test : Fin d → GProg Bool) (O : GOracle) :
    List (Fin d) → Bool
  | [] => false
  | r :: _ => (test r).run O

/-- One test call on the head of an orbit. -/
private def orbitTagStepP {d : ℕ} (test : Fin d → GProg Bool) (o : List (Fin d)) :
    GProg (List (Fin d) × Bool) :=
  match o with
  | [] => pure (o, false)
  | r :: _ =>
    (do
      let b ← test r
      pure (o, b))

private lemma orbitTagStepP_run {d : ℕ} (test : Fin d → GProg Bool) (O : GOracle)
    (o : List (Fin d)) :
    (orbitTagStepP test o).run O = (o, orbitTagOf test O o) := by
  cases o with
  | nil => rfl
  | cons r t => simp [orbitTagStepP, orbitTagOf]

/-- Partition the orbits of `⟨gens⟩` on `Fin d` by the result of `test` on their heads, and return
the union of the orbits with head test `true` (`I₀`) and with head test `false` (`I₁`). -/
def orbitSplitByP (d : ℕ) (gens : List (Perm (Fin d))) (test : Fin d → GProg Bool) :
    GProg (List (Fin d) × List (Fin d)) := do
  let orbs ← computeOrbitsP d gens
  let tagged ← orbs.mapM (orbitTagStepP test)
  pure (((tagged.filter fun p => p.2).map Prod.fst).flatten,
        ((tagged.filter fun p => !p.2).map Prod.fst).flatten)

#assert_computable GaloisGroups.E2E.Primitive.orbitSplitByP

/-- `orbitSplitByP` in terms of the orbit partition and the head test. -/
theorem orbitSplitByP_run (O : GOracle) (d : ℕ) (gens : List (Perm (Fin d)))
    (test : Fin d → GProg Bool) :
    (orbitSplitByP d gens test).run O =
      let orbs := (computeOrbitsP d gens).run O
      ((orbs.filter fun o => orbitTagOf test O o).flatten,
        (orbs.filter fun o => !orbitTagOf test O o).flatten) := by
  simp only [orbitSplitByP, Prog.run_bind, Prog.run_mapM, Prog.run_pure']
  rw [List.map_congr_left (fun o _ => orbitTagStepP_run test O o)]
  simp only [List.filter_map, List.map_map, Function.comp_def, List.map_id_fun']
  rfl

private lemma orbitTagOf_true {d : ℕ} (test : Fin d → GProg Bool) (O : GOracle)
    {o : List (Fin d)} (hne : o ≠ []) :
    orbitTagOf test O o = true ↔ ∃ r, o.head? = some r ∧ (test r).run O = true := by
  cases o with
  | nil => exact absurd rfl hne
  | cons r t => simp [orbitTagOf]

private lemma orbitTagOf_false {d : ℕ} (test : Fin d → GProg Bool) (O : GOracle)
    {o : List (Fin d)} (hne : o ≠ []) :
    orbitTagOf test O o = false ↔ ∃ r, o.head? = some r ∧ (test r).run O = false := by
  cases o with
  | nil => exact absurd rfl hne
  | cons r t => simp [orbitTagOf]

/-- Correctness of the `I₀`/`I₁` split. The two lists are duplicate-free and disjoint, an index
lies in `I₀` exactly when its orbit has a head that passes `test`, `I₁` is the complementary
set, and both parts are invariant under `⟨gens⟩`. -/
theorem orbitSplitByP_spec (O : GOracle) {d : ℕ} (hd : 1 ≤ d)
    (gens : List (Perm (Fin d))) (test : Fin d → GProg Bool) :
    let orbs := (computeOrbitsP d gens).run O
    let res := (orbitSplitByP d gens test).run O
    res.1 = (orbs.filter fun o => orbitTagOf test O o).flatten ∧
    res.2 = (orbs.filter fun o => !orbitTagOf test O o).flatten ∧
    res.1.Nodup ∧ res.2.Nodup ∧
    List.Disjoint res.1 res.2 ∧
    (∀ x : Fin d, x ∈ res.1 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = true) ∧
    (∀ x : Fin d, x ∈ res.2 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = false) ∧
    (∀ x : Fin d, x ∈ res.1 ∨ x ∈ res.2) ∧
    (∀ g ∈ genGroup gens, ∀ x ∈ res.1, g x ∈ res.1) ∧
    (∀ g ∈ genGroup gens, ∀ x ∈ res.2, g x ∈ res.2) := by
  dsimp only
  rw [orbitSplitByP_run]
  dsimp only
  set orbs := (computeOrbitsP d gens).run O
  set res1 := (orbs.filter fun o => orbitTagOf test O o).flatten
  set res2 := (orbs.filter fun o => !orbitTagOf test O o).flatten
  have hspec := computeOrbitsP_spec (O := O) hd gens
  have horbs_ne : ∀ o ∈ orbs, o ≠ [] := fun o ho => (hspec.2.1 o ho).1
  have hmem1 : ∀ x : Fin d, x ∈ res1 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = true := by
    intro x
    rw [show res1 = (orbs.filter fun o => orbitTagOf test O o).flatten from rfl, List.mem_flatten]
    constructor
    · rintro ⟨o, ho, hxo⟩
      exact ⟨o, (List.mem_filter.1 ho).1, hxo,
        (orbitTagOf_true test O (horbs_ne o (List.mem_filter.1 ho).1)).1
          (List.mem_filter.1 ho).2⟩
    · rintro ⟨o, ho, hxo, r, hr, htest⟩
      exact ⟨o, List.mem_filter_of_mem ho
        ((orbitTagOf_true test O (horbs_ne o ho)).2 ⟨r, hr, htest⟩), hxo⟩
  have hmem2 : ∀ x : Fin d, x ∈ res2 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = false := by
    intro x
    rw [show res2 = (orbs.filter fun o => !orbitTagOf test O o).flatten from rfl, List.mem_flatten]
    constructor
    · rintro ⟨o, ho, hxo⟩
      have htag : (!orbitTagOf test O o) = true := (List.mem_filter.1 ho).2
      exact ⟨o, (List.mem_filter.1 ho).1, hxo,
        (orbitTagOf_false test O (horbs_ne o (List.mem_filter.1 ho).1)).1
          (by simpa using htag)⟩
    · rintro ⟨o, ho, hxo, r, hr, htest⟩
      exact ⟨o, List.mem_filter_of_mem ho (by
        have := (orbitTagOf_false test O (horbs_ne o ho)).2 ⟨r, hr, htest⟩
        simpa using this), hxo⟩
  have hnd1 : res1.Nodup :=
    List.nodup_flatten.2 ⟨fun o ho => (hspec.2.1 o (List.mem_of_mem_filter ho)).2.1,
      hspec.2.2.1.filter (fun o => orbitTagOf test O o)⟩
  have hnd2 : res2.Nodup :=
    List.nodup_flatten.2 ⟨fun o ho => (hspec.2.1 o (List.mem_of_mem_filter ho)).2.1,
      hspec.2.2.1.filter (fun o => !orbitTagOf test O o)⟩
  have hdisj : List.Disjoint res1 res2 := by
    intro x hx1 hx2
    rw [List.mem_flatten] at hx1 hx2
    obtain ⟨o1, ho1, hx1o⟩ := hx1
    obtain ⟨o2, ho2, hx2o⟩ := hx2
    have ho1' : o1 ∈ orbs := (List.mem_filter.1 ho1).1
    have ho2' : o2 ∈ orbs := (List.mem_filter.1 ho2).1
    have htag1 : orbitTagOf test O o1 = true := (List.mem_filter.1 ho1).2
    have htag2 : (!orbitTagOf test O o2) = true := (List.mem_filter.1 ho2).2
    have htag2' : orbitTagOf test O o2 = false := by simpa using htag2
    have ho12 : o1 = o2 := by
      by_contra hne
      exact (hspec.2.2.1.forall ho1' ho2' hne) hx1o hx2o
    rw [ho12] at htag1
    rw [htag2'] at htag1
    exact Bool.noConfusion htag1
  have hcov : ∀ x : Fin d, x ∈ res1 ∨ x ∈ res2 := by
    intro x
    obtain ⟨o, ho, hxo⟩ := hspec.2.2.2.1 x
    cases htag : orbitTagOf test O o with
    | true => exact Or.inl (List.mem_flatten.2 ⟨o, List.mem_filter_of_mem ho htag, hxo⟩)
    | false =>
      exact Or.inr (List.mem_flatten.2 ⟨o, List.mem_filter_of_mem ho (by simp [htag]), hxo⟩)
  refine ⟨rfl, rfl, hnd1, hnd2, hdisj, hmem1, hmem2, hcov, ?_, ?_⟩
  · intro g hg x hx
    obtain ⟨o, ho, hxo, r, hr, htest⟩ := (hmem1 x).1 hx
    exact (hmem1 (g x)).2 ⟨o, ho, (hspec.2.1 o ho).2.2.1 g hg x hxo, r, hr, htest⟩
  · intro g hg x hx
    obtain ⟨o, ho, hxo, r, hr, htest⟩ := (hmem2 x).1 hx
    exact (hmem2 (g x)).2 ⟨o, ho, (hspec.2.1 o ho).2.2.1 g hg x hxo, r, hr, htest⟩

/-! ## 4. The invariant `z_M` -/

/-- Invariant SLPs `z_M` for a list of candidate normal subgroups, one `normalSubgroupInvSLPP`
call per candidate. In step (B1) the candidates are the normal subgroups `M ◁ H` with `H/M` a
fixed nonabelian simple group. -/
def orbitInvariantsP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (gGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
    (uCands : List (List (Perm (Fin f.natDegree)))) : GProg (List (SLP f.natDegree)) :=
  uCands.mapM fun u => normalSubgroupInvSLPP f a M gGens u pts

#assert_computable GaloisGroups.E2E.Primitive.orbitInvariantsP

/-- Each output of `orbitInvariantsP` is the `z_M` of one of the input normal subgroups and
satisfies `NormalSubInvOut`, by the specification of `normalSubgroupInvSLPP`. -/
theorem orbitInvariantsP_spec (O : GOracle) (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : ℕ}
    {gGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    {uCands : List (List (Perm (Fin f.natDegree)))}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) (hpts_ne : pts ≠ []) (hpts_nd : pts.Nodup)
    (hG : genGroup gGens ≤ GalLab f ℓ)
    (hUG : ∀ u ∈ uCands, genGroup u ≤ genGroup gGens)
    (hU_gal : ∀ u ∈ uCands, (genGroup u).relIndex (GalLab f ℓ) ≤ M)
    (hNorm : ∀ u ∈ uCands, ∀ g ∈ genGroup gGens, ∀ v ∈ genGroup u,
      g * v * g⁻¹ ∈ genGroup u)
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hKer : ∀ u ∈ uCands, genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup u) :
    let res := (orbitInvariantsP f a M gGens pts uCands).run O
    res.length = uCands.length ∧
    (∀ z ∈ res, ∃ u ∈ uCands,
      z = (normalSubgroupInvSLPP f a M gGens u pts).run O ∧
      NormalSubInvOut f ℓ (pts.length * M) gGens u pts z) := by
  dsimp only
  have hrun : (orbitInvariantsP f a M gGens pts uCands).run O =
      uCands.map (fun u => (normalSubgroupInvSLPP f a M gGens u pts).run O) := by
    simp only [orbitInvariantsP, Prog.run_mapM]
  refine ⟨?_, ?_⟩
  · rw [hrun, List.length_map]
  · intro z hz
    rw [hrun, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨u, hu, rfl,
      normalSubgroupInvSLPP_spec hO hA hPS hg hn hpts_ne hpts_nd hG (hUG u hu)
        (hU_gal u hu) (hNorm u hu) hGpts (hKer u hu)⟩

/-! ## 5. The linear-factor test for `g_{c,a}` -/

/-- Test whether `g` has a linear factor over the number field `K`: factor `g` over `K` and test
the factors for degree one. -/
def hasLinearFactorP (K : NFData) (g : NFPoly) : GProg Bool := do
  let fs ← askFactorNF K g
  pure (fs.any (nfIsDegOne K))

#assert_computable GaloisGroups.E2E.Primitive.hasLinearFactorP

@[simp]
theorem hasLinearFactorP_run (O : GOracle) (K : NFData) (g : NFPoly) :
    (hasLinearFactorP K g).run O = (ansFactorNF O K g).any (nfIsDegOne K) := by
  simp [hasLinearFactorP]

/-- The linear-factor test returns `true` exactly when the oracle factors of `g` over `K`
contain a factor of degree one. -/
theorem hasLinearFactorP_spec (O : GOracle) (hO : Level0Spec O)
    {K : NFData} {g : NFPoly} (hK : K.Valid) (hmon : (g.toK K).Monic) :
    (hasLinearFactorP K g).run O = true ↔
      ∃ h ∈ ansFactorNF O K g, (h.toK K).natDegree = 1 := by
  have hfac := hO.nfFactor K g hK hmon
  rw [hasLinearFactorP_run, List.any_eq_true]
  constructor
  · rintro ⟨h, hmem, hdeg⟩
    exact ⟨h, hmem,
      (nfIsDegOne_spec hK (hfac.1 h hmem).1 (hfac.1 h hmem).2).1 hdeg⟩
  · rintro ⟨h, hmem, hdeg⟩
    exact ⟨h, hmem,
      (nfIsDegOne_spec hK (hfac.1 h hmem).1 (hfac.1 h hmem).2).2 hdeg⟩

/-- Cost of the linear-factor test is the cost of one `factorNF` query. -/
theorem hasLinearFactorP_cost (O : GOracle) (K : NFData) (g : NFPoly) :
    (hasLinearFactorP K g).cost O = O.cost (.factorNF K g) := by
  simp [hasLinearFactorP, cost_askFactorNF]

/-- The linear-factor test is decided by the existence of a root of `g` in the number field. -/
theorem hasLinearFactorP_true_iff_root (O : GOracle) (hO : Level0Spec O)
    {K : NFData} {g : NFPoly} (hK : K.Valid) (hmon : (g.toK K).Monic) :
    (hasLinearFactorP K g).run O = true ↔ ∃ x : K.field, (g.toK K).IsRoot x := by
  have hfac := hO.nfFactor K g hK hmon
  constructor
  · intro htrue
    obtain ⟨h, hmem, hdeg⟩ := (hasLinearFactorP_spec O hO hK hmon).1 htrue
    have hmon_h := (hfac.1 h hmem).1
    have hirr_h := (hfac.1 h hmem).2
    have hC := (nfIsDegOne_root hK hmon_h hirr_h
      ((nfIsDegOne_spec hK hmon_h hirr_h).2 hdeg)).1
    set a : K.field := ⟨eltVal K (h.getD 0 []), eltVal_mem K _⟩ with ha
    have hmap : (h.toK K).map (algebraMap K.field ℂ) =
        (Polynomial.C a + Polynomial.X).map (algebraMap K.field ℂ) := by
      rw [NFPoly.map_toK, hC]
      simp [ha]
    have heq : h.toK K = Polynomial.C a + Polynomial.X :=
      Polynomial.map_injective (algebraMap K.field ℂ) (algebraMap K.field ℂ).injective hmap
    have hroot_h : (h.toK K).IsRoot (-a) := by
      rw [heq]
      simp [Polynomial.IsRoot]
    have hdvd : h.toK K ∣ g.toK K :=
      hfac.2 ▸ List.dvd_prod (List.mem_map_of_mem hmem)
    exact ⟨-a, Polynomial.IsRoot.dvd hroot_h hdvd⟩
  · rintro ⟨x, hx⟩
    have hprod := hfac.2
    have hprod_eval : ((ansFactorNF O K g).map (fun h => (h.toK K).eval x)).prod = 0 := by
      have h1 := congrArg (Polynomial.eval x) hprod
      rw [Polynomial.eval_list_prod, hx] at h1
      simpa [List.map_map, Function.comp_def] using h1
    obtain ⟨h, hmem, hzero⟩ :=
      List.mem_map.1 (List.prod_eq_zero_iff.1 hprod_eval)
    have hmon_h := (hfac.1 h hmem).1
    have hirr_h := (hfac.1 h hmem).2
    have hroot_h : (h.toK K).IsRoot x := hzero
    have hdvd : Polynomial.X - Polynomial.C x ∣ h.toK K :=
      (Polynomial.dvd_iff_isRoot).2 hroot_h
    have hXnotUnit : ¬ IsUnit (Polynomial.X - Polynomial.C x : K.field[X]) :=
      Polynomial.not_isUnit_of_natDegree_pos _ (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
    have hassoc : Associated (h.toK K) (Polynomial.X - Polynomial.C x) :=
      (hirr_h.dvd_iff.1 hdvd).resolve_left hXnotUnit
    have heq : h.toK K = Polynomial.X - Polynomial.C x :=
      Polynomial.eq_of_monic_of_associated hmon_h (Polynomial.monic_X_sub_C x) hassoc
    exact (hasLinearFactorP_spec O hO hK hmon).2
      ⟨h, hmem, by rw [heq, Polynomial.natDegree_X_sub_C]⟩

/-! ## 6. The B1 entry points -/

/-- The `I₀`/`I₁` split on the layer index set `[l] × [e]`, from generators of the induced
action on `Fin (l * e)`. -/
def b1OrbitSplitP (l e : ℕ) (igGens : List (Perm (Fin (l * e))))
    (test : Fin (l * e) → GProg Bool) :
    GProg (List (Fin (l * e)) × List (Fin (l * e))) :=
  orbitSplitByP (l * e) igGens test

#assert_computable GaloisGroups.E2E.Primitive.b1OrbitSplitP

/-- Representatives of the `P̄`-orbits on the layer index set. -/
def b1OrbitRepsP (l e : ℕ) (igGens : List (Perm (Fin (l * e)))) :
    GProg (List (Fin (l * e))) :=
  orbitRepsP (l * e) igGens

#assert_computable GaloisGroups.E2E.Primitive.b1OrbitRepsP

/-- Correctness of the B1 split, a specialization of `orbitSplitByP_spec` to `Fin (l * e)`. -/
theorem b1OrbitSplitP_spec (O : GOracle) (l e : ℕ) (hle : 1 ≤ l * e)
    (igGens : List (Perm (Fin (l * e)))) (test : Fin (l * e) → GProg Bool) :
    let orbs := (computeOrbitsP (l * e) igGens).run O
    let res := (b1OrbitSplitP l e igGens test).run O
    res.1 = (orbs.filter fun o => orbitTagOf test O o).flatten ∧
    res.2 = (orbs.filter fun o => !orbitTagOf test O o).flatten ∧
    res.1.Nodup ∧ res.2.Nodup ∧
    List.Disjoint res.1 res.2 ∧
    (∀ x : Fin (l * e), x ∈ res.1 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = true) ∧
    (∀ x : Fin (l * e), x ∈ res.2 ↔
      ∃ o ∈ orbs, x ∈ o ∧ ∃ r, o.head? = some r ∧ (test r).run O = false) ∧
    (∀ x : Fin (l * e), x ∈ res.1 ∨ x ∈ res.2) ∧
    (∀ g ∈ genGroup igGens, ∀ x ∈ res.1, g x ∈ res.1) ∧
    (∀ g ∈ genGroup igGens, ∀ x ∈ res.2, g x ∈ res.2) :=
  orbitSplitByP_spec (O := O) hle igGens test

end GaloisGroups.E2E.Primitive

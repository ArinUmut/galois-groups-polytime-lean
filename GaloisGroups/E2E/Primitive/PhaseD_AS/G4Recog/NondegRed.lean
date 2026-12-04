import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Descent

/-!
# Non-Degenerate `k`-Subspace Reduction (`N_k → S`) and Soundness
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.NondegRed`)

Provides:
1. Computable `chooseTuples`, `nKBlockPartsOfTuple`, `nKBlockOfTuple`, `nKBlockCands`, and
   `lemmaBBlockResolventP` (combining `PolyTools.{tupleOrbFastP, tupleOrbitalGraph,
   joinPartitions, lemmaBResolventsP}` with `CoreHelpers.subsetFamilyResolventP`).
2. Unconditional soundness `nKBlockOfTuple_sound` and `nKBlockCands_sound`: every emitted
   candidate `(M, B_pts)` satisfies `4 ≤ M ≤ 6 * n`, `IsSubsetFamily (GalLab f ℓ) B_pts`,
   and injective incidence `inc` (`liftPermViaInc?_spec`), with an associated
   `IsTupleBlockSystem O_orb parts (GalLab f ℓ)` for `PolyTools.lemmaBResolventsP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset Polynomial GaloisGroups GaloisGroups.E2E

/-! ## 1. Computable `N_k` Orbital-Join Block Extraction -/

/-- All ordered `r`-tuples drawn from `xs` (`length = xs.length ^ r`). -/
def chooseTuples {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | r + 1, xs => xs.flatMap fun x => (chooseTuples r xs).map (x :: ·)

theorem length_chooseTuples {α : Type*} (r : ℕ) (xs : List α) :
    (chooseTuples r xs).length = xs.length ^ r := by
  induction r with
  | zero => simp [chooseTuples]
  | succ k ih =>
    simp only [chooseTuples, List.length_flatMap, List.map_const', List.length_map, ih,
      List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_chooseTuples {α : Type*} :
    ∀ (r : ℕ) (xs : List α) (l : List α),
      l ∈ chooseTuples r xs ↔ l.length = r ∧ ∀ x ∈ l, x ∈ xs
  | 0, xs, l => by
    cases l <;> simp [chooseTuples]
  | r + 1, xs, l => by
    simp only [chooseTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      obtain ⟨hlen, hall⟩ := (mem_chooseTuples r xs t).1 ht
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hyt
      · exact hx
      · exact hall y hyt
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons x t =>
        refine ⟨x, hall x List.mem_cons_self, t, ?_, rfl⟩
        exact (mem_chooseTuples r xs t).2 ⟨by simpa using hlen, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩

/-- Check whether the incidence map `r ↦ canonFinList {y | r ∈ B_pts y}` is injective on `Fin n`. -/
def isIncInjectiveB {n M : ℕ} (B_pts : Fin M → List (Fin n)) : Bool :=
  let inc : Fin n → List (Fin M) := fun r =>
    canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_pts y))
  (List.finRange n).all fun r₁ =>
    (List.finRange n).all fun r₂ => (r₁ == r₂) || (inc r₁ != inc r₂)

/-- Raw tuple-block partition on `O_orb` obtained by joining the orbital graphs
`tupleOrbitalGraph O_orb orbs x₀ y` for `y ∈ ys`. -/
def nKBlockPartsOfTuple {n : ℕ} (O_orb : List (Fin 2 ↪ Fin n))
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)))
    (x₀ : Fin 2 ↪ Fin n) (ys : List (Fin 2 ↪ Fin n)) : List (List (Fin 2 ↪ Fin n)) :=
  let adjs : List (Fin O_orb.length → Fin O_orb.length → Bool) :=
    ys.map fun y => (tupleOrbitalGraph O_orb orbs x₀ y).adj
  (joinPartitions O_orb.length adjs).map fun comp => comp.map fun idx => O_orb.get idx

/-- Extract a verified `(M, B_pts)` point-subset candidate (`4 ≤ M ≤ 6 * n`, distinct `B_pts`,
injective `inc`) from the orbital-join partition `nKBlockPartsOfTuple O_orb orbs x₀ ys`. -/
def nKBlockOfTuple {n : ℕ} (O_orb : List (Fin 2 ↪ Fin n))
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)))
    (x₀ : Fin 2 ↪ Fin n) (ys : List (Fin 2 ↪ Fin n)) :
    Option (Σ M : ℕ, (Fin M → List (Fin n))) :=
  let parts := nKBlockPartsOfTuple O_orb orbs x₀ ys
  let M := parts.length
  if 4 ≤ M ∧ M ≤ 6 * n then
    let B_pts : Fin M → List (Fin n) := fun i =>
      canonFinList ((parts.get i).map fun ω => ω ⟨0, by omega⟩)
    if isDistinctCanon B_pts && isIncInjectiveB B_pts then some ⟨M, B_pts⟩ else none
  else none

/-- Uniform Levi-generator orbital-join depth (`r = 7` covers `Sp` (`≤ 5`), `SU` (`≤ 6`),
and `O` (`≤ 7`) uniformly). -/
def nKJoinDepth : ℕ := 7

/-- Generate all `N_k` point-subset candidates from the `0..4`-tuple orbits `o0..o4`. -/
def nKBlockCands {n : ℕ}
    (o0 : List (List (Fin 0 ↪ Fin n))) (o1 : List (List (Fin 1 ↪ Fin n)))
    (o2 : List (List (Fin 2 ↪ Fin n))) (o3 : List (List (Fin 3 ↪ Fin n)))
    (o4 : List (List (Fin 4 ↪ Fin n))) :
    List (Σ M : ℕ, (Fin M → List (Fin n))) :=
  let orbs : (k : ℕ) → List (List (Fin k ↪ Fin n)) := fun k =>
    match k with
    | 0 => o0 | 1 => o1 | 2 => o2 | 3 => o3 | 4 => o4 | _ => []
  o2.flatMap fun O_raw =>
    let O_orb := O_raw.eraseDups
    match O_orb with
    | [] => []
    | x₀ :: _ =>
      (chooseTuples nKJoinDepth O_orb).filterMap fun ys =>
        nKBlockOfTuple O_orb orbs x₀ ys

/-- Direct Lemma-B block-system resolvent wrapper around `PolyTools.lemmaBResolventsP` for any
orbital-join partition `nKBlockPartsOfTuple`. -/
def lemmaBBlockResolventP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (O_orb : List (Fin 2 ↪ Fin f.natDegree))
    (orbs : (k : ℕ) → List (List (Fin k ↪ Fin f.natDegree)))
    (x₀ : Fin 2 ↪ Fin f.natDegree) (ys : List (Fin 2 ↪ Fin f.natDegree)) :
    GProg (Option (ℕ × ℤ × ℤ[X] × List (ℚ × ℚ))) :=
  lemmaBResolventsP f a 2 O_orb (nKBlockPartsOfTuple O_orb orbs x₀ ys)

#assert_computable chooseTuples isIncInjectiveB nKBlockPartsOfTuple nKBlockOfTuple
  nKJoinDepth nKBlockCands lemmaBBlockResolventP

/-! ## 2. Unconditional Soundness of `nKBlockPartsOfTuple`, `nKBlockOfTuple`, and `nKBlockCands` -/

section NondegRedSound

theorem isIncInjectiveB_iff_nodup {n M : ℕ} (B_pts : Fin M → List (Fin n)) :
    isIncInjectiveB B_pts = true ↔
      ((List.finRange n).map fun r =>
        canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_pts y))).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange n)]
  simp only [isIncInjectiveB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · intro h r₁ r₂ heq
    exact (h r₁ r₂).resolve_right (not_not.2 heq)
  · intro h r₁ r₂
    by_cases heq : r₁ = r₂
    · exact Or.inl heq
    · exact Or.inr fun hc => heq (h r₁ r₂ hc)

/-- Every orbital-join partition `nKBlockPartsOfTuple O_orb orbs x₀ ys` of a `G`-closed `Nodup`
pair orbit `O_orb` is a `G`-invariant `IsTupleBlockSystem`. -/
theorem nKBlockPartsOfTuple_isTupleBlockSystem {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {O_orb : List (Fin 2 ↪ Fin n)} (hnd : O_orb.Nodup)
    (hclosed : ∀ π ∈ G, ∀ ω ∈ O_orb, ω.trans π.toEmbedding ∈ O_orb)
    {orbs : (k : ℕ) → List (List (Fin k ↪ Fin n))}
    (horbs : ∀ k ≤ 4, ∀ x y : Fin k ↪ Fin n,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    (x₀ : Fin 2 ↪ Fin n) (ys : List (Fin 2 ↪ Fin n)) :
    IsTupleBlockSystem O_orb (nKBlockPartsOfTuple O_orb orbs x₀ ys) G := by
  let adjs : List (Fin O_orb.length → Fin O_orb.length → Bool) :=
    ys.map fun y => (tupleOrbitalGraph O_orb orbs x₀ y).adj
  let comps := joinPartitions O_orb.length adjs
  let Γ := unionGraphData O_orb.length adjs
  have hcomps_eq : comps = graphComponents Γ := rfl
  have hparts_eq : nKBlockPartsOfTuple O_orb orbs x₀ ys =
      comps.map fun c => c.map fun idx => O_orb.get idx := rfl
  rw [hparts_eq]
  have hget_inj : Function.Injective (fun idx : Fin O_orb.length => O_orb.get idx) := fun a b h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  have hgc_outer_nodup : (graphComponents Γ).Nodup := by
    have hrep : (compReps Γ).Nodup := (List.nodup_finRange Γ.N).filter _
    rw [graphComponents_eq, List.nodup_map_iff_inj_on hrep]
    intro i₁ hi₁ i₂ hi₂ hEq
    have h12 : Γ.toGraph.Reachable i₁ i₂ :=
      (mem_compBlock_iff Γ i₁ i₂).1 (hEq ▸ (mem_compBlock_iff Γ i₂ i₂).2 (SimpleGraph.Reachable.refl i₂))
    rw [mem_compReps_iff] at hi₁ hi₂
    exact Fin.ext (le_antisymm (hi₁ i₂ h12) (hi₂ i₁ h12.symm))
  have hlen_comps : (comps.map fun c => c.map fun idx => O_orb.get idx).length = comps.length :=
    List.length_map _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hB
    intro hnil
    exact graphComponents_nonempty Γ c hc (List.map_eq_nil_iff.1 hnil)
  · intro B hB
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hB
    exact (graphComponents_nodup Γ c hc).map hget_inj
  · intro B hB ω hω
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hB
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hω
    exact List.get_mem O_orb idx
  · intro i j hij ω hωi hωj
    let i' : Fin comps.length := ⟨i.1, hlen_comps ▸ i.2⟩
    let j' : Fin comps.length := ⟨j.1, hlen_comps ▸ j.2⟩
    have hgi : (comps.map fun c => c.map fun idx => O_orb.get idx).get i =
        (comps.get i').map fun idx => O_orb.get idx := by simp [i']
    have hgj : (comps.map fun c => c.map fun idx => O_orb.get idx).get j =
        (comps.get j').map fun idx => O_orb.get idx := by simp [j']
    rw [hgi] at hωi; rw [hgj] at hωj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hωi
    obtain ⟨b, hb, hab⟩ := List.mem_map.1 hωj
    have hab' : a = b := hget_inj hab.symm
    subst hab'
    have hceq := graphComponents_disjoint Γ
      (comps.get i') (List.get_mem _ _)
      (comps.get j') (List.get_mem _ _) a ha hb
    have hidx : i'.1 = j'.1 := (List.Nodup.getElem_inj_iff hgc_outer_nodup).1 hceq
    exact hij (Fin.ext hidx)
  · intro π hπ i
    have hcl1 : ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb := fun u =>
      hclosed π hπ _ (List.get_mem O_orb u)
    have hcl2 : ∀ u : Fin O_orb.length, (O_orb.get u).trans π⁻¹.toEmbedding ∈ O_orb := fun u =>
      hclosed π⁻¹ (G.inv_mem hπ) _ (List.get_mem O_orb u)
    let σ := permOnTupleList O_orb hnd π hcl1 hcl2
    have hσ_adj : ∀ adj ∈ adjs, ∀ u v : Fin O_orb.length,
        (GraphData.mk O_orb.length adj).toGraph.Adj (σ u) (σ v) ↔
          (GraphData.mk O_orb.length adj).toGraph.Adj u v := by
      intro adj hadj u v
      obtain ⟨y, _, rfl⟩ := List.mem_map.1 hadj
      exact tupleOrbitalGraph_invariant O_orb hnd orbs horbs x₀ y π hπ hcl1 hcl2 u v
    have hΓ_inv : ∀ u v : Fin Γ.N, Γ.toGraph.Adj (σ u) (σ v) ↔ Γ.toGraph.Adj u v := fun u v => by
      have h1 := unionGraphData_adj O_orb.length adjs (σ u) (σ v)
      have h2 := unionGraphData_adj O_orb.length adjs u v
      exact h1.trans ((exists_congr fun adj => and_congr_right fun hadj => hσ_adj adj hadj u v).trans h2.symm)
    let i' : Fin comps.length := ⟨i.1, hlen_comps ▸ i.2⟩
    let ci := comps.get i'
    have hci : ci ∈ graphComponents Γ := List.get_mem comps i'
    obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil ci (graphComponents_nonempty Γ ci hci)
    obtain ⟨cj, hcj, hσu₀⟩ := graphComponents_cover Γ (σ u₀)
    obtain ⟨jIdx, hjIdx, hcj_eq⟩ := List.getElem_of_mem hcj
    have hj_lt : jIdx < (comps.map fun c => c.map fun idx => O_orb.get idx).length := by
      rw [hlen_comps]; exact hjIdx
    refine ⟨⟨jIdx, hj_lt⟩, fun ω => ?_⟩
    have hgi : (comps.map fun c => c.map fun idx => O_orb.get idx).get i =
        ci.map fun idx => O_orb.get idx := by simp [ci, i']
    have hgj : (comps.map fun c => c.map fun idx => O_orb.get idx).get ⟨jIdx, hj_lt⟩ =
        cj.map fun idx => O_orb.get idx := by
      simp only [List.get_eq_getElem, List.getElem_map]
      exact congrArg (List.map fun idx => O_orb.get idx) hcj_eq
    rw [hgi, hgj]
    let iso : Γ.toGraph ≃g Γ.toGraph := ⟨σ, fun {a b} => hΓ_inv a b⟩
    have hreach_iso : ∀ a b : Fin O_orb.length,
        Γ.toGraph.Reachable (σ a) (σ b) ↔ Γ.toGraph.Reachable a b := fun a b =>
      ⟨fun ⟨w⟩ => by
        have h1 : Γ.toGraph.Reachable (iso.symm (σ a)) (iso.symm (σ b)) := ⟨w.map iso.symm.toHom⟩
        have ha : iso.symm (σ a) = a := σ.symm_apply_apply a
        have hb : iso.symm (σ b) = b := σ.symm_apply_apply b
        rwa [ha, hb] at h1,
       fun ⟨w⟩ => ⟨w.map iso.toHom⟩⟩
    constructor
    · intro hmem_j
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hmem_j
      have hreach2 : Γ.toGraph.Reachable (σ u₀) v :=
        (graphComponents_same_iff Γ (σ u₀) v).1 ⟨cj, hcj, hσu₀, hv⟩
      have hreach1 : Γ.toGraph.Reachable u₀ (σ⁻¹ v) := by
        rw [← hreach_iso, perm_apply_inv_self]; exact hreach2
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff Γ u₀ (σ⁻¹ v)).2 hreach1
      have hc'eq : c' = ci := graphComponents_disjoint Γ c' hc' ci hci u₀ h1' hu₀
      subst hc'eq
      refine ⟨O_orb.get (σ⁻¹ v), List.mem_map.2 ⟨σ⁻¹ v, h2', rfl⟩, ?_⟩
      have h1 := permOnTupleList_apply O_orb hnd π hcl1 hcl2 (σ⁻¹ v)
      change O_orb.get (σ (σ⁻¹ v)) = _ at h1
      rw [perm_apply_inv_self] at h1
      exact h1
    · rintro ⟨_, hmem_i, rfl⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hmem_i
      have hreach1 : Γ.toGraph.Reachable u₀ u :=
        (graphComponents_same_iff Γ u₀ u).1 ⟨ci, hci, hu₀, hu⟩
      have hreach2 : Γ.toGraph.Reachable (σ u₀) (σ u) := (hreach_iso u₀ u).2 hreach1
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff Γ (σ u₀) (σ u)).2 hreach2
      have hc'eq : c' = cj := graphComponents_disjoint Γ c' hc' cj hcj (σ u₀) h1' hσu₀
      subst hc'eq
      exact List.mem_map.2 ⟨σ u, h2', permOnTupleList_apply O_orb hnd π hcl1 hcl2 u⟩

/-- Unconditional soundness of `nKBlockOfTuple`: every emitted `(M, B_pts)` satisfies
`4 ≤ M ≤ 6 * n`, `IsSubsetFamily G B_pts`, and injective `inc` (`liftPermViaInc?_spec`). -/
theorem nKBlockOfTuple_sound {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {O_orb : List (Fin 2 ↪ Fin n)} (hnd : O_orb.Nodup)
    (hclosed : ∀ π ∈ G, ∀ ω ∈ O_orb, ω.trans π.toEmbedding ∈ O_orb)
    {orbs : (k : ℕ) → List (List (Fin k ↪ Fin n))}
    (horbs : ∀ k ≤ 4, ∀ x y : Fin k ↪ Fin n,
      (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)
    {x₀ : Fin 2 ↪ Fin n} {ys : List (Fin 2 ↪ Fin n)}
    {M : ℕ} {B_pts : Fin M → List (Fin n)}
    (hres : nKBlockOfTuple O_orb orbs x₀ ys = some ⟨M, B_pts⟩) :
    4 ≤ M ∧ M ≤ 6 * n ∧
    IsSubsetFamily G B_pts ∧
    ((List.finRange n).map fun r =>
      canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_pts y))).Nodup := by
  have hsys := nKBlockPartsOfTuple_isTupleBlockSystem hnd hclosed horbs x₀ ys
  unfold nKBlockOfTuple at hres
  dsimp only at hres
  split_ifs at hres with hsz hchk
  obtain ⟨rfl, hB⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hres)
  obtain rfl := eq_of_heq hB
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨hdist, hinc⟩ := hchk
  set parts := nKBlockPartsOfTuple O_orb orbs x₀ ys
  have hB_inj : Function.Injective (fun i : Fin parts.length =>
      (canonFinList ((parts.get i).map fun ω => ω ⟨0, by omega⟩)).toFinset) := by
    intro i j hij
    dsimp only at hij
    rw [canonFinList_toFinset, canonFinList_toFinset] at hij
    have hcan : canonFinList ((parts.get i).map fun ω => ω ⟨0, by omega⟩) =
        canonFinList ((parts.get j).map fun ω => ω ⟨0, by omega⟩) :=
      (canonFinList_eq_iff _ _).2 hij
    simp only [isDistinctCanon, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hdist
    exact (hdist i j).resolve_right (not_not.2 hcan)
  have hB_inv : ∀ π ∈ G, ∀ i : Fin parts.length, ∃ j : Fin parts.length,
      (canonFinList ((parts.get i).map fun ω => ω ⟨0, by omega⟩)).toFinset.map π.toEmbedding =
        (canonFinList ((parts.get j).map fun ω => ω ⟨0, by omega⟩)).toFinset := by
    intro π hπ i
    obtain ⟨j, hj⟩ := hsys.2.2.2.2 π hπ i
    refine ⟨j, ?_⟩
    rw [canonFinList_toFinset, canonFinList_toFinset]
    ext y
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨ω.trans π.toEmbedding, (hj _).2 ⟨ω, hω, rfl⟩, rfl⟩
    · rintro ⟨ω', hω', rfl⟩
      obtain ⟨ω, hω, rfl⟩ := (hj ω').1 hω'
      exact ⟨ω ⟨0, by omega⟩, ⟨ω, hω, rfl⟩, rfl⟩
  exact ⟨hsz.1, hsz.2, ⟨hB_inj, hB_inv⟩, (isIncInjectiveB_iff_nodup _).1 hinc⟩

/-- Unconditional soundness of `nKBlockCands` when fed `(tupleOrbFastP f a k).run O` (`k = 0..4`). -/
theorem nKBlockCands_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {B_pts : Fin M → List (Fin f.natDegree)}
    (hmem : (⟨M, B_pts⟩ : Σ M : ℕ, (Fin M → List (Fin f.natDegree))) ∈
      nKBlockCands ((tupleOrbFastP f a 0).run O) ((tupleOrbFastP f a 1).run O)
        ((tupleOrbFastP f a 2).run O) ((tupleOrbFastP f a 3).run O)
        ((tupleOrbFastP f a 4).run O)) :
    4 ≤ M ∧ M ≤ 6 * f.natDegree ∧
    IsSubsetFamily (GalLab f ℓ) B_pts ∧
    ((List.finRange f.natDegree).map fun r =>
      canonFinList ((List.finRange M).filter fun y => decide (r ∈ B_pts y))).Nodup := by
  unfold nKBlockCands at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨O_raw, hO_mem, hsub⟩ := hmem
  cases hO_eq : O_raw.eraseDups with
  | nil => rw [hO_eq] at hsub; simp at hsub
  | cons x₀ rest =>
    rw [hO_eq] at hsub
    obtain ⟨ys, _, hres⟩ := List.mem_filterMap.1 hsub
    have hO_nd : (x₀ :: rest).Nodup := hO_eq ▸ nodup_eraseDups_g5 O_raw
    have hO_closed : ∀ π ∈ GalLab f ℓ, ∀ ω ∈ x₀ :: rest, ω.trans π.toEmbedding ∈ x₀ :: rest := by
      intro π hπ ω hω
      have hω_raw : ω ∈ O_raw := List.mem_eraseDups.1 (hO_eq.symm ▸ hω)
      have htr_raw : ω.trans π.toEmbedding ∈ O_raw :=
        (tupleOrbFastP_block_closed hO hg 2 O_raw hO_mem ω hω_raw
          (ω.trans π.toEmbedding)).2 ⟨π, hπ, rfl⟩
      exact hO_eq ▸ List.mem_eraseDups.2 htr_raw
    let orbs : (k : ℕ) → List (List (Fin k ↪ Fin f.natDegree)) := fun k =>
      match k with
      | 0 => (tupleOrbFastP f a 0).run O | 1 => (tupleOrbFastP f a 1).run O
      | 2 => (tupleOrbFastP f a 2).run O | 3 => (tupleOrbFastP f a 3).run O
      | 4 => (tupleOrbFastP f a 4).run O | _ => []
    have horbs : ∀ k ≤ 4, ∀ x y : Fin k ↪ Fin f.natDegree,
        (∃ B ∈ orbs k, x ∈ B ∧ y ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y := by
      intro k hk x y
      interval_cases k
      · exact (tupleOrbFastP_spec hO hg 0).2 x y
      · exact (tupleOrbFastP_spec hO hg 1).2 x y
      · exact (tupleOrbFastP_spec hO hg 2).2 x y
      · exact (tupleOrbFastP_spec hO hg 3).2 x y
      · exact (tupleOrbFastP_spec hO hg 4).2 x y
    exact nKBlockOfTuple_sound hO_nd hO_closed horbs hres

end NondegRedSound

end GaloisGroups.E2E.Primitive

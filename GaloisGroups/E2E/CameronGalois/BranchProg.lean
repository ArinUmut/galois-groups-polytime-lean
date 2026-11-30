import Mathlib
import GaloisGroups.E2E.CameronGalois.Orbitals
import GaloisGroups.E2E.CameronGalois.StructComp

/-!
# Algorithm 3.7 (inventory C.17) and the correctness of its outputs (Theorem 3.8, first claim)

`cameronProg`, a computable program over the subroutines `progT`, `progR`, `progL`:

1. the orbits of `G` on ordered pairs of roots (`IsResolventTupleOrbitsAlg`, `t = 2`);
2. for every ordered pair `x₀` of distinct roots (`pairList`, `n(n-1)` candidates), the orbital
   graph `Γ_{x₀}`, its Cartesian prime factorization ([FHS85], query `cartesianFactor`) and
   Proposition 3.3 on it (`structOfC`); the structures obtained are sorted by `r`;
3. `structProg` on each structure in this order; the first output is returned;
4. no output (`none`) otherwise.

Uncharged local steps:
* `pairList n`: the `n(n-1)` ordered pairs of distinct roots;
* `orbitGraphData orb x₀`: `n²` membership tests `SameBlock orb x₀ (i, j)`, each a search of the
  orbit list `orb` (linear in its length);
* `structOfC`: the check `CoordOK` of the coordinates returned by [FHS85] (`n²` adjacency
  comparisons and `n²` coordinate comparisons), the recognition of each factor as a Johnson graph
  (`johnsonRecognize`, polynomial in the factor size) and the assembly of the isomorphism;
* `sortByR`: a merge sort of at most `n(n-1)` structures.

`cameronProg_sound`: for primitive `G`, every output generates `G`.

The candidates of step 2 are all ordered pairs rather than the first elements of the orbit lists:
the count `n(n-1)` of factorization queries is then independent of the length of the answer `orb`.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

/-- The query `cartesianFactor Γ` [FHS85], with its answer typed. -/
def askFHS (Γd : GraphData) : GProg (FHSOut Γd.N) := ask (.cartesianFactor Γd)

theorem run_askFHS (O : GOracle) (Γd : GraphData) : (askFHS Γd).run O = ansFHS O Γd := rfl

theorem cost_askFHS (O : GOracle) (Γd : GraphData) :
    (askFHS Γd).cost O = O.cost (.cartesianFactor Γd) := Prog.cost_ask O _

variable {n : ℕ}

/-- The ordered pairs of distinct points of `[n]`. -/
def pairList (n : ℕ) : List (Fin 2 ↪ Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).filterMap fun j => if h : i ≠ j then some (pairEmb i j h) else none

theorem mem_pairList (x : Fin 2 ↪ Fin n) : x ∈ pairList n := by
  have h : x 0 ≠ x 1 := fun h => absurd (x.injective h) (by decide)
  have hx : pairEmb (x 0) (x 1) h = x := Function.Embedding.ext fun a => by fin_cases a <;> rfl
  simp only [pairList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  exact ⟨x 0, x 1, by rw [dif_pos h, hx]⟩

theorem length_pairList_le (n : ℕ) : (pairList n).length ≤ n * n := by
  rw [pairList, List.length_flatMap]
  have := List.sum_le_length_nsmul ((List.finRange n).map fun i => ((List.finRange n).filterMap
    fun j => if h : i ≠ j then some (pairEmb i j h) else none).length) n (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (List.length_filterMap_le _ _).trans (List.length_finRange).le)
  simpa using this

/-- The structure found on the orbital graph of `x₀`. -/
def repStruct (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n) :
    GProg (Option (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :=
  askFHS (orbitGraphData orb x₀) >>= fun out =>
    pure ((structOfC (orbitGraphData orb x₀) out).map fun S => ⟨x₀, S⟩)

/-- All structures, one for each pair where Proposition 3.3 succeeds. -/
def structList (orb : List (List (Fin 2 ↪ Fin n))) :
    GProg (List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :=
  (fun l => l.filterMap id) <$> (pairList n).mapM (repStruct orb)

/-- The structures sorted by `r`. -/
def sortByR {orb : List (List (Fin 2 ↪ Fin n))}
    (L : List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :
    List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph) :=
  L.mergeSort fun p q => decide (p.2.r ≤ q.2.r)

variable (progT : TupProg) (progR : ResProg) (progL : LanProg)

/-- **Algorithm 3.7.** -/
def cameronProg (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  progT f a 2 >>= fun orb =>
  structList orb >>= fun L =>
  firstSomeM (fun p => structProg (f := f) p.2 progT progR progL a) (sortByR L)

theorem mem_structList {O : GOracle} {orb : List (List (Fin 2 ↪ Fin n))}
    {p : Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph}
    (hp : p ∈ (structList orb).run O) :
    structOfC (orbitGraphData orb p.1) (ansFHS O (orbitGraphData orb p.1)) = some p.2 := by
  simp only [structList, Prog.run_map, Prog.run_mapM, List.mem_filterMap, List.mem_map, id] at hp
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := hp
  simp only [repStruct, Prog.run_bind, run_askFHS, Prog.run_pure'] at hx
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact hS

theorem mem_structList_iff {O : GOracle} {orb : List (List (Fin 2 ↪ Fin n))}
    {p : Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph} :
    p ∈ (structList orb).run O ↔
      structOfC (orbitGraphData orb p.1) (ansFHS O (orbitGraphData orb p.1)) = some p.2 := by
  refine ⟨mem_structList, fun h => ?_⟩
  simp only [structList, Prog.run_map, Prog.run_mapM, List.mem_filterMap, List.mem_map, id]
  refine ⟨_, ⟨p.1, mem_pairList p.1, rfl⟩, ?_⟩
  simp only [repStruct, Prog.run_bind, run_askFHS, Prog.run_pure', h, Option.map_some]

theorem length_structList_le (O : GOracle) (orb : List (List (Fin 2 ↪ Fin n))) :
    ((structList orb).run O).length ≤ n * n := by
  simp only [structList, Prog.run_map, Prog.run_mapM]
  exact (List.length_filterMap_le _ _).trans ((List.length_map _).le.trans (length_pairList_le n))

/-- **Theorem 3.8, first claim**: every output of Algorithm 3.7 generates `G` (for primitive `G`). -/
theorem cameronProg_sound {O : GOracle} {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    (hLLL : LLLSpec O) (hSix : SixTransitiveGiant)
    (hAut : AutAlternating) (hIM : ImrichMillerPower) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hgood : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (h : (cameronProg progT progR progL f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  haveI : MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  unfold cameronProg at h
  simp only [Prog.run_bind] at h
  obtain ⟨⟨x, S⟩, hp, hrun⟩ := firstSomeM_eq_some h
  rw [sortByR, List.mem_mergeSort] at hp
  have hS' := mem_structList hp
  obtain ⟨hm, hk, h5, -, hr⟩ := structOfC_sound hS'
  have hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω',
      (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj (g ω) (g ω') ↔
        (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj ω ω' :=
    fun g hg ω ω' => orbitGraph_invariant (G := GalLab f ℓ) (hT f a ℓ 2 hgood) x g hg ω ω'
  exact structProg_sound ℓ S hT hR hL hLLL hSix hAut hIM hgood hG hk hm h5 hr hrun

end GaloisGroups
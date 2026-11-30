import Mathlib
import GaloisGroups.E2E.CameronGalois.Orbitals

/-!
# Algorithm 3.7 (inventory C.17) and the correctness of its outputs (Theorem 3.8, first claim)

`cameronProg`:

1. the orbits of `G` on ordered pairs of roots (`ResolventTupleOrbitsSpec`, `t = 2`);
2. for the representative `x₀` of every orbit, the orbital graph `Γ_{x₀}`, its Cartesian prime
   factorization ([FHS85], query `cartesianFactor`) and Proposition 3.3 on it (`structOf`, the cameron
   package's `structureAlg`); the structures obtained are sorted by `r`;
3. `structProg` on each structure in this order; the first output is returned;
4. no output (`none`) otherwise.

`cameronProg_sound`: for primitive `G`, every output generates `G`.
-/

namespace GaloisGroups

open Polynomial Equiv E2E

open scoped Classical

noncomputable section

/-- The query `cartesianFactor Γ` [FHS85], with its answer typed. -/
def askFHS (Γd : GraphData) : GProg (FHSOut Γd.N) := ask (.cartesianFactor Γd)

theorem run_askFHS (O : GOracle) (Γd : GraphData) : (askFHS Γd).run O = ansFHS O Γd := rfl

/-- **Proposition 3.3 on an answer of the factorization oracle**: if the answer is a factorization
into prime graphs with coordinates, the algorithm `structureAlg` of the cameron package. -/
def structOf (Γd : GraphData) (out : FHSOut Γd.N) : Option (ProductStructure Γd.toGraph) :=
  if h : (∀ i, E2E.IsPrimeGraph (out.factorGraph i)) ∧
      ∃ e : Γd.toGraph ≃g piBox out.factorGraph, ⇑e = out.coord then
    structureAlg
      ({ r := out.s
         V := fun i => Fin (out.sizes i)
         F := out.factorGraph
         prime := fun i => isPrimeGraph_of_E2E (h.1 i)
         iso := ⟨h.2.choose.toEquiv, h.2.choose.map_rel_iff'⟩ } : CartFactorization Γd.toGraph)
  else none

variable {n : ℕ}

/-- The structure found on the orbital graph of `x₀`. -/
def repStruct (orb : List (List (Fin 2 ↪ Fin n))) (x₀ : Fin 2 ↪ Fin n) :
    GProg (Option (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :=
  askFHS (orbitGraphData orb x₀) >>= fun out =>
    pure ((structOf (orbitGraphData orb x₀) out).map fun S => ⟨x₀, S⟩)

/-- All structures, one for each orbit representative where Proposition 3.3 succeeds. -/
def structList (orb : List (List (Fin 2 ↪ Fin n))) :
    GProg (List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :=
  (fun l => l.filterMap id) <$> (orb.filterMap List.head?).mapM (repStruct orb)

/-- The structures sorted by `r`. -/
def sortByR {orb : List (List (Fin 2 ↪ Fin n))}
    (L : List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph)) :
    List (Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph) :=
  L.mergeSort fun p q => decide (p.2.r ≤ q.2.r)

variable (progT : TupProg) (progR : ResProg) (progL progS : LanProg)

/-- **Algorithm 3.7.** -/
def cameronProg (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  progT f a 2 >>= fun orb =>
  structList orb >>= fun L =>
  firstSomeM (fun p => structProg (f := f) p.2 progT progR progL progS a) (sortByR L)

theorem structOf_sound {Γd : GraphData} {out : FHSOut Γd.N} {S : ProductStructure Γd.toGraph}
    (h : structOf Γd out = some S) :
    2 * S.k < S.m ∧ 1 ≤ S.k ∧ 5 ≤ S.m ∧ (S.k, S.r) ≠ (1, 1) ∧ 0 < S.r := by
  unfold structOf at h
  split_ifs at h with hc
  exact structureAlg_sound h

theorem mem_structList {O : GOracle} {orb : List (List (Fin 2 ↪ Fin n))}
    {p : Σ x : Fin 2 ↪ Fin n, ProductStructure (orbitGraphData orb x).toGraph}
    (hp : p ∈ (structList orb).run O) :
    structOf (orbitGraphData orb p.1) (ansFHS O (orbitGraphData orb p.1)) = some p.2 := by
  simp only [structList, Prog.run_map, Prog.run_mapM, List.mem_filterMap, List.mem_map, id] at hp
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := hp
  simp only [repStruct, Prog.run_bind, run_askFHS, Prog.run_pure'] at hx
  obtain ⟨S, hS, rfl⟩ := Option.map_eq_some_iff.1 hx
  exact hS

/-- **Theorem 3.8, first claim**: every output of Algorithm 3.7 generates `G` (for primitive `G`). -/
theorem cameronProg_sound {O : GOracle} {progT : TupProg} {progR : ResProg} {progL progS : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSpecO O progL)
    (hS : LanSepSpecO O progS) (hLLL : LLLSpec O) (hSix : SixTransitiveGiant)
    (hAut : AutAlternating) (hIM : ImrichMillerPower) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hgood : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {gens : List (Perm (Fin f.natDegree))}
    (h : (cameronProg progT progR progL progS f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  haveI : MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  unfold cameronProg at h
  simp only [Prog.run_bind] at h
  obtain ⟨⟨x, S⟩, hp, hrun⟩ := firstSomeM_eq_some h
  rw [sortByR, List.mem_mergeSort] at hp
  have hS' := mem_structList hp
  obtain ⟨hm, hk, h5, -, hr⟩ := structOf_sound hS'
  have hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω',
      (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj (g ω) (g ω') ↔
        (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj ω ω' :=
    fun g hg ω ω' => orbitGraph_invariant (G := GalLab f ℓ) (hT f a ℓ 2 hgood) x g hg ω ω'
  exact structProg_sound ℓ S hT hR hL hS hLLL hSix hAut hIM hgood hG hk hm h5 hr hrun

end

end GaloisGroups
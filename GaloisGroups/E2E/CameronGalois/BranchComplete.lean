import Mathlib
import GaloisGroups.E2E.CameronGalois.BranchProg
import GaloisGroups.E2E.Cameron.Orbital

/-!
# Algorithm 3.7 outputs `G` for Cameron groups (Theorem 3.8, second claim; inventory C.18)

`cameronProg_complete`: if `G = Gal(f)` is primitive and a Cameron group of type `(m, k, r)` with
`m ≥ 5`, Algorithm 3.7 returns an output. The orbit of a pair of adjacent vertices of `Γ_J` gives the
orbital graph `Γ_J` (`orbitGraph_eq_gammaJ`, from Lemma 3.1 (b), `gammaJ_orbital`); it is connected,
so the factorization oracle [FHS85] returns a prime factorization, on which Proposition 3.3 succeeds
with parameters `(m, k, r)` (`structOfC_complete`, under Sabidussi's theorem); for this structure
`A_m^r ≤ pull G` (`cameronBranch_passes`), so `structProg` returns an output
(`structProg_complete`).
-/

namespace GaloisGroups

open Polynomial Equiv E2E


variable {Ω : Type}

theorem actVia_mem_aut {m k r : ℕ} (ι₀ : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k}))
    {G : Subgroup (Perm Ω)} (htop : G ≤ (actVia ι₀).range) :
    ∀ g ∈ G, ∀ ω ω', (gammaJ ι₀).Adj (g ω) (g ω') ↔ (gammaJ ι₀).Adj ω ω' := by
  intro g hg ω ω'
  obtain ⟨w, rfl⟩ := htop hg
  exact gammaJ_invariant ι₀ w ω ω'

/-- The isomorphism of a graph with an equal graph. -/
def isoOfEq {V : Type} {Γ Γ' : SimpleGraph V} (h : Γ = Γ') : Γ ≃g Γ' :=
  ⟨Equiv.refl V, by subst h; exact Iff.rfl⟩

variable {f : ℤ[X]} {ℓ : Labelling f}

/-- **The orbit of an edge of `Γ_J` is `Γ_J`.** -/
theorem orbitGraph_eq_gammaJ {orb : List (List (Fin 2 ↪ Fin f.natDegree))}
    (horb : ∀ x y : Fin 2 ↪ Fin f.natDegree, SameBlock orb x y ↔
      ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y)
    {m k r : ℕ} (ι₀ : Fin f.natDegree ≃ (Fin r → {S : Finset (Fin m) // S.card = k}))
    (hk : 1 ≤ k) (hm : 2 * k < m) (h5 : 5 ≤ m)
    (hbase : (Wr.altBase m r).map (actVia ι₀) ≤ GalLab f ℓ)
    (htop : GalLab f ℓ ≤ (actVia ι₀).range)
    (htt : ∀ c c' : Fin r, ∃ w : Wr m r, actVia ι₀ w ∈ GalLab f ℓ ∧ w.right c = c')
    {ω₁ ω₂ : Fin f.natDegree} (hω : (gammaJ ι₀).Adj ω₁ ω₂) {x₀ : Fin 2 ↪ Fin f.natDegree}
    (hx₀ : SameBlock orb x₀ (pairEmb ω₁ ω₂ hω.ne)) :
    (orbitGraphData orb x₀).toGraph = gammaJ ι₀ := by
  have haut := actVia_mem_aut ι₀ htop
  obtain ⟨π₀, hπ₀, hπ₀e⟩ := (horb _ _).1 hx₀
  -- `SameBlock orb x₀ y` iff some element of `G` maps `(ω₁, ω₂)` to `y`
  have key : ∀ y : Fin 2 ↪ Fin f.natDegree, SameBlock orb x₀ y ↔
      ∃ π ∈ GalLab f ℓ, (pairEmb ω₁ ω₂ hω.ne).trans π.toEmbedding = y := by
    intro y
    rw [horb]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨π * π₀⁻¹, (GalLab f ℓ).mul_mem hπ ((GalLab f ℓ).inv_mem hπ₀), ?_⟩
      rw [← hπ₀e]
      refine Function.Embedding.ext fun i => ?_
      simp [Perm.mul_apply]
    · rintro ⟨π, hπ, rfl⟩
      refine ⟨π * π₀, (GalLab f ℓ).mul_mem hπ hπ₀, ?_⟩
      rw [← hπ₀e]
      rfl
  have hedge : ∀ i j (h : i ≠ j), SameBlock orb x₀ (pairEmb i j h) ↔ (gammaJ ι₀).Adj i j := by
    intro i j h
    rw [key]
    constructor
    · rintro ⟨π, hπ, hπe⟩
      have h0 : π ω₁ = i := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 0) hπe
      have h1 : π ω₂ = j := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 1) hπe
      rw [← h0, ← h1]
      exact (haut π hπ ω₁ ω₂).2 hω
    · intro hij
      obtain ⟨g, hg, h0, h1⟩ := gammaJ_orbital hk hm h5 hbase htt hω hij
      refine ⟨g, hg, Function.Embedding.ext fun a => ?_⟩
      fin_cases a
      · exact h0
      · exact h1
  ext i j
  refine (orbitGraph_adj orb x₀ i j).trans ?_
  constructor
  · rintro ⟨h, h1 | h1⟩
    · exact (hedge i j h).1 h1
    · exact ((hedge j i _).1 h1).symm
  · intro hij
    exact ⟨hij.ne, Or.inl ((hedge i j hij.ne).2 hij)⟩

/-- **Theorem 3.8, second claim**: on a primitive Cameron group of type `(m, k, r)` with `m ≥ 5`,
Algorithm 3.7 returns an output; the structure found on the orbital graph `Γ_J` has parameters
`(m, k, r)` and lies in the sorted list (`cameronProg_complete_struct`). -/
theorem cameronProg_complete_struct {O : GOracle} {progT : TupProg} {progR : ResProg}
    {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL) (hLLL : LLLSpec O)
    (hFHS : FHSSpec O) (hSix : SixTransitiveGiant) (hIM : ImrichMillerPower)
    (hSab : SabidussiUnique)
    {a : List (ℚ × ℚ)} (hgood : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {m k r : ℕ} (hCam : E2E.IsCameron (GalLab f ℓ) m k r) (h5 : 5 ≤ m) :
    ∃ p ∈ sortByR ((structList ((progT f a 2).run O)).run O), p.2.r = r ∧
      ∃ gens, (structProg (f := f) p.2 progT progR progL a).run O = some gens := by
  haveI : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
  haveI : MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  have hr : 1 ≤ r := hCam.2.2.1
  obtain ⟨hk, hm, h11, ι₀, hbase0, htop0⟩ := isCameron_of_E2E hCam
  have haut := actVia_mem_aut ι₀ htop0
  have htt : ∀ c c' : Fin r, ∃ w : Wr m r, actVia ι₀ w ∈ GalLab f ℓ ∧ w.right c = c' := by
    intro c c'
    obtain ⟨w, hw, hwc⟩ := (ProductStructure.topTransitive_pull (Γ := gammaJ ι₀)
      ⟨m, k, r, gammaJIso ι₀⟩ hIM hk hm (GalLab f ℓ) haut) c c'
    exact ⟨w, hw, hwc⟩
  -- an edge of `Γ_J` and its orbit
  obtain ⟨x, y, -, -, -, -, hxy, -⟩ := johnsonPow_edge_nonedge hk hm hr h11
  have hω : (gammaJ ι₀).Adj (ι₀.symm x) (ι₀.symm y) := by
    change (johnsonPow (Fin m) k r).Adj (ι₀ (ι₀.symm x)) (ι₀ (ι₀.symm y))
    simpa using hxy
  set orb := (progT f a 2).run O with horb
  set x₀ := pairEmb _ _ hω.ne
  have hsame : SameBlock orb x₀ x₀ :=
    (hT f a ℓ 2 hgood x₀ x₀).2 ⟨1, (GalLab f ℓ).one_mem, Function.Embedding.ext fun _ => rfl⟩
  have hΓ := orbitGraph_eq_gammaJ (hT f a ℓ 2 hgood) ι₀ hk hm h5 hbase0 htop0 htt hω hsame
  -- the factorization and Proposition 3.3
  have hconn : (orbitGraphData orb x₀).toGraph.Connected := by
    rw [hΓ]
    exact gammaJ_connected ι₀ (by omega)
  obtain ⟨hprime, e, he⟩ := hFHS (orbitGraphData orb x₀) hconn
  obtain ⟨S, hSsome, hSm, hSk, hSr⟩ := structOfC_complete hSab hconn hprime he
    ((isoOfEq hΓ).trans (gammaJIso ι₀)) hk hm h5 h11 (by omega)
  have hpass : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ) := by
    obtain ⟨m', k', r', ιS⟩ := S
    dsimp only at hSm hSk hSr ⊢
    subst hSm hSk hSr
    exact cameronBranch_passes hIM hk hm hbase0 ((isoOfEq hΓ).symm.trans ιS)
  have hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω',
      (orbitGraphData orb x₀).toGraph.Adj (g ω) (g ω') ↔ (orbitGraphData orb x₀).toGraph.Adj ω ω' :=
    fun g hg ω ω' => orbitGraph_invariant (G := GalLab f ℓ) (hT f a ℓ 2 hgood) x₀ g hg ω ω'
  have hgens := structProg_complete ℓ S hT hR hL hLLL hIM hgood hG
    (hSk ▸ hk) (by rw [hSk, hSm]; exact hm) (hSm ▸ h5) (by rw [hSr]; omega) hSix hpass
  refine ⟨⟨x₀, S⟩, ?_, hSr, hgens⟩
  rw [sortByR, List.mem_mergeSort]
  exact mem_structList_iff.2 hSsome

/-- **Theorem 3.8, second claim**: on a primitive Cameron group of type `(m, k, r)` with `m ≥ 5`,
Algorithm 3.7 returns an output. -/
theorem cameronProg_complete {O : GOracle} {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL) (hLLL : LLLSpec O)
    (hFHS : FHSSpec O) (hSix : SixTransitiveGiant) (hIM : ImrichMillerPower)
    (hSab : SabidussiUnique)
    {a : List (ℚ × ℚ)} (hgood : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {m k r : ℕ} (hCam : E2E.IsCameron (GalLab f ℓ) m k r) (h5 : 5 ≤ m) :
    ∃ gens, (cameronProg progT progR progL f a).run O = some gens := by
  obtain ⟨p, hp, -, gens, hgens⟩ :=
    cameronProg_complete_struct hT hR hL hLLL hFHS hSix hIM hSab hgood hprim hCam h5
  unfold cameronProg
  simp only [Prog.run_bind]
  exact firstSomeM_isSome hp hgens

end GaloisGroups
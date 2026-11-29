import Mathlib
import GaloisGroups.JohnsonCliques
import GaloisGroups.JohnsonPrime
import GaloisGroups.JohnsonOrbital

/-!
# Lemma 3.2: recognizing Johnson graphs by a recursion on stars

A graph is given by a finite vertex set inside an ambient type and a symmetric, irreflexive Boolean
adjacency (`FGraph`). The recursion of Lemma 3.2 builds a graph on `Finset V` from a graph on `V`, so the
vertex type changes from level to level; `recog` is defined by structural recursion on a fuel
parameter, and `johnsonRecognize F = recog |V(F)| F`.

One level of the recursion (`recog`):

* if `F` is complete, output `k = 1` and the family of singletons when `|V(F)| ≥ 3`, and reject
  otherwise (`FGraph.baseStep`);
* otherwise every edge `{u, v}` must pass `FGraph.EdgeOK`: the common neighbourhood is the union of two
  cliques `A`, `B` with no edges between them and `|A| > |B| ≥ 1`. Then `σ(e) = A ∪ {u, v}`
  (`FGraph.star`), `𝒮` is the set of these stars (`FGraph.stars`), the size check `|𝒮| < |V(F)|` is
  applied, and the recursion runs on the graph `F'` on `𝒮` in which two stars are adjacent when they
  meet (`FGraph.starGraph`);
* from the output `(k - 1, 𝒱')` on `F'`, the family `𝒱 = {⋃ P : P ∈ 𝒱'}` is formed and verified
  (`FGraph.liftStep`, `FGraph.Check`).

The output is the pair `(k, 𝒱)`, where `𝒱` is the family of vertex sets `V_x` itself; the points of
the Johnson graph are the members of `𝒱`, and `ψ(v) = {P ∈ 𝒱 : v ∈ P}` (`FGraph.psi`). Choosing a
bijection `𝒱 ≃ [m]` gives the formulation of the paper (`johnsonRecognize_sound'`).

Main results:

* `recog_sound`: every output is correct (soundness on arbitrary input).
* `recog_succ_eq`, `recog_eq_of_le`: the size check bounds the depth of the recursion by `|V(F)|`, so
  any fuel `n ≥ |V(F)|` gives the same result (termination).
* `recog_iso`: the algorithm commutes with isomorphisms of graphs, possibly between different vertex
  types. In particular the output family is permuted by `Aut F` (`johnsonRecognize_aut`).
* `recog_johnson`: on `J(α, k)` with `2k < |α|` the algorithm outputs `k` and the family
  `V_x = {S : x ∈ S}`; with `recog_iso` this gives `johnsonRecognize_of_iso` (correctness on every
  graph isomorphic to `J(m, k)`, `m > 2k`).
* `johnson_aut_induced`: every automorphism of `J(α, k)`, `2k < |α|`, is induced by a permutation of
  `α`. This is the first statement of Lemma 2.9 (c), obtained here from Lemma 3.2.
-/

namespace GaloisGroups

open Finset

universe u

/-- A finite graph inside an ambient type `V`: a finite vertex set and a symmetric, irreflexive Boolean
adjacency. Adjacency is only consulted between vertices. -/
structure FGraph (V : Type u) where
  verts : Finset V
  adj : V → V → Bool
  symm : ∀ u v, adj u v = adj v u
  irrefl : ∀ v, adj v v = false

namespace FGraph

variable {V : Type u} [DecidableEq V] (F : FGraph V)

/-- The common neighbourhood `N(u) ∩ N(v)`. -/
def common (u v : V) : Finset V := F.verts.filter fun w => F.adj u w = true ∧ F.adj v w = true

/-- The closed neighbourhood of `a` inside `C`. -/
def closedIn (C : Finset V) (a : V) : Finset V := C.filter fun b => b = a ∨ F.adj a b = true

/-- The points of `C` whose closed neighbourhood in `C` contains more than half of `C`. When `C` is the
union of two cliques `A`, `B` with no edges between them and `|A| > |B|`, this is `A`. -/
def bigPart (C : Finset V) : Finset V := C.filter fun a => #C < 2 * #(F.closedIn C a)

/-- `A` is a clique. -/
def IsClique (A : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → F.adj a b = true

/-- There are no edges between `A` and `B`. -/
def NoEdges (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, F.adj a b = false

instance (A : Finset V) : Decidable (F.IsClique A) := by unfold IsClique; infer_instance

instance (A B : Finset V) : Decidable (F.NoEdges A B) := by unfold NoEdges; infer_instance

/-- The part `A` of the common neighbourhood of `{u, v}`. -/
def partA (u v : V) : Finset V := F.bigPart (F.common u v)

/-- The part `B` of the common neighbourhood of `{u, v}`. -/
def partB (u v : V) : Finset V := F.common u v \ F.partA u v

/-- The edge test of Lemma 3.2: the common neighbourhood of `{u, v}` consists of two cliques `A`, `B`
with no edges between them and `|A| > |B| ≥ 1`, that is, it has exactly two connected components, both
cliques, of different sizes. -/
def EdgeOK (u v : V) : Prop :=
  (F.partB u v).Nonempty ∧ #(F.partB u v) < #(F.partA u v) ∧ F.IsClique (F.partA u v) ∧
    F.IsClique (F.partB u v) ∧ F.NoEdges (F.partA u v) (F.partB u v)

instance (u v : V) : Decidable (F.EdgeOK u v) := by unfold EdgeOK; infer_instance

/-- `σ(e) = A ∪ {u, v}`. -/
def star (u v : V) : Finset V := insert u (insert v (F.partA u v))

/-- `F` is complete. -/
def IsComplete : Prop := ∀ u ∈ F.verts, ∀ v ∈ F.verts, u ≠ v → F.adj u v = true

instance : Decidable F.IsComplete := by unfold IsComplete; infer_instance

/-- Ordered pairs of adjacent vertices. -/
def edges : Finset (V × V) := (F.verts ×ˢ F.verts).filter fun p => F.adj p.1 p.2 = true

/-- The set `𝒮` of the distinct sets `σ(e)`. -/
def stars : Finset (Finset V) := F.edges.image fun p => F.star p.1 p.2

/-- The graph `F'` on `𝒮`: two members are adjacent when they intersect. -/
def starGraph : FGraph (Finset V) where
  verts := F.stars
  adj σ τ := decide (σ ≠ τ ∧ (σ ∩ τ).Nonempty)
  symm σ τ := by
    simp only [ne_comm, inter_comm]
  irrefl σ := by simp

/-- `ψ(v)`: the members of the family `𝒱` that contain `v`. -/
def psi (𝒱 : Finset (Finset V)) (v : V) : Finset (Finset V) := 𝒱.filter fun P => v ∈ P

/-- The final verification of Lemma 3.2: `m = |𝒱| > 2k`, and `ψ` is a bijection from the vertices onto
the `k`-subsets of `𝒱` and an isomorphism from `F` onto the Johnson graph `J(𝒱, k)`. -/
def Check (k : ℕ) (𝒱 : Finset (Finset V)) : Prop :=
  2 * k < #𝒱 ∧ (∀ v ∈ F.verts, #(psi 𝒱 v) = k) ∧
    (∀ u ∈ F.verts, ∀ v ∈ F.verts, psi 𝒱 u = psi 𝒱 v → u = v) ∧
    (∀ T ∈ 𝒱.powersetCard k, ∃ v ∈ F.verts, psi 𝒱 v = T) ∧
    ∀ u ∈ F.verts, ∀ v ∈ F.verts, F.adj u v = decide (#(psi 𝒱 u ∩ psi 𝒱 v) + 1 = k)

instance (k : ℕ) (𝒱 : Finset (Finset V)) : Decidable (F.Check k 𝒱) := by
  unfold Check; infer_instance

/-- The output for a complete graph: `k = 1` and the family of singletons, if `|V(F)| ≥ 3`. -/
def baseStep : Option (ℕ × Finset (Finset V)) :=
  if 3 ≤ #F.verts then some (1, F.verts.image fun v => {v}) else none

/-- The union of a set of stars. -/
def unionStars (P : Finset (Finset V)) : Finset V := P.biUnion id

/-- From the output `(k - 1, 𝒱')` on `F'`: form `𝒱 = {⋃ P : P ∈ 𝒱'}`, check that distinct members of
`𝒱'` have distinct unions (so that the points of `F'` and of `F` correspond), and verify. -/
def liftStep (r : ℕ × Finset (Finset (Finset V))) : Option (ℕ × Finset (Finset V)) :=
  if #(r.2.image unionStars) = #r.2 ∧ F.Check (r.1 + 1) (r.2.image unionStars) then
    some (r.1 + 1, r.2.image unionStars)
  else none

end FGraph

open FGraph in
/-- The recursion of Lemma 3.2, with fuel `n`. -/
def recog : ℕ → ∀ {V : Type u} [DecidableEq V], FGraph V → Option (ℕ × Finset (Finset V))
  | 0, _, _, _ => none
  | n + 1, _, _, F =>
    if F.IsComplete then F.baseStep
    else if (∀ p ∈ F.edges, F.EdgeOK p.1 p.2) ∧ #F.stars < #F.verts then
      (recog n F.starGraph).bind F.liftStep
    else none

/-- **Lemma 3.2, the algorithm.** `johnsonRecognize F` runs the recursion with fuel `|V(F)|`, which is
enough by `recog_eq_of_le`. -/
def johnsonRecognize {V : Type u} [DecidableEq V] (F : FGraph V) : Option (ℕ × Finset (Finset V)) :=
  recog #F.verts F

section Basic

variable {V : Type u} [DecidableEq V]

theorem recog_zero (F : FGraph V) : recog 0 F = none := rfl

theorem recog_succ (n : ℕ) (F : FGraph V) :
    recog (n + 1) F =
      if F.IsComplete then F.baseStep
      else if (∀ p ∈ F.edges, F.EdgeOK p.1 p.2) ∧ #F.stars < #F.verts then
        (recog n F.starGraph).bind F.liftStep
      else none := rfl

namespace FGraph

variable (F : FGraph V)

omit [DecidableEq V] in
theorem mem_common {u v w : V} :
    w ∈ F.common u v ↔ w ∈ F.verts ∧ F.adj u w = true ∧ F.adj v w = true := by
  simp [common]

omit [DecidableEq V] in
theorem common_subset (u v : V) : F.common u v ⊆ F.verts := filter_subset _ _

theorem partA_subset_common (u v : V) : F.partA u v ⊆ F.common u v := filter_subset _ _

theorem partA_subset (u v : V) : F.partA u v ⊆ F.verts :=
  (F.partA_subset_common u v).trans (F.common_subset u v)

omit [DecidableEq V] in
theorem mem_edges {p : V × V} :
    p ∈ F.edges ↔ p.1 ∈ F.verts ∧ p.2 ∈ F.verts ∧ F.adj p.1 p.2 = true := by
  simp [edges, and_assoc]

theorem star_subset {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) : F.star u v ⊆ F.verts :=
  insert_subset hu (insert_subset hv (F.partA_subset u v))

theorem subset_of_mem_stars {σ : Finset V} (h : σ ∈ F.stars) : σ ⊆ F.verts := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h
  obtain ⟨h1, h2, -⟩ := F.mem_edges.1 hp
  exact F.star_subset h1 h2

theorem starGraph_verts : F.starGraph.verts = F.stars := rfl

theorem starGraph_adj (σ τ : Finset V) :
    F.starGraph.adj σ τ = decide (σ ≠ τ ∧ (σ ∩ τ).Nonempty) := rfl

theorem mem_psi {𝒱 : Finset (Finset V)} {v : V} {P : Finset V} :
    P ∈ psi 𝒱 v ↔ P ∈ 𝒱 ∧ v ∈ P := mem_filter

theorem unionStars_subset {P : Finset (Finset V)} {s : Finset V} (h : ∀ σ ∈ P, σ ⊆ s) :
    unionStars P ⊆ s := by
  intro x hx
  obtain ⟨σ, hσ, hx⟩ := mem_biUnion.1 hx
  exact h σ hσ hx

theorem mem_unionStars {P : Finset (Finset V)} {x : V} :
    x ∈ unionStars P ↔ ∃ σ ∈ P, x ∈ σ := by
  simp [unionStars]

theorem baseStep_eq_some {k : ℕ} {𝒱 : Finset (Finset V)} (h : F.baseStep = some (k, 𝒱)) :
    3 ≤ #F.verts ∧ k = 1 ∧ 𝒱 = F.verts.image fun v => {v} := by
  unfold baseStep at h
  split_ifs at h with h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h3, h.1.symm, h.2.symm⟩

theorem liftStep_eq_some {r : ℕ × Finset (Finset (Finset V))} {k : ℕ} {𝒱 : Finset (Finset V)}
    (h : F.liftStep r = some (k, 𝒱)) :
    #(r.2.image unionStars) = #r.2 ∧ F.Check (r.1 + 1) (r.2.image unionStars) ∧ k = r.1 + 1 ∧
      𝒱 = r.2.image unionStars := by
  unfold liftStep at h
  split_ifs at h with hc
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨hc.1, hc.2, h.1.symm, h.2.symm⟩

/-- The family of singletons passes the verification with `k = 1` when `F` is complete with at least
three vertices. -/
theorem check_singletons (hc : F.IsComplete) (h3 : 3 ≤ #F.verts) :
    F.Check 1 (F.verts.image fun v => {v}) := by
  have hpsi : ∀ v ∈ F.verts, psi (F.verts.image fun v => {v}) v = {{v}} := by
    intro v hv
    ext P
    simp only [mem_psi, mem_image, mem_singleton]
    constructor
    · rintro ⟨⟨w, -, rfl⟩, hvw⟩
      rw [mem_singleton.1 hvw]
    · rintro rfl
      exact ⟨⟨v, hv, rfl⟩, mem_singleton_self v⟩
  have hcard : #(F.verts.image fun v => ({v} : Finset V)) = #F.verts :=
    card_image_of_injective _ singleton_injective
  refine ⟨by omega, fun v hv => by rw [hpsi v hv, card_singleton], fun u hu v hv huv => ?_, ?_, ?_⟩
  · rw [hpsi u hu, hpsi v hv] at huv
    exact singleton_injective (singleton_injective huv)
  · intro T hT
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
    obtain ⟨P, rfl⟩ := card_eq_one.1 hTcard
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (hTsub (mem_singleton_self P))
    exact ⟨w, hw, hpsi w hw⟩
  · intro u hu v hv
    rw [hpsi u hu, hpsi v hv]
    by_cases huv : u = v
    · subst huv
      rw [F.irrefl, inter_self, card_singleton]
      simp
    · have hne : ({u} : Finset V) ≠ {v} := fun h => huv (singleton_injective h)
      have hdisj : ({{u}} ∩ {{v}} : Finset (Finset V)) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro P hP
        rw [mem_inter, mem_singleton, mem_singleton] at hP
        exact hne (hP.1.symm.trans hP.2)
      rw [hc u hu v hv huv, hdisj, card_empty]
      simp

end FGraph

open FGraph

/-- **Soundness of Lemma 3.2.** Whenever the recursion outputs `(k, 𝒱)`, we have `k ≥ 1`, every member
of `𝒱` is a set of vertices, and the verification holds: `|𝒱| > 2k` and `ψ` is an isomorphism from `F`
onto the Johnson graph on the `k`-subsets of `𝒱`. -/
theorem recog_sound : ∀ (n : ℕ) {V : Type u} [DecidableEq V] (F : FGraph V) {k : ℕ}
    {𝒱 : Finset (Finset V)}, recog n F = some (k, 𝒱) →
      1 ≤ k ∧ (∀ P ∈ 𝒱, P ⊆ F.verts) ∧ F.Check k 𝒱
  | 0, _, _, F, _, _, h => by simp [recog_zero] at h
  | n + 1, V, _, F, k, 𝒱, h => by
    rw [recog_succ] at h
    by_cases hc : F.IsComplete
    · rw [ite_eq_left hc] at h
      obtain ⟨h3, rfl, rfl⟩ := F.baseStep_eq_some h
      refine ⟨le_refl 1, ?_, F.check_singletons hc h3⟩
      intro P hP
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hP
      exact singleton_subset_iff.2 hv
    · rw [ite_eq_right hc] at h
      split_ifs at h with hcond
      obtain ⟨r, hr, hlift⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨-, hcheck, rfl, rfl⟩ := F.liftStep_eq_some hlift
      have ih := recog_sound n F.starGraph (k := r.1) (𝒱 := r.2) (by rw [hr])
      refine ⟨by omega, ?_, hcheck⟩
      intro P hP
      obtain ⟨P', hP', rfl⟩ := mem_image.1 hP
      exact unionStars_subset fun σ hσ => F.subset_of_mem_stars (ih.2.1 P' hP' hσ)

/-- **Termination.** The size check `|𝒮| < |V(F)|` makes the number of vertices drop strictly from one
level to the next, so fuel `|V(F)|` suffices: one more unit of fuel does not change the result. -/
theorem recog_succ_eq : ∀ (n : ℕ) {V : Type u} [DecidableEq V] (F : FGraph V),
    #F.verts ≤ n → recog (n + 1) F = recog n F
  | 0, V, _, F, h => by
    have h0 : F.verts = ∅ := card_eq_zero.1 (Nat.le_zero.1 h)
    have hc : F.IsComplete := by
      intro u hu
      rw [h0] at hu
      exact absurd hu (notMem_empty u)
    rw [recog_succ, ite_eq_left hc, recog_zero]
    unfold baseStep
    rw [h0, card_empty, ite_eq_right (by omega)]
  | n + 1, V, _, F, h => by
    rw [recog_succ, recog_succ n F]
    by_cases hc : F.IsComplete
    · rw [ite_eq_left hc, ite_eq_left hc]
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases hcond : (∀ p ∈ F.edges, F.EdgeOK p.1 p.2) ∧ #F.stars < #F.verts
      · rw [ite_eq_left hcond, ite_eq_left hcond, recog_succ_eq n F.starGraph (by
          rw [starGraph_verts]; omega)]
      · rw [ite_eq_right hcond, ite_eq_right hcond]

/-- Any fuel `n ≥ |V(F)|` gives the result of `johnsonRecognize`. -/
theorem recog_eq_of_le {V : Type u} [DecidableEq V] (F : FGraph V) {n : ℕ} (hn : #F.verts ≤ n) :
    recog n F = johnsonRecognize F := by
  unfold johnsonRecognize
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [recog_succ_eq n F hn, ih]

end Basic

/-! ### Isomorphism invariance -/

section Iso

open FGraph

/-- If `f` is injective on `t`, then `Finset.image f` is injective on the finite subsets of `t`. -/
theorem injOn_image_of_injOn {α β : Type*} [DecidableEq β] {f : α → β} {t : Set α}
    (h : Set.InjOn f t) : Set.InjOn (Finset.image f) {s : Finset α | ↑s ⊆ t} := by
  have key : ∀ {a b : Finset α}, ↑a ⊆ t → ↑b ⊆ t → a.image f = b.image f → a ⊆ b := by
    intro a b ha hb hab x hx
    have hfx : f x ∈ b.image f := hab ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hfx
    rw [← h (hb hy) (ha hx) hyx]
    exact hy
  intro s hs s' hs' heq
  exact Subset.antisymm (key hs hs' heq) (key hs' hs heq.symm)

/-- Filtering commutes with an image when the predicates correspond on `s`. -/
theorem filter_image_eq {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β} {p : α → Prop}
    {q : β → Prop} [DecidablePred p] [DecidablePred q] (hpq : ∀ a ∈ s, q (f a) ↔ p a) :
    (s.image f).filter q = (s.filter p).image f := by
  rw [filter_image]
  congr 1
  exact filter_congr hpq

theorem unionStars_image {V W : Type u} [DecidableEq V] [DecidableEq W] (f : V → W) (P : Finset (Finset V)) :
    unionStars (P.image (image f)) = (unionStars P).image f := by
  unfold unionStars
  rw [image_biUnion, biUnion_image]
  rfl

variable {V W : Type u} [DecidableEq V] [DecidableEq W]

/-- `f` maps `F` isomorphically onto `G`: it is injective on the vertices of `F`, maps them onto the
vertices of `G`, and preserves adjacency. -/
structure IsoAlong (f : V → W) (F : FGraph V) (G : FGraph W) : Prop where
  injOn : Set.InjOn f F.verts
  verts_eq : G.verts = F.verts.image f
  adj_eq : ∀ u ∈ F.verts, ∀ v ∈ F.verts, G.adj (f u) (f v) = F.adj u v

namespace FGraph

variable (F : FGraph V)

theorem closedIn_subset (C : Finset V) (a : V) : F.closedIn C a ⊆ C := filter_subset _ _

theorem partB_subset (u v : V) : F.partB u v ⊆ F.verts :=
  sdiff_subset.trans (F.common_subset u v)

end FGraph

namespace IsoAlong

variable {f : V → W} {F : FGraph V} {G : FGraph W}

theorem mem_verts_iff (h : IsoAlong f F G) {w : W} : w ∈ G.verts ↔ ∃ v ∈ F.verts, f v = w := by
  rw [h.verts_eq, mem_image]

theorem map_mem (h : IsoAlong f F G) {v : V} (hv : v ∈ F.verts) : f v ∈ G.verts :=
  h.mem_verts_iff.2 ⟨v, hv, rfl⟩

theorem eq_iff (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    f u = f v ↔ u = v :=
  ⟨fun e => h.injOn hu hv e, fun e => e ▸ rfl⟩

theorem card_image (h : IsoAlong f F G) {s : Finset V} (hs : s ⊆ F.verts) : #(s.image f) = #s :=
  card_image_of_injOn (h.injOn.mono (coe_subset.2 hs))

theorem card_verts (h : IsoAlong f F G) : #G.verts = #F.verts := by
  rw [h.verts_eq, h.card_image (Subset.refl _)]

theorem mem_image_iff (h : IsoAlong f F G) {s : Finset V} (hs : s ⊆ F.verts) {v : V}
    (hv : v ∈ F.verts) : f v ∈ s.image f ↔ v ∈ s := by
  constructor
  · intro hfv
    obtain ⟨w, hw, hwv⟩ := mem_image.1 hfv
    rw [← h.injOn (hs hw) hv hwv]
    exact hw
  · exact mem_image_of_mem f

theorem image_inter (h : IsoAlong f F G) {s t : Finset V} (hs : s ⊆ F.verts) (ht : t ⊆ F.verts) :
    (s ∩ t).image f = s.image f ∩ t.image f :=
  image_inter_of_injOn s t (h.injOn.mono (Set.union_subset (coe_subset.2 hs) (coe_subset.2 ht)))

theorem image_sdiff (h : IsoAlong f F G) {s t : Finset V} (hs : s ⊆ F.verts) (ht : t ⊆ F.verts) :
    (s \ t).image f = s.image f \ t.image f := by
  ext w
  simp only [mem_image, mem_sdiff]
  constructor
  · rintro ⟨v, ⟨hvs, hvt⟩, rfl⟩
    refine ⟨⟨v, hvs, rfl⟩, ?_⟩
    rintro ⟨v', hv't, hv'v⟩
    have e : v' = v := h.injOn (ht hv't) (hs hvs) hv'v
    exact hvt (e ▸ hv't)
  · rintro ⟨⟨v, hvs, rfl⟩, hvt⟩
    exact ⟨v, ⟨hvs, fun hv => hvt ⟨v, hv, rfl⟩⟩, rfl⟩

/-- `Finset.image f` is injective on the sets of vertices of `F`. -/
theorem injOn_sub (h : IsoAlong f F G) : Set.InjOn (Finset.image f) {s : Finset V | ↑s ⊆ ↑F.verts} :=
  injOn_image_of_injOn h.injOn

theorem isComplete_iff (h : IsoAlong f F G) : G.IsComplete ↔ F.IsComplete := by
  constructor
  · intro hG u hu v hv huv
    rw [← h.adj_eq u hu v hv]
    exact hG _ (h.map_mem hu) _ (h.map_mem hv) fun e => huv (h.injOn hu hv e)
  · intro hF w₁ hw₁ w₂ hw₂ hne
    obtain ⟨u, hu, rfl⟩ := h.mem_verts_iff.1 hw₁
    obtain ⟨v, hv, rfl⟩ := h.mem_verts_iff.1 hw₂
    rw [h.adj_eq u hu v hv]
    exact hF u hu v hv fun e => hne (e ▸ rfl)

theorem common_eq (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    G.common (f u) (f v) = (F.common u v).image f := by
  unfold FGraph.common
  rw [h.verts_eq]
  exact filter_image_eq fun w hw => by simp only [h.adj_eq u hu w hw, h.adj_eq v hv w hw]

theorem closedIn_eq (h : IsoAlong f F G) {C : Finset V} (hC : C ⊆ F.verts) {a : V} (ha : a ∈ C) :
    G.closedIn (C.image f) (f a) = (F.closedIn C a).image f := by
  unfold FGraph.closedIn
  exact filter_image_eq fun b hb => by
    simp only [h.eq_iff (hC hb) (hC ha), h.adj_eq a (hC ha) b (hC hb)]

theorem bigPart_eq (h : IsoAlong f F G) {C : Finset V} (hC : C ⊆ F.verts) :
    G.bigPart (C.image f) = (F.bigPart C).image f := by
  unfold FGraph.bigPart
  refine filter_image_eq fun a ha => ?_
  rw [h.closedIn_eq hC ha, h.card_image hC, h.card_image ((F.closedIn_subset C a).trans hC)]

theorem partA_eq (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    G.partA (f u) (f v) = (F.partA u v).image f := by
  unfold FGraph.partA
  rw [h.common_eq hu hv, h.bigPart_eq (F.common_subset u v)]

theorem partB_eq (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    G.partB (f u) (f v) = (F.partB u v).image f := by
  unfold FGraph.partB
  rw [h.common_eq hu hv, h.partA_eq hu hv,
    h.image_sdiff (F.common_subset u v) (F.partA_subset u v)]

theorem isClique_iff (h : IsoAlong f F G) {A : Finset V} (hA : A ⊆ F.verts) :
    G.IsClique (A.image f) ↔ F.IsClique A := by
  unfold FGraph.IsClique
  simp only [forall_mem_image]
  constructor
  · intro hG a ha b hb hab
    rw [← h.adj_eq a (hA ha) b (hA hb)]
    exact hG ha hb fun e => hab (h.injOn (hA ha) (hA hb) e)
  · intro hF a ha b hb hab
    rw [h.adj_eq a (hA ha) b (hA hb)]
    exact hF a ha b hb fun e => hab (e ▸ rfl)

theorem noEdges_iff (h : IsoAlong f F G) {A B : Finset V} (hA : A ⊆ F.verts) (hB : B ⊆ F.verts) :
    G.NoEdges (A.image f) (B.image f) ↔ F.NoEdges A B := by
  unfold FGraph.NoEdges
  simp only [forall_mem_image]
  constructor
  · intro hG a ha b hb
    rw [← h.adj_eq a (hA ha) b (hB hb)]
    exact hG ha hb
  · intro hF a ha b hb
    rw [h.adj_eq a (hA ha) b (hB hb)]
    exact hF a ha b hb

theorem edgeOK_iff (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    G.EdgeOK (f u) (f v) ↔ F.EdgeOK u v := by
  unfold FGraph.EdgeOK
  rw [h.partA_eq hu hv, h.partB_eq hu hv, image_nonempty, h.card_image (F.partB_subset u v),
    h.card_image (F.partA_subset u v), h.isClique_iff (F.partA_subset u v),
    h.isClique_iff (F.partB_subset u v), h.noEdges_iff (F.partA_subset u v) (F.partB_subset u v)]

theorem edges_eq (h : IsoAlong f F G) : G.edges = F.edges.image (Prod.map f f) := by
  ext ⟨w₁, w₂⟩
  simp only [FGraph.mem_edges, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨hw₁, hw₂, hadj⟩
    obtain ⟨u, hu, rfl⟩ := h.mem_verts_iff.1 hw₁
    obtain ⟨v, hv, rfl⟩ := h.mem_verts_iff.1 hw₂
    exact ⟨u, v, ⟨hu, hv, by rw [← h.adj_eq u hu v hv]; exact hadj⟩, rfl, rfl⟩
  · rintro ⟨u, v, ⟨hu, hv, hadj⟩, rfl, rfl⟩
    exact ⟨h.map_mem hu, h.map_mem hv, by rw [h.adj_eq u hu v hv]; exact hadj⟩

theorem star_eq (h : IsoAlong f F G) {u v : V} (hu : u ∈ F.verts) (hv : v ∈ F.verts) :
    G.star (f u) (f v) = (F.star u v).image f := by
  unfold FGraph.star
  rw [h.partA_eq hu hv, image_insert, image_insert]

theorem stars_eq (h : IsoAlong f F G) : G.stars = F.stars.image (image f) := by
  unfold FGraph.stars
  rw [h.edges_eq, image_image, image_image]
  refine image_congr fun p hp => ?_
  obtain ⟨h1, h2, -⟩ := F.mem_edges.1 hp
  exact h.star_eq h1 h2

theorem card_stars (h : IsoAlong f F G) : #G.stars = #F.stars := by
  rw [h.stars_eq]
  exact card_image_of_injOn fun σ hσ τ hτ e =>
    h.injOn_sub (coe_subset.2 (F.subset_of_mem_stars hσ)) (coe_subset.2 (F.subset_of_mem_stars hτ)) e

/-- The star graphs are isomorphic along `image f`. -/
theorem starGraph (h : IsoAlong f F G) : IsoAlong (image f) F.starGraph G.starGraph where
  injOn σ hσ τ hτ e :=
    h.injOn_sub (coe_subset.2 (F.subset_of_mem_stars hσ)) (coe_subset.2 (F.subset_of_mem_stars hτ)) e
  verts_eq := h.stars_eq
  adj_eq σ hσ τ hτ := by
    have hσ' := F.subset_of_mem_stars hσ
    have hτ' := F.subset_of_mem_stars hτ
    rw [FGraph.starGraph_adj, FGraph.starGraph_adj, decide_eq_decide, ← h.image_inter hσ' hτ',
      image_nonempty]
    refine and_congr (not_congr ?_) Iff.rfl
    exact ⟨fun e => h.injOn_sub (coe_subset.2 hσ') (coe_subset.2 hτ') e, fun e => e ▸ rfl⟩

theorem psi_eq (h : IsoAlong f F G) {𝒱 : Finset (Finset V)} (h𝒱 : ∀ P ∈ 𝒱, P ⊆ F.verts) {v : V}
    (hv : v ∈ F.verts) : psi (𝒱.image (image f)) (f v) = (psi 𝒱 v).image (image f) := by
  unfold psi
  exact filter_image_eq fun P hP => h.mem_image_iff (h𝒱 P hP) hv

theorem check_iff (h : IsoAlong f F G) {k : ℕ} {𝒱 : Finset (Finset V)}
    (h𝒱 : ∀ P ∈ 𝒱, P ⊆ F.verts) : G.Check k (𝒱.image (image f)) ↔ F.Check k 𝒱 := by
  have hinj1 : Set.InjOn (image f) ↑𝒱 := fun P hP Q hQ e =>
    h.injOn_sub (coe_subset.2 (h𝒱 P hP)) (coe_subset.2 (h𝒱 Q hQ)) e
  have hinj2 : Set.InjOn (image (image f)) {T : Finset (Finset V) | ↑T ⊆ (↑𝒱 : Set (Finset V))} :=
    injOn_image_of_injOn hinj1
  have hpsi_sub : ∀ v, (↑(psi 𝒱 v) : Set (Finset V)) ⊆ ↑𝒱 := fun v => coe_subset.2 (filter_subset _ _)
  have hpsicard : ∀ v, #((psi 𝒱 v).image (image f)) = #(psi 𝒱 v) := fun v =>
    card_image_of_injOn (hinj1.mono (hpsi_sub v))
  unfold FGraph.Check
  rw [card_image_of_injOn hinj1]
  refine and_congr Iff.rfl (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [h.verts_eq, forall_mem_image]
    refine forall₂_congr fun v hv => ?_
    rw [h.psi_eq h𝒱 hv, hpsicard]
  · rw [h.verts_eq, forall_mem_image]
    refine forall₂_congr fun u hu => ?_
    rw [forall_mem_image]
    refine forall₂_congr fun v hv => ?_
    rw [h.psi_eq h𝒱 hu, h.psi_eq h𝒱 hv, h.eq_iff hu hv]
    constructor
    · intro H e
      exact H (congrArg _ e)
    · intro H e
      exact H (hinj2 (hpsi_sub u) (hpsi_sub v) e)
  · constructor
    · intro H T₀ hT₀
      obtain ⟨hT₀sub, hT₀card⟩ := mem_powersetCard.1 hT₀
      have hT₀' : (↑T₀ : Set (Finset V)) ⊆ ↑𝒱 := coe_subset.2 hT₀sub
      obtain ⟨w, hw, hwT⟩ := H (T₀.image (image f)) (mem_powersetCard.2
        ⟨image_subset_image hT₀sub, by rw [card_image_of_injOn (hinj1.mono hT₀'), hT₀card]⟩)
      obtain ⟨v, hv, rfl⟩ := h.mem_verts_iff.1 hw
      rw [h.psi_eq h𝒱 hv] at hwT
      exact ⟨v, hv, hinj2 (hpsi_sub v) hT₀' hwT⟩
    · intro H T hT
      obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
      obtain ⟨T₀, hT₀sub, rfl⟩ := subset_image_iff.1 hTsub
      have hT₀' : (↑T₀ : Set (Finset V)) ⊆ ↑𝒱 := coe_subset.2 hT₀sub
      rw [card_image_of_injOn (hinj1.mono hT₀')] at hTcard
      obtain ⟨v, hv, hvT⟩ := H T₀ (mem_powersetCard.2 ⟨hT₀sub, hTcard⟩)
      exact ⟨f v, h.map_mem hv, by rw [h.psi_eq h𝒱 hv, hvT]⟩
  · rw [h.verts_eq, forall_mem_image]
    refine forall₂_congr fun u hu => ?_
    rw [forall_mem_image]
    refine forall₂_congr fun v hv => ?_
    rw [h.adj_eq u hu v hv, h.psi_eq h𝒱 hu, h.psi_eq h𝒱 hv,
      ← image_inter_of_injOn _ _ (hinj1.mono (Set.union_subset (hpsi_sub u) (hpsi_sub v))),
      card_image_of_injOn (hinj1.mono ((coe_subset.2 inter_subset_left).trans (hpsi_sub u)))]

theorem baseStep_eq (h : IsoAlong f F G) :
    G.baseStep = F.baseStep.map (fun r => (r.1, r.2.image (image f))) := by
  unfold FGraph.baseStep
  rw [h.card_verts]
  split_ifs
  · rw [Option.map_some, h.verts_eq, image_image, image_image]
    congr 2
  · rfl

theorem liftStep_eq (h : IsoAlong f F G) {k : ℕ} {𝒱' : Finset (Finset (Finset V))}
    (h𝒱' : ∀ P ∈ 𝒱', P ⊆ F.stars) :
    G.liftStep (k, 𝒱'.image (image (image f))) =
      (F.liftStep (k, 𝒱')).map (fun r => (r.1, r.2.image (image f))) := by
  have hU : (𝒱'.image (image (image f))).image unionStars =
      (𝒱'.image unionStars).image (image f) := by
    rw [image_image, image_image]
    exact image_congr fun P _ => unionStars_image f P
  have hsub : ∀ Q ∈ 𝒱'.image unionStars, Q ⊆ F.verts := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hQ
    exact unionStars_subset fun σ hσ => F.subset_of_mem_stars (h𝒱' P hP hσ)
  have hinj1 : Set.InjOn (image f) ↑(𝒱'.image unionStars) := fun P hP Q hQ e =>
    h.injOn_sub (coe_subset.2 (hsub P hP)) (coe_subset.2 (hsub Q hQ)) e
  have hinj2 : Set.InjOn (image (image f)) ↑𝒱' := fun P hP Q hQ e =>
    injOn_image_of_injOn h.starGraph.injOn (coe_subset.2 (h𝒱' P hP)) (coe_subset.2 (h𝒱' Q hQ)) e
  unfold FGraph.liftStep
  dsimp only
  rw [hU, card_image_of_injOn hinj1, card_image_of_injOn hinj2]
  by_cases hc : #(𝒱'.image unionStars) = #𝒱' ∧ F.Check (k + 1) (𝒱'.image unionStars)
  · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, (h.check_iff hsub).2 hc.2⟩]
    rfl
  · rw [ite_eq_right hc, ite_eq_right (fun hG => hc ⟨hG.1, (h.check_iff hsub).1 hG.2⟩)]
    rfl

end IsoAlong

open FGraph in
/-- **Isomorphism invariance of Lemma 3.2.** Every step of the recursion is defined in terms of the
graph alone, so the algorithm commutes with isomorphisms: if `f` maps `F` isomorphically onto `G`,
then the output on `G` is the image under `f` of the output on `F`. -/
theorem recog_iso : ∀ (n : ℕ) {V W : Type u} [DecidableEq V] [DecidableEq W] {f : V → W}
    {F : FGraph V} {G : FGraph W}, IsoAlong f F G →
      recog n G = (recog n F).map (fun r => (r.1, r.2.image (image f)))
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, V, W, _, _, f, F, G, h => by
    rw [recog_succ, recog_succ]
    by_cases hc : F.IsComplete
    · rw [ite_eq_left hc, ite_eq_left (h.isComplete_iff.2 hc), h.baseStep_eq]
    · rw [ite_eq_right hc, ite_eq_right (mt h.isComplete_iff.1 hc)]
      have hcond : ((∀ p ∈ G.edges, G.EdgeOK p.1 p.2) ∧ #G.stars < #G.verts) ↔
          ((∀ p ∈ F.edges, F.EdgeOK p.1 p.2) ∧ #F.stars < #F.verts) := by
        rw [h.edges_eq, forall_mem_image, h.card_stars, h.card_verts]
        refine and_congr (forall₂_congr fun p hp => ?_) Iff.rfl
        obtain ⟨h1, h2, -⟩ := F.mem_edges.1 hp
        exact h.edgeOK_iff h1 h2
      by_cases hF : (∀ p ∈ F.edges, F.EdgeOK p.1 p.2) ∧ #F.stars < #F.verts
      · rw [ite_eq_left hF, ite_eq_left (hcond.2 hF), recog_iso n h.starGraph]
        rcases hr : recog n F.starGraph with _ | ⟨k, 𝒱'⟩
        · rfl
        · have hsub := (recog_sound n F.starGraph hr).2.1
          rw [Option.map_some, Option.bind_some, Option.bind_some]
          exact h.liftStep_eq hsub
      · rw [ite_eq_right hF, ite_eq_right (mt hcond.1 hF)]
        rfl

end Iso

/-! ### The edge test as a statement about two cliques -/

namespace FGraph

variable {V : Type u} [DecidableEq V] (F : FGraph V)

theorem closedIn_split_left {A B : Finset V} (hAB : Disjoint A B) (hA : F.IsClique A)
    (hNo : F.NoEdges A B) {a : V} (ha : a ∈ A) : F.closedIn (A ∪ B) a = A := by
  ext b
  simp only [closedIn, mem_filter, mem_union]
  constructor
  · rintro ⟨hb | hb, h⟩
    · exact hb
    · rcases h with h | h
      · exact (disjoint_left.1 hAB ha (show a ∈ B from h ▸ hb)).elim
      · rw [hNo a ha b hb] at h
        exact absurd h Bool.false_ne_true
  · intro hb
    refine ⟨Or.inl hb, ?_⟩
    by_cases hba : b = a
    · exact Or.inl hba
    · exact Or.inr (hA a ha b hb (Ne.symm hba))

theorem closedIn_split_right {A B : Finset V} (hAB : Disjoint A B) (hB : F.IsClique B)
    (hNo : F.NoEdges A B) {b : V} (hb : b ∈ B) : F.closedIn (A ∪ B) b = B := by
  ext c
  simp only [closedIn, mem_filter, mem_union]
  constructor
  · rintro ⟨hc | hc, h⟩
    · rcases h with h | h
      · exact (disjoint_left.1 hAB (show b ∈ A from h ▸ hc) hb).elim
      · rw [F.symm b c, hNo c hc b hb] at h
        exact absurd h Bool.false_ne_true
    · exact hc
  · intro hc
    refine ⟨Or.inr hc, ?_⟩
    by_cases hcb : c = b
    · exact Or.inl hcb
    · exact Or.inr (hB b hb c hc (Ne.symm hcb))

/-- If `C = A ∪ B` with `A`, `B` disjoint cliques, no edges between them and `|A| > |B|`, then the
larger part computed by the algorithm is `A`. -/
theorem bigPart_split {A B : Finset V} (hAB : Disjoint A B) (hA : F.IsClique A)
    (hB : F.IsClique B) (hNo : F.NoEdges A B) (hlt : #B < #A) : F.bigPart (A ∪ B) = A := by
  have hcard : #(A ∪ B) = #A + #B := card_union_of_disjoint hAB
  ext a
  simp only [bigPart, mem_filter, mem_union]
  constructor
  · rintro ⟨ha | ha, h⟩
    · exact ha
    · rw [F.closedIn_split_right hAB hB hNo ha] at h
      omega
  · intro ha
    refine ⟨Or.inl ha, ?_⟩
    rw [F.closedIn_split_left hAB hA hNo ha]
    omega

theorem edgeOK_of_split {u v : V} {A B : Finset V} (hC : F.common u v = A ∪ B)
    (hAB : Disjoint A B) (hA : F.IsClique A) (hB : F.IsClique B) (hNo : F.NoEdges A B)
    (hlt : #B < #A) (hBne : B.Nonempty) :
    F.partA u v = A ∧ F.partB u v = B ∧ F.EdgeOK u v := by
  have hpA : F.partA u v = A := by
    unfold partA
    rw [hC]
    exact F.bigPart_split hAB hA hB hNo hlt
  have hpB : F.partB u v = B := by
    unfold partB
    rw [hpA, hC, union_sdiff_left]
    exact sdiff_eq_self_of_disjoint hAB.symm
  refine ⟨hpA, hpB, ?_⟩
  unfold EdgeOK
  rw [hpA, hpB]
  exact ⟨hBne, hlt, hA, hB, hNo⟩

/-- **The edge test is the condition of Lemma 3.2.** `EdgeOK u v` holds exactly when the common
neighbourhood of `u` and `v` is the union of two disjoint cliques `A` and `B` with no edges between
them and `|A| > |B| ≥ 1`; these are then its two connected components, and `partA u v = A`. -/
theorem edgeOK_iff {u v : V} :
    F.EdgeOK u v ↔ ∃ A B : Finset V, F.common u v = A ∪ B ∧ Disjoint A B ∧ F.IsClique A ∧
      F.IsClique B ∧ F.NoEdges A B ∧ #B < #A ∧ B.Nonempty := by
  constructor
  · rintro ⟨hBne, hlt, hA, hB, hNo⟩
    refine ⟨F.partA u v, F.partB u v, ?_, disjoint_sdiff, hA, hB, hNo, hlt, hBne⟩
    unfold partB
    exact (union_sdiff_of_subset (F.partA_subset_common u v)).symm
  · rintro ⟨A, B, hC, hAB, hA, hB, hNo, hlt, hBne⟩
    exact (F.edgeOK_of_split hC hAB hA hB hNo hlt hBne).2.2

end FGraph

/-! ### The Johnson graph `J(α, k)` -/

section JohnsonGraph

open FGraph

variable {α : Type u} [Fintype α] [DecidableEq α]

instance JAdj.instDecidable (k : ℕ) (S R : Finset α) : Decidable (JAdj k S R) := by
  unfold JAdj; infer_instance

variable (α) in
/-- The Johnson graph `J(α, k)` as an `FGraph` on `Finset α`: the vertices are the `k`-subsets of `α`,
adjacent when they meet in `k - 1` points. -/
def jGraph (k : ℕ) : FGraph (Finset α) where
  verts := powersetCard k univ
  adj S R := decide (JAdj k S R)
  symm _ _ := decide_eq_decide.2 ⟨JAdj.symm, JAdj.symm⟩
  irrefl S := decide_eq_false_iff_not.2 fun h => by
    have h3 := h.2.2
    rw [inter_self, h.1] at h3
    omega

theorem jGraph_adj_eq {k : ℕ} (S R : Finset α) : (jGraph α k).adj S R = decide (JAdj k S R) := rfl

theorem jGraph_adj {k : ℕ} {S R : Finset α} : (jGraph α k).adj S R = true ↔ JAdj k S R :=
  decide_eq_true_iff

theorem mem_jGraph_verts {k : ℕ} {S : Finset α} : S ∈ (jGraph α k).verts ↔ #S = k := by
  simp [jGraph, mem_powersetCard]

omit [Fintype α] in
/-- Two distinct `k`-sets meeting in at least `k - 1` points are adjacent. -/
theorem jadj_of_le {k : ℕ} {S R : Finset α} (hS : #S = k) (hR : #R = k) (hne : S ≠ R)
    (hle : k ≤ #(S ∩ R) + 1) : JAdj k S R := by
  refine ⟨hS, hR, ?_⟩
  have hlt : #(S ∩ R) < k := by
    by_contra hge
    have hge' : k ≤ #(S ∩ R) := not_lt.1 hge
    have h1 : S ∩ R = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : S ∩ R = R := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  omega

omit [Fintype α] in
theorem jadj_ne {k : ℕ} {S R : Finset α} (h : JAdj k S R) : S ≠ R := by
  rintro rfl
  have h3 := h.2.2
  rw [inter_self, h.1] at h3
  omega

omit [Fintype α] in
theorem card_union_of_jadj {k : ℕ} {S S' : Finset α} (h : JAdj k S S') : #(S ∪ S') = k + 1 := by
  have := card_union_add_card_inter S S'
  have h1 := h.1
  have h2 := h.2.1
  have h3 := h.2.2
  omega

omit [Fintype α] in
theorem insert_inter_insert {T : Finset α} {b b' : α} (hbb' : b ≠ b') :
    insert b T ∩ insert b' T = T := by
  ext x
  simp only [mem_inter, mem_insert]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact absurd (h1.symm.trans h2) hbb'
    · exact h2
    · exact h1
    · exact h1
  · intro hx
    exact ⟨Or.inr hx, Or.inr hx⟩

section Edge

variable {k : ℕ} {S S' : Finset α}

/-- The star part of the common neighbourhood of an edge `{S, S'}`: the sets `(S ∩ S') ∪ {b}` with
`b ∉ S ∪ S'`. -/
def starPartJ (S S' : Finset α) : Finset (Finset α) :=
  (univ \ (S ∪ S')).image fun b => insert b (S ∩ S')

/-- The top part of the common neighbourhood of an edge `{S, S'}`: the sets `(S ∪ S') \ {a}` with
`a ∈ S ∩ S'`. -/
def topPartJ (S S' : Finset α) : Finset (Finset α) := (S ∩ S').image fun a => (S ∪ S').erase a

/-- **The common neighbourhood of an edge of `J(α, k)`** is the union of the star part and the top
part. -/
theorem common_jGraph (h : JAdj k S S') :
    (jGraph α k).common S S' = starPartJ S S' ∪ topPartJ S S' := by
  have hU := card_union_of_jadj h
  have hT := h.2.2
  have hSk := h.1
  have hS'k := h.2.1
  ext R
  simp only [FGraph.mem_common, mem_jGraph_verts, jGraph_adj, mem_union, starPartJ, topPartJ,
    mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨hR, hSR, hS'R⟩
    rcases common_neighbour_cases h hSR hS'R with ⟨hTR, h1⟩ | ⟨hRU, h1⟩
    · left
      obtain ⟨b, hb⟩ := card_eq_one.1 h1
      have hbR : b ∈ R \ (S ∪ S') := hb ▸ mem_singleton_self b
      refine ⟨b, fun h' => (mem_sdiff.1 hbR).2 (mem_union.2 h'), ?_⟩
      have hbT : b ∉ S ∩ S' := fun hbT => (mem_sdiff.1 hbR).2 (inter_subset_union hbT)
      apply eq_of_subset_of_card_le (insert_subset (mem_sdiff.1 hbR).1 hTR)
      rw [card_insert_of_notMem hbT]
      omega
    · right
      obtain ⟨a, ha⟩ := card_eq_one.1 h1
      have haT : a ∈ (S ∩ S') \ R := ha ▸ mem_singleton_self a
      refine ⟨a, (mem_sdiff.1 haT).1, ?_⟩
      have haU : a ∈ S ∪ S' := inter_subset_union (mem_sdiff.1 haT).1
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.2 ⟨fun e => (mem_sdiff.1 haT).2 (e ▸ hx), hRU hx⟩
      · rw [card_erase_of_mem haU]
        omega
  · rintro (⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩)
    · have hbT : b ∉ S ∩ S' := fun hbT => hb (mem_union.1 (inter_subset_union hbT))
      have hcard : #(insert b (S ∩ S')) = k := by
        rw [card_insert_of_notMem hbT]
        omega
      refine ⟨hcard, jadj_of_le hSk hcard ?_ ?_, jadj_of_le hS'k hcard ?_ ?_⟩
      · intro e
        exact hb (Or.inl (e ▸ mem_insert_self b _))
      · have hsub : S ∩ S' ⊆ S ∩ insert b (S ∩ S') := fun x hx =>
          mem_inter.2 ⟨(mem_inter.1 hx).1, mem_insert_of_mem hx⟩
        have := card_le_card hsub
        omega
      · intro e
        exact hb (Or.inr (e ▸ mem_insert_self b _))
      · have hsub : S ∩ S' ⊆ S' ∩ insert b (S ∩ S') := fun x hx =>
          mem_inter.2 ⟨(mem_inter.1 hx).2, mem_insert_of_mem hx⟩
        have := card_le_card hsub
        omega
    · have haU : a ∈ S ∪ S' := inter_subset_union ha
      have hcard : #((S ∪ S').erase a) = k := by
        rw [card_erase_of_mem haU]
        omega
      refine ⟨hcard, jadj_of_le hSk hcard ?_ ?_, jadj_of_le hS'k hcard ?_ ?_⟩
      · intro e
        have : a ∈ (S ∪ S').erase a := e ▸ (mem_inter.1 ha).1
        simp at this
      · have hsub : S.erase a ⊆ S ∩ (S ∪ S').erase a := fun x hx =>
          mem_inter.2 ⟨mem_of_mem_erase hx,
            mem_erase.2 ⟨ne_of_mem_erase hx, mem_union_left _ (mem_of_mem_erase hx)⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.1 ha).1] at h1
        omega
      · intro e
        have : a ∈ (S ∪ S').erase a := e ▸ (mem_inter.1 ha).2
        simp at this
      · have hsub : S'.erase a ⊆ S' ∩ (S ∪ S').erase a := fun x hx =>
          mem_inter.2 ⟨mem_of_mem_erase hx,
            mem_erase.2 ⟨ne_of_mem_erase hx, mem_union_right _ (mem_of_mem_erase hx)⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_inter.1 ha).2] at h1
        omega

theorem disjoint_parts : Disjoint (starPartJ S S') (topPartJ S S') := by
  rw [disjoint_left]
  intro R hR hR'
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hR
  obtain ⟨a, -, he⟩ := mem_image.1 hR'
  have hbU : b ∉ S ∪ S' := (mem_sdiff.1 hb).2
  have : b ∈ (S ∪ S').erase a := he ▸ mem_insert_self b _
  exact hbU (mem_of_mem_erase this)

theorem starPartJ_clique (h : JAdj k S S') : (jGraph α k).IsClique (starPartJ S S') := by
  intro R hR R' hR' hne
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hR
  obtain ⟨b', hb', rfl⟩ := mem_image.1 hR'
  have hbb' : b ≠ b' := fun e => hne (e ▸ rfl)
  have hbT : b ∉ S ∩ S' := fun hbT => (mem_sdiff.1 hb).2 (inter_subset_union hbT)
  have hb'T : b' ∉ S ∩ S' := fun hbT => (mem_sdiff.1 hb').2 (inter_subset_union hbT)
  exact jGraph_adj.2 (star_part_adj h.2.2 hbT hb'T hbb')

theorem topPartJ_clique (h : JAdj k S S') : (jGraph α k).IsClique (topPartJ S S') := by
  intro R hR R' hR' hne
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hR
  obtain ⟨a', ha', rfl⟩ := mem_image.1 hR'
  have haa' : a ≠ a' := fun e => hne (e ▸ rfl)
  exact jGraph_adj.2 (top_part_adj (card_union_of_jadj h) (inter_subset_union ha)
    (inter_subset_union ha') haa')

theorem parts_noEdges (h : JAdj k S S') :
    (jGraph α k).NoEdges (starPartJ S S') (topPartJ S S') := by
  intro R hR R' hR'
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hR
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hR'
  rw [jGraph_adj_eq, decide_eq_false_iff_not]
  exact star_top_not_adj inter_subset_union h.2.2 ha (mem_sdiff.1 hb).2

theorem card_starPartJ (h : JAdj k S S') : #(starPartJ S S') = Fintype.card α - (k + 1) := by
  unfold starPartJ
  rw [card_image_of_injOn, card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_jadj h]
  intro b hb b' _ e
  have hb1 : b ∉ S ∩ S' := fun hbT => (mem_sdiff.1 hb).2 (inter_subset_union hbT)
  have : b ∈ insert b' (S ∩ S') := (show insert b (S ∩ S') = insert b' (S ∩ S') from e) ▸
    mem_insert_self b _
  rcases mem_insert.1 this with h' | h'
  · exact h'
  · exact absurd h' hb1

theorem card_topPartJ (h : JAdj k S S') : #(topPartJ S S') = k - 1 := by
  unfold topPartJ
  rw [card_image_of_injOn]
  · have := h.2.2
    omega
  · intro a _ a' ha' e
    by_contra hne
    have : a' ∈ (S ∪ S').erase a := mem_erase.2 ⟨Ne.symm hne, inter_subset_union ha'⟩
    rw [show (S ∪ S').erase a = (S ∪ S').erase a' from e] at this
    simp at this

/-- **The edge test on `J(α, k)`** (`k ≥ 2`, `|α| > 2k`): every edge passes, and the larger part of the
common neighbourhood is the star part. -/
theorem edge_jGraph (hk : 2 ≤ k) (hm : 2 * k < Fintype.card α) (h : JAdj k S S') :
    (jGraph α k).partA S S' = starPartJ S S' ∧ (jGraph α k).EdgeOK S S' := by
  have hT : #(S ∩ S') + 1 = k := h.2.2
  have hlt : #(topPartJ S S') < #(starPartJ S S') := by
    rw [card_starPartJ h, card_topPartJ h]
    omega
  have hne : (topPartJ S S').Nonempty := by
    rw [← card_pos, card_topPartJ h]
    omega
  obtain ⟨hA, -, hok⟩ := (jGraph α k).edgeOK_of_split (common_jGraph h) disjoint_parts
    (starPartJ_clique h) (topPartJ_clique h) (parts_noEdges h) hlt hne
  exact ⟨hA, hok⟩

end Edge

/-- The star of a set `T`: the `k`-sets containing `T`. -/
def starOf (k : ℕ) (T : Finset α) : Finset (Finset α) :=
  (powersetCard k univ).filter fun R => T ⊆ R

theorem mem_starOf {k : ℕ} {T R : Finset α} : R ∈ starOf k T ↔ #R = k ∧ T ⊆ R := by
  simp [starOf, mem_powersetCard]

/-- On `J(α, k)`, `σ(e)` is the star of `S ∩ S'`. -/
theorem star_jGraph {k : ℕ} {S S' : Finset α} (hk : 2 ≤ k) (hm : 2 * k < Fintype.card α)
    (h : JAdj k S S') : (jGraph α k).star S S' = starOf k (S ∩ S') := by
  rw [FGraph.star, (edge_jGraph hk hm h).1]
  have hT : #(S ∩ S') + 1 = k := h.2.2
  ext R
  rw [mem_starOf, mem_insert, mem_insert]
  simp only [starPartJ, mem_image, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
    · exact ⟨h.1, inter_subset_left⟩
    · exact ⟨h.2.1, inter_subset_right⟩
    · refine ⟨?_, subset_insert _ _⟩
      rw [card_insert_of_notMem (fun hbT => hb (inter_subset_union hbT))]
      exact hT
  · rintro ⟨hR, hTR⟩
    by_cases hRS : R = S
    · exact Or.inl hRS
    by_cases hRS' : R = S'
    · exact Or.inr (Or.inl hRS')
    right; right
    have hcard : #(R \ (S ∩ S')) = 1 := by
      have := card_sdiff_of_subset hTR
      omega
    obtain ⟨b, hb⟩ := card_eq_one.1 hcard
    have hbRT : b ∈ R \ (S ∩ S') := hb ▸ mem_singleton_self b
    have hbR : b ∈ R := (mem_sdiff.1 hbRT).1
    have hbT : b ∉ S ∩ S' := (mem_sdiff.1 hbRT).2
    have hReq : insert b (S ∩ S') = R := by
      apply eq_of_subset_of_card_le (insert_subset hbR hTR)
      rw [card_insert_of_notMem hbT]
      omega
    refine ⟨b, fun hbU => ?_, hReq⟩
    rcases mem_union.1 hbU with hbS | hbS'
    · exact hRS (hReq.symm.trans (eq_of_subset_of_card_le (insert_subset hbS inter_subset_left)
        (by rw [card_insert_of_notMem hbT, h.1]; omega)))
    · exact hRS' (hReq.symm.trans (eq_of_subset_of_card_le (insert_subset hbS' inter_subset_right)
        (by rw [card_insert_of_notMem hbT, h.2.1]; omega)))

/-- The stars of `J(α, k + 1)` are the stars of the `k`-sets. -/
theorem stars_jGraph {k : ℕ} (hk : 1 ≤ k) (hm : 2 * (k + 1) < Fintype.card α) :
    (jGraph α (k + 1)).stars = (powersetCard k univ).image (starOf (k + 1)) := by
  ext σ
  simp only [FGraph.stars, mem_image, Prod.exists]
  constructor
  · rintro ⟨S, S', hp, rfl⟩
    obtain ⟨-, -, hadj⟩ := (jGraph α (k + 1)).mem_edges.1 hp
    have h := jGraph_adj.1 hadj
    have h3 : #(S ∩ S') + 1 = k + 1 := h.2.2
    refine ⟨S ∩ S', mem_powersetCard.2 ⟨subset_univ _, by omega⟩, ?_⟩
    exact (star_jGraph (by omega) hm h).symm
  · rintro ⟨T, hT, rfl⟩
    have hTk : #T = k := (mem_powersetCard.1 hT).2
    obtain ⟨b, b', hb, hb', hbb'⟩ := exists_two_outside (U := T) (by omega)
    have hadj : JAdj (k + 1) (insert b T) (insert b' T) := star_part_adj (by omega) hb hb' hbb'
    refine ⟨insert b T, insert b' T, (jGraph α (k + 1)).mem_edges.2
      ⟨mem_jGraph_verts.2 hadj.1, mem_jGraph_verts.2 hadj.2.1, jGraph_adj.2 hadj⟩, ?_⟩
    rw [star_jGraph (by omega) hm hadj, insert_inter_insert hbb']

theorem starOf_injOn {k : ℕ} (hm : k + 2 ≤ Fintype.card α) :
    Set.InjOn (starOf (k + 1)) (powersetCard k (univ : Finset α) : Set (Finset α)) := by
  intro T hT T' hT' e
  have hTk : #T = k := (mem_powersetCard.1 hT).2
  have hT'k : #T' = k := (mem_powersetCard.1 hT').2
  obtain ⟨b, b', hb, hb', hbb'⟩ := exists_two_outside (U := T) (by omega)
  have h1 : insert b T ∈ starOf (k + 1) T' := by
    rw [← (show starOf (k + 1) T = starOf (k + 1) T' from e), mem_starOf,
      card_insert_of_notMem hb, hTk]
    exact ⟨rfl, subset_insert _ _⟩
  have h2 : insert b' T ∈ starOf (k + 1) T' := by
    rw [← (show starOf (k + 1) T = starOf (k + 1) T' from e), mem_starOf,
      card_insert_of_notMem hb', hTk]
    exact ⟨rfl, subset_insert _ _⟩
  have hsub : T' ⊆ insert b T ∩ insert b' T :=
    subset_inter (mem_starOf.1 h1).2 (mem_starOf.1 h2).2
  rw [insert_inter_insert hbb'] at hsub
  exact (eq_of_subset_of_card_le hsub (by omega)).symm

/-- **The graph `F'` of stars of `J(α, k + 1)` is `J(α, k)`**, along `T ↦ star(T)`. -/
theorem isoAlong_starOf {k : ℕ} (hk : 1 ≤ k) (hm : 2 * (k + 1) < Fintype.card α) :
    IsoAlong (starOf (k + 1)) (jGraph α k) (jGraph α (k + 1)).starGraph where
  injOn := starOf_injOn (by omega)
  verts_eq := stars_jGraph hk hm
  adj_eq T hT T' hT' := by
    rw [FGraph.starGraph_adj, jGraph_adj_eq, decide_eq_decide]
    have hTk : #T = k := mem_jGraph_verts.1 hT
    have hT'k : #T' = k := mem_jGraph_verts.1 hT'
    constructor
    · rintro ⟨hne, R, hR⟩
      have hTT' : T ≠ T' := fun e => hne (e ▸ rfl)
      obtain ⟨hRk, hTR⟩ := mem_starOf.1 (mem_inter.1 hR).1
      obtain ⟨-, hT'R⟩ := mem_starOf.1 (mem_inter.1 hR).2
      have := (star_inter (k := k + 1) (by omega) (by omega) hTT' hRk hTR hT'R).2
      exact ⟨hTk, hT'k, by omega⟩
    · intro h
      have hTT' : T ≠ T' := jadj_ne h
      refine ⟨fun e => hTT' (starOf_injOn (by omega) hT hT' e), T ∪ T', ?_⟩
      have h3 := h.2.2
      obtain ⟨hU, h1, h2⟩ := star_meet_of_card_inter (k := k + 1) (T := T) (T' := T')
        (by omega) (by omega) (by omega)
      exact mem_inter.2 ⟨mem_starOf.2 ⟨hU, h1⟩, mem_starOf.2 ⟨hU, h2⟩⟩

/-! ### The family `V_x` and the completeness of the recursion -/

/-- `V_x`: the `k`-sets containing `x`. -/
def vSet (k : ℕ) (x : α) : Finset (Finset α) := (powersetCard k univ).filter fun S => x ∈ S

variable (α) in
/-- The family `{V_x : x ∈ α}`. -/
def vFam (k : ℕ) : Finset (Finset (Finset α)) := univ.image (vSet k)

theorem mem_vSet {k : ℕ} {x : α} {S : Finset α} : S ∈ vSet k x ↔ #S = k ∧ x ∈ S := by
  simp [vSet, mem_powersetCard]

theorem vSet_injective {k : ℕ} (hk : 1 ≤ k) (hm : k < Fintype.card α) :
    Function.Injective (vSet (α := α) k) := by
  intro x y hxy
  by_contra hne
  have hcard : k - 1 ≤ #((univ.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hne, mem_univ y⟩), card_erase_of_mem (mem_univ x),
      card_univ]
    omega
  obtain ⟨R, hR, hRk⟩ := exists_subset_card_eq hcard
  have hxR : x ∉ R := fun h => (mem_erase.1 (mem_of_mem_erase (hR h))).1 rfl
  have hyR : y ∉ R := fun h => (mem_erase.1 (hR h)).1 rfl
  have hS : insert x R ∈ vSet k x := mem_vSet.2 ⟨by rw [card_insert_of_notMem hxR]; omega,
    mem_insert_self x R⟩
  rw [hxy, mem_vSet, mem_insert] at hS
  rcases hS.2 with h | h
  · exact hne h.symm
  · exact hyR h

theorem card_vFam {k : ℕ} (hk : 1 ≤ k) (hm : k < Fintype.card α) :
    #(vFam α k) = Fintype.card α := by
  rw [vFam, card_image_of_injective _ (vSet_injective hk hm), card_univ]

/-- `ψ(S) = {V_x : x ∈ S}` for the family `V_x`. -/
theorem psi_vFam {k : ℕ} {S : Finset α} (hS : #S = k) : psi (vFam α k) S = S.image (vSet k) := by
  ext P
  simp only [mem_psi, vFam, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, rfl⟩, hS'⟩
    exact ⟨x, (mem_vSet.1 hS').2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, mem_vSet.2 ⟨hS, hx⟩⟩

/-- **The family `V_x` passes the verification on `J(α, k)`.** -/
theorem check_vFam {k : ℕ} (hk : 1 ≤ k) (hm : 2 * k < Fintype.card α) :
    (jGraph α k).Check k (vFam α k) := by
  have hinj := vSet_injective (α := α) hk (by omega)
  refine ⟨by rw [card_vFam hk (by omega)]; exact hm, fun S hS => ?_, fun S hS S' hS' e => ?_,
    fun T hT => ?_, fun S hS S' hS' => ?_⟩
  · rw [psi_vFam (mem_jGraph_verts.1 hS), card_image_of_injective _ hinj]
    exact mem_jGraph_verts.1 hS
  · rw [psi_vFam (mem_jGraph_verts.1 hS), psi_vFam (mem_jGraph_verts.1 hS')] at e
    exact image_injective hinj e
  · obtain ⟨hTsub, hTk⟩ := mem_powersetCard.1 hT
    obtain ⟨X, -, rfl⟩ := subset_image_iff.1 hTsub
    rw [card_image_of_injective _ hinj] at hTk
    exact ⟨X, mem_jGraph_verts.2 hTk, psi_vFam hTk⟩
  · have hSk := mem_jGraph_verts.1 hS
    have hS'k := mem_jGraph_verts.1 hS'
    rw [jGraph_adj_eq, psi_vFam hSk, psi_vFam hS'k, ← image_inter_of_injOn _ _ hinj.injOn,
      card_image_of_injective _ hinj, decide_eq_decide]
    exact ⟨fun h => h.2.2, fun h => ⟨hSk, hS'k, h⟩⟩

/-- The union of the stars of the `k`-sets containing `x` is the set of `(k + 1)`-sets containing `x`. -/
theorem unionStars_vSet {k : ℕ} (hk : 1 ≤ k) (x : α) :
    unionStars ((vSet k x).image (starOf (k + 1))) = vSet (k + 1) x := by
  ext R
  rw [mem_unionStars, mem_vSet]
  constructor
  · rintro ⟨σ, hσ, hR⟩
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hσ
    obtain ⟨hRk, hTR⟩ := mem_starOf.1 hR
    exact ⟨hRk, hTR (mem_vSet.1 hT).2⟩
  · rintro ⟨hRk, hxR⟩
    obtain ⟨y, hyR, hyx⟩ := exists_mem_ne (by omega : 1 < #R) x
    refine ⟨starOf (k + 1) (R.erase y), mem_image.2 ⟨R.erase y, mem_vSet.2
      ⟨by rw [card_erase_of_mem hyR]; omega, mem_erase.2 ⟨Ne.symm hyx, hxR⟩⟩, rfl⟩,
      mem_starOf.2 ⟨hRk, erase_subset y R⟩⟩

theorem union_vFam {k : ℕ} (hk : 1 ≤ k) :
    ((vFam α k).image (image (starOf (k + 1)))).image unionStars = vFam α (k + 1) := by
  rw [vFam, vFam, image_image, image_image]
  exact image_congr fun x _ => unionStars_vSet hk x

theorem jGraph_one_complete : (jGraph α 1).IsComplete := by
  intro S hS R hR hne
  exact jGraph_adj.2 (jadj_of_le (mem_jGraph_verts.1 hS) (mem_jGraph_verts.1 hR) hne (by omega))

theorem jGraph_not_complete {k : ℕ} (hk : 2 ≤ k) (hm : 2 * k ≤ Fintype.card α) :
    ¬ (jGraph α k).IsComplete := by
  intro hc
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k)
    (by rw [card_univ]; omega)
  obtain ⟨R, hR, hRk⟩ := exists_subset_card_eq (s := univ \ S) (n := k)
    (by rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega)
  have hdisj : S ∩ R = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    exact (mem_sdiff.1 (hR (mem_inter.1 hx).2)).2 (mem_inter.1 hx).1
  have hne : S ≠ R := by
    intro e
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < #S by omega)
    rw [← inter_self S, e] at hx
    exact (mem_sdiff.1 (hR (mem_inter.1 hx).1)).2 (e ▸ (mem_inter.1 hx).2)
  have h := jGraph_adj.1 (hc S (mem_jGraph_verts.2 hS) R (mem_jGraph_verts.2 hRk) hne)
  have h3 := h.2.2
  rw [hdisj, card_empty] at h3
  omega

theorem choose_lt_choose_succ {m k : ℕ} (hm : 2 * k + 1 < m) : m.choose k < m.choose (k + 1) := by
  have h := Nat.choose_succ_right_eq m k
  have hpos : 0 < m.choose k := Nat.choose_pos (by omega)
  have hlt : m.choose k * (k + 1) < m.choose k * (m - k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← h] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Correctness of Lemma 3.2 on `J(α, k)`.** For `1 ≤ k` and `|α| > 2k`, the recursion with fuel at
least `k` outputs `k` and the family `{V_x : x ∈ α}`. -/
theorem recog_johnson {k : ℕ} (hk : 1 ≤ k) (hm : 2 * k < Fintype.card α) {n : ℕ} (hn : k ≤ n) :
    recog n (jGraph α k) = some (k, vFam α k) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [recog_succ, ite_eq_left jGraph_one_complete]
    unfold FGraph.baseStep
    have hcard : #(jGraph α 1).verts = Fintype.card α := by
      rw [show (jGraph α 1).verts = powersetCard 1 univ from rfl, card_powersetCard, card_univ,
        Nat.choose_one_right]
    rw [hcard, ite_eq_left (by omega)]
    congr 2
    rw [show (jGraph α 1).verts = powersetCard 1 univ from rfl, powersetCard_one, vFam, map_eq_image,
      image_image]
    refine image_congr fun x _ => ?_
    ext P
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk, mem_singleton, mem_vSet]
    constructor
    · rintro rfl
      exact ⟨card_singleton x, mem_singleton_self x⟩
    · rintro ⟨hP, hxP⟩
      obtain ⟨y, rfl⟩ := card_eq_one.1 hP
      rw [mem_singleton.1 hxP]
  | succ k hk ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hiso := isoAlong_starOf (α := α) hk hm
    have hedges : ∀ p ∈ (jGraph α (k + 1)).edges, (jGraph α (k + 1)).EdgeOK p.1 p.2 := by
      intro p hp
      obtain ⟨-, -, hadj⟩ := (jGraph α (k + 1)).mem_edges.1 hp
      exact (edge_jGraph (by omega) hm (jGraph_adj.1 hadj)).2
    have hsize : #(jGraph α (k + 1)).stars < #(jGraph α (k + 1)).verts := by
      rw [stars_jGraph hk hm, card_image_of_injOn (starOf_injOn (by omega)),
        show (jGraph α (k + 1)).verts = powersetCard (k + 1) univ from rfl, card_powersetCard,
        card_powersetCard, card_univ]
      exact choose_lt_choose_succ (by omega)
    rw [recog_succ, ite_eq_right (jGraph_not_complete (by omega) (by omega)),
      ite_eq_left ⟨hedges, hsize⟩, recog_iso n hiso, ih (by omega) (by omega), Option.map_some,
      Option.bind_some]
    unfold FGraph.liftStep
    dsimp only
    rw [union_vFam hk]
    have hc1 : #(vFam α (k + 1)) = #((vFam α k).image (image (starOf (k + 1)))) := by
      apply le_antisymm
      · rw [← union_vFam hk]
        exact card_image_le
      · rw [card_vFam (by omega) (by omega)]
        calc #((vFam α k).image (image (starOf (k + 1)))) ≤ #(vFam α k) := card_image_le
          _ = Fintype.card α := card_vFam hk (by omega)
    rw [ite_eq_left ⟨hc1, check_vFam (by omega) hm⟩]

end JohnsonGraph

/-! ### Lemma 3.2 for simple graphs -/

section SimpleGraphForm

open FGraph

instance johnsonGraph.instDecidableRelAdj {α : Type*} [DecidableEq α] (k : ℕ) :
    DecidableRel (johnsonGraph α k).Adj := fun S R =>
  inferInstanceAs (Decidable ((S.1 ∩ R.1).card + 1 = k))

/-- Relabelling the points of a Johnson graph along a bijection. -/
def johnsonRelabel {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) (k : ℕ) :
    johnsonGraph α k ≃g johnsonGraph β k where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [card_map]; exact S.2⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [card_map]; exact S.2⟩
  left_inv S := Subtype.ext (by simp [map_map])
  right_inv S := Subtype.ext (by simp [map_map])
  map_rel_iff' {S R} := by
    change ((S.1.map σ.toEmbedding ∩ R.1.map σ.toEmbedding).card + 1 = k) ↔ (S.1 ∩ R.1).card + 1 = k
    rw [← map_inter, card_map]

theorem mem_johnsonRelabel {α β : Type*} [DecidableEq α] [DecidableEq β] (σ : α ≃ β) {k : ℕ}
    (S : {S : Finset α // S.card = k}) (y : β) :
    y ∈ (johnsonRelabel σ k S).1 ↔ σ.symm y ∈ S.1 := by
  change y ∈ S.1.map σ.toEmbedding ↔ _
  rw [mem_map_equiv]

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A simple graph on a finite type as an `FGraph`. -/
def fGraphOf : FGraph V where
  verts := univ
  adj u v := decide (G.Adj u v)
  symm _ _ := decide_eq_decide.2 ⟨fun h => h.symm, fun h => h.symm⟩
  irrefl v := decide_eq_false_iff_not.2 (G.irrefl)

theorem fGraphOf_adj {u v : V} : (fGraphOf G).adj u v = true ↔ G.Adj u v := decide_eq_true_iff

variable {G}

/-- A graph isomorphism gives an isomorphism of the associated `FGraph`s. -/
theorem isoAlong_of_iso {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : IsoAlong e (fGraphOf G) (fGraphOf H) where
  injOn := e.injective.injOn
  verts_eq := (image_univ_of_surjective e.surjective).symm
  adj_eq u _ v _ := decide_eq_decide.2 e.map_adj_iff

/-- **Lemma 3.2, isomorphism invariance.** Isomorphic graphs give corresponding outputs. -/
theorem johnsonRecognize_iso {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    johnsonRecognize (fGraphOf H) =
      (johnsonRecognize (fGraphOf G)).map (fun r => (r.1, r.2.image (image e))) := by
  have hcard : #(fGraphOf H).verts = #(fGraphOf G).verts := (isoAlong_of_iso e).card_verts
  unfold johnsonRecognize
  rw [hcard]
  exact recog_iso _ (isoAlong_of_iso e)

/-- **Lemma 3.2, invariance of the family `V_x`.** Every automorphism of `G` permutes the output
family. -/
theorem johnsonRecognize_aut (φ : G ≃g G) {k : ℕ} {𝒱 : Finset (Finset V)}
    (h : johnsonRecognize (fGraphOf G) = some (k, 𝒱)) : 𝒱.image (image φ) = 𝒱 := by
  have := johnsonRecognize_iso φ
  rw [h, Option.map_some] at this
  simp only [Option.some.injEq, Prod.mk.injEq] at this
  exact this.2.symm

/-- The canonical points: `ψ(v)` as a set of members of `𝒱`. -/
def psiPts (𝒱 : Finset (Finset V)) (v : V) : Finset 𝒱 := univ.filter fun P => v ∈ P.1

omit [Fintype V] in
theorem map_psiPts (𝒱 : Finset (Finset V)) (v : V) :
    (psiPts 𝒱 v).map (Function.Embedding.subtype _) = psi 𝒱 v := by
  ext P
  simp only [psiPts, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    mem_psi]
  constructor
  · rintro ⟨Q, hQ, rfl⟩
    exact ⟨Q.2, hQ⟩
  · rintro ⟨hP, hv⟩
    exact ⟨⟨P, hP⟩, hv, rfl⟩

/-- From a successful verification, the isomorphism `G ≃ J(𝒱, k)` given by `ψ`. -/
noncomputable def isoOfCheck {k : ℕ} {𝒱 : Finset (Finset V)} (hc : (fGraphOf G).Check k 𝒱) :
    G ≃g johnsonGraph 𝒱 k where
  toEquiv := Equiv.ofBijective
    (fun v => ⟨psiPts 𝒱 v, by rw [← card_map, map_psiPts]; exact hc.2.1 v (mem_univ v)⟩) (by
      constructor
      · intro u v e
        have e' : psiPts 𝒱 u = psiPts 𝒱 v := congrArg Subtype.val e
        have := congrArg (map (Function.Embedding.subtype _)) e'
        rw [map_psiPts, map_psiPts] at this
        exact hc.2.2.1 u (mem_univ u) v (mem_univ v) this
      · intro T
        have hT : T.1.map (Function.Embedding.subtype _) ∈ 𝒱.powersetCard k := by
          refine mem_powersetCard.2 ⟨?_, by rw [card_map]; exact T.2⟩
          intro P hP
          obtain ⟨Q, -, rfl⟩ := mem_map.1 hP
          exact Q.2
        obtain ⟨v, -, hv⟩ := hc.2.2.2.1 _ hT
        refine ⟨v, Subtype.ext ?_⟩
        apply map_injective (Function.Embedding.subtype (· ∈ 𝒱))
        change (psiPts 𝒱 v).map _ = _
        rw [map_psiPts, hv])
  map_rel_iff' {u v} := by
    change ((psiPts 𝒱 u ∩ psiPts 𝒱 v).card + 1 = k) ↔ G.Adj u v
    have hadj := hc.2.2.2.2 u (mem_univ u) v (mem_univ v)
    rw [← card_map (Function.Embedding.subtype (· ∈ 𝒱)), map_inter, map_psiPts, map_psiPts]
    rw [← fGraphOf_adj, hadj, decide_eq_true_iff]

theorem mem_isoOfCheck {k : ℕ} {𝒱 : Finset (Finset V)} (hc : (fGraphOf G).Check k 𝒱) (v : V)
    (P : 𝒱) : P ∈ (isoOfCheck hc v).1 ↔ v ∈ P.1 := by
  change P ∈ psiPts 𝒱 v ↔ _
  simp [psiPts]

/-- **Lemma 3.2, soundness (canonical form).** If the algorithm outputs `(k, 𝒱)`, then `k ≥ 1`,
`m = |𝒱| > 2k`, and `v ↦ {P ∈ 𝒱 : v ∈ P}` is an isomorphism from `G` onto the Johnson graph on the
`k`-subsets of `𝒱`. -/
theorem johnsonRecognize_sound {k : ℕ} {𝒱 : Finset (Finset V)}
    (h : johnsonRecognize (fGraphOf G) = some (k, 𝒱)) :
    1 ≤ k ∧ 2 * k < #𝒱 ∧ ∃ e : G ≃g johnsonGraph 𝒱 k, ∀ v (P : 𝒱), P ∈ (e v).1 ↔ v ∈ P.1 := by
  obtain ⟨hk, -, hc⟩ := recog_sound _ _ h
  exact ⟨hk, hc.1, isoOfCheck hc, mem_isoOfCheck hc⟩

/-- **Lemma 3.2, soundness (the form of the paper).** If the algorithm outputs `(k, 𝒱)`, then with
`m = |𝒱|` we have `m > 2k ≥ 2` and an isomorphism `ψ : G ≃ J(m, k)`, and the sets
`V_x = {v : x ∈ ψ(v)}`, `x ∈ [m]`, are exactly the members of `𝒱`. -/
theorem johnsonRecognize_sound' {k : ℕ} {𝒱 : Finset (Finset V)}
    (h : johnsonRecognize (fGraphOf G) = some (k, 𝒱)) :
    1 ≤ k ∧ 2 * k < #𝒱 ∧ ∃ ψ : G ≃g johnsonGraph (Fin #𝒱) k,
      (univ.image fun x => univ.filter fun v => x ∈ (ψ v).1) = 𝒱 := by
  obtain ⟨hk, hm, e, he⟩ := johnsonRecognize_sound h
  refine ⟨hk, hm, e.trans (johnsonRelabel 𝒱.equivFin k), ?_⟩
  have hx : ∀ x : Fin #𝒱, (univ.filter fun v => x ∈ ((e.trans (johnsonRelabel 𝒱.equivFin k)) v).1) =
      (𝒱.equivFin.symm x).1 := by
    intro x
    ext v
    rw [mem_filter]
    change v ∈ univ ∧ x ∈ (johnsonRelabel 𝒱.equivFin k (e v)).1 ↔ _
    rw [mem_johnsonRelabel, he]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩
  rw [image_congr fun x _ => hx x]
  ext P
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    exact (𝒱.equivFin.symm x).2
  · intro hP
    exact ⟨𝒱.equivFin ⟨P, hP⟩, by simp⟩

/-- **Lemma 3.2, correctness on Johnson graphs.** If `G ≅ J(α, k)` with `1 ≤ k` and `|α| > 2k`, the
algorithm does not reject: it outputs `k` and the family `V_x = {v : x ∈ e(v)}`, `x ∈ α`. -/
theorem johnsonRecognize_of_iso {α : Type u} [Fintype α] [DecidableEq α] {k : ℕ}
    (e : G ≃g johnsonGraph α k) (hk : 1 ≤ k) (hm : 2 * k < Fintype.card α) :
    johnsonRecognize (fGraphOf G) =
      some (k, univ.image fun x => univ.filter fun v => x ∈ (e v).1) := by
  set f : V → Finset α := fun v => (e v).1 with hf
  have hfinj : Function.Injective f := fun u v huv => e.injective (Subtype.ext huv)
  have hverts : (jGraph α k).verts = (fGraphOf G).verts.image f := by
    ext S
    simp only [mem_jGraph_verts, mem_image, fGraphOf, mem_univ, true_and]
    constructor
    · intro hS
      exact ⟨e.symm ⟨S, hS⟩, by simp [f]⟩
    · rintro ⟨v, rfl⟩
      exact (e v).2
  have hadj : ∀ u ∈ (fGraphOf G).verts, ∀ v ∈ (fGraphOf G).verts,
      (jGraph α k).adj (f u) (f v) = (fGraphOf G).adj u v := by
    intro u _ v _
    rw [jGraph_adj_eq]
    change decide (JAdj k (e u).1 (e v).1) = decide (G.Adj u v)
    rw [decide_eq_decide, ← johnsonGraph_adj_iff, e.map_adj_iff]
  have hiso : IsoAlong f (fGraphOf G) (jGraph α k) := ⟨hfinj.injOn, hverts, hadj⟩
  set n := max k #(fGraphOf G).verts
  have h1 := recog_iso n hiso
  rw [recog_johnson hk hm (le_max_left _ _), recog_eq_of_le _ (le_max_right _ _)] at h1
  obtain ⟨⟨k', 𝒱⟩, hr, hmap⟩ := Option.map_eq_some_iff.1 h1.symm
  simp only [Prod.mk.injEq] at hmap
  rw [hr, hmap.1]
  congr 2
  apply image_injective (image_injective hfinj)
  rw [hmap.2, image_image]
  refine (image_congr fun x _ => ?_).symm.trans rfl
  ext R
  simp only [Function.comp_apply, mem_image, mem_filter, mem_univ, true_and, mem_vSet]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(e v).2, hv⟩
  · rintro ⟨hR, hxR⟩
    exact ⟨e.symm ⟨R, hR⟩, by simp [hxR], by simp [f]⟩

/-- The family `{V_x}` of a graph isomorphic to `J(α, k)` has `|α|` members (`1 ≤ k < |α|`). -/
theorem card_family_of_iso {α : Type u} [Fintype α] [DecidableEq α] {k : ℕ}
    (e : G ≃g johnsonGraph α k) (hk : 1 ≤ k) (hm : k < Fintype.card α) :
    #(univ.image fun x => univ.filter fun v => x ∈ (e v).1) = Fintype.card α := by
  rw [card_image_of_injective _ ?_, card_univ]
  intro x y hxy'
  have hxy : (univ.filter fun v => x ∈ (e v).1) = univ.filter fun v => y ∈ (e v).1 := hxy'
  apply vSet_injective (α := α) hk hm
  ext S
  rw [mem_vSet, mem_vSet]
  constructor
  · rintro ⟨hS, hx⟩
    have h : e.symm ⟨S, hS⟩ ∈ univ.filter fun v => x ∈ (e v).1 := by simp [hx]
    rw [hxy] at h
    exact ⟨hS, by simpa using h⟩
  · rintro ⟨hS, hy⟩
    have h : e.symm ⟨S, hS⟩ ∈ univ.filter fun v => y ∈ (e v).1 := by simp [hy]
    rw [← hxy] at h
    exact ⟨hS, by simpa using h⟩

end SimpleGraphForm

/-! ### Automorphisms of `J(m, k)` (first statement of Lemma 2.9 (c)) -/

section Automorphisms

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- **Every automorphism of `J(α, k)`, `1 ≤ k`, `|α| > 2k`, is induced by a permutation of `α`.**
The family `V_x` of Lemma 3.2 is permuted by the automorphism, and this permutation of `α` induces
it. -/
theorem johnson_aut_induced {k : ℕ} (hk : 1 ≤ k) (hm : 2 * k < Fintype.card α)
    (φ : johnsonGraph α k ≃g johnsonGraph α k) :
    ∃ π : Equiv.Perm α, ∀ S, (φ S).1 = S.1.map π.toEmbedding := by
  set W : α → Finset {S : Finset α // S.card = k} := fun x => univ.filter fun v => x ∈ v.1
  have hrec := johnsonRecognize_of_iso (G := johnsonGraph α k) (SimpleGraph.Iso.refl : johnsonGraph α k ≃g johnsonGraph α k) hk hm
  have hinv := johnsonRecognize_aut φ hrec
  have hW : (univ.image fun x => univ.filter fun v : {S : Finset α // S.card = k} =>
      x ∈ ((SimpleGraph.Iso.refl : johnsonGraph α k ≃g johnsonGraph α k) v).1) = univ.image W := rfl
  rw [hW] at hinv
  have hWinj : Function.Injective W := by
    intro x y hxy
    apply vSet_injective (α := α) hk (by omega)
    ext S
    rw [mem_vSet, mem_vSet]
    constructor
    · rintro ⟨hS, hx⟩
      have : (⟨S, hS⟩ : {S : Finset α // S.card = k}) ∈ W y := hxy ▸ (by simp [W, hx])
      exact ⟨hS, by simpa [W] using this⟩
    · rintro ⟨hS, hy⟩
      have : (⟨S, hS⟩ : {S : Finset α // S.card = k}) ∈ W x := hxy.symm ▸ (by simp [W, hy])
      exact ⟨hS, by simpa [W] using this⟩
  have hex : ∀ x, ∃ y, W y = (W x).image φ := by
    intro x
    have : (W x).image φ ∈ (univ.image W).image (image φ) :=
      mem_image_of_mem _ (mem_image_of_mem _ (mem_univ x))
    rw [hinv] at this
    obtain ⟨y, -, hy⟩ := mem_image.1 this
    exact ⟨y, hy⟩
  choose π' hπ' using hex
  have hπ'inj : Function.Injective π' := by
    intro x x' e
    apply hWinj
    have h := hπ' x
    rw [e, hπ' x'] at h
    exact image_injective φ.injective h.symm
  let π := Equiv.ofBijective π' (Finite.injective_iff_bijective.1 hπ'inj)
  refine ⟨π, fun S => ?_⟩
  ext y
  rw [mem_map_equiv]
  obtain ⟨x, rfl⟩ := π.surjective y
  rw [Equiv.symm_apply_apply]
  have hmem : φ S ∈ W (π x) ↔ S ∈ W x := by
    change φ S ∈ W (π' x) ↔ _
    rw [hπ' x]
    exact ⟨fun h => by
      obtain ⟨T, hT, hTS⟩ := mem_image.1 h
      rwa [φ.injective hTS] at hT, fun h => mem_image_of_mem _ h⟩
  simpa [W] using hmem

end Automorphisms

end GaloisGroups

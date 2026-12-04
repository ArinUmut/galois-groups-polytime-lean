import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Branch

/-!
# Polar Grassmannian Descent (`TS_k → S`) and Equivariance Soundness
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Descent`)

Provides the computable polar Grassmannian descent `polarGrassStep` and `polarGrassDescent`
(reversing `TS_k → TS_{k-1} → ... → TS_1 = S` via common-neighbor pencil/clique/non-clique
decomposition and 3-step `Star(H)` closure), together with unconditional `Aut(G)`-equivariance
soundness (`polarGrassDescent_sound`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset GaloisGroups GaloisGroups.E2E

/-! ## 1. Computable Polar Grassmannian Descent -/

/-- Check whether `S` is a clique in `(Fin m, adj)`. -/
def isCliqueAdj {m : ℕ} (adj : Fin m → Fin m → Bool) (S : List (Fin m)) : Bool :=
  S.all fun x => S.all fun y => (x == y) || adj x y

/-- Check whether two vertex lists share a common element. -/
def hasCommonFin {m : ℕ} (A B : List (Fin m)) : Bool :=
  A.any fun x => decide (x ∈ B)

/-- Local star-slice extraction for an edge `(u, w)` in `(Fin m, adj)`:
decomposes `C = N(u) ∩ N(w)` into universal pencil `P` and remainder `R = C \ P`; when the
connected components of `R` consist of exactly one clique (`Top'`) and one non-clique (`Star'`),
returns `(canonFinList (u :: w :: P ++ Star'), Star')`. -/
def starLocalOfEdge {m : ℕ} (adj : Fin m → Fin m → Bool) (u w : Fin m) :
    Option (List (Fin m) × List (Fin m)) :=
  if !adj u w then none
  else
    let C := (List.finRange m).filter fun x => adj u x && adj w x
    let P := C.filter fun x => C.all fun y => (x == y) || adj x y
    let R := C.filter fun x => !decide (x ∈ P)
    let GR : GraphData := ⟨R.length, fun i j => adj (R.get i) (R.get j)⟩
    let comps := (graphComponents GR).map fun comp =>
      canonFinList (comp.map fun idx => R.get idx)
    let cliques := comps.filter (isCliqueAdj adj)
    let noncliques := comps.filter fun c => !(isCliqueAdj adj c)
    match cliques, noncliques with
    | [_], [star'] => some (canonFinList (u :: w :: P ++ star'), star')
    | _, _ => none

/-- 3-step `Star(H)` recovery from an edge `(u, w)`:
- `S₁ = starLocal(u, w) = U^⊥ ∩ W^⊥ ∩ Star(H)`
- `S₂ = S₁ ∪ ⋃_{z ∈ Star'(u, w)} starLocal(u, z) = U^⊥ ∩ Star(H)`
- `S₃ = S₂ ∪ ⋃_{x ∈ S₂ \ {u}} ⋃_{z ∈ Star'(u, x)} starLocal(x, z) = Star(H)`. -/
def starFullOfEdge {m : ℕ} (adj : Fin m → Fin m → Bool) (u w : Fin m) :
    Option (List (Fin m)) :=
  match starLocalOfEdge adj u w with
  | none => none
  | some (s1, st') =>
    let s2 := canonFinList (s1 ++ st'.flatMap fun z =>
      match starLocalOfEdge adj u z with
      | some (sz, _) => sz
      | none => [])
    let s3 := canonFinList (s2 ++ s2.flatMap fun x =>
      if x == u then []
      else match starLocalOfEdge adj u x with
        | some (_, stUX) => stUX.flatMap fun z =>
            match starLocalOfEdge adj x z with
            | some (sxz, _) => sxz
            | none => []
        | none => [])
    some s3

/-- Check whether `psiTop : Fin m' → List (Fin n)` assigns pairwise distinct canonical lists. -/
def isDistinctCanon {n m' : ℕ} (psiTop : Fin m' → List (Fin n)) : Bool :=
  (List.finRange m').all fun i =>
    (List.finRange m').all fun j => (i == j) || (psiTop i != psiTop j)

/-- One polar Grassmannian descent step `(m, adj, psiTop) ↦ (m', adj', psiTop')` with `4 ≤ m' < m`.
Returns `none` when the graph does not decompose as a higher polar Grassmannian (in particular at
`k = 1`, where `R` has `0` clique components and `1` non-clique component). -/
def polarGrassStep {n m : ℕ} (adj : Fin m → Fin m → Bool) (psiTop : Fin m → List (Fin n)) :
    Option (Σ m' : ℕ, (Fin m' → Fin m' → Bool) × (Fin m' → List (Fin n))) :=
  let edges := (List.finRange m).flatMap fun u =>
    ((List.finRange m).filter fun w => adj u w).map fun w => (u, w)
  if edges.isEmpty then none
  else if !(edges.all fun e => (starLocalOfEdge adj e.1 e.2).isSome) then none
  else
    let stars := (edges.filterMap fun e => starFullOfEdge adj e.1 e.2).eraseDups
    if 4 ≤ stars.length ∧ stars.length < m then
      let m' := stars.length
      let adj' : Fin m' → Fin m' → Bool := fun i j =>
        i != j && hasCommonFin (stars.get i) (stars.get j)
      let psiTop' : Fin m' → List (Fin n) := fun i =>
        canonFinList ((stars.get i).flatMap psiTop)
      if isDistinctCanon psiTop' then some ⟨m', adj', psiTop'⟩ else none
    else none

/-- Fuelled polar Grassmannian descent loop. -/
def polarGrassDescentLoop {n : ℕ} :
    ℕ → (m : ℕ) → (Fin m → Fin m → Bool) → (Fin m → List (Fin n)) →
    Σ M : ℕ, (Fin M → Fin M → Bool) × (Fin M → List (Fin n))
  | 0, m, adj, psiTop => ⟨m, adj, psiTop⟩
  | fuel + 1, m, adj, psiTop =>
    match polarGrassStep adj psiTop with
    | none => ⟨m, adj, psiTop⟩
    | some ⟨m', adj', psiTop'⟩ => polarGrassDescentLoop fuel m' adj' psiTop'

/-- Full polar Grassmannian descent starting from a symmetric graph on `Fin n`. -/
def polarGrassDescent {n : ℕ} (adj : Fin n → Fin n → Bool) :
    Σ M : ℕ, (Fin M → Fin M → Bool) × (Fin M → List (Fin n)) :=
  polarGrassDescentLoop n n adj fun i => [i]

#assert_computable isCliqueAdj hasCommonFin starLocalOfEdge starFullOfEdge isDistinctCanon
  polarGrassStep polarGrassDescentLoop polarGrassDescent

/-! ## 2. Graph-Automorphism Equivariance & Unconditional Soundness -/

section DescentSound

private theorem mem_canonFinList_iff {m : ℕ} (L : List (Fin m)) (z : Fin m) :
    z ∈ canonFinList L ↔ z ∈ L := by
  have := congrArg (z ∈ ·) (canonFinList_toFinset L)
  simpa [List.mem_toFinset] using this

private theorem mem_canonFinList_map {m : ℕ} (σ : Perm (Fin m)) (L : List (Fin m)) (z : Fin m) :
    z ∈ canonFinList (L.map σ) ↔ σ⁻¹ z ∈ L := by
  rw [mem_canonFinList_iff, List.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => by rw [← h]; simpa using ha,
    fun h => ⟨σ⁻¹ z, h, perm_apply_inv_self σ z⟩⟩

private theorem isCliqueAdj_map {m : ℕ} {adj : Fin m → Fin m → Bool} {σ : Perm (Fin m)}
    (hσ : ∀ x y, adj (σ x) (σ y) = adj x y) (S : List (Fin m)) :
    isCliqueAdj adj (canonFinList (S.map σ)) = isCliqueAdj adj S := by
  apply Bool.eq_iff_iff.2
  simp only [isCliqueAdj, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, mem_canonFinList_map]
  constructor
  · intro h x hx y hy
    have h1 := h (σ x) (by simpa using hx) (σ y) (by simpa using hy)
    rw [hσ] at h1
    rcases h1 with heq | hadj
    · exact Or.inl (σ.injective heq)
    · exact Or.inr hadj
  · intro h x hx y hy
    rcases h (σ⁻¹ x) hx (σ⁻¹ y) hy with heq | hadj
    · exact Or.inl (σ⁻¹.injective heq)
    · right
      have h1 := hσ (σ⁻¹ x) (σ⁻¹ y)
      rw [perm_apply_inv_self, perm_apply_inv_self] at h1
      exact h1.trans hadj

/-- Graph components of an induced subgraph on `R` transform equivariantly under any graph
automorphism `σ` of `adj`. -/
private theorem induced_comps_equivariant {m : ℕ} {adj : Fin m → Fin m → Bool}
    {σ : Perm (Fin m)} (hσ : ∀ x y, adj (σ x) (σ y) = adj x y)
    {R₁ R₂ : List (Fin m)} (hR₁ : R₁.Nodup) (hR₂ : R₂.Nodup)
    (hR : ∀ z : Fin m, z ∈ R₂ ↔ σ⁻¹ z ∈ R₁) :
    let G₁ : GraphData := ⟨R₁.length, fun i j => adj (R₁.get i) (R₁.get j)⟩
    let G₂ : GraphData := ⟨R₂.length, fun i j => adj (R₂.get i) (R₂.get j)⟩
    let cs₁ := (graphComponents G₁).map fun c => canonFinList (c.map fun i => R₁.get i)
    let cs₂ := (graphComponents G₂).map fun c => canonFinList (c.map fun i => R₂.get i)
    cs₁.Nodup ∧ cs₂.Nodup ∧
      ∀ S : List (Fin m), S ∈ cs₂ ↔ ∃ T ∈ cs₁, S = canonFinList (T.map σ) := by
  intro G₁ G₂ cs₁ cs₂
  have hmap_idx : ∀ i : Fin R₁.length, σ (R₁.get i) ∈ R₂ := fun i =>
    (hR _).2 (by simp)
  have hmap_inv : ∀ j : Fin R₂.length, σ⁻¹ (R₂.get j) ∈ R₁ := fun j =>
    (hR _).1 (List.get_mem R₂ j)
  let eR : Fin R₁.length ≃ Fin R₂.length :=
    { toFun := fun i => ⟨R₂.idxOf (σ (R₁.get i)), List.idxOf_lt_length_of_mem (hmap_idx i)⟩
      invFun := fun j => ⟨R₁.idxOf (σ⁻¹ (R₂.get j)), List.idxOf_lt_length_of_mem (hmap_inv j)⟩
      left_inv := fun i => Fin.ext (by
        have h1 : R₂.get ⟨R₂.idxOf (σ (R₁.get i)), List.idxOf_lt_length_of_mem (hmap_idx i)⟩ = σ (R₁.get i) :=
          List.getElem_idxOf _
        change R₁.idxOf (σ⁻¹ (R₂.get ⟨R₂.idxOf (σ (R₁.get i)), _⟩)) = i.1
        rw [h1, show σ⁻¹ (σ (R₁.get i)) = R₁.get i from by simp]
        exact List.Nodup.idxOf_getElem hR₁ i.1 i.2)
      right_inv := fun j => Fin.ext (by
        have h1 : R₁.get ⟨R₁.idxOf (σ⁻¹ (R₂.get j)), List.idxOf_lt_length_of_mem (hmap_inv j)⟩ = σ⁻¹ (R₂.get j) :=
          List.getElem_idxOf _
        change R₂.idxOf (σ (R₁.get ⟨R₁.idxOf (σ⁻¹ (R₂.get j)), _⟩)) = j.1
        rw [h1, perm_apply_inv_self]
        exact List.Nodup.idxOf_getElem hR₂ j.1 j.2) }
  have heR_get : ∀ i : Fin R₁.length, R₂.get (eR i) = σ (R₁.get i) := fun i => List.getElem_idxOf _
  have heR_adj : ∀ i j : Fin R₁.length, G₂.toGraph.Adj (eR i) (eR j) ↔ G₁.toGraph.Adj i j := fun i j => by
    simp only [GraphData.toGraph, G₁, G₂, heR_get, hσ]
    exact ⟨fun ⟨hne, h⟩ => ⟨fun hij => hne (congrArg eR hij), h⟩,
      fun ⟨hne, h⟩ => ⟨fun hij => hne (eR.injective hij), h⟩⟩
  have heR_reach : ∀ i j : Fin R₁.length, G₂.toGraph.Reachable (eR i) (eR j) ↔ G₁.toGraph.Reachable i j := by
    let iso : G₁.toGraph ≃g G₂.toGraph := ⟨eR, fun {a b} => heR_adj a b⟩
    intro i j
    constructor
    · rintro ⟨w⟩
      have h1 : G₁.toGraph.Reachable (iso.symm (eR i)) (iso.symm (eR j)) := ⟨w.map iso.symm.toHom⟩
      simpa [iso] using h1
    · rintro ⟨w⟩; exact ⟨w.map iso.toHom⟩
  have hcomp_nodup : ∀ (R : List (Fin m)) (hR : R.Nodup),
      let G : GraphData := ⟨R.length, fun i j => adj (R.get i) (R.get j)⟩
      ((graphComponents G).map fun c => canonFinList (c.map fun i => R.get i)).Nodup := by
    intro R hR G
    have hdisj := graphComponents_disjoint G
    have hne := graphComponents_nonempty G
    have hgc_nodup : (graphComponents G).Nodup := by
      have hrep : (compReps G).Nodup := (List.nodup_finRange G.N).filter _
      rw [graphComponents_eq, List.nodup_map_iff_inj_on hrep]
      intro i₁ hi₁ i₂ hi₂ hEq
      have h12 : G.toGraph.Reachable i₁ i₂ :=
        (mem_compBlock_iff G i₁ i₂).1 (hEq ▸ (mem_compBlock_iff G i₂ i₂).2 (SimpleGraph.Reachable.refl i₂))
      rw [mem_compReps_iff] at hi₁ hi₂
      exact Fin.ext (le_antisymm (hi₁ i₂ h12) (hi₂ i₁ h12.symm))
    rw [List.nodup_map_iff_inj_on hgc_nodup]
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil c₁ (hne c₁ hc₁)
    have hmem : R.get u ∈ (c₂.map fun i => R.get i).toFinset := by
      have h1 := (canonFinList_eq_iff _ _).1 heq
      rw [← h1, List.mem_toFinset]
      exact List.mem_map_of_mem hu
    rw [List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨v, hv, hvu⟩ := hmem
    have huv : u = v := Fin.ext ((List.Nodup.getElem_inj_iff hR).1 hvu.symm)
    subst huv
    exact hdisj c₁ hc₁ c₂ hc₂ u hu hv
  refine ⟨hcomp_nodup R₁ hR₁, hcomp_nodup R₂ hR₂, fun S => ?_⟩
  constructor
  · intro hS
    obtain ⟨c₂, hc₂, rfl⟩ := List.mem_map.1 hS
    obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil c₂ (graphComponents_nonempty G₂ c₂ hc₂)
    obtain ⟨c₁, hc₁, hi₀⟩ := graphComponents_cover G₁ (eR.symm j₀)
    refine ⟨canonFinList (c₁.map fun i => R₁.get i), List.mem_map_of_mem hc₁, ?_⟩
    rw [canonFinList_eq_iff]
    ext z
    simp only [List.mem_toFinset, List.mem_map, mem_canonFinList_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hreach2 : G₂.toGraph.Reachable j₀ j :=
        (graphComponents_same_iff G₂ j₀ j).1 ⟨c₂, hc₂, hj₀, hj⟩
      have hreach1 : G₁.toGraph.Reachable (eR.symm j₀) (eR.symm j) := by
        rw [← heR_reach, eR.apply_symm_apply, eR.apply_symm_apply]; exact hreach2
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff G₁ (eR.symm j₀) (eR.symm j)).2 hreach1
      have hc'eq : c' = c₁ := graphComponents_disjoint G₁ c' hc' c₁ hc₁ _ h1' hi₀
      subst hc'eq
      exact ⟨R₁.get (eR.symm j), ⟨eR.symm j, h2', rfl⟩, by rw [← heR_get, eR.apply_symm_apply]⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have hreach1 : G₁.toGraph.Reachable (eR.symm j₀) i :=
        (graphComponents_same_iff G₁ (eR.symm j₀) i).1 ⟨c₁, hc₁, hi₀, hi⟩
      have hreach2 : G₂.toGraph.Reachable j₀ (eR i) := by
        have := (heR_reach (eR.symm j₀) i).2 hreach1
        rwa [eR.apply_symm_apply] at this
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff G₂ j₀ (eR i)).2 hreach2
      have hc'eq : c' = c₂ := graphComponents_disjoint G₂ c' hc' c₂ hc₂ _ h1' hj₀
      subst hc'eq
      exact ⟨eR i, h2', heR_get i⟩
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.1 hT
    obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil c₁ (graphComponents_nonempty G₁ c₁ hc₁)
    obtain ⟨c₂, hc₂, hj₀⟩ := graphComponents_cover G₂ (eR i₀)
    refine List.mem_map.2 ⟨c₂, hc₂, ?_⟩
    rw [canonFinList_eq_iff]
    ext z
    simp only [List.mem_toFinset, List.mem_map, mem_canonFinList_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hreach2 : G₂.toGraph.Reachable (eR i₀) j :=
        (graphComponents_same_iff G₂ (eR i₀) j).1 ⟨c₂, hc₂, hj₀, hj⟩
      have hreach1 : G₁.toGraph.Reachable i₀ (eR.symm j) := by
        rw [← heR_reach, eR.apply_symm_apply]; exact hreach2
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff G₁ i₀ (eR.symm j)).2 hreach1
      have hc'eq : c' = c₁ := graphComponents_disjoint G₁ c' hc' c₁ hc₁ _ h1' hi₀
      subst hc'eq
      exact ⟨R₁.get (eR.symm j), ⟨eR.symm j, h2', rfl⟩, by rw [← heR_get, eR.apply_symm_apply]⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      have hreach1 : G₁.toGraph.Reachable i₀ i :=
        (graphComponents_same_iff G₁ i₀ i).1 ⟨c₁, hc₁, hi₀, hi⟩
      have hreach2 : G₂.toGraph.Reachable (eR i₀) (eR i) := (heR_reach i₀ i).2 hreach1
      obtain ⟨c', hc', h1', h2'⟩ := (graphComponents_same_iff G₂ (eR i₀) (eR i)).2 hreach2
      have hc'eq : c' = c₂ := graphComponents_disjoint G₂ c' hc' c₂ hc₂ _ h1' hj₀
      subst hc'eq
      exact ⟨eR i, h2', heR_get i⟩

/-- `starLocalOfEdge` is `Aut(adj)`-equivariant. -/
theorem starLocalOfEdge_equivariant {m : ℕ} {adj : Fin m → Fin m → Bool}
    {σ : Perm (Fin m)} (hσ : ∀ x y, adj (σ x) (σ y) = adj x y) (u w : Fin m) :
    starLocalOfEdge adj (σ u) (σ w) =
      (starLocalOfEdge adj u w).map fun p => (canonFinList (p.1.map σ), canonFinList (p.2.map σ)) := by
  unfold starLocalOfEdge
  rw [hσ u w]
  by_cases hadj : adj u w = true
  · simp only [hadj, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set C₁ := (List.finRange m).filter fun x => adj u x && adj w x
    set C₂ := (List.finRange m).filter fun x => adj (σ u) x && adj (σ w) x
    have hC : ∀ z : Fin m, z ∈ C₂ ↔ σ⁻¹ z ∈ C₁ := fun z => by
      simp only [C₁, C₂, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
      have h1 := hσ u (σ⁻¹ z); have h2 := hσ w (σ⁻¹ z)
      rw [perm_apply_inv_self] at h1 h2
      rw [h1, h2]
    set P₁ := C₁.filter fun x => C₁.all fun y => (x == y) || adj x y
    set P₂ := C₂.filter fun x => C₂.all fun y => (x == y) || adj x y
    have hP : ∀ z : Fin m, z ∈ P₂ ↔ σ⁻¹ z ∈ P₁ := fun z => by
      simp only [P₁, P₂, List.mem_filter, hC, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
      · have h1 := h (σ y) (by simpa using hy)
        rw [show z = σ (σ⁻¹ z) from (perm_apply_inv_self σ z).symm, hσ] at h1
        rcases h1 with heq | ha
        · exact Or.inl (σ.injective heq)
        · exact Or.inr ha
      · rcases h (σ⁻¹ y) hy with heq | ha
        · exact Or.inl (σ⁻¹.injective heq)
        · right
          have h1 := hσ (σ⁻¹ z) (σ⁻¹ y)
          rw [perm_apply_inv_self, perm_apply_inv_self] at h1
          exact h1.trans ha
    set R₁ := C₁.filter fun x => !decide (x ∈ P₁)
    set R₂ := C₂.filter fun x => !decide (x ∈ P₂)
    have hR : ∀ z : Fin m, z ∈ R₂ ↔ σ⁻¹ z ∈ R₁ := fun z => by
      simp only [R₁, R₂, List.mem_filter, hC, hP]
    have hR₁_nd : R₁.Nodup := ((List.nodup_finRange m).filter _).filter _
    have hR₂_nd : R₂.Nodup := ((List.nodup_finRange m).filter _).filter _
    obtain ⟨hnd1, hnd2, hcs⟩ := induced_comps_equivariant hσ hR₁_nd hR₂_nd hR
    set cs₁ := (graphComponents ⟨R₁.length, fun i j => adj (R₁.get i) (R₁.get j)⟩).map fun c =>
      canonFinList (c.map fun i => R₁.get i)
    set cs₂ := (graphComponents ⟨R₂.length, fun i j => adj (R₂.get i) (R₂.get j)⟩).map fun c =>
      canonFinList (c.map fun i => R₂.get i)
    have hcl : ∀ S : List (Fin m), S ∈ cs₂.filter (isCliqueAdj adj) ↔
        ∃ T ∈ cs₁.filter (isCliqueAdj adj), S = canonFinList (T.map σ) := fun S => by
      simp only [List.mem_filter, hcs]
      exact ⟨fun ⟨⟨T, hT, hEq⟩, hq⟩ => ⟨T, ⟨hT, by rw [hEq, isCliqueAdj_map hσ] at hq; exact hq⟩, hEq⟩,
        fun ⟨T, ⟨hT, hq⟩, hEq⟩ => ⟨⟨T, hT, hEq⟩, by rw [hEq, isCliqueAdj_map hσ]; exact hq⟩⟩
    have hncl : ∀ S : List (Fin m), S ∈ cs₂.filter (fun c => !(isCliqueAdj adj c)) ↔
        ∃ T ∈ cs₁.filter (fun c => !(isCliqueAdj adj c)), S = canonFinList (T.map σ) := fun S => by
      simp only [List.mem_filter, hcs]
      exact ⟨fun ⟨⟨T, hT, hEq⟩, hq⟩ => ⟨T, ⟨hT, by rw [hEq, isCliqueAdj_map hσ] at hq; exact hq⟩, hEq⟩,
        fun ⟨T, ⟨hT, hq⟩, hEq⟩ => ⟨⟨T, hT, hEq⟩, by rw [hEq, isCliqueAdj_map hσ]; exact hq⟩⟩
    have hlen_bij : ∀ (L₁ L₂ : List (List (Fin m))), L₁.Nodup → L₂.Nodup →
        (∀ S, S ∈ L₂ ↔ ∃ T ∈ L₁, S = canonFinList (T.map σ)) →
        (∀ T ∈ L₁, T = canonFinList T) →
        L₂.length = L₁.length := by
      intro L₁ L₂ h1 h2 hiff hcan
      have hinj : Set.InjOn (fun T => canonFinList (T.map σ)) {T | T ∈ L₁} := fun a ha b hb hab => by
        have hset : a.toFinset = b.toFinset := by
          ext x
          have hx := iff_of_eq (congrArg (σ x ∈ ·) ((canonFinList_eq_iff _ _).1 hab))
          simp only [List.mem_toFinset, List.mem_map] at hx ⊢
          exact ⟨fun hxa => by obtain ⟨y, hy, hxy⟩ := hx.1 ⟨x, hxa, rfl⟩; exact (σ.injective hxy) ▸ hy,
            fun hxb => by obtain ⟨y, hy, hxy⟩ := hx.2 ⟨x, hxb, rfl⟩; exact (σ.injective hxy) ▸ hy⟩
        rw [hcan a ha, hcan b hb, canonFinList_eq_iff]; exact hset
      have hcard : L₂.toFinset.card = (L₁.toFinset.image fun T => canonFinList (T.map σ)).card := by
        congr 1; ext S; simp [hiff, eq_comm]
      rw [List.toFinset_card_of_nodup h2, Finset.card_image_of_injOn (fun a ha b hb h =>
        hinj (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) h),
        List.toFinset_card_of_nodup h1] at hcard
      exact hcard
    have hcan1 : ∀ T ∈ cs₁, T = canonFinList T := by
      intro T hT; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hT
      symm; rw [canonFinList_eq_iff, canonFinList_toFinset]
    have hcl_len : (cs₂.filter (isCliqueAdj adj)).length = (cs₁.filter (isCliqueAdj adj)).length :=
      hlen_bij _ _ (hnd1.filter _) (hnd2.filter _) hcl fun T hT => hcan1 T (List.mem_filter.1 hT).1
    have hncl_len : (cs₂.filter fun c => !(isCliqueAdj adj c)).length =
        (cs₁.filter fun c => !(isCliqueAdj adj c)).length :=
      hlen_bij _ _ (hnd1.filter _) (hnd2.filter _) hncl fun T hT => hcan1 T (List.mem_filter.1 hT).1
    cases h1 : cs₁.filter (isCliqueAdj adj) with
    | nil =>
      have h2 : cs₂.filter (isCliqueAdj adj) = [] := List.eq_nil_of_length_eq_zero (by rw [hcl_len, h1]; rfl)
      rw [h2]; rfl
    | cons a1 l1 =>
      cases l1 with
      | cons b1 l1' =>
        cases h2 : cs₂.filter (isCliqueAdj adj) with
        | nil => simp [h1, h2] at hcl_len
        | cons a2 l2 =>
          cases l2 with
          | nil => simp [h1, h2] at hcl_len
          | cons b2 l2' => rfl
      | nil =>
        cases h2 : cs₂.filter (isCliqueAdj adj) with
        | nil => simp [h1, h2] at hcl_len
        | cons a2 l2 =>
          cases l2 with
          | cons b2 l2' => simp [h1, h2] at hcl_len
          | nil =>
            cases hn1 : cs₁.filter (fun c => !(isCliqueAdj adj c)) with
            | nil =>
              have hn2 : cs₂.filter (fun c => !(isCliqueAdj adj c)) = [] :=
                List.eq_nil_of_length_eq_zero (by rw [hncl_len, hn1]; rfl)
              rw [hn2]; rfl
            | cons s1 ln1 =>
              cases ln1 with
              | cons t1 ln1' =>
                cases hn2 : cs₂.filter (fun c => !(isCliqueAdj adj c)) with
                | nil => simp [hn1, hn2] at hncl_len
                | cons s2 ln2 =>
                  cases ln2 with
                  | nil => simp [hn1, hn2] at hncl_len
                  | cons t2 ln2' => rfl
              | nil =>
                cases hn2 : cs₂.filter (fun c => !(isCliqueAdj adj c)) with
                | nil => simp [hn1, hn2] at hncl_len
                | cons s2 ln2 =>
                  cases ln2 with
                  | cons t2 ln2' => simp [hn1, hn2] at hncl_len
                  | nil =>
                    have hs2_eq : s2 = canonFinList (s1.map σ) := by
                      have hmem := (hncl s2).1 (by rw [hn2]; exact List.mem_cons_self)
                      rw [hn1] at hmem
                      obtain ⟨T, hT, hEq⟩ := hmem
                      rw [List.mem_singleton.1 hT] at hEq
                      exact hEq
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
                    refine ⟨?_, hs2_eq⟩
                    rw [canonFinList_eq_iff]
                    ext z
                    simp only [List.mem_toFinset, List.mem_cons, List.mem_append,
                      hs2_eq, mem_canonFinList_iff, List.mem_map, hP]
                    constructor
                    · rintro ((rfl | rfl | hp) | ⟨a, ha, rfl⟩)
                      · exact ⟨u, Or.inl (Or.inl rfl), rfl⟩
                      · exact ⟨w, Or.inl (Or.inr (Or.inl rfl)), rfl⟩
                      · exact ⟨σ⁻¹ z, Or.inl (Or.inr (Or.inr hp)), perm_apply_inv_self σ z⟩
                      · exact ⟨a, Or.inr ha, rfl⟩
                    · rintro ⟨x, ((rfl | rfl | hp) | hs), rfl⟩
                      · exact Or.inl (Or.inl rfl)
                      · exact Or.inl (Or.inr (Or.inl rfl))
                      · exact Or.inl (Or.inr (Or.inr (by simpa using hp)))
                      · exact Or.inr ⟨x, hs, rfl⟩
  · have hfalse : adj u w = false := Bool.eq_false_iff.2 hadj
    simp [hfalse]

/-- `starFullOfEdge` is `Aut(adj)`-equivariant. -/
theorem starFullOfEdge_equivariant {m : ℕ} {adj : Fin m → Fin m → Bool}
    {σ : Perm (Fin m)} (hσ : ∀ x y, adj (σ x) (σ y) = adj x y) (u w : Fin m) :
    starFullOfEdge adj (σ u) (σ w) =
      (starFullOfEdge adj u w).map fun S => canonFinList (S.map σ) := by
  unfold starFullOfEdge
  rw [starLocalOfEdge_equivariant hσ u w]
  cases hloc : starLocalOfEdge adj u w with
  | none => rfl
  | some p =>
    rcases p with ⟨s1, st'⟩
    simp only [Option.map_some, Option.some.injEq]
    set s2₁ := canonFinList (s1 ++ st'.flatMap fun z =>
      match starLocalOfEdge adj u z with | some (sz, _) => sz | none => [])
    set s2₂ := canonFinList (canonFinList (s1.map σ) ++ (canonFinList (st'.map σ)).flatMap fun z =>
      match starLocalOfEdge adj (σ u) z with | some (sz, _) => sz | none => [])
    have hs2 : ∀ y : Fin m, y ∈ s2₂ ↔ σ⁻¹ y ∈ s2₁ := fun y => by
      simp only [s2₁, s2₂, mem_canonFinList_iff, List.mem_append, List.mem_flatMap, List.mem_map]
      refine or_congr ⟨fun ⟨a, ha, h⟩ => by rw [← h]; simpa using ha, fun h => ⟨σ⁻¹ y, h, perm_apply_inv_self σ y⟩⟩ ?_
      constructor
      · rintro ⟨z, ⟨a, ha, rfl⟩, hyz⟩
        refine ⟨a, ha, ?_⟩
        rw [starLocalOfEdge_equivariant hσ u a] at hyz
        cases hlu : starLocalOfEdge adj u a with
        | none => rw [hlu] at hyz; simp at hyz
        | some q => rw [hlu] at hyz; simpa [mem_canonFinList_map] using hyz
      · rintro ⟨z, hz, hyz⟩
        refine ⟨σ z, ⟨z, hz, rfl⟩, ?_⟩
        rw [starLocalOfEdge_equivariant hσ u z]
        cases hlu : starLocalOfEdge adj u z with
        | none => rw [hlu] at hyz; simp at hyz
        | some q => rw [hlu] at hyz; simpa [mem_canonFinList_map] using hyz
    rw [canonFinList_eq_iff]
    ext y
    simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_map, mem_canonFinList_iff]
    have hrhs : (∃ a, (a ∈ s2₁ ∨ ∃ x ∈ s2₁, a ∈ (if x == u then []
        else match starLocalOfEdge adj u x with
          | some (_, stUX) => stUX.flatMap fun z =>
              match starLocalOfEdge adj x z with | some (sxz, _) => sxz | none => []
          | none => [])) ∧ σ a = y) ↔
        σ⁻¹ y ∈ s2₁ ∨ ∃ x ∈ s2₁, σ⁻¹ y ∈ (if x == u then []
        else match starLocalOfEdge adj u x with
          | some (_, stUX) => stUX.flatMap fun z =>
              match starLocalOfEdge adj x z with | some (sxz, _) => sxz | none => []
          | none => []) :=
      ⟨fun ⟨a, ha, hay⟩ => by rw [← hay, show σ⁻¹ (σ a) = a from by simp]; exact ha,
       fun hy => ⟨σ⁻¹ y, hy, perm_apply_inv_self σ y⟩⟩
    rw [hrhs, hs2]
    refine or_congr Iff.rfl ?_
    constructor
    · rintro ⟨x, hx, hyx⟩
      refine ⟨σ⁻¹ x, (hs2 x).1 hx, ?_⟩
      by_cases hxu : x = σ u
      · subst hxu; simp at hyx
      · have hx'u : σ⁻¹ x ≠ u := fun h => hxu (by rw [← h, perm_apply_inv_self])
        simp only [beq_iff_eq, hxu, ↓reduceIte, hx'u] at hyx ⊢
        have hlux := starLocalOfEdge_equivariant hσ u (σ⁻¹ x)
        rw [perm_apply_inv_self] at hlux; rw [hlux] at hyx
        cases hlu : starLocalOfEdge adj u (σ⁻¹ x) with
        | none => rw [hlu] at hyx; simp at hyx
        | some q =>
          rw [hlu] at hyx
          simp only [Option.map_some, List.mem_flatMap, mem_canonFinList_map] at hyx ⊢
          obtain ⟨z, hz, hyz⟩ := hyx
          refine ⟨σ⁻¹ z, hz, ?_⟩
          have hlxz := starLocalOfEdge_equivariant hσ (σ⁻¹ x) (σ⁻¹ z)
          rw [perm_apply_inv_self, perm_apply_inv_self] at hlxz; rw [hlxz] at hyz
          cases hl2 : starLocalOfEdge adj (σ⁻¹ x) (σ⁻¹ z) with
          | none => rw [hl2] at hyz; simp at hyz
          | some r => rw [hl2] at hyz; simpa [mem_canonFinList_map] using hyz
    · rintro ⟨x, hx, hyx⟩
      refine ⟨σ x, (hs2 (σ x)).2 (by simpa using hx), ?_⟩
      by_cases hxu : x = u
      · subst hxu; simp at hyx
      · have hsxu : σ x ≠ σ u := fun h => hxu (σ.injective h)
        simp only [beq_iff_eq, hxu, hsxu, ↓reduceIte] at hyx ⊢
        rw [starLocalOfEdge_equivariant hσ u x]
        cases hlu : starLocalOfEdge adj u x with
        | none => rw [hlu] at hyx; simp at hyx
        | some q =>
          rw [hlu] at hyx
          simp only [Option.map_some, List.mem_flatMap, mem_canonFinList_map] at hyx ⊢
          obtain ⟨z, hz, hyz⟩ := hyx
          refine ⟨σ z, by simpa using hz, ?_⟩
          rw [starLocalOfEdge_equivariant hσ x z]
          cases hl2 : starLocalOfEdge adj x z with
          | none => rw [hl2] at hyz; simp at hyz
          | some r => rw [hl2] at hyz; simpa [mem_canonFinList_map] using hyz

/-- One step of `polarGrassStep` preserves `IsSubsetFamily`, symmetry, irreflexivity, and
`permOnSubsetFamily`-invariance of `adj`. -/
theorem polarGrassStep_sound {n m : ℕ} {G : Subgroup (Perm (Fin n))}
    {adj : Fin m → Fin m → Bool}
    {psiTop : Fin m → List (Fin n)} (hpsi : IsSubsetFamily G psiTop)
    (hadj : ∀ π ∈ G, ∀ x y : Fin m,
      adj (permOnSubsetFamily psiTop π x) (permOnSubsetFamily psiTop π y) = adj x y)
    {m' : ℕ} {adj' : Fin m' → Fin m' → Bool} {psiTop' : Fin m' → List (Fin n)}
    (hstep : polarGrassStep adj psiTop = some ⟨m', adj', psiTop'⟩) :
    m' < m ∧ 4 ≤ m' ∧
    (∀ i j, adj' i j = adj' j i) ∧ (∀ i, adj' i i = false) ∧
    IsSubsetFamily G psiTop' ∧
    (∀ π ∈ G, ∀ i j : Fin m',
      adj' (permOnSubsetFamily psiTop' π i) (permOnSubsetFamily psiTop' π j) = adj' i j) := by
  unfold polarGrassStep at hstep
  dsimp only at hstep
  split_ifs at hstep with he0 hall hsz hdist
  obtain ⟨rfl, hpair⟩ := Sigma.mk.inj_iff.1 (Option.some.inj hstep)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hpair)
  set edges := (List.finRange m).flatMap fun u =>
    ((List.finRange m).filter fun w => adj u w).map fun w => (u, w)
  set stars := (edges.filterMap fun e => starFullOfEdge adj e.1 e.2).eraseDups
  have hsym' : ∀ i j : Fin stars.length,
      (i != j && hasCommonFin (stars.get i) (stars.get j)) =
      (j != i && hasCommonFin (stars.get j) (stars.get i)) := fun i j => by
    apply Bool.eq_iff_iff.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hasCommonFin, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨h, x, hx1, hx2⟩ => ⟨Ne.symm h, x, hx2, hx1⟩,
      fun ⟨h, x, hx1, hx2⟩ => ⟨Ne.symm h, x, hx2, hx1⟩⟩
  have hirr' : ∀ i : Fin stars.length,
      (i != i && hasCommonFin (stars.get i) (stars.get i)) = false := fun i => by simp
  have hpsi'_inj : Function.Injective (fun i : Fin stars.length =>
      (canonFinList ((stars.get i).flatMap psiTop)).toFinset) := by
    intro i j hij
    dsimp only at hij
    rw [canonFinList_toFinset, canonFinList_toFinset] at hij
    have hcan : canonFinList ((stars.get i).flatMap psiTop) = canonFinList ((stars.get j).flatMap psiTop) :=
      (canonFinList_eq_iff _ _).2 hij
    simp only [isDistinctCanon, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hdist
    exact (hdist i j).resolve_right (not_not.2 hcan)
  have hmem_stars : ∀ S : List (Fin m), S ∈ stars ↔
      ∃ u w : Fin m, adj u w = true ∧ starFullOfEdge adj u w = some S := fun S => by
    simp only [stars, List.mem_eraseDups, List.mem_filterMap, edges, List.mem_flatMap,
      List.mem_finRange, true_and, List.mem_map, List.mem_filter]
    exact ⟨fun ⟨⟨_, _⟩, ⟨u', w', hw', hpair⟩, hfull⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨u', w', hw', hfull⟩,
      fun ⟨u, w, hw, hfull⟩ => ⟨(u, w), ⟨u, w, hw, rfl⟩, hfull⟩⟩
  have hstar_map : ∀ (π : Perm (Fin n)) (hπ : π ∈ G) (i : Fin stars.length),
      ∃ j : Fin stars.length,
        stars.get j = canonFinList ((stars.get i).map (permOnSubsetFamily psiTop π)) := by
    intro π hπ i
    let σ := permOnSubsetFamily psiTop π
    have hσ := hadj π hπ
    obtain ⟨u, w, hw, hfull⟩ := (hmem_stars (stars.get i)).1 (List.get_mem stars i)
    have hmem' : canonFinList ((stars.get i).map σ) ∈ stars := by
      rw [hmem_stars]
      refine ⟨σ u, σ w, by rw [hσ]; exact hw, ?_⟩
      rw [starFullOfEdge_equivariant hσ u w, hfull]; rfl
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem'
    exact ⟨⟨idx, hidx⟩, hget⟩
  have hpush_set : ∀ (π : Perm (Fin n)) (hπ : π ∈ G) (i j : Fin stars.length),
      stars.get j = canonFinList ((stars.get i).map (permOnSubsetFamily psiTop π)) →
      (canonFinList ((stars.get i).flatMap psiTop)).toFinset.map π.toEmbedding =
        (canonFinList ((stars.get j).flatMap psiTop)).toFinset := by
    intro π hπ i j hj
    rw [canonFinList_toFinset, canonFinList_toFinset]
    ext y
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_flatMap, Equiv.coe_toEmbedding, hj,
      mem_canonFinList_map]
    constructor
    · rintro ⟨x, ⟨u, hu, hxu⟩, rfl⟩
      refine ⟨permOnSubsetFamily psiTop π u, by simpa using hu, ?_⟩
      rw [← List.mem_toFinset, ← permOnSubsetFamily_apply hpsi hπ u, Finset.mem_map]
      exact ⟨x, List.mem_toFinset.2 hxu, rfl⟩
    · rintro ⟨v, hv, hyv⟩
      set u := (permOnSubsetFamily psiTop π)⁻¹ v
      have hset := permOnSubsetFamily_apply hpsi hπ u
      rw [perm_apply_inv_self] at hset
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (hset.symm ▸ List.mem_toFinset.2 hyv)
      exact ⟨x, ⟨u, hv, List.mem_toFinset.1 hx⟩, rfl⟩
  have hpsi'_inv : ∀ π ∈ G, ∀ i : Fin stars.length, ∃ j : Fin stars.length,
      (canonFinList ((stars.get i).flatMap psiTop)).toFinset.map π.toEmbedding =
        (canonFinList ((stars.get j).flatMap psiTop)).toFinset := fun π hπ i => by
    obtain ⟨j, hj⟩ := hstar_map π hπ i
    exact ⟨j, hpush_set π hπ i j hj⟩
  have hpsi' : IsSubsetFamily G (fun i : Fin stars.length => canonFinList ((stars.get i).flatMap psiTop)) :=
    ⟨hpsi'_inj, hpsi'_inv⟩
  refine ⟨hsz.2, hsz.1, hsym', hirr', hpsi', fun π hπ i j => ?_⟩
  let τ := permOnSubsetFamily (fun k : Fin stars.length => canonFinList ((stars.get k).flatMap psiTop)) π
  have hτ_stars : ∀ k : Fin stars.length,
      stars.get (τ k) = canonFinList ((stars.get k).map (permOnSubsetFamily psiTop π)) := fun k => by
    obtain ⟨k', hk'⟩ := hstar_map π hπ k
    have hτk : τ k = k' := hpsi'_inj ((permOnSubsetFamily_apply hpsi' hπ k).symm.trans (hpush_set π hπ k k' hk'))
    rw [hτk, hk']
  apply Bool.eq_iff_iff.2
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, hasCommonFin, List.any_eq_true, decide_eq_true_eq]
  change (τ i ≠ τ j ∧ ∃ x ∈ stars.get (τ i), x ∈ stars.get (τ j)) ↔
    (i ≠ j ∧ ∃ x ∈ stars.get i, x ∈ stars.get j)
  rw [hτ_stars i, hτ_stars j]
  simp only [mem_canonFinList_map]
  refine and_congr ⟨fun h hij => h (congrArg τ hij), fun h hij => h (τ.injective hij)⟩ ?_
  exact ⟨fun ⟨z, hz1, hz2⟩ => ⟨(permOnSubsetFamily psiTop π)⁻¹ z, hz1, hz2⟩,
    fun ⟨x, hx1, hx2⟩ => ⟨permOnSubsetFamily psiTop π x, by simpa using hx1, by simpa using hx2⟩⟩

/-- Unconditional soundness of `polarGrassDescentLoop`. -/
theorem polarGrassDescentLoop_sound {n : ℕ} {G : Subgroup (Perm (Fin n))} :
    ∀ (fuel m : ℕ) (adj : Fin m → Fin m → Bool) (psiTop : Fin m → List (Fin n))
      (res : Σ M : ℕ, (Fin M → Fin M → Bool) × (Fin M → List (Fin n))),
      polarGrassDescentLoop fuel m adj psiTop = res →
      (∀ x y, adj x y = adj y x) → (∀ x, adj x x = false) →
      IsSubsetFamily G psiTop →
      (∀ π ∈ G, ∀ x y : Fin m,
        adj (permOnSubsetFamily psiTop π x) (permOnSubsetFamily psiTop π y) = adj x y) →
      res.1 ≤ m ∧
      (∀ i j, res.2.1 i j = res.2.1 j i) ∧ (∀ i, res.2.1 i i = false) ∧
      IsSubsetFamily G res.2.2 ∧
      (∀ π ∈ G, ∀ i j : Fin res.1,
        res.2.1 (permOnSubsetFamily res.2.2 π i) (permOnSubsetFamily res.2.2 π j) = res.2.1 i j)
  | 0, m, adj, psiTop, res, hres, hsym, hirr, hpsi, hadj => by
    subst hres; exact ⟨le_rfl, hsym, hirr, hpsi, hadj⟩
  | fuel + 1, m, adj, psiTop, res, hres, hsym, hirr, hpsi, hadj => by
    simp only [polarGrassDescentLoop] at hres
    cases hs : polarGrassStep adj psiTop with
    | none =>
      rw [hs] at hres; subst hres; exact ⟨le_rfl, hsym, hirr, hpsi, hadj⟩
    | some nxt =>
      rw [hs] at hres
      rcases nxt with ⟨m', adj', psiTop'⟩
      obtain ⟨hlt, _, hsym', hirr', hpsi', hadj'⟩ := polarGrassStep_sound hpsi hadj hs
      have ih := polarGrassDescentLoop_sound fuel m' adj' psiTop' res hres hsym' hirr' hpsi' hadj'
      exact ⟨ih.1.trans hlt.le, ih.2⟩

/-- Unconditional soundness of `polarGrassDescent` on any symmetric irreflexive `G`-invariant graph
on `Fin n`. -/
theorem polarGrassDescent_sound {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {adj : Fin n → Fin n → Bool}
    (hsym : ∀ x y, adj x y = adj y x) (hirr : ∀ x, adj x x = false)
    (hG : ∀ π ∈ G, ∀ x y : Fin n, adj (π x) (π y) = adj x y) :
    let res := polarGrassDescent adj
    res.1 ≤ n ∧
    (∀ i j, res.2.1 i j = res.2.1 j i) ∧ (∀ i, res.2.1 i i = false) ∧
    IsSubsetFamily G res.2.2 ∧
    (∀ π ∈ G, ∀ i j : Fin res.1,
      res.2.1 (permOnSubsetFamily res.2.2 π i) (permOnSubsetFamily res.2.2 π j) = res.2.1 i j) := by
  have hpsi0 : IsSubsetFamily G (fun i : Fin n => [i]) :=
    ⟨fun a b h => Finset.singleton_injective (by simpa using h),
     fun π _ a => ⟨π a, by ext z; simp⟩⟩
  have hperm0 : ∀ π ∈ G, permOnSubsetFamily (fun i : Fin n => [i]) π = π := fun π hπ => by
    ext a
    have h := permOnSubsetFamily_apply hpsi0 hπ a
    have h1 : ({π a} : Finset (Fin n)) = {permOnSubsetFamily (fun i : Fin n => [i]) π a} := by
      simpa using h
    exact congrArg Fin.val (Finset.singleton_injective h1).symm
  exact polarGrassDescentLoop_sound n n adj (fun i => [i]) _ rfl hsym hirr hpsi0
    fun π hπ x y => by rw [hperm0 π hπ]; exact hG π hπ x y

end DescentSound

end GaloisGroups.E2E.Primitive

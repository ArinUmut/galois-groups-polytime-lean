import Mathlib

/-!
# Cliques of a Cartesian power `G^{□r}` (product structure in Theorem A)

`G^{□r}` lives on `Fin r → V`; `x ~ y` iff `x` and `y` differ in exactly one coordinate `i` and
`G.Adj (x i) (y i)`. For `G = K_m` and `r = 2` this is the rook graph of `RookCliques`; for
`G = J(m,k)` it is the orbital graph of a Cameron group in product action.

* `power_clique_line`: for `r ≠ 0`, every clique lies in a single *coordinate line*
  `{y | ∀ j ≠ i, y j = p j}` through any of its points.
* `power_maxClique_lift`: a maximal clique of `G^{□r}` is the full preimage, in a coordinate line, of
  a maximal clique of `G`. So the coordinate structure is recovered from the cliques.

The hypothesis `r ≠ 0` is needed: for `r = 0` the singleton `{p}` is a clique but there is no
coordinate.
-/

namespace GaloisGroups

variable {V : Type*} {r : ℕ}

/-- Adjacency in the Cartesian power `G^{□r}`. -/
def powAdj (G : SimpleGraph V) (x y : Fin r → V) : Prop :=
  ∃ i, G.Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j

/-- A clique of `G^{□r}`. -/
def IsPowClique (G : SimpleGraph V) (s : Set (Fin r → V)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → powAdj G x y

/-- The coordinate line of direction `i` through `p`. -/
def line (p : Fin r → V) (i : Fin r) : Set (Fin r → V) := {y | ∀ j, j ≠ i → y j = p j}

/-- Two adjacent vertices differ in exactly one coordinate. -/
theorem powAdj_unique_coord {G : SimpleGraph V} {x y : Fin r → V} {i i' : Fin r}
    (hi : G.Adj (x i) (y i)) (hi' : ∀ j, j ≠ i' → x j = y j) : i = i' := by
  by_contra h
  exact hi.ne (hi' i h)

/-- **Every clique of `G^{□r}` (`r ≠ 0`) lies in one coordinate line through each of its
points.** -/
theorem power_clique_line [NeZero r] {G : SimpleGraph V} {s : Set (Fin r → V)}
    (hs : IsPowClique G s) {p : Fin r → V} (hp : p ∈ s) : ∃ i, s ⊆ line p i := by
  by_cases htriv : ∀ q ∈ s, q = p
  · exact ⟨0, fun q hq j _ => by rw [htriv q hq]⟩
  · push Not at htriv
    obtain ⟨q, hq, hqp⟩ := htriv
    obtain ⟨i, hadj, hagree⟩ := hs p hp q hq (Ne.symm hqp)
    refine ⟨i, fun t ht => ?_⟩
    intro j hj
    by_contra htj
    -- `t` differs from `p` at `j ≠ i`, so the coordinate in which they differ is `j`
    have hpq_i : p i ≠ q i := hadj.ne
    have htp : t ≠ p := fun e => htj (by rw [e])
    obtain ⟨i₁, -, hagree₁⟩ := hs t ht p hp htp
    have hi₁ : i₁ = j := by
      by_contra hne
      exact htj (hagree₁ j (Ne.symm hne))
    -- then `t i = p i ≠ q i` and `t j ≠ p j = q j`: `t` and `q` differ in two coordinates
    have hti : t i = p i := hagree₁ i (by rw [hi₁]; exact fun e => hj e.symm)
    have htq : t ≠ q := fun e => hpq_i (by rw [← hti, e])
    obtain ⟨i₂, -, hagree₂⟩ := hs t ht q hq htq
    have h1 : i₂ = i := by
      by_contra hne
      exact hpq_i (by rw [← hti]; exact hagree₂ i (Ne.symm hne))
    have h2 : i₂ = j := by
      by_contra hne
      exact htj ((hagree₂ j (Ne.symm hne)).trans (hagree j hj).symm)
    exact hj (h2.symm.trans h1)

/-- The `i`-th projection of a set. -/
def proj (s : Set (Fin r → V)) (i : Fin r) : Set V := (fun y => y i) '' s

/-- Maximal cliques of `G`. -/
def IsMaxCliqueG (G : SimpleGraph V) (C : Set V) : Prop :=
  G.IsClique C ∧ ∀ D, G.IsClique D → C ⊆ D → D = C

/-- Maximal cliques of `G^{□r}`. -/
def IsMaxPowClique (G : SimpleGraph V) (s : Set (Fin r → V)) : Prop :=
  IsPowClique G s ∧ ∀ t, IsPowClique G t → s ⊆ t → t = s

/-- Inside a line, power adjacency is adjacency of the varying coordinate. -/
theorem powAdj_in_line {G : SimpleGraph V} {p x y : Fin r → V} {i : Fin r}
    (hx : x ∈ line p i) (hy : y ∈ line p i) (hxy : x ≠ y) : powAdj G x y ↔ G.Adj (x i) (y i) := by
  constructor
  · rintro ⟨i', hadj, hagree⟩
    have : i' = i := by
      by_contra hne
      apply hxy
      funext j
      by_cases hj : j = i
      · subst hj; exact hagree j (Ne.symm hne)
      · rw [hx j hj, hy j hj]
    subst this; exact hadj
  · intro h
    exact ⟨i, h, fun j hj => by rw [hx j hj, hy j hj]⟩

/-- The full preimage in the line of direction `i` through `p` of a set `C ⊆ V`. -/
def lift (p : Fin r → V) (i : Fin r) (C : Set V) : Set (Fin r → V) :=
  {y | y ∈ line p i ∧ y i ∈ C}

theorem lift_clique {G : SimpleGraph V} {p : Fin r → V} {i : Fin r} {C : Set V}
    (hC : G.IsClique C) : IsPowClique G (lift p i C) := by
  intro x hx y hy hxy
  rw [powAdj_in_line hx.1 hy.1 hxy]
  have hxy' : x i ≠ y i := by
    intro e; apply hxy; funext j
    by_cases hj : j = i
    · subst hj; exact e
    · rw [hx.1 j hj, hy.1 j hj]
  exact hC hx.2 hy.2 hxy'

/-- **Maximal cliques of `G^{□r}` (`r ≠ 0`) are exactly lifts of maximal cliques of `G` along a
coordinate line.** -/
theorem power_maxClique_lift [NeZero r] {G : SimpleGraph V} {s : Set (Fin r → V)}
    (hmax : IsMaxPowClique G s) {p : Fin r → V} (hp : p ∈ s) :
    ∃ i, s = lift p i (proj s i) ∧ IsMaxCliqueG G (proj s i) := by
  obtain ⟨i, hline⟩ := power_clique_line hmax.1 hp
  have hproj : G.IsClique (proj s i) := by
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩ hab
    have hxy : x ≠ y := fun e => hab (by rw [e])
    exact (powAdj_in_line (hline hx) (hline hy) hxy).1 (hmax.1 x hx y hy hxy)
  have hseq : s = lift p i (proj s i) := by
    apply le_antisymm
    · intro x hx; exact ⟨hline hx, ⟨x, hx, rfl⟩⟩
    · exact (hmax.2 _ (lift_clique hproj) (fun x hx => ⟨hline hx, ⟨x, hx, rfl⟩⟩)).symm ▸ le_refl _
  refine ⟨i, hseq, hproj, fun D hD hsub => ?_⟩
  have hD' := lift_clique (p := p) (i := i) hD
  have hle : s ⊆ lift p i D := fun x hx => ⟨hline hx, hsub ⟨x, hx, rfl⟩⟩
  have heq := hmax.2 _ hD' hle
  apply le_antisymm _ hsub
  intro a ha
  -- the point of the line with coordinate `a`
  let y : Fin r → V := Function.update p i a
  have hy : y ∈ lift p i D := ⟨fun j hj => by simp [y, Function.update_of_ne hj], by simp [y, ha]⟩
  rw [heq] at hy
  exact ⟨y, hy, by simp [y]⟩

end GaloisGroups

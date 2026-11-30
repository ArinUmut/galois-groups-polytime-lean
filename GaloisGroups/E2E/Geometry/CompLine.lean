import GaloisGroups.E2E.Geometry.RecognizePLY
import GaloisGroups.E2E.Interface.Contracts

/-!
# The line structure from orbit data (computable layer, step 1)

All definitions in this file are computable. Input: the output `out` of the `ResolventOrbitsSpec`
program for `t = 3` (a list of blocks of `3`-subsets of `Fin n`).

* `inOrb out s T`: some block of `out` contains `s` and `T`.
* `cnt out s x y`: `#{z ∉ {x, y} : {x, y, z} ∈ orbit of s}`, a count over `Fin n`.
* `cstarB out s`: the `3`-set `s` lies in `C_*`: for some `x ≠ y` in `s`, `cnt² < n`.
* `lineB out x y z`: `z = x ∨ z = y ∨ {x, y, z} ∈ C_*`.

`OrbitOK G out` is the part of the specification of `ResolventOrbitsSpec` that is used.
`inOrb_iff`, `cstarB_iff`, `lineB_iff`: for `G` `2`-transitive, `lineB out` is `lineRel G`.

Uncharged local work: each of these functions does a bounded number of passes over `Fin n` and the
blocks of `out`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ}

/-- The part of `ResolventOrbitsSpec` (`t = 3`) that is used. -/
def OrbitOK (G : Subgroup (Perm (Fin n))) (out : List (List (Finset (Fin n)))) : Prop :=
  (∀ B ∈ out, ∀ S ∈ B, S.card = 3) ∧
    ∀ S T : Finset (Fin n), S.card = 3 → T.card = 3 →
      ((∃ B ∈ out, S ∈ B ∧ T ∈ B) ↔ ∃ π ∈ G, S.map π.toEmbedding = T)

/-- `s` and `T` lie in one block. -/
def inOrb (out : List (List (Finset (Fin n)))) (s T : Finset (Fin n)) : Bool :=
  out.any fun B => decide (s ∈ B) && decide (T ∈ B)

theorem inOrb_iff (out : List (List (Finset (Fin n)))) (s T : Finset (Fin n)) :
    inOrb out s T = true ↔ ∃ B ∈ out, s ∈ B ∧ T ∈ B := by
  simp [inOrb, List.any_eq_true]

/-- `#{z ∉ {x, y} : {x, y, z} ∈ orbit of s}`. -/
def cnt (out : List (List (Finset (Fin n)))) (s : Finset (Fin n)) (x y : Fin n) : ℕ :=
  (Finset.univ.filter fun z : Fin n => z ≠ x ∧ z ≠ y ∧ inOrb out s {x, y, z} = true).card

/-- `s ∈ C_*`. -/
def cstarB (out : List (List (Finset (Fin n)))) (s : Finset (Fin n)) : Bool :=
  decide (s.card = 3 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ cnt out s x y ^ 2 < n)

/-- The line relation. -/
def lineB (out : List (List (Finset (Fin n)))) (x y z : Fin n) : Bool :=
  decide (z = x ∨ z = y ∨ cstarB out {x, y, z} = true)

variable {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem card_pair_triple {x y z : Fin n} (hxy : x ≠ y) (hxz : z ≠ x) (hyz : z ≠ y) :
    ({x, y, z} : Finset (Fin n)).card = 3 := card_triple hxy (Ne.symm hxz) (Ne.symm hyz)

theorem cnt_eq (h : OrbitOK G out) {s : Finset (Fin n)} (hs : s.card = 3) (x y : Fin n)
    (hxy : x ≠ y) : cnt out s x y = sNum G s x y := by
  classical
  unfold cnt sNum
  rw [← Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    obtain ⟨π, hπ, e⟩ := (h.2 s _ hs (card_pair_triple hxy h1 h2)).1 ((inOrb_iff _ _ _).1 h3)
    exact ⟨π, hπ, e⟩
  · rintro ⟨h1, h2, π, hπ, e⟩
    exact ⟨h1, h2, (inOrb_iff _ _ _).2 ((h.2 s _ hs (card_pair_triple hxy h1 h2)).2 ⟨π, hπ, e⟩)⟩

theorem cstarB_iff (h : OrbitOK G out) (s : Finset (Fin n)) : cstarB out s = true ↔ s ∈ Cstar G := by
  unfold cstarB Cstar
  simp only [decide_eq_true_eq, Set.mem_setOf_eq, Fintype.card_fin]
  constructor
  · rintro ⟨hs, x, hx, y, hy, hxy, hc⟩
    exact ⟨hs, x, hx, y, hy, hxy, by rwa [← cnt_eq h hs x y hxy]⟩
  · rintro ⟨hs, x, hx, y, hy, hxy, hc⟩
    exact ⟨hs, x, hx, y, hy, hxy, by rwa [cnt_eq h hs x y hxy]⟩

/-- **`lineB` is `lineRel G`.** -/
theorem lineB_iff (h : OrbitOK G out) (x y z : Fin n) :
    lineB out x y z = true ↔ lineRel G x y z := by
  unfold lineB lineRel
  simp only [decide_eq_true_eq, cstarB_iff h]

end GaloisGroups.E2E.Geometry

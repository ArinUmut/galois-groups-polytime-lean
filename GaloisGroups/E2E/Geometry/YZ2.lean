import GaloisGroups.E2E.Geometry.YZ1
import GaloisGroups.E2E.Geometry.CompP6

/-!
# Family (Y): the orthogonality relation from orbit data (computable layer, step 1)

`zrB out T₀ o x y`: `x = o ∨ y = o ∨ x = y`, or `o, x, y` collinear (`lineB`), or `{o, x, y}` lies in the
block of `T₀`. All uncharged local work is a bounded number of passes over `out`.

`zr_spec0`: for `T₀ = {o, x₀, y₀}` with `B(ι x₀ - ι o, ι y₀ - ι o) = 0` and `o, x₀, y₀` not collinear,
`zrB out T₀ o x y ⇔ B(ι x - ι o, ι y - ι o) = 0`. The reason: collinear triples have `B = 0`, and the
non-collinear triples with `B = 0` form one orbit of `V ⋊ Sp(B) ≤ G` (`exists_orth_move`), which is
`G`-stable because `G ≤ V ⋊ ΓSp(B)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

/-- The relation of the orthogonality graph seen from `o`. -/
def zrB {n : ℕ} (out : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n)) (o x y : Fin n) : Bool :=
  decide (x = o ∨ y = o ∨ x = y) || lineB out o x y || inOrb out T₀ {o, x, y}

section Model

variable {K : Type} [Field K] [Finite K] {m : ℕ} {n : ℕ}
  {B : LinearMap.BilinForm K (Fin m → K)} {G : Subgroup (Perm (Fin n))}

omit [Finite K] in
theorem PO_all (hB : B.IsAlt) {p q r : Fin m → K} (h : PO B p q r) :
    PO B q p r ∧ PO B p r q ∧ PO B q r p ∧ PO B r p q ∧ PO B r q p := by
  have h1 := (PO_swap12 hB).1 h
  have h2 := (PO_swap23 hB).1 h
  exact ⟨h1, h2, (PO_swap23 hB).1 h1, (PO_swap12 hB).1 h2, (PO_swap23 hB).1 ((PO_swap12 hB).1 h2)⟩

theorem PO_inv (ι : Fin n ≃ (Fin m → K)) (hA : tr ι G ≤ AGammaSp K B) {g : Perm (Fin n)}
    (hg : g ∈ G) (a b c : Fin n) :
    PO B (ι (g a)) (ι (g b)) (ι (g c)) ↔ PO B (ι a) (ι b) (ι c) := by
  have hinv := orthInv_of_le ι hA
  unfold PO
  constructor
  · intro h
    have := hinv g⁻¹ (G.inv_mem hg) (g a) (g b) (g c) h
    simpa using this
  · exact hinv g hg a b c

theorem PO_collinear (hB : B.IsAlt) {a b c : Fin m → K} (h : AffOnLine (K := K) a b c) :
    PO B a b c := by
  obtain ⟨t, rfl⟩ := h
  unfold PO
  rw [add_sub_cancel_left, map_smul]
  rw [hB (b - a), smul_zero]

/-- **The orthogonality relation is computed by `zrB`.** -/
theorem zr_spec0 (hSp : SpTransPairs) (hm : 4 ≤ m) (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin m → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out) (o x₀ y₀ : Fin n)
    (hox : o ≠ x₀) (hoy : o ≠ y₀) (hxy : x₀ ≠ y₀)
    (hnc : ¬ AffOnLine (K := K) (ι o) (ι x₀) (ι y₀)) (hP0 : PO B (ι o) (ι x₀) (ι y₀)) (x y : Fin n) :
    zrB out {o, x₀, y₀} o x y = true ↔ PO B (ι o) (ι x) (ι y) := by
  have hc0 : ({o, x₀, y₀} : Finset (Fin n)).card = 3 := card_triple hox hoy hxy
  by_cases hdeg : x = o ∨ y = o ∨ x = y
  · have hl : zrB out {o, x₀, y₀} o x y = true := by simp [zrB, hdeg]
    simp only [hl, true_iff]
    unfold PO
    rcases hdeg with rfl | rfl | rfl
    · simp
    · simp
    · exact hBa _
  · have hxo : x ≠ o := fun h => hdeg (Or.inl h)
    have hyo : y ≠ o := fun h => hdeg (Or.inr (Or.inl h))
    have hxy' : x ≠ y := fun h => hdeg (Or.inr (Or.inr h))
    have hcol : lineB out o x y = true ↔ AffOnLine (K := K) (ι o) (ι x) (ι y) := by
      unfold lineB
      simp only [decide_eq_true_eq]
      rw [cstarB_iff hout, cstar_iff_Y hSp hm hBa hBn ι hS hA (Ne.symm hxo) (Ne.symm hyo) hxy']
      constructor
      · rintro (h | h | h)
        · exact absurd h hyo
        · exact absurd h.symm hxy'
        · exact h
      · exact fun h => Or.inr (Or.inr h)
    have hz : zrB out {o, x₀, y₀} o x y = true ↔
        lineB out o x y = true ∨ inOrb out {o, x₀, y₀} {o, x, y} = true := by
      simp [zrB, hdeg]
    rw [hz, hcol]
    by_cases hcl : AffOnLine (K := K) (ι o) (ι x) (ι y)
    · simp only [hcl, true_or, true_iff]
      exact PO_collinear hBa hcl
    · simp only [hcl, false_or]
      have hc1 : ({o, x, y} : Finset (Fin n)).card = 3 := card_triple (Ne.symm hxo) (Ne.symm hyo) hxy'
      rw [inOrb_iff, hout.2 _ _ hc0 hc1]
      constructor
      · rintro ⟨π, hπ, hmap⟩
        rw [map_triple] at hmap
        have hP' : PO B (ι (π o)) (ι (π x₀)) (ι (π y₀)) := (PO_inv ι hA hπ o x₀ y₀).2 hP0
        have hall := PO_all hBa hP'
        have ho : o ∈ ({π o, π x₀, π y₀} : Finset (Fin n)) := by rw [hmap]; simp
        have hx : x ∈ ({π o, π x₀, π y₀} : Finset (Fin n)) := by rw [hmap]; simp
        have hy : y ∈ ({π o, π x₀, π y₀} : Finset (Fin n)) := by rw [hmap]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ho hx hy
        obtain ⟨q1, q2, q3, q4, q5⟩ := hall
        rcases ho with h1 | h1 | h1 <;> rcases hx with h2 | h2 | h2 <;> rcases hy with h3 | h3 | h3 <;>
          first
          | exact absurd (h1.trans h2.symm) (Ne.symm hxo)
          | exact absurd (h1.trans h3.symm) (Ne.symm hyo)
          | exact absurd (h2.trans h3.symm) hxy'
          | (rw [h1, h2, h3]; first | exact hP' | exact q1 | exact q2 | exact q3 | exact q4 | exact q5)
      · intro hP
        have hnc' : ¬ AffOnLine (K := K) (ι o) (ι x) (ι y) := hcl
        obtain ⟨g, hg, e1, e2, e3⟩ := exists_orth_move hSp hBa hBn ι hS hox (Ne.symm hxo) hnc hnc'
          (by rw [show B (ι x₀ - ι o) (ι y₀ - ι o) = 0 from hP0]; exact hP.symm)
        refine ⟨g, hg, ?_⟩
        rw [map_triple, e1, e2, e3]

theorem mem_map_perm (S : Finset (Fin n)) (π : Perm (Fin n)) (z : Fin n) :
    z ∈ S.map π.toEmbedding ↔ π⁻¹ z ∈ S := by
  rw [Finset.mem_map_equiv]
  rfl

theorem inOrb_congr {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out)
    {S T s : Finset (Fin n)} (hS : S.card = 3) (hT : T.card = 3) (hs : s.card = 3)
    (hST : inOrb out S T = true) : inOrb out S s = true ↔ inOrb out T s = true := by
  rw [inOrb_iff, inOrb_iff, hout.2 _ _ hS hs, hout.2 _ _ hT hs]
  rw [inOrb_iff, hout.2 _ _ hS hT] at hST
  obtain ⟨π0, h0, e0⟩ := hST
  constructor
  · rintro ⟨π, hπ, e⟩
    refine ⟨π * π0⁻¹, G.mul_mem hπ (G.inv_mem h0), ?_⟩
    ext z
    rw [← e, mem_map_perm, mem_map_perm, ← e0, mem_map_perm]
    simp [Perm.mul_apply]
  · rintro ⟨π, hπ, e⟩
    refine ⟨π * π0, G.mul_mem hπ h0, ?_⟩
    ext z
    rw [← e, mem_map_perm, mem_map_perm, ← e0, mem_map_perm]
    simp [Perm.mul_apply]

/-- **The orthogonality relation, with a candidate from the head of a block.** -/
theorem zr_spec (hSp : SpTransPairs) (hm : 4 ≤ m) (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin m → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out) (o : Fin n) [Fintype K] :
    ∃ T₀ ∈ out.filterMap List.head?, ∀ x y, zrB out T₀ o x y = true ↔ PO B (ι o) (ι x) (ι y) := by
  obtain ⟨u, w, hli, hBuw⟩ := exists_orth_pair hm hBn hBa
  set x₀ : Fin n := ι.symm (ι o + u) with hx₀
  set y₀ : Fin n := ι.symm (ι o + w) with hy₀
  have hu : u ≠ 0 := hli.ne_zero 0
  have hw : w ≠ 0 := hli.ne_zero 1
  have huw : u ≠ w := fun h => by
    have := hli.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hux : ι x₀ = ι o + u := by simp [hx₀]
  have hwy : ι y₀ = ι o + w := by simp [hy₀]
  have hox : o ≠ x₀ := fun h => hu (by have := congrArg ι h; rw [hux] at this; simpa using this.symm)
  have hoy : o ≠ y₀ := fun h => hw (by have := congrArg ι h; rw [hwy] at this; simpa using this.symm)
  have hxy : x₀ ≠ y₀ := fun h => huw (by
    have := congrArg ι h; rw [hux, hwy] at this; simpa using this)
  have hnc : ¬ AffOnLine (K := K) (ι o) (ι x₀) (ι y₀) := by
    rw [not_affOnLine_iff (ι.injective.ne hox)]
    have e1 : ι x₀ - ι o = u := by rw [hux]; abel
    have e2 : ι y₀ - ι o = w := by rw [hwy]; abel
    rw [e1, e2]; exact hli
  have hP0 : PO B (ι o) (ι x₀) (ι y₀) := by
    unfold PO
    have e1 : ι x₀ - ι o = u := by rw [hux]; abel
    have e2 : ι y₀ - ι o = w := by rw [hwy]; abel
    rw [e1, e2]; exact hBuw
  have hc0 : ({o, x₀, y₀} : Finset (Fin n)).card = 3 := card_triple hox hoy hxy
  -- a block containing `{o, x₀, y₀}`
  obtain ⟨B0, hB0, hT0B0, -⟩ : ∃ B0 ∈ out, ({o, x₀, y₀} : Finset (Fin n)) ∈ B0 ∧ True := by
    have := (hout.2 _ _ hc0 hc0).2 ⟨1, G.one_mem, by ext z; simp [mem_map_perm]⟩
    obtain ⟨B0, h1, h2, -⟩ := this
    exact ⟨B0, h1, h2, trivial⟩
  obtain ⟨h, t, rfl⟩ : ∃ h t, B0 = h :: t := by
    cases B0 with
    | nil => exact absurd hT0B0 (by simp)
    | cons h t => exact ⟨h, t, rfl⟩
  have hhB : h ∈ (h :: t) := List.mem_cons_self
  have hhc : h.card = 3 := hout.1 _ hB0 _ hhB
  have hhT : inOrb out h {o, x₀, y₀} = true := (inOrb_iff _ _ _).2 ⟨_, hB0, hhB, hT0B0⟩
  refine ⟨h, List.mem_filterMap.2 ⟨_, hB0, rfl⟩, fun x y => ?_⟩
  rw [← zr_spec0 hSp hm hBa hBn ι hS hA hout o x₀ y₀ hox hoy hxy hnc hP0 x y]
  unfold zrB
  by_cases hdeg : x = o ∨ y = o ∨ x = y
  · simp [hdeg]
  · have hxo : x ≠ o := fun h => hdeg (Or.inl h)
    have hyo : y ≠ o := fun h => hdeg (Or.inr (Or.inl h))
    have hxy' : x ≠ y := fun h => hdeg (Or.inr (Or.inr h))
    have hc1 : ({o, x, y} : Finset (Fin n)).card = 3 := card_triple (Ne.symm hxo) (Ne.symm hyo) hxy'
    have := inOrb_congr hout hhc hc0 hc1 hhT
    simp only [hdeg, decide_false, Bool.false_or]
    rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, this]
    simp

end Model

end GaloisGroups.E2E.Geometry
import GaloisGroups.E2E.Geometry.Prop45

/-!
# Lemma 4.6: the collinear orbits

For a group `G ≤ Sym(Ω)` and a `3`-set `t`, `orbit3 G t` is the `G`-orbit of `t`. For distinct `x, y`,
`sNum G t x y = #{z : {x, y, z} ∈ orbit3 G t}` is the number `s_O` of the paper (`O` the orbit of
`t`); for `2`-transitive `G` it does not depend on `x, y` (`sNum_indep`, D.11). `Cstar G` is the union
of the orbits with `s_O < √n` (`s_O² < n`), and `lineOf G x y = {x, y} ∪ {z : {x, y, z} ∈ C_*}`.

* `cstar_iff_of`: the criterion behind Lemma 4.6. If a symmetric `G`-invariant relation `col` has
  `#{z : col x y z}² < n` for all `x ≠ y`, and every non-collinear triple `(x, y, z)` has at least
  `√n` images of `z` under the stabilizer of `x, y`, then `C_*` is the set of collinear triples.
* The families are in `CollinearFam.lean` and `CollinearQ.lean`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv MulAction GaloisGroups GaloisGroups.E2E Finset

open scoped LinearAlgebra.Projectivization

theorem natCard_subtype_mono {Ω : Type*} [Finite Ω] {P Q : Ω → Prop} (h : ∀ z, P z → Q z) :
    Nat.card {z // P z} ≤ Nat.card {z // Q z} :=
  Nat.card_le_card_of_injective (fun z => ⟨z.1, h _ z.2⟩) fun a b hab =>
    Subtype.ext (congrArg Subtype.val hab :)

section Orbits

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The `G`-orbit of a finite set `t`. -/
def orbit3 (G : Subgroup (Perm Ω)) (t : Finset Ω) : Set (Finset Ω) :=
  {s | ∃ g ∈ G, t.map g.toEmbedding = s}

/-- `s_O(x, y) = #{z ∉ {x, y} : {x, y, z} ∈ O}` for the orbit `O` of `t`. -/
noncomputable def sNum (G : Subgroup (Perm Ω)) (t : Finset Ω) (x y : Ω) : ℕ :=
  Nat.card {z // z ≠ x ∧ z ≠ y ∧ ({x, y, z} : Finset Ω) ∈ orbit3 G t}

/-- `C_*`: the union of the orbits on `3`-sets with `s_O < √n`, i.e. `s_O² < n`. -/
def Cstar (G : Subgroup (Perm Ω)) : Set (Finset Ω) :=
  {s | s.card = 3 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ sNum G s x y ^ 2 < Fintype.card Ω}

open Classical in
/-- `ℓ(x, y) = {x, y} ∪ {z : {x, y, z} ∈ C_*}`. -/
noncomputable def lineOf (G : Subgroup (Perm Ω)) (x y : Ω) : Finset Ω :=
  univ.filter fun z => z = x ∨ z = y ∨ ({x, y, z} : Finset Ω) ∈ Cstar G

theorem map_triple (g : Perm Ω) (x y z : Ω) :
    ({x, y, z} : Finset Ω).map g.toEmbedding = {g x, g y, g z} := by
  simp [Finset.map_insert, Finset.map_singleton]

theorem orbit3_smul {G : Subgroup (Perm Ω)} {t s : Finset Ω} (hs : s ∈ orbit3 G t) {g : Perm Ω}
    (hg : g ∈ G) : s.map g.toEmbedding ∈ orbit3 G t := by
  obtain ⟨h, hh, rfl⟩ := hs
  refine ⟨g * h, G.mul_mem hg hh, ?_⟩
  rw [Finset.map_map]
  rfl

/-- **D.11.** For `2`-transitive `G`, `s_O(x, y)` does not depend on the pair `x ≠ y`. -/
theorem sNum_indep {G : Subgroup (Perm Ω)} (h2 : IsMultiplyPretransitive G Ω 2) (t : Finset Ω)
    {x y x' y' : Ω} (hxy : x ≠ y) (hxy' : x' ≠ y') : sNum G t x y = sNum G t x' y' := by
  obtain ⟨g, hg, hgx, hgy⟩ := two_trans_apply h2 hxy hxy'
  unfold sNum
  refine Nat.card_congr (Equiv.subtypeEquiv g fun z => ?_)
  constructor
  · rintro ⟨hzx, hzy, hz⟩
    refine ⟨fun h => hzx (g.injective (h.trans hgx.symm)),
      fun h => hzy (g.injective (h.trans hgy.symm)), ?_⟩
    have := orbit3_smul hz hg
    rwa [map_triple, hgx, hgy] at this
  · rintro ⟨hwx, hwy, hw⟩
    refine ⟨fun h => hwx (by rw [h, hgx]), fun h => hwy (by rw [h, hgy]), ?_⟩
    have := orbit3_smul hw (G.inv_mem hg)
    rw [map_triple] at this
    convert this using 2 <;> simp [← hgx, ← hgy]

/-- A `3`-set containing distinct `a, b` is `{a, b, c}` for a third point `c`. -/
theorem exists_third {s : Finset Ω} (hs : s.card = 3) {a b : Ω} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : ∃ c ∈ s, c ≠ a ∧ c ≠ b ∧ s = {a, b, c} := by
  have h1 : (s.erase a).erase b ≠ ∅ := by
    intro h
    have := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩)
    rw [h, Finset.card_erase_of_mem ha, hs] at this
    simp at this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 h1
  simp only [Finset.mem_erase] at hc
  refine ⟨c, hc.2.2, hc.2.1, hc.1, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc.2.2
  · rw [hs, Finset.card_insert_of_notMem, Finset.card_pair hc.1.symm]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hab, hc.2.1.symm⟩

theorem card_triple {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
  simp [hxy, hxz]

variable {col : Ω → Ω → Ω → Prop}

/-- A relation invariant under the two generating transpositions is invariant under every
reordering of a triple. -/
theorem col_of_triple_eq (h1 : ∀ x y z, col x y z → col y x z)
    (h2 : ∀ x y z, col x y z → col x z y) {a b c a' b' c' : Ω}
    (he : ({a, b, c} : Finset Ω) = {a', b', c'}) (hab : a' ≠ b') (hac : a' ≠ c') (hbc : b' ≠ c')
    (h : col a b c) : col a' b' c' := by
  have ha : a' ∈ ({a, b, c} : Finset Ω) := by rw [he]; simp
  have hb : b' ∈ ({a, b, c} : Finset Ω) := by rw [he]; simp
  have hc : c' ∈ ({a, b, c} : Finset Ω) := by rw [he]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hac
    | exact absurd rfl hbc
    | exact h
    | exact h1 _ _ _ h
    | exact h2 _ _ _ h
    | exact h1 _ _ _ (h2 _ _ _ h)
    | exact h2 _ _ _ (h1 _ _ _ h)
    | exact h1 _ _ _ (h2 _ _ _ (h1 _ _ _ h))

/-- **The criterion of Lemma 4.6.** -/
theorem cstar_iff_of (G : Subgroup (Perm Ω)) (h1 : ∀ x y z, col x y z → col y x z)
    (h2 : ∀ x y z, col x y z → col x z y)
    (hinv : ∀ g ∈ G, ∀ x y z, col x y z → col (g x) (g y) (g z))
    (hfew : ∀ x y, x ≠ y → Nat.card {z // z ≠ x ∧ z ≠ y ∧ col x y z} ^ 2 < Fintype.card Ω)
    (hmany : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ¬ col x y z →
      Fintype.card Ω ≤ Nat.card {z' // z' ≠ x ∧ z' ≠ y ∧
        ∃ g ∈ G, g x = x ∧ g y = y ∧ g z = z'} ^ 2)
    {x y z : Ω} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset Ω) ∈ Cstar G ↔ col x y z := by
  constructor
  · rintro ⟨-, a, ha, b, hb, hab, hlt⟩
    obtain ⟨c, hc, hca, hcb, hs⟩ := exists_third (card_triple hxy hxz hyz) ha hb hab
    by_contra hcol
    have hcol' : ¬ col a b c := fun h =>
      hcol (col_of_triple_eq h1 h2 hs.symm hxy hxz hyz h)
    have hle := hmany a b c hab (Ne.symm hca) (Ne.symm hcb) hcol'
    have hsub := natCard_subtype_mono (P := fun z' => z' ≠ a ∧ z' ≠ b ∧
        ∃ g ∈ G, g a = a ∧ g b = b ∧ g c = z')
      (Q := fun z' => z' ≠ a ∧ z' ≠ b ∧ ({a, b, z'} : Finset Ω) ∈ orbit3 G ({x, y, z} : Finset Ω))
      (by
        rintro w ⟨hwa, hwb, g, hg, hga, hgb, hgc⟩
        refine ⟨hwa, hwb, g, hg, ?_⟩
        rw [hs, map_triple, hga, hgb, hgc])
    have h3 : sNum G {x, y, z} a b ^ 2 < Fintype.card Ω := hlt
    unfold sNum at h3
    have := Nat.pow_le_pow_left hsub 2
    omega
  · intro hcol
    refine ⟨card_triple hxy hxz hyz, x, by simp, y, by simp, hxy, ?_⟩
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (natCard_subtype_mono ?_) 2) (hfew x y hxy)
    rintro w ⟨hwx, hwy, g, hg, hgw⟩
    refine ⟨hwx, hwy, ?_⟩
    rw [map_triple] at hgw
    exact col_of_triple_eq h1 h2 hgw hxy (Ne.symm hwx) (Ne.symm hwy) (hinv g hg x y z hcol)

end Orbits

end GaloisGroups.E2E.Geometry

import GaloisGroups.E2E.Geometry.Y2
import GaloisGroups.E2E.Geometry.CompP6

/-!
# Family (Y), q = 2: completions from tuple orbits (computable layer, step 1)

`TupOK G t out`: the part of `ResolventTupleOrbitsSpec` that is used (orbits of `G` on injective
`t`-tuples). `sizeAt out f`: the number of tuples in the union of the blocks containing `f`.
`complB out3 out4 x y z w`: the orbit of `(x, y, z, w)` has as many elements as the orbit of `(x, y, z)`.
`complB_iff`: for distinct `x, y, z, w` this is `IsComplG G x y z w`.

Uncharged local work: `sizeAt` is a pass over the blocks and a deduplication of the matching tuples.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ}

/-- The part of `ResolventTupleOrbitsSpec` that is used. -/
def TupOK (G : Subgroup (Perm (Fin n))) (t : ℕ) (out : List (List (Fin t ↪ Fin n))) : Prop :=
  (∀ x : Fin t ↪ Fin n, ∃ B ∈ out, x ∈ B) ∧
    ∀ x y : Fin t ↪ Fin n, ((∃ B ∈ out, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ G, x.trans π.toEmbedding = y)

/-- The size of the union of the blocks containing the tuple `f`. -/
def sizeAt {t : ℕ} (out : List (List (Fin t ↪ Fin n))) (f : Fin t → Fin n) : ℕ :=
  ((out.filter fun B => B.any fun e => decide (⇑e = f)).flatten).dedup.length

/-- The completion test. -/
def complB (out3 : List (List (Fin 3 ↪ Fin n))) (out4 : List (List (Fin 4 ↪ Fin n)))
    (x y z w : Fin n) : Bool :=
  decide (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) &&
    decide (sizeAt out4 ![x, y, z, w] = sizeAt out3 ![x, y, z])

variable {G : Subgroup (Perm (Fin n))}

theorem sizeAt_eq {t : ℕ} {out : List (List (Fin t ↪ Fin n))} (h : TupOK G t out)
    (e : Fin t ↪ Fin n) :
    sizeAt out ⇑e = Nat.card {y : Fin t ↪ Fin n // ∃ π ∈ G, e.trans π.toEmbedding = y} := by
  classical
  unfold sizeAt
  rw [← List.card_toFinset]
  have hset : {y : Fin t ↪ Fin n | ∃ π ∈ G, e.trans π.toEmbedding = y} =
      ↑((out.filter fun B => B.any fun e' => decide (⇑e' = ⇑e)).flatten.toFinset) := by
    ext y
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset, List.mem_flatten,
      List.mem_filter, List.any_eq_true, decide_eq_true_eq]
    rw [← h.2 e y]
    constructor
    · rintro ⟨B, hB, he, hy⟩
      exact ⟨B, ⟨hB, e, he, rfl⟩, hy⟩
    · rintro ⟨B, ⟨hB, e', he', hee'⟩, hy⟩
      have : e' = e := DFunLike.coe_injective hee'
      subst this
      exact ⟨B, hB, he', hy⟩
  symm
  rw [show Nat.card {y : Fin t ↪ Fin n // ∃ π ∈ G, e.trans π.toEmbedding = y} =
      Set.ncard {y : Fin t ↪ Fin n | ∃ π ∈ G, e.trans π.toEmbedding = y} from
    (Nat.card_coe_set_eq {y : Fin t ↪ Fin n | ∃ π ∈ G, e.trans π.toEmbedding = y}), hset,
    Set.ncard_coe_finset]

/-- Restriction of a `4`-tuple to its first three entries. -/
def restr (f : Fin 4 ↪ Fin n) : Fin 3 ↪ Fin n := (Fin.castLEEmb (by norm_num : 3 ≤ 4)).trans f

theorem restr_trans (f : Fin 4 ↪ Fin n) (g : Perm (Fin n)) :
    restr (f.trans g.toEmbedding) = (restr f).trans g.toEmbedding := rfl

/-- The tuple `(x, y, z)` of distinct points. -/
def tup3 (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Fin 3 ↪ Fin n :=
  ⟨![x, y, z], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

/-- The tuple `(x, y, z, w)` of distinct points. -/
def tup4 (x y z w : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w)
    (hzw : z ≠ w) : Fin 4 ↪ Fin n :=
  ⟨![x, y, z, w], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

theorem restr_tup4 {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) :
    restr (tup4 x y z w hxy hxz hxw hyz hyw hzw) = tup3 x y z hxy hxz hyz := by
  ext i
  fin_cases i <;> rfl

theorem complB_iff {out3 : List (List (Fin 3 ↪ Fin n))} {out4 : List (List (Fin 4 ↪ Fin n))}
    (h3 : TupOK G 3 out3) (h4 : TupOK G 4 out4) {x y z w : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    complB out3 out4 x y z w = true ↔ IsComplG G x y z w := by
  classical
  set e3 := tup3 x y z hxy hxz hyz with he3
  set e4 := tup4 x y z w hxy hxz hxw hyz hyw hzw with he4
  have hr : restr e4 = e3 := restr_tup4 hxy hxz hxw hyz hyw hzw
  unfold complB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hd : (x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) := ⟨hxy, hxz, hxw, hyz, hyw, hzw⟩
  have e4c : (⇑e4 : Fin 4 → Fin n) = ![x, y, z, w] := rfl
  have e3c : (⇑e3 : Fin 3 → Fin n) = ![x, y, z] := rfl
  rw [← e4c, ← e3c, sizeAt_eq h4, sizeAt_eq h3]
  set O4 : Set (Fin 4 ↪ Fin n) := {y | ∃ π ∈ G, e4.trans π.toEmbedding = y} with hO4
  set O3 : Set (Fin 3 ↪ Fin n) := {y | ∃ π ∈ G, e3.trans π.toEmbedding = y} with hO3
  have himg : restr '' O4 = O3 := by
    ext f
    constructor
    · rintro ⟨g, ⟨π, hπ, rfl⟩, rfl⟩
      exact ⟨π, hπ, by rw [restr_trans, hr]⟩
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨e4.trans π.toEmbedding, ⟨π, hπ, rfl⟩, by rw [restr_trans, hr]⟩
  have hfin : O4.Finite := Set.toFinite _
  have hcard : Nat.card {y : Fin 4 ↪ Fin n // ∃ π ∈ G, e4.trans π.toEmbedding = y} = O4.ncard :=
    Nat.card_coe_set_eq O4
  have hcard3 : Nat.card {y : Fin 3 ↪ Fin n // ∃ π ∈ G, e3.trans π.toEmbedding = y} = O3.ncard :=
    Nat.card_coe_set_eq O3
  rw [and_iff_right hd, hcard, hcard3, ← himg, eq_comm, Set.ncard_image_iff hfin]
  constructor
  · intro hinj π hπ h1 h2 h3'
    have hmem1 : e4.trans π.toEmbedding ∈ O4 := ⟨π, hπ, rfl⟩
    have hmem2 : e4.trans (1 : Perm (Fin n)).toEmbedding ∈ O4 := ⟨1, G.one_mem, rfl⟩
    have := hinj hmem1 hmem2 (by
      rw [restr_trans, restr_trans, hr]
      ext i
      fin_cases i <;> simp [e3c, h1, h2, h3'] <;> rfl)
    have := congrArg (fun f : Fin 4 ↪ Fin n => f 3) this
    simpa [e4c] using this
  · intro hc f1 hf1 f2 hf2 hr12
    obtain ⟨π1, hπ1, rfl⟩ := hf1
    obtain ⟨π2, hπ2, rfl⟩ := hf2
    have hxyz : π1 x = π2 x ∧ π1 y = π2 y ∧ π1 z = π2 z := by
      have a0 := congrArg (fun f : Fin 3 ↪ Fin n => f 0) hr12
      have a1 := congrArg (fun f : Fin 3 ↪ Fin n => f 1) hr12
      have a2 := congrArg (fun f : Fin 3 ↪ Fin n => f 2) hr12
      simp [restr_trans, hr, e3c] at a0 a1 a2
      exact ⟨a0, a1, a2⟩
    have hfix : (π2⁻¹ * π1) x = x ∧ (π2⁻¹ * π1) y = y ∧ (π2⁻¹ * π1) z = z := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [Perm.mul_apply, hxyz.1, hxyz.2.1, hxyz.2.2]
    have hw := hc (π2⁻¹ * π1) (G.mul_mem (G.inv_mem hπ2) hπ1) hfix.1 hfix.2.1 hfix.2.2
    have hw' : π1 w = π2 w := by
      have := congrArg π2 hw
      simpa [Perm.mul_apply] using this
    ext i
    fin_cases i <;> simp [e4c, Function.Embedding.trans_apply, hxyz.1, hxyz.2.1, hxyz.2.2, hw']

end GaloisGroups.E2E.Geometry
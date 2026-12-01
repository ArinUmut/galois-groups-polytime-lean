import GaloisGroups.E2E.OuterSubs.SetBlocks
import GaloisGroups.E2E.Geometry.CompLine

/-!
# The residue line relation is the `ρ`-transport of the complex one

From the 3-set transport (`setBlocks3_transport`), the number `cnt` of points completing a 3-set
into an edge of an orbit, the predicate `cstarB`, and the line relation `lineB` are all carried by
`ρ`. This gives the residue line isomorphism `IsLineIso (LR (lineB res)) (LR (lineB out)) ρ`
used by the A-clause.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

variable {n : ℕ}

/-- The transport of `inOrb` from the 3-set transport. -/
theorem inOrb_setBlocks3_transport {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) (S T : Finset (Fin n)) :
    inOrb (setBlocks3 res) S T = true ↔
      inOrb (setBlocks3 out) (S.map ρ.toEmbedding) (T.map ρ.toEmbedding) = true := by
  rw [inOrb_iff, inOrb_iff]
  exact setBlocks3_transport hρ hres_cover hout_ne hout_disj hout_nodup hlen

/-- `cnt` is equivariant under `ρ`. -/
theorem cnt_map {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) (s : Finset (Fin n)) (x y : Fin n) :
    cnt (setBlocks3 res) s x y =
      cnt (setBlocks3 out) (s.map ρ.toEmbedding) (ρ x) (ρ y) := by
  classical
  have hinOrb := inOrb_setBlocks3_transport hρ hres_cover hout_ne hout_disj hout_nodup hlen
  unfold cnt
  have hmap : (Finset.univ.filter fun w : Fin n => w ≠ ρ x ∧ w ≠ ρ y ∧
        inOrb (setBlocks3 out) (s.map ρ.toEmbedding) {ρ x, ρ y, w} = true)
      = (Finset.univ.filter fun z : Fin n => z ≠ x ∧ z ≠ y ∧
        inOrb (setBlocks3 res) s {x, y, z} = true).map ρ.toEmbedding := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_filter] at hw
      obtain ⟨-, hwx, hwy, hwo⟩ := hw
      refine Finset.mem_map.2 ⟨ρ.symm w, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro h; exact hwx (by simpa using congrArg ρ h)
      · intro h; exact hwy (by simpa using congrArg ρ h)
      · exact (hinOrb s {x, y, ρ.symm w}).2 (by simpa [Finset.map_insert] using hwo)
    · intro hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hw
      rw [Finset.mem_filter] at hz ⊢
      obtain ⟨-, hzx, hzy, hzo⟩ := hz
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro h; exact hzx (ρ.injective h)
      · intro h; exact hzy (ρ.injective h)
      · have h1 := (hinOrb s {x, y, z}).1 hzo
        simpa [Finset.map_insert] using h1
  rw [hmap, Finset.card_map]

/-- `cstarB` is equivariant under `ρ`. -/
theorem cstarB_map {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) (s : Finset (Fin n)) :
    cstarB (setBlocks3 res) s = cstarB (setBlocks3 out) (s.map ρ.toEmbedding) := by
  classical
  have hcnt := cnt_map hρ hres_cover hout_ne hout_disj hout_nodup hlen
  unfold cstarB
  have hiff : (s.card = 3 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
        cnt (setBlocks3 res) s x y ^ 2 < n) ↔
      ((s.map ρ.toEmbedding).card = 3 ∧ ∃ x ∈ s.map ρ.toEmbedding,
        ∃ y ∈ s.map ρ.toEmbedding, x ≠ y ∧
          cnt (setBlocks3 out) (s.map ρ.toEmbedding) x y ^ 2 < n) := by
    constructor
    · rintro ⟨hcard, x, hx, y, hy, hxy, hlt⟩
      refine ⟨by rwa [Finset.card_map], ρ x, Finset.mem_map.2 ⟨x, hx, rfl⟩,
        ρ y, Finset.mem_map.2 ⟨y, hy, rfl⟩, fun h => hxy (ρ.injective h), ?_⟩
      simpa [hcnt s x y] using hlt
    · rintro ⟨hcard, x, hx, y, hy, hxy, hlt⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
      refine ⟨by rwa [Finset.card_map] at hcard, x', hx', y', hy', fun h => hxy (by rw [h]), ?_⟩
      simpa [hcnt s x' y'] using hlt
  by_cases hP : (s.card = 3 ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧
      cnt (setBlocks3 res) s x y ^ 2 < n)
  · rw [decide_eq_true hP, decide_eq_true (hiff.mp hP)]
  · rw [decide_eq_false hP, decide_eq_false (fun hQ => hP (hiff.mpr hQ))]

/-- The line relation is equivariant under `ρ`. -/
theorem lineB_map {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) (x y z : Fin n) :
    lineB (setBlocks3 res) x y z = lineB (setBlocks3 out) (ρ x) (ρ y) (ρ z) := by
  classical
  have h3 := cstarB_map hρ hres_cover hout_ne hout_disj hout_nodup hlen {x, y, z}
  have h4 : ({x, y, z} : Finset (Fin n)).map ρ.toEmbedding = {ρ x, ρ y, ρ z} := by simp
  rw [h4] at h3
  have hiff : (z = x ∨ z = y ∨ cstarB (setBlocks3 res) {x, y, z} = true) ↔
      (ρ z = ρ x ∨ ρ z = ρ y ∨ cstarB (setBlocks3 out) {ρ x, ρ y, ρ z} = true) := by
    rw [← h3]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (ρ.injective h)
      · exact Or.inr (Or.inl (ρ.injective h))
      · exact Or.inr (Or.inr h)
  unfold lineB
  by_cases hP : (z = x ∨ z = y ∨ cstarB (setBlocks3 res) {x, y, z} = true)
  · rw [decide_eq_true hP, decide_eq_true (hiff.mp hP)]
  · rw [decide_eq_false hP, decide_eq_false (fun hQ => hP (hiff.mpr hQ))]

/-- **The residue line relation is the `ρ`-transport of the complex one.** -/
theorem lineIso_residue {out res : List (List (Fin 3 ↪ Fin n))} {ρ : Perm (Fin n)}
    (hρ : structureOKT 3 n out res ρ = true)
    (hres_cover : ∀ x : Fin 3 ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hout_ne : ∀ B ∈ out, B ≠ []) (hout_disj : BlocksDisjoint out) (hout_nodup : out.Nodup)
    (hlen : res.length = out.length) :
    IsLineIso (LR (lineB (setBlocks3 res))) (LR (lineB (setBlocks3 out))) ρ := by
  intro x y z _
  rw [LR, LR, lineB_map hρ hres_cover hout_ne hout_disj hout_nodup hlen x y z]

end GaloisGroups.E2E.OuterSubs

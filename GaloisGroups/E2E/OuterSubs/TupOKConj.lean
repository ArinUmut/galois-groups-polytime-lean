import GaloisGroups.E2E.OuterSubs.CoordBridge

/-!
# The conjugate orbit partition of the residue tuples

`structureOKT` says that the change of labels `ρ` carries every residue block into a complex block.
If the complex blocks are the `G`-orbit partition of the injective `t`-tuples and the residue blocks
form a partition with as many nonempty blocks, then the residue blocks are exactly the orbit
partition of `ρ⁻¹ G ρ`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

variable {t n : ℕ} {G : Subgroup (Perm (Fin n))}
  {out res : List (List (Fin t ↪ Fin n))} {ρ : Perm (Fin n)}

/-- **The residue tuple partition is the orbit partition of the conjugate group.** -/
theorem tupOK_of_structureOKT
    (hout : TupOK t G out) (hcover : ∀ x : Fin t ↪ Fin n, ∃ B ∈ res, x ∈ B)
    (hne : ∀ B ∈ out, B ≠ []) (hdisj : BlocksDisjoint out) (hnodup : out.Nodup)
    (hlen : res.length = out.length)
    (hstruct : structureOKT t n out res ρ = true) :
    TupOK t (G.map (MulAut.conj ρ.symm)) res := by
  classical
  refine ⟨hcover, fun x y => ?_⟩
  obtain ⟨k, hk⟩ := exists_blkMap hstruct
  have hkbij := blkMap_bijective hk hcover hne hdisj hnodup hlen
  constructor
  · rintro ⟨B, hB, hxB, hyB⟩
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 hB
    have hx' : x ∈ res.get ⟨j, hj⟩ := by rw [List.get_eq_getElem, hje]; exact hxB
    have hy' : y ∈ res.get ⟨j, hj⟩ := by rw [List.get_eq_getElem, hje]; exact hyB
    have hx2 := hk ⟨j, hj⟩ x hx'
    have hy2 := hk ⟨j, hj⟩ y hy'
    have hcx : ∃ B ∈ out, x.trans ρ.toEmbedding ∈ B ∧ y.trans ρ.toEmbedding ∈ B :=
      ⟨out.get ⟨k ⟨j, hj⟩, (k ⟨j, hj⟩).2⟩, List.getElem_mem _, hx2, hy2⟩
    obtain ⟨g, hg, hgxy⟩ := (hout.2 _ _).1 hcx
    refine ⟨ρ.symm * g * ρ, ?_, ?_⟩
    · refine Subgroup.mem_map.2 ⟨g, hg, ?_⟩
      rfl
    · ext i
      have h := congrArg (fun f : Fin t ↪ Fin n => (f i : Fin n)) hgxy
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply]
      rw [h]
      simp
  · rintro ⟨π, hπ, hπxy⟩
    obtain ⟨g, hg, hπg⟩ := Subgroup.mem_map.1 hπ
    have hπeq : π = ρ.symm * g * ρ := by
      rw [← hπg]
      rfl
    -- `ρ x` and `ρ y` lie in a common complex block
    have hgxy : (x.trans ρ.toEmbedding).trans g.toEmbedding = y.trans ρ.toEmbedding := by
      ext i
      have h := congrArg (fun f : Fin t ↪ Fin n => (f i : Fin n)) hπxy
      rw [hπeq] at h
      have h' : ρ.symm (g (ρ (x i))) = y i := by
        simpa [Equiv.Perm.mul_apply] using h
      have h2 : g (ρ (x i)) = ρ (y i) := by
        have := congrArg ρ h'
        simpa using this
      simpa only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] using
        congrArg Fin.val h2
    obtain ⟨B', hB', hx2, hy2⟩ := (hout.2 _ _).2 ⟨g, hg, hgxy⟩
    -- the residue blocks of `x` and of `y` map to `B'`
    obtain ⟨Bx, hBx, hxBx⟩ := hcover x
    obtain ⟨By, hBy, hyBy⟩ := hcover y
    obtain ⟨ix, hix, hixB⟩ := List.mem_iff_getElem.1 hBx
    obtain ⟨iy, hiy, hiyB⟩ := List.mem_iff_getElem.1 hBy
    have hxB : x ∈ res.get ⟨ix, hix⟩ := by rw [List.get_eq_getElem, hixB]; exact hxBx
    have hyB : y ∈ res.get ⟨iy, hiy⟩ := by rw [List.get_eq_getElem, hiyB]; exact hyBy
    have hmapx := hk ⟨ix, hix⟩ x hxB
    have hmapy := hk ⟨iy, hiy⟩ y hyB
    have hEx : out.get (k ⟨ix, hix⟩) = B' :=
      hdisj _ (List.getElem_mem _) _ hB' (x.trans ρ.toEmbedding) hmapx hx2
    have hEy : out.get (k ⟨iy, hiy⟩) = B' :=
      hdisj _ (List.getElem_mem _) _ hB' (y.trans ρ.toEmbedding) hmapy hy2
    have hkxy : k ⟨ix, hix⟩ = k ⟨iy, hiy⟩ := by
      apply Fin.ext
      apply (hnodup.getElem_inj_iff (i := (k ⟨ix, hix⟩).1)
        (hi := (k ⟨ix, hix⟩).2) (j := (k ⟨iy, hiy⟩).1) (hj := (k ⟨iy, hiy⟩).2)).1
      rw [← List.get_eq_getElem (l := out) (i := k ⟨ix, hix⟩),
        ← List.get_eq_getElem (l := out) (i := k ⟨iy, hiy⟩), hEx, hEy]
    have hixy : (⟨ix, hix⟩ : Fin res.length) = ⟨iy, hiy⟩ := hkbij.1 hkxy
    have hres : res.get ⟨ix, hix⟩ = res.get ⟨iy, hiy⟩ := by rw [hixy]
    exact ⟨res.get ⟨ix, hix⟩, List.getElem_mem _, hxB, by rw [hres]; exact hyB⟩

end GaloisGroups.E2E.OuterSubs

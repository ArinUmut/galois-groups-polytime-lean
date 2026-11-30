import GaloisGroups.E2E.Geometry.YZ2

/-!
# Family (Y): `zrB` is `G`-invariant (soundness, step 1)

`zrB_inv`: if `G ≤ Sym(n)` has orbit data `out` (`OrbitOK`), `T₀` has three elements, the line structure
of `out` is the affine one under `ι`, and `ι G ι⁻¹ ≤ AΓL`, then `zrB out T₀ o x y = true` implies
`zrB out T₀ (g o) (g x) (g y) = true` for `g ∈ G`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} {K : Type} [Field K] {m : ℕ} {G : Subgroup (Perm (Fin n))}
  {out : List (List (Finset (Fin n)))}

theorem zrB_inv (hout : OrbitOK G out) {T₀ : Finset (Fin n)} (hT : T₀.card = 3)
    (ι : Fin n ≃ (Fin m → K)) (hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι)
    (hA : tr ι G ≤ AGammaL K (Fin m → K)) {g : Perm (Fin n)} (hg : g ∈ G) (o x y : Fin n) :
    zrB out T₀ o x y = true → zrB out T₀ (g o) (g x) (g y) = true := by
  have hπ : ι.permCongr g ∈ AGammaL K (Fin m → K) := hA (permCongr_mem_tr hg)
  have hπι : ∀ z, ι.permCongr g (ι z) = ι (g z) := fun z => by simp [Equiv.permCongr_apply]
  have hdeg : (x = o ∨ y = o ∨ x = y) → (g x = g o ∨ g y = g o ∨ g x = g y) := by
    rintro (h | h | h)
    · exact Or.inl (by rw [h])
    · exact Or.inr (Or.inl (by rw [h]))
    · exact Or.inr (Or.inr (by rw [h]))
  unfold zrB
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rintro ((hd | hl) | ho)
  · exact Or.inl (Or.inl (hdeg hd))
  · by_cases hox : o = x
    · exact Or.inl (Or.inl (Or.inl (by rw [hox])))
    · have hl' : AffOnLine (K := K) (ι o) (ι x) (ι y) := (hι o x y hox).1 hl
      have := affOnLine_of_mem_AGammaL hπ hl'
      rw [hπι, hπι, hπι] at this
      exact Or.inl (Or.inr ((hι (g o) (g x) (g y) (g.injective.ne hox)).2 this))
  · by_cases hd : x = o ∨ y = o ∨ x = y
    · exact Or.inl (Or.inl (hdeg hd))
    · have hxo : x ≠ o := fun h => hd (Or.inl h)
      have hyo : y ≠ o := fun h => hd (Or.inr (Or.inl h))
      have hxy : x ≠ y := fun h => hd (Or.inr (Or.inr h))
      have hc1 : ({o, x, y} : Finset (Fin n)).card = 3 := card_triple (Ne.symm hxo) (Ne.symm hyo) hxy
      have hc2 : ({g o, g x, g y} : Finset (Fin n)).card = 3 :=
        card_triple (g.injective.ne (Ne.symm hxo)) (g.injective.ne (Ne.symm hyo)) (g.injective.ne hxy)
      refine Or.inr ((inOrb_iff _ _ _).2 ?_)
      obtain ⟨B0, hB0, h1, h2⟩ := (inOrb_iff _ _ _).1 ho
      have h3 := (hout.2 _ _ hT hc1).1 ⟨B0, hB0, h1, h2⟩
      obtain ⟨π, hπG, hmap⟩ := h3
      rw [hout.2 _ _ hT hc2]
      refine ⟨g * π, G.mul_mem hg hπG, ?_⟩
      rw [← map_triple g, ← hmap]
      ext z
      rw [mem_map_perm, mem_map_perm, mem_map_perm]
      simp [mul_inv_rev, Perm.mul_apply]

end GaloisGroups.E2E.Geometry

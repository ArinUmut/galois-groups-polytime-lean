import GaloisGroups.E2E.OuterSubs.QCoordAux
import GaloisGroups.E2E.Geometry.QBranch

/-!
# Family (Q): the last mile of the coordinatization

Any element of the group `Sp_{2d}(2)` acts on the coordinates `Rv` of `Ω^ε` by an affine map
`r ↦ g r + s` whose linear part is symplectic and which preserves `Q₀`.  This module proves the
converse: a permutation of the labels whose coordinate action is such an affine map lies in the
Galois group.  This is the `A`-clause of the coordinatization; it is independent of how the
coordinates were reconstructed.

* `sympShift g`: the unique `s` with `Q₀ (g x) = Q₀ x + B(s, x)`.
* `omegaAct_affine_shift`: `ω(g)` acts on the coordinates by `r ↦ g r + sympShift g⁻¹`.
* `affine_symp_mem_G`: an affine symplectic coordinate action preserving `Q₀` is in `G`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open QCoord (z2_add_cancel)

variable {d n : ℕ} {ε : ℤ}

/-! ### The symplectic shift -/

/-- `Q₀ ∘ g` is a form polarizing to `B`. -/
theorem q0_comp_polar (g : sympPerms d) :
    ∀ x y, Q0 d ((g : Perm (V2 d)) (x + y)) =
      Q0 d ((g : Perm (V2 d)) x) + Q0 d ((g : Perm (V2 d)) y) + stdSympF2 d x y := by
  intro x y
  rw [g.2.1, Q0_polar, g.2.2]

theorem exists_sympShift (g : sympPerms d) :
    ∃ s : V2 d, ∀ x, Q0 d ((g : Perm (V2 d)) x) = Q0 d x + stdSympF2 d s x := by
  obtain ⟨s, hs⟩ := formOf_surjective
    ⟨fun x => Q0 d ((g : Perm (V2 d)) x), q0_comp_polar g⟩
  exact ⟨s, fun x => by
    have := congrArg (fun q : QFormsOver (stdSympF2 d) => q.1 x) hs
    simpa only [formOf_apply] using this.symm⟩

/-- The shift `s` with `Q₀ (g x) = Q₀ x + B(s, x)`. -/
noncomputable def sympShift (g : sympPerms d) : V2 d :=
  (exists_sympShift g).choose

theorem sympShift_spec (g : sympPerms d) :
    ∀ x, Q0 d ((g : Perm (V2 d)) x) = Q0 d x + stdSympF2 d (sympShift g) x :=
  (exists_sympShift g).choose_spec

theorem sympShift_unique {g : sympPerms d} {s : V2 d}
    (h : ∀ x, Q0 d ((g : Perm (V2 d)) x) = Q0 d x + stdSympF2 d s x) : s = sympShift g := by
  have h2 : ∀ x, stdSympF2 d s x = stdSympF2 d (sympShift g) x := by
    intro x
    have h1 := h x
    have h3 := sympShift_spec g x
    rw [h1] at h3
    generalize stdSympF2 d s x = b at h3
    generalize stdSympF2 d (sympShift g) x = c at h3
    generalize Q0 d x = a at h3
    revert a b c
    decide
  apply B_nondeg
  intro x
  rw [h2 x]

/-- `sympShift` of the inverse is the image of `sympShift` under `g`. -/
theorem sympShift_inv (g : sympPerms d) :
    sympShift g⁻¹ = (g : Perm (V2 d)) (sympShift g) := by
  refine (sympShift_unique (g := g⁻¹) ?_).symm
  intro x
  have h1 : Q0 d ((g : Perm (V2 d)) ((g : Perm (V2 d))⁻¹ x)) =
      Q0 d ((g : Perm (V2 d))⁻¹ x) + stdSympF2 d (sympShift g) ((g : Perm (V2 d))⁻¹ x) :=
    sympShift_spec g _
  rw [perm_apply_inv_self] at h1
  have h2 : stdSympF2 d (sympShift g) ((g : Perm (V2 d))⁻¹ x) =
      stdSympF2 d ((g : Perm (V2 d)) (sympShift g)) x := by
    rw [← g.2.2 (sympShift g) ((g : Perm (V2 d))⁻¹ x), perm_apply_inv_self]
  rw [h2] at h1
  rw [show ((g⁻¹ : sympPerms d) : Perm (V2 d)) = (g : Perm (V2 d))⁻¹ from rfl]
  generalize Q0 d x = A at h1 ⊢
  generalize Q0 d ((g : Perm (V2 d))⁻¹ x) = B at h1 ⊢
  generalize stdSympF2 d ((g : Perm (V2 d)) (sympShift g)) x = C at h1 ⊢
  revert A B C
  decide

/-- **`ω(g)` acts on the coordinates by `r ↦ g r + sympShift g⁻¹`.** -/
theorem omegaAct_affine_shift (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) (g : sympPerms d)
    (Q : OmegaEps (stdSympF2 d) d ε) :
    ((omegaZ hd hε (omegaAct d ε g Q) : ZS d (cEps ε)) : V2 d) =
      (g : Perm (V2 d)) ((omegaZ hd hε Q : ZS d (cEps ε)) : V2 d) + sympShift g⁻¹ := by
  set e := omegaZ hd hε with he
  set s := sympShift g⁻¹ with hsdef
  have hs : ∀ x, Q0 d (((g⁻¹ : sympPerms d) : Perm (V2 d)) x) = Q0 d x + stdSympF2 d s x := by
    intro x
    exact sympShift_spec g⁻¹ x
  have hbase : ∀ x, Q0 d ((g : Perm (V2 d))⁻¹ x) = Q0 d x + stdSympF2 d s x := by
    intro x
    have := hs x
    rwa [show ((g⁻¹ : sympPerms d) : Perm (V2 d)) = (g : Perm (V2 d))⁻¹ from rfl] at this
  have hform : ∀ x, stdSympF2 d (e Q) ((g : Perm (V2 d))⁻¹ x) =
      stdSympF2 d ((g : Perm (V2 d)) (e Q)) x := by
    intro x
    rw [← g.2.2 (e Q) ((g : Perm (V2 d))⁻¹ x), perm_apply_inv_self]
  have key : omegaAct d ε g Q = e.symm ⟨(g : Perm (V2 d)) (e Q) + s, by
      have h := (omegaAct d ε g Q).2
      have hf : (omegaAct d ε g Q).1 = formOf ((g : Perm (V2 d)) (e Q) + s) := by
        apply Subtype.ext
        funext x
        rw [omegaAct_apply]
        conv_lhs => rw [show Q = e.symm (e Q) from (e.symm_apply_apply Q).symm]
        rw [omegaZ_symm_apply, formOf_apply, hbase x, hform x, B_add_left]
        generalize Q0 d x = a
        generalize stdSympF2 d ((g : Perm (V2 d)) (e Q)) x = b
        generalize stdSympF2 d s x = c
        revert a b c
        decide
      rw [hf] at h
      exact (mem_omega_iff hd hε _).1 h⟩
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [omegaZ_symm_apply, omegaAct_apply]
    conv_lhs => rw [show Q = e.symm (e Q) from (e.symm_apply_apply Q).symm]
    rw [omegaZ_symm_apply, hbase x, hform x, B_add_left]
    generalize Q0 d x = a
    generalize stdSympF2 d ((g : Perm (V2 d)) (e Q)) x = b
    generalize stdSympF2 d s x = c
    revert a b c
    decide
  rw [key, Equiv.apply_symm_apply]

/-- **A permutation whose coordinate action is affine, symplectic and preserves `Q₀` lies in
`G`.** -/
theorem affine_symp_mem_G (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε} {G : Subgroup (Perm (Fin n))}
    (hG : tr ι G = Sp2dOmega d ε)
    {a : Perm (Fin n)} {g : sympPerms d} {t : V2 d}
    (haff : ∀ x, Rv hd hε ι (a x) = (g : Perm (V2 d)) (Rv hd hε ι x) + t)
    (hpres : ∀ r : V2 d, Q0 d ((g : Perm (V2 d)) r + t) = Q0 d r) :
    a ∈ G := by
  classical
  -- the translation part is the shift of the inverse
  have ht : t = sympShift g⁻¹ := by
    have hstep : ∀ r, stdSympF2 d (sympShift g) r + stdSympF2 d r ((g : Perm (V2 d))⁻¹ t) +
        Q0 d t = 0 := by
      intro r
      have h1 := hpres r
      rw [Q0_polar, sympShift_spec g r] at h1
      have h2 : stdSympF2 d ((g : Perm (V2 d)) r) t = stdSympF2 d r ((g : Perm (V2 d))⁻¹ t) := by
        rw [← g.2.2 r ((g : Perm (V2 d))⁻¹ t), perm_apply_inv_self]
      rw [h2] at h1
      generalize Q0 d r = A at h1
      generalize stdSympF2 d (sympShift g) r = B at h1
      generalize Q0 d t = C at h1
      generalize stdSympF2 d r ((g : Perm (V2 d))⁻¹ t) = D at h1
      revert A B C D
      decide
    have hQ0t : Q0 d t = 0 := by
      have h0 := hstep 0
      rw [show stdSympF2 d (sympShift g) (0 : V2 d) = 0 from B_zero_right _,
        show stdSympF2 d (0 : V2 d) ((g : Perm (V2 d))⁻¹ t) = 0 from B_zero_left _,
        zero_add, zero_add] at h0
      exact h0
    have hlin : sympShift g = (g : Perm (V2 d))⁻¹ t := by
      apply B_nondeg
      intro r
      have h1 := hstep r
      rw [hQ0t, add_zero] at h1
      have h2 : stdSympF2 d r ((g : Perm (V2 d))⁻¹ t) = stdSympF2 d ((g : Perm (V2 d))⁻¹ t) r :=
        B_comm _ _
      rw [h2] at h1
      exact z2_add_cancel _ _ h1
    calc t = (g : Perm (V2 d)) ((g : Perm (V2 d))⁻¹ t) := (perm_apply_inv_self _ _).symm
      _ = (g : Perm (V2 d)) (sympShift g) := by rw [hlin]
      _ = sympShift g⁻¹ := (sympShift_inv g).symm
  -- both `a` and `ω(g)` act on the coordinates in the same way
  have hcoord : ∀ x, omegaZ hd hε (ι (a x)) =
      (g : Perm (V2 d)) (omegaZ hd hε (ι x)) + sympShift g⁻¹ := by
    intro x
    have h1 : omegaZ hd hε (ι (a x)) = (g : Perm (V2 d)) (omegaZ hd hε (ι x)) + t :=
      haff x
    rw [h1, ht]
  have hperm : ι.permCongr a = omegaAct d ε g := by
    ext Q
    apply (omegaZ hd hε).injective
    apply Subtype.ext
    have h1 : ((omegaZ hd hε ((ι.permCongr a) Q) : ZS d (cEps ε)) : V2 d) =
        (g : Perm (V2 d)) ((omegaZ hd hε Q : ZS d (cEps ε)) : V2 d) + sympShift g⁻¹ := by
      rw [Equiv.permCongr_apply]
      simpa using hcoord (ι.symm Q)
    rw [h1, omegaAct_affine_shift hd hε g Q]
  have hmem : ι.permCongr a ∈ Sp2dOmega d ε := by
    rw [hperm, ← range_omegaAct]
    exact ⟨g, rfl⟩
  have hfin : ι.symm.permCongr (ι.permCongr a) = a := by
    ext x
    simp [Equiv.permCongr_apply]
  have := (mem_tr (ι := ι)).1 (hG ▸ hmem)
  rwa [hfin] at this

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.Geometry.QGen2

/-!
# Family (Q): the pair-class involutions generate `G`

`qGens_generate`: for `d ≥ 4`, `ι : Fin n ≃ Ω^ε` with `tr ι G = Sp2dOmega d ε`, and orbit data of `G` on
`3`- and `4`-tuples, `genGroup (qGens outT3 outT4) = G` (under `SymplecticTransvectionsGenerate`).
Every nonzero `u ∈ V2 d` is a difference `R x + R y` of two coordinates (`exists_one`), so
`qGens` contains every label permutation `gv u` of a transvection.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d n : ℕ} {ε : ℤ}

theorem transvP_zero : transvP (d := d) 0 = 1 := Equiv.ext fun x => by
  rw [transvP_apply, B_zero_left, zero_smul, add_zero]; rfl

theorem mem_qGens_iff {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}
    {g : Perm (Fin n)} : g ∈ qGens outT3 outT4 ↔ ∃ x y : Fin n, x < y ∧ g = qGen outT3 outT4 x y := by
  simp only [qGens, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, y, h⟩
    by_cases hxy : x < y
    · rw [if_pos hxy] at h
      exact ⟨x, y, hxy, (Option.some.inj h).symm⟩
    · rw [if_neg hxy] at h
      exact absurd h (by simp)
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨x, y, by rw [if_pos hxy]⟩

section

variable (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
  (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) {G : Subgroup (Perm (Fin n))}
  (hG : tr ι G = Sp2dOmega d ε) {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))} (h3 : TupOK G 3 outT3) (h4 : TupOK G 4 outT4)

include hd hG h3 h4 in
theorem qGen_eq_gv {x y : Fin n} (hxy : x ≠ y) :
    qGen outT3 outT4 x y = gv ι (Rv (by omega) hε ι x + Rv (by omega) hε ι y) := by
  unfold qGen
  have : qPartner outT3 outT4 x y =
      ⇑(gv ι (Rv (show 1 ≤ d by omega) hε ι x + Rv (show 1 ≤ d by omega) hε ι y)) :=
    funext fun z => qPartner_eq hd (by omega) hε ι hG h3 h4 hxy z
  rw [this]
  exact Equiv.ext fun z => permOfFun_apply (Equiv.injective _) z

include hd hε hG h3 h4 in
theorem qGens_le : genGroup (qGens outT3 outT4) ≤ G := by
  unfold genGroup
  rw [Subgroup.closure_le]
  intro g hg
  obtain ⟨x, y, hxy, rfl⟩ := mem_qGens_iff.1 hg
  rw [qGen_eq_gv hd hε ι hG h3 h4 hxy.ne]
  exact gv_mem ι hG _

include hd hε hG h3 h4 in
theorem gv_mem_closure {v : V2 d} (hv : v ≠ 0) : gv ι v ∈ genGroup (qGens outT3 outT4) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a, ha0, ha1⟩ := exists_one (by omega : 2 ≤ d) hv (cEps ε) (Q0 d v)
  have hb0 : Q0 d (a + v) = cEps ε := by
    rw [Q0_polar, ha0, B_comm a v, ha1]
    generalize cEps ε = c
    generalize Q0 d v = q
    revert c q
    decide
  set x : Fin n := ι.symm ((omegaZ hd1 hε).symm ⟨a, ha0⟩) with hx
  set y : Fin n := ι.symm ((omegaZ hd1 hε).symm ⟨a + v, hb0⟩) with hy
  have hRx : Rv hd1 hε ι x = a := by simp [Rv, hx]
  have hRy : Rv hd1 hε ι y = a + v := by simp [Rv, hy]
  have hsum : Rv hd1 hε ι x + Rv hd1 hε ι y = v := by
    rw [hRx, hRy, ← add_assoc, add_self_V2, zero_add]
  have hxy : x ≠ y := fun h => hv (by rw [← hsum, h]; exact add_self_V2 _)
  have hmem : ∀ {p q : Fin n}, p < q → qGen outT3 outT4 p q ∈ genGroup (qGens outT3 outT4) :=
    fun hpq => Subgroup.subset_closure (mem_qGens_iff.2 ⟨_, _, hpq, rfl⟩)
  rcases lt_or_gt_of_ne hxy with h | h
  · have := hmem h
    rwa [qGen_eq_gv hd hε ι hG h3 h4 hxy, hsum] at this
  · have := hmem h
    rwa [qGen_eq_gv hd hε ι hG h3 h4 hxy.symm, add_comm, hsum] at this

include hd hε hG h3 h4 in
theorem qGens_generate (hSG : SymplecticTransvectionsGenerate) :
    genGroup (qGens outT3 outT4) = G := by
  have hd1 : 1 ≤ d := by omega
  refine le_antisymm (qGens_le hd hε ι hG h3 h4) fun g hg => ?_
  have hmem : ι.permCongr g ∈ Sp2dOmega d ε := hG ▸ permCongr_mem_tr hg
  rw [← range_omegaAct] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have hgγ : g = permCongrHom ι.symm (omegaAct d ε γ) := by
    show g = ι.symm.permCongr (omegaAct d ε γ)
    rw [hγ]
    exact Equiv.ext fun x => by simp [Equiv.permCongr_apply]
  have hcl := sympPerms_le_closure hSG γ.2
  have key : ∀ (p : Perm (V2 d)) (hp : p ∈ Subgroup.closure (Set.range (transvP (d := d)))),
      ∃ h : p ∈ sympPerms d,
        permCongrHom ι.symm (omegaAct d ε ⟨p, h⟩) ∈ genGroup (qGens outT3 outT4) := by
    intro p hp
    induction hp using Subgroup.closure_induction with
    | mem p hp =>
      obtain ⟨v, rfl⟩ := hp
      refine ⟨transvP_mem v, ?_⟩
      by_cases hv : v = 0
      · subst hv
        have : (⟨transvP 0, transvP_mem 0⟩ : sympPerms d) = 1 := Subtype.ext transvP_zero
        rw [this, map_one, map_one]
        exact Subgroup.one_mem _
      · exact gv_mem_closure hd hε ι hG h3 h4 hv
    | one => exact ⟨Subgroup.one_mem _, by
        have : (⟨1, Subgroup.one_mem _⟩ : sympPerms d) = 1 := rfl
        rw [this, map_one, map_one]; exact Subgroup.one_mem _⟩
    | mul p q _ _ hp hq =>
      obtain ⟨hp', hp''⟩ := hp
      obtain ⟨hq', hq''⟩ := hq
      refine ⟨Subgroup.mul_mem _ hp' hq', ?_⟩
      have : (⟨p * q, Subgroup.mul_mem _ hp' hq'⟩ : sympPerms d) = ⟨p, hp'⟩ * ⟨q, hq'⟩ := rfl
      rw [this, map_mul, map_mul]
      exact Subgroup.mul_mem _ hp'' hq''
    | inv p _ hp =>
      obtain ⟨hp', hp''⟩ := hp
      refine ⟨Subgroup.inv_mem _ hp', ?_⟩
      have : (⟨p⁻¹, Subgroup.inv_mem _ hp'⟩ : sympPerms d) = ⟨p, hp'⟩⁻¹ := rfl
      rw [this, map_inv, map_inv]
      exact Subgroup.inv_mem _ hp''
  obtain ⟨h, hh⟩ := key γ.1 hcl
  rw [hgγ]
  have : (⟨γ.1, h⟩ : sympPerms d) = γ := Subtype.ext rfl
  rwa [this] at hh

end

end GaloisGroups.E2E.Geometry
import GaloisGroups.E2E.Geometry.QTransv
import GaloisGroups.E2E.Geometry.Y2Comp1

/-!
# Family (Q): completions are the zero-sum blocks

Setting: `d ≥ 4`, `ι : Fin n ≃ Ω^ε`, `tr ι G = Sp2dOmega d ε`. `Rv x`: the coordinate `r` of the label `x`.
* `R_affine`: every `g ∈ G` acts on the coordinates by `r ↦ γ r + s`;
* `gv v`: the label permutation of the transvection `T_v`, `R (gv v x) = R x + (Q_{R x}(v) + 1) v`;
* `isComplG_iff_sum`: for distinct labels, `G_{xyz}` fixes `w` iff `R w = R x + R y + R z`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d n : ℕ} {ε : ℤ}

/-- The coordinate of the label `x`. -/
noncomputable def Rv (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε)
    (x : Fin n) : V2 d := ((omegaZ hd1 hε (ι x) : ZS d (cEps ε)) : V2 d)

section

variable (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε)

theorem Rv_inj {x y : Fin n} (h : Rv hd1 hε ι x = Rv hd1 hε ι y) : x = y := by
  apply ι.injective
  apply (omegaZ hd1 hε).injective
  exact Subtype.ext h

theorem Q0_Rv (x : Fin n) : Q0 d (Rv hd1 hε ι x) = cEps ε := (omegaZ hd1 hε (ι x)).2

variable {G : Subgroup (Perm (Fin n))} (hG : tr ι G = Sp2dOmega d ε)

include hG in
theorem R_affine {g : Perm (Fin n)} (hg : g ∈ G) :
    ∃ (γ : sympPerms d) (s : V2 d), ∀ x, Rv hd1 hε ι (g x) = (γ : Perm (V2 d)) (Rv hd1 hε ι x) + s := by
  have hmem : ι.permCongr g ∈ Sp2dOmega d ε := hG ▸ permCongr_mem_tr hg
  rw [← range_omegaAct] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  obtain ⟨s, hs⟩ := omegaAct_affine hd1 hε (ε := ε) γ
  refine ⟨γ, s, fun x => ?_⟩
  have h1 : omegaAct d ε γ (ι x) = ι (g x) := by
    rw [hγ]; simp [Equiv.permCongr_apply]
  have := hs (ι x)
  rw [h1] at this
  exact this

/-- The label permutation of the transvection `T_v`. -/
noncomputable def gv (v : V2 d) : Perm (Fin n) :=
  ι.symm.permCongr (omegaAct d ε ⟨transvP v, transvP_mem v⟩)

include hG in
theorem gv_mem (v : V2 d) : gv ι v ∈ G := by
  have : omegaAct d ε ⟨transvP v, transvP_mem v⟩ ∈ tr ι G := by
    rw [hG, ← range_omegaAct]; exact ⟨_, rfl⟩
  exact mem_tr.1 this

theorem Rv_gv (v : V2 d) (x : Fin n) :
    Rv hd1 hε ι (gv ι v x) =
      Rv hd1 hε ι x + (Q0 d v + stdSympF2 d (Rv hd1 hε ι x) v + 1) • v := by
  have h1 : ι (gv ι v x) = omegaAct d ε ⟨transvP v, transvP_mem v⟩ (ι x) := by
    simp [gv, Equiv.permCongr_apply]
  have h2 : ι x = (omegaZ hd1 hε).symm (omegaZ hd1 hε (ι x)) := (Equiv.symm_apply_apply _ _).symm
  unfold Rv
  rw [h1]
  conv_lhs => rw [h2]
  exact omegaZ_transv hd1 hε v (omegaZ hd1 hε (ι x))

end

end GaloisGroups.E2E.Geometry

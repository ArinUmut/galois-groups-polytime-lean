import GaloisGroups.E2E.Geometry.QCstar

/-!
# Proposition 4.8, family (Q) (`C_* = ∅`)

`recogQ G d ε`: a bijection `ι' : Ω ≃ Ω^ε` such that `G` maps the preimages of the blocks to
preimages of blocks (the blocks of `Ω^ε` are the zero-sum `4`-sets, `QBlocks`); output
`ι'⁻¹ Sp_{2d}(2) ι'`, both as `S` and as `A`.

`recogQ_correct`: in family (Q) the output is `(G, G)`. The true coordinates qualify, since
`Sp_{2d}(2)` acts on the coordinates by affine maps (`omegaAct_affine`) and so preserves the blocks
(`Sp2dOmega_blocks`). For any qualifying `ι'`, `ι' G ι'⁻¹` maps blocks to blocks, hence lies in
`Sp_{2d}(2)` (`mem_Sp2dOmega_of_blocks`, the union–find argument), and has the same order; so it is
`Sp_{2d}(2)`. This is the paper's verification "`G ≤ Sp(V, B)` acting on `Ω^ε`, hence `G = Sp_{2d}(2)`
by order", with faithfulness of the action contained in `|G| = |Sp2dOmega d ε|`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {d : ℕ}

/-- In coordinates, `g ∈ Sp(V, B)` acts on `Ω^ε` by `r ↦ g r + s`. -/
theorem omegaAct_affine (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (g : sympPerms d) :
    ∃ s : V2 d, ∀ Q : OmegaEps (stdSympF2 d) d ε,
      ((omegaZ hd hε (omegaAct d ε g Q) : ZS d (cEps ε)) : V2 d) =
        (g : Perm (V2 d)) (omegaZ hd hε Q) + s := by
  set e := omegaZ hd hε
  have hpol : ∀ x y, Q0 d ((g : Perm (V2 d))⁻¹ (x + y)) =
      Q0 d ((g : Perm (V2 d))⁻¹ x) + Q0 d ((g : Perm (V2 d))⁻¹ y) + stdSympF2 d x y := by
    intro x y
    rw [((sympPerms d).inv_mem g.2).1, Q0_polar, sympPerms_inv_B g.2]
  obtain ⟨s, hs⟩ := formOf_surjective (d := d)
    ⟨fun x => Q0 d ((g : Perm (V2 d))⁻¹ x), hpol⟩
  refine ⟨s, fun Q => ?_⟩
  have hQ : Q = e.symm (e Q) := (e.symm_apply_apply Q).symm
  have key : omegaAct d ε g Q = e.symm ⟨(g : Perm (V2 d)) (e Q) + s, by
      have h := (omegaAct d ε g Q).2
      have hf : (omegaAct d ε g Q).1 = formOf ((g : Perm (V2 d)) (e Q) + s) := by
        apply Subtype.ext; funext x
        rw [omegaAct_apply]
        conv_lhs => rw [hQ]
        rw [omegaZ_symm_apply, formOf_apply]
        have h1 : Q0 d ((g : Perm (V2 d))⁻¹ x) = Q0 d x + stdSympF2 d s x := by
          have := congrArg (fun q : QFormsOver (stdSympF2 d) => q.1 x) hs
          simpa [formOf_apply] using this.symm
        have h2 : stdSympF2 d (e Q) ((g : Perm (V2 d))⁻¹ x) =
            stdSympF2 d ((g : Perm (V2 d)) (e Q)) x := by
          rw [← g.2.2 (e Q) ((g : Perm (V2 d))⁻¹ x), perm_apply_inv_self]
        rw [h1, h2, B_add_left, add_assoc, add_comm (stdSympF2 d s x)]
      rw [hf] at h
      exact (mem_omega_iff hd hε _).1 h⟩ := by
    apply Subtype.ext; apply Subtype.ext; funext x
    rw [omegaZ_symm_apply, omegaAct_apply]
    conv_lhs => rw [hQ]
    rw [omegaZ_symm_apply]
    have h1 : Q0 d ((g : Perm (V2 d))⁻¹ x) = Q0 d x + stdSympF2 d s x := by
      have := congrArg (fun q : QFormsOver (stdSympF2 d) => q.1 x) hs
      simpa [formOf_apply] using this.symm
    have h2 : stdSympF2 d (e Q) ((g : Perm (V2 d))⁻¹ x) =
        stdSympF2 d ((g : Perm (V2 d)) (e Q)) x := by
      rw [← g.2.2 (e Q) ((g : Perm (V2 d))⁻¹ x), perm_apply_inv_self]
    rw [h1, h2, B_add_left, add_assoc, add_comm (stdSympF2 d s x)]
  rw [key, Equiv.apply_symm_apply]

open Classical in
/-- `Sp_{2d}(2)` maps blocks to blocks. -/
theorem Sp2dOmega_blocks (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {π : Perm (OmegaEps (stdSympF2 d) d ε)}
    (hπ : π ∈ Sp2dOmega d ε) : ∀ s ∈ QBlocks hd hε, s.map π.toEmbedding ∈ QBlocks hd hε := by
  rw [← range_omegaAct] at hπ
  obtain ⟨g, rfl⟩ := hπ
  obtain ⟨t, ht⟩ := omegaAct_affine hd hε (ε := ε) g
  rintro s ⟨hc, hs⟩
  refine ⟨by rw [Finset.card_map, hc], ?_⟩
  rw [Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, ht]
  rw [Finset.sum_add_distrib, Finset.sum_const, hc]
  have hadd := g.2.1
  have hsum : ∑ Q ∈ s, (g : Perm (V2 d)) (omegaZ hd hε Q) =
      (g : Perm (V2 d)) (∑ Q ∈ s, (omegaZ hd hε Q : V2 d)) := by
    exact (map_sum (AddMonoidHom.mk' (g : Perm (V2 d)) hadd)
      (fun Q => (omegaZ hd hε Q : V2 d)) s).symm
  rw [hsum, hs, map_zero_of_add hadd, zero_add]
  rw [show (4 : ℕ) • t = (t + t) + (t + t) by rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul],
    add_self_V2]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- `G` maps preimages of blocks under `ι'` to preimages of blocks. -/
def BlocksInv (G : Subgroup (Perm Ω)) (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ι' : Ω ≃ OmegaEps (stdSympF2 d) d ε) : Prop :=
  ∀ g ∈ G, ∀ s ∈ QBlocks hd hε, s.map (ι'.permCongr g).toEmbedding ∈ QBlocks hd hε

open Classical in
/-- **The recognition for (Q).** -/
noncomputable def recogQ (G : Subgroup (Perm Ω)) (d : ℕ) (ε : ℤ) :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if hd : 3 ≤ d then
    if hε : ε = 1 ∨ ε = -1 then
      if h1 : ∃ ι' : Ω ≃ OmegaEps (stdSympF2 d) d ε, BlocksInv G (by omega) hε ι' then
        some (tr h1.choose.symm (Sp2dOmega d ε), tr h1.choose.symm (Sp2dOmega d ε))
      else none
    else none
  else none

/-- **Proposition 4.8, family (Q)**: the recognition returns `(G, G)`. -/
theorem recogQ_correct {G : Subgroup (Perm Ω)} (hd : 3 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ι : Ω ≃ OmegaEps (stdSympF2 d) d ε) (hG : tr ι G = Sp2dOmega d ε) :
    recogQ G d ε = some (G, G) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have h1 : ∃ ι' : Ω ≃ OmegaEps (stdSympF2 d) d ε, BlocksInv G hd1 hε ι' :=
    ⟨ι, fun g hg => Sp2dOmega_blocks hd1 hε (hG ▸ permCongr_mem_tr hg)⟩
  set ι' := h1.choose
  have hι' := h1.choose_spec
  -- `ι' G ι'⁻¹ ≤ Sp_{2d}(2)` and the orders agree
  have hle : tr ι' G ≤ Sp2dOmega d ε := by
    intro π hπ
    obtain ⟨g, hg, hgπ⟩ := exists_of_mem_tr hπ
    have hπg : π = ι'.permCongr g := Equiv.ext fun Q => by
      obtain ⟨x, rfl⟩ := ι'.surjective Q
      rw [hgπ]; simp
    rw [hπg]
    exact mem_Sp2dOmega_of_blocks hd hε (hι' g hg)
  have hcard : Nat.card (Sp2dOmega d ε) ≤ Nat.card (tr ι' G) := by
    rw [card_tr, ← hG, card_tr]
  have heq : tr ι' G = Sp2dOmega d ε := Subgroup.eq_of_le_of_card_ge hle hcard
  have hout : tr ι'.symm (Sp2dOmega d ε) = G := by rw [← heq, tr_symm_tr]
  unfold recogQ
  rw [dif_pos hd, dif_pos hε, dif_pos h1]
  exact congrArg some (Prod.ext hout hout)

end GaloisGroups.E2E.Geometry

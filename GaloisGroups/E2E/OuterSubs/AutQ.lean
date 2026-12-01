import GaloisGroups.E2E.OuterSubs.AutY2
import GaloisGroups.E2E.Geometry.QCompl2
import GaloisGroups.E2E.Geometry.QBranch

/-!
# (D), family (Q)

The blocks `QBlocks` of `Ω^ε` are the zero-sum `4`-subsets. A permutation of the orbit partition of
`4`-tuples preserves the completion `4`-sets `CompSets G` (`compSets_map_iff` of `AutY2.lean`), and
`isComplG_iff_sum` (`Geometry/QCompl2.lean`) identifies, for `4 ≤ d`, `IsComplG G x y z w` with the
zero-sum condition `R w = R x + R y + R z` on the coordinates `R = ωZ ∘ ψ`. Hence the blocks are
carried to blocks, and `mem_Sp2dOmega_of_blocks` finishes.

`isComplG_iff_sum` is stated in the repository under `4 ≤ d`; its proof uses `exists_three`
(`Geometry/QThree.lean`), a count of the solutions of `Q₀ a = c` together with three linear
conditions `B (vᵢ, a) = κᵢ`, which needs `d ≥ 4`. For `d = 3` the proposition `QComplThree` below is
exactly that step, and `autQ` takes it as a hypothesis.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

variable {d n : ℕ} {ε : ℤ}

/-- The zero-sum condition of `QBlocks`, written with the labels. -/
theorem sum_map_eq (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε} {a b c e : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ∑ Q ∈ ({a, b, c, e} : Finset (Fin n)).map ι.toEmbedding,
        ((omegaZ hd1 hε Q : ZS d (cEps ε)) : V2 d) =
      Rv hd1 hε ι a + Rv hd1 hε ι b + Rv hd1 hε ι c + Rv hd1 hε ι e := by
  classical
  have hne : ∀ {u v : Fin n}, u ≠ v → ι u ≠ ι v := fun huv => ι.injective.ne huv
  have hmap : ({a, b, c, e} : Finset (Fin n)).map ι.toEmbedding = {ι a, ι b, ι c, ι e} := by
    simp [Finset.map_insert, Finset.map_singleton]
  rw [hmap]
  have h := (sum_four (fun Q : OmegaEps (stdSympF2 d) d ε =>
    ((omegaZ hd1 hε Q : ZS d (cEps ε)) : V2 d))
    (hne hab) (hne hac) (hne hae) (hne hbc) (hne hbe) (hne hce)).2
  rw [h]
  rfl

/-- **`CompSets` are the zero-sum `4`-sets**, given the completion characterisation. -/
theorem compSets_iff_blocks (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε)
    (hcompl : ∀ {x y z w : Fin n}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (IsComplG G x y z w ↔ Rv hd1 hε ι w =
        Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z))
    (s : Finset (Fin n)) :
    s ∈ CompSets G ↔ s.map ι.toEmbedding ∈ QBlocks hd1 hε := by
  classical
  constructor
  · rintro ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, rfl, hc⟩
    have hsum := (hcompl hxy hxz hxw hyz hyw hzw).1 hc
    have hcard : ({x, y, z, w} : Finset (Fin n)).card = 4 :=
      (sum_four (fun _ => ()) hxy hxz hxw hyz hyw hzw).1
    refine ⟨by rw [Finset.card_map]; exact hcard, ?_⟩
    rw [sum_map_eq hd1 hε hxy hxz hxw hyz hyw hzw]
    calc Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z + Rv hd1 hε ι w
        = (Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z) +
          (Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z) := by rw [hsum]
      _ = 0 := add_self_V2 _
  · rintro ⟨hcard, hsum0⟩
    have hcard' : s.card = 4 := by
      rw [← Finset.card_map (f := ι.toEmbedding)]
      exact hcard
    obtain ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl⟩ := card_eq_four hcard'
    have hsum : Rv hd1 hε ι a + Rv hd1 hε ι b + Rv hd1 hε ι c + Rv hd1 hε ι e = 0 :=
      (sum_map_eq hd1 hε hab hac hae hbc hbe hce).symm.trans hsum0
    have hsum' : (Rv hd1 hε ι a + Rv hd1 hε ι b + Rv hd1 hε ι c) + Rv hd1 hε ι e = 0 := by
      rw [← hsum]
    have he : Rv hd1 hε ι e = Rv hd1 hε ι a + Rv hd1 hε ι b + Rv hd1 hε ι c :=
      (eq_of_add_eq_zero_V2 hsum').symm
    exact ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, rfl,
      (hcompl hab hac hae hbc hbe hce).2 he⟩

/-- **Blocks are carried to blocks** (given the completion characterisation). -/
theorem blocks_map (hd : 3 ≤ d) (hd1 : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε)
    (hcompl : ∀ {x y z w : Fin n}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (IsComplG G x y z w ↔ Rv hd1 hε ι w =
        Rv hd1 hε ι x + Rv hd1 hε ι y + Rv hd1 hε ι z))
    {a : Perm (Fin n)} (h4 : PreservesTupleOrbits 4 G a)
    {s : Finset (OmegaEps (stdSympF2 d) d ε)} (hs : s ∈ QBlocks hd1 hε) :
    s.map (ι.permCongr a).toEmbedding ∈ QBlocks hd1 hε := by
  classical
  have h4' : PreservesTupleOrbits' 4 G a := (preservesTupleOrbits_iff 4 G a).1 h4
  have h1 : s.map ι.symm.toEmbedding ∈ CompSets G := by
    rw [compSets_iff_blocks hd1 hε hG hcompl]
    rwa [map_symm_map_equiv']
  have h2 : (s.map ι.symm.toEmbedding).map a.toEmbedding ∈ CompSets G :=
    (compSets_map_iff h4' (s.map ι.symm.toEmbedding)).2 h1
  have h3 : ((s.map ι.symm.toEmbedding).map a.toEmbedding).map ι.toEmbedding ∈
      QBlocks hd1 hε :=
    (compSets_iff_blocks hd1 hε hG hcompl _).1 h2
  have hcomp : ((s.map ι.symm.toEmbedding).map a.toEmbedding).map ι.toEmbedding =
      s.map (ι.permCongr a).toEmbedding := by
    rw [Finset.map_map, Finset.map_map]
    rfl
  rwa [hcomp] at h3

/-- The missing completion characterisation for family (Q) in dimension `3` (see the module
docstring): `isComplG_iff_sum` of `Geometry/QCompl2.lean` with `3 ≤ d` instead of `4 ≤ d`. -/
def QComplThree : Prop :=
  ∀ (d : ℕ) (ε : ℤ) (n : ℕ) (hd : 3 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (G : Subgroup (Perm (Fin n))) (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε),
    tr ι G = Sp2dOmega d ε →
    ∀ {x y z w : Fin n}, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      (IsComplG G x y z w ↔ Rv (by omega : 1 ≤ d) hε ι w =
        Rv (by omega : 1 ≤ d) hε ι x + Rv (by omega : 1 ≤ d) hε ι y +
        Rv (by omega : 1 ≤ d) hε ι z)

/-- **(D), family (Q), for `4 ≤ d`.** -/
theorem mem_Sp2dOmega_of_tupleOrbits (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {G : Subgroup (Perm (Fin n))} {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε) {a : Perm (Fin n)}
    (h4 : PreservesTupleOrbits 4 G a) : ι.permCongr a ∈ Sp2dOmega d ε :=
  mem_Sp2dOmega_of_blocks (by omega) hε
    (fun s hs => blocks_map (by omega) (by omega) hε hG
      (fun {x y z w} hxy hxz hxw hyz hyw hzw =>
        isComplG_iff_sum hd (by omega) hε ι hG hxy hxz hxw hyz hyw hzw) h4 hs)

/-- **(D), family (Q).** -/
theorem autQ (hQ3 : QComplThree) (hWQ : WittQuadraticChar2) : AutQ hWQ := by
  intro d ε n hd hε G ψ hG a h3 h4
  classical
  have hd1 : 1 ≤ d := by omega
  rcases Nat.lt_or_ge d 4 with hlt | hge
  · exact mem_Sp2dOmega_of_blocks (by omega) hε (fun s hs => blocks_map (by omega) hd1 hε hG
      (fun {x y z w} hxy hxz hxw hyz hyw hzw =>
        hQ3 d ε n (by omega) hε G ψ hG hxy hxz hxw hyz hyw hzw) h4 hs)
  · exact mem_Sp2dOmega_of_tupleOrbits hge hε hG h4

end GaloisGroups.E2E.OuterSubs

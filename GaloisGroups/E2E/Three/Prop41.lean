import Mathlib
import GaloisGroups.E2E.Three.Hering

/-!
# Proposition 4.1

**Proposition 4.1** (CFSG). Let `G` be a `3`-transitive group of degree `n > 24` with `A_n ≰ G`. Then
either `n = 2^d` and `G = AGL_d(2)`, or `n = q + 1` and `PSL_2(q) ≤ G ≤ PΓL_2(q)`; in the second case
`|G| ≤ n⁴`.

* `affine_case`: the affine case, from `affine_coords`, `not_two_trans_odd` (`p` odd) and
  `GL_le_of_hering` (`p = 2`, Hering's theorem).
* `almostSimple_case`: the almost simple case, from the list `ThreeTransitiveAlmostSimple` and the
  order bound `|PΓL_2(q)| ≤ (q+1)q(q-1)e` (WP-5, `card_PGammaL_two_le`).
* `prop41`: the proposition, from Burnside's theorem (`BurnsideTwoTransitive`).
-/

namespace GaloisGroups.E2E

open Equiv MulAction

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

omit [DecidableEq Ω] in
/-- **Proposition 4.1, affine case.** A `3`-transitive group of affine type of degree `n > 24` is
`AGL_d(2)` for some identification of the points with `𝔽₂^d`, `n = 2^d`. -/
theorem affine_case (hH : HeringEven) (G : Subgroup (Perm Ω)) (h3 : IsMultiplyPretransitive G Ω 3)
    (hn : 24 < Fintype.card Ω) (haff : IsAffineType G) :
    ∃ d : ℕ, Fintype.card Ω = 2 ^ d ∧ ∃ ι : Ω ≃ (Fin d → ZMod 2),
      G.map (permCongrHom ι).toMonoidHom = AGL (ZMod 2) (Fin d → ZMod 2) := by
  classical
  obtain ⟨N, hNG, hnN, hreg, hcomm, p, hp, hexp⟩ := haff
  haveI := Fact.mk hp
  obtain ⟨ω₀⟩ : Nonempty Ω := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨m, ι, hι0, htr, htr', hlin⟩ := affine_coords p hNG hnN hreg hcomm hexp ω₀
  have hcard : Fintype.card Ω = p ^ m := by
    rw [Fintype.card_congr ι, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  let Gs : Subgroup (Perm Ω) := G ⊓ stabilizer (Perm Ω) ω₀
  let G₀ : Subgroup (Perm (Fin m → ZMod p)) := Gs.map (permCongrHom ι).toMonoidHom
  have hmemG₀ : ∀ g ∈ G, g ω₀ = ω₀ → permCongrHom ι g ∈ G₀ := fun g hg hgω =>
    ⟨g, ⟨hg, mem_stabilizer_iff.2 hgω⟩, rfl⟩
  have hG₀lin : ∀ π ∈ G₀, ∃ L : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p),
      π = linearToPerm _ _ L := by
    rintro _ ⟨g, ⟨hg, hgω⟩, rfl⟩
    obtain ⟨L, hL⟩ := hlin g hg (mem_stabilizer_iff.1 hgω)
    exact ⟨L, Equiv.ext fun v => hL v⟩
  have hne0 : ∀ v, v ≠ 0 → ι.symm v ≠ ω₀ := fun v hv h =>
    hv (by rw [← hι0, ← h, Equiv.apply_symm_apply])
  have hinj : ∀ v w, v ≠ w → ι.symm v ≠ ι.symm w := fun v w h e => h (ι.symm.injective e)
  have h2 : TwoTransNZ G₀ := by
    intro v w v' w' hv hw hv' hw' hvw hvw'
    obtain ⟨g, hg, hg0, hg1, hg2⟩ := three_trans_apply h3 (hne0 v hv).symm (hinj v w hvw)
      (hne0 w hw).symm (hne0 v' hv').symm (hinj v' w' hvw') (hne0 w' hw').symm
    refine ⟨_, hmemG₀ g hg hg0, ?_, ?_⟩
    · change ι (g (ι.symm v)) = v'
      rw [hg1, Equiv.apply_symm_apply]
    · change ι (g (ι.symm w)) = w'
      rw [hg2, Equiv.apply_symm_apply]
  have h1 : ∀ v w : Fin m → ZMod p, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w := by
    intro v w hv hw
    have h2t := two_of_three h3 (by rw [Nat.card_eq_fintype_card]; omega)
    obtain ⟨g, hg, hg0, hg1⟩ := two_trans_apply h2t (hne0 v hv).symm (hne0 w hw).symm
    refine ⟨_, hmemG₀ g hg hg0, ?_⟩
    change ι (g (ι.symm v)) = w
    rw [hg1, Equiv.apply_symm_apply]
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have hm : 5 ≤ m := by
      by_contra h
      have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hle : G₀ ≤ GLV (ZMod 2) (Fin m → ZMod 2) := fun π hπ => by
      obtain ⟨L, rfl⟩ := hG₀lin π hπ
      exact ⟨L, rfl⟩
    have hGL := GL_le_of_hering hH hm G₀ hle h1 h2
    refine ⟨m, hcard, ι, map_eq_AGL_of hNG hreg htr htr' hlin fun L => ?_⟩
    obtain ⟨g, ⟨hg, -⟩, hgL⟩ := hGL ⟨L, rfl⟩
    exact ⟨g, hg, fun v => congrArg (fun π : Perm (Fin m → ZMod 2) => π v) hgL⟩
  · exfalso
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hodd
    refine not_two_trans_odd hp2 (by rw [← Fintype.card_congr ι]; omega) G₀
      (fun g hg v => ?_) h2
    obtain ⟨L, rfl⟩ := hG₀lin g hg
    exact map_neg L v

/-- **Proposition 4.1, almost simple case.** -/
theorem almostSimple_case (h3AS : ThreeTransitiveAlmostSimple) (G : Subgroup (Perm Ω))
    (h3 : IsMultiplyPretransitive G Ω 3) (hAS : IsAlmostSimple G) (hg : ¬ IsGiant G)
    (hn : 24 < Fintype.card Ω) :
    (∃ (p : ℕ) (_ : Fact p.Prime) (e : ℕ), 1 ≤ e ∧ Fintype.card Ω = p ^ e + 1 ∧
      ∃ ι : Ω ≃ ℙ (GaloisField p e) (Fin 2 → GaloisField p e),
        PSL (GaloisField p e) (Fin 2 → GaloisField p e) ≤ G.map (permCongrHom ι).toMonoidHom ∧
        G.map (permCongrHom ι).toMonoidHom ≤ PGammaL (GaloisField p e) (Fin 2 → GaloisField p e)) ∧
    Nat.card G ≤ Fintype.card Ω ^ 4 := by
  obtain ⟨p, hp, e, he, ι, hPSL, hPΓL⟩ := h3AS Ω G h3 hAS hg hn
  letI : Fintype (GaloisField p e) := Fintype.ofFinite _
  have hq := fintype_card_galoisField p e (by omega)
  have hcardP : Nat.card (ℙ (GaloisField p e) (Fin 2 → GaloisField p e)) =
      Nat.card (GaloisField p e) + 1 :=
    Projectivization.card_of_finrank_two _ _ (Module.finrank_fin_fun _)
  have hcard : Fintype.card Ω = p ^ e + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, hcardP, Nat.card_eq_fintype_card, hq]
  refine ⟨⟨p, hp, e, he, hcard, ι, hPSL, hPΓL⟩, ?_⟩
  have h1 : Nat.card G = Nat.card (G.map (permCongrHom ι).toMonoidHom) :=
    (Subgroup.card_map_of_injective (permCongrHom ι).injective).symm
  have h2 := Subgroup.card_le_of_le hPΓL
  have h3' := card_PGammaL_two_le (GaloisField p e)
  rw [hq, card_ringAut_galoisField p (by omega)] at h3'
  have heq : e ≤ p ^ e := (Nat.lt_pow_self hp.out.one_lt).le
  calc Nat.card G ≤ (p ^ e + 1) * p ^ e * (p ^ e - 1) * e := h1 ▸ h2.trans h3'
    _ ≤ (p ^ e + 1) * (p ^ e + 1) * (p ^ e + 1) * (p ^ e + 1) := by
        gcongr <;> omega
    _ = Fintype.card Ω ^ 4 := by rw [hcard]; ring

/-- **Proposition 4.1** (CFSG): from Burnside's theorem, Hering's theorem (characteristic 2) and the
list of almost simple `3`-transitive groups. -/
theorem prop41 (hB : BurnsideTwoTransitive) (hH : HeringEven) (h3AS : ThreeTransitiveAlmostSimple)
    (G : Subgroup (Perm Ω)) (h3 : IsMultiplyPretransitive G Ω 3) (hn : 24 < Fintype.card Ω)
    (hg : ¬ IsGiant G) :
    (∃ d : ℕ, Fintype.card Ω = 2 ^ d ∧ ∃ ι : Ω ≃ (Fin d → ZMod 2),
      G.map (permCongrHom ι).toMonoidHom = AGL (ZMod 2) (Fin d → ZMod 2)) ∨
    ((∃ (p : ℕ) (_ : Fact p.Prime) (e : ℕ), 1 ≤ e ∧ Fintype.card Ω = p ^ e + 1 ∧
      ∃ ι : Ω ≃ ℙ (GaloisField p e) (Fin 2 → GaloisField p e),
        PSL (GaloisField p e) (Fin 2 → GaloisField p e) ≤ G.map (permCongrHom ι).toMonoidHom ∧
        G.map (permCongrHom ι).toMonoidHom ≤ PGammaL (GaloisField p e) (Fin 2 → GaloisField p e)) ∧
      Nat.card G ≤ Fintype.card Ω ^ 4) := by
  rcases hB Ω G (two_of_three h3 (by rw [Nat.card_eq_fintype_card]; omega)) with haff | has
  · exact Or.inl (affine_case hH G h3 hn haff)
  · exact Or.inr (almostSimple_case h3AS G h3 has hg hn)

end GaloisGroups.E2E

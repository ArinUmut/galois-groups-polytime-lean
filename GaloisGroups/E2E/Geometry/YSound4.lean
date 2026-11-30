import GaloisGroups.E2E.Geometry.YSound3

/-!
# Family (Y), q ≥ 3: soundness of the computed generators (step 4)

`compY_sound`: see `YSound3`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Finite K]
  {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem compY_sound (hSp : SpTransPairs) (hSG : SymplecticTransvectionsGenerate)
    (hout : OrbitOK G out) (hk : 2 ≤ k) (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (ι : Fin n ≃ (Fin (k + 2) → K)) (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    {T₀ : Finset (Fin n)} (hT : T₀.card = 3)
    (hind : indepB (lineB out) bs (k + 2) = true) (hchk : checkG (lineB out) bs (k := k) out T₀ = true) :
    genGroup (gensSY (lineB out) bs (k := k) (gramB (lineB out) bs (k := k) out T₀)
        (gramN (lineB out) bs (k := k) out T₀)) = tr ι.symm (ASp K B) ∧
    genGroup (gensAY (lineB out) bs (k := k) (gramB (lineB out) bs (k := k) out T₀)
        (gramN (lineB out) bs (k := k) out T₀)) = tr ι.symm (AGammaSp K B) := by
  have hA' : tr ι G ≤ AGammaL K (Fin (k + 2) → K) :=
    hA.trans (affineImage_mono _ _ (GammaSp_le_GammaL K B))
  have hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have hw := seq_aff_indep (lineB out) h3 hι bs ((indepB_iff _ _ _).1 hind) (k + 2) le_rfl
  obtain ⟨P⟩ := exists_coordPack (lineB out) bs h3 hι hw
  obtain ⟨-, hnz, hzr⟩ := checkG_unpack hchk
  set β := gramB (lineB out) bs (k := k) out T₀ with hβdef
  set βn := gramN (lineB out) bs (k := k) out T₀ with hβndef
  have hβ : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k) (β a) := gramB_base0 P.D out T₀
  have hβn : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k) (βn a) := gramN_base0 P.D out T₀
  have hneg : ∀ a, a < (k + 2) / 2 → P.σ (βn a) = - P.σ (β a) := fun a _ => gramN_neg P.D out T₀ a
  have hβ0 : ∀ a, a < (k + 2) / 2 → P.σ (β a) ≠ 0 := fun a ha h0 =>
    hnz a ha (P.D.inj _ _ (hβ a) (zP_base P.D) (by rw [h0, σ_zP P.D]))
  have hm : (k + 2) % 2 = 0 := by
    have := even_finrank hBa hBn
    rwa [Module.finrank_fin_fun] at this
  have hκ : ∀ x, kvE P x = sva P.σ (acoord (k := k) (lineB out) bs x) := fun x => rfl
  -- the zero set of the computed form
  have hz : ∀ x y, zrB out T₀ (affO bs) x y = true ↔
      Bg (fun a => P.σ (β a)) (kv P x) (kv P y) = 0 := by
    intro x y
    rw [hzr x y]
    have hbf := σ_bformC' P.D hβ hβn hneg (fun j => acoord_base P x j) (fun j => acoord_base P y j)
    constructor
    · intro h
      have := hbf.2
      rw [h, σ_zP P.D] at this
      exact this.symm
    · intro h
      exact P.D.inj _ _ hbf.1 (zP_base P.D) (by rw [hbf.2, σ_zP P.D]; exact h)
  have hg0 := gS_ne (k := k) hβ0
  have hB'a : (Bg (m := k + 2) (fun a => P.σ (β a))).IsAlt := Bg_isAlt _
  have hB'n : (Bg (m := k + 2) (fun a => P.σ (β a))).Nondegenerate := by
    rw [← Bg_gS (k := k) P.σ β]
    exact Bg_nondegenerate _ hm fun a _ => hg0 a
  have hB''a : (Btr P B).IsAlt := Btr_isAlt P hBa
  have hB''n : (Btr P B).Nondegenerate := Btr_nondegenerate P hBn
  have hinv : ∀ h ∈ Sp K (Fin (k + 2) → K) (Btr P B), ∀ u w,
      Bg (fun a => P.σ (β a)) u w = 0 → Bg (fun a => P.σ (β a)) (h u) (h w) = 0 := by
    intro h hh u w huw
    have hhA : h ∈ ASp K (Btr P B) := mem_affineImage_of_mem _ _ hh
    obtain ⟨g, hg, hgh⟩ := exists_of_mem_tr (ASp_le_trY P B hS hhA)
    have h0 : h 0 = 0 := GammaL_map_zero K _ (GLV_le_GammaL K _ (Sp_le_GLV K _ _ hh))
    have ho : kvE P (affO bs) = 0 := by
      rw [kvE_apply, kv_eq]
      simp only [sub_self, map_zero]
      funext j
      simp [vmap]
    have hgo : g (affO bs) = affO bs := by
      apply (kvE P).injective
      rw [← hgh, ho, h0]
    obtain ⟨x, rfl⟩ := (kvE P).surjective u
    obtain ⟨y, rfl⟩ := (kvE P).surjective w
    have hxy : zrB out T₀ (affO bs) x y = true := (hz x y).2 huw
    have hxy' := zrB_inv hout hT ι hι hA' hg (affO bs) x y hxy
    rw [hgo] at hxy'
    rw [hgh x, hgh y]
    exact (hz _ _).1 hxy'
  obtain ⟨c, hc, hcB⟩ := prop_of_inv hSp hB'a hB'n hB''a hB''n hinv
  have hBg : Bg (m := k + 2) (gS (k := k) P.σ β) = c • Btr P B := by rw [Bg_gS]; exact hcB
  refine ⟨?_, ?_⟩
  · rw [genGroup_gensSY P.D hβ hβn hneg hβ0 hm hκ hSG, hBg, ASp_smul _ hc]
    exact trY_ASp P B
  · rw [genGroup_gensAY P.D hβ hβn hneg hβ0 hm hκ hSG p, hBg, AGammaSp_smul _ hc]
    exact trY_AGammaSp P B

end GaloisGroups.E2E.Geometry
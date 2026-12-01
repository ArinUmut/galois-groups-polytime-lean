import GaloisGroups.E2E.OuterSubs.CoordYLine
import GaloisGroups.E2E.Geometry.YSound4
import GaloisGroups.E2E.Geometry.YAffine

/-!
# Family (Y): the reconstructed form is the transported symplectic form

`checkG` says that the relation `zrB out T₀ o` computed from the `3`-set orbit partition is the zero
set of the block form `Bg (σ ∘ gramB …)` in the computed affine coordinates (`zrB_iff_Bg_gramB`).
For a permutation group `ASp B ≤ ι G ι⁻¹ ≤ AΓSp B`, that zero set is `Sp(Btr)`-invariant, so
`prop_of_inv` makes `Bg (σ ∘ gramB …)` a nonzero multiple of the transported form `Btr P B`
(`Bg_gramB_eq_smul_Btr`). Consequently `zrB out T₀ o` is the orthogonality relation of the model form
`B` (`zrB_iff_model`), even when the candidate `T₀` is not the one produced by `zr_spec`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

variable {n k : ℕ} [NeZero n] {bs : ℕ → Fin n}
  {K : Type} [Field K] [Finite K] {G : Subgroup (Perm (Fin n))}
  {out : List (List (Finset (Fin n)))} {T₀ : Finset (Fin n)}
  {ι : Fin n ≃ (Fin (k + 2) → K)}

omit [Finite K] in
/-- **`zrB` is the zero set of the reconstructed block form.** -/
theorem zrB_iff_Bg_gramB (P : CoordPack (lineB out) bs (k := k) ι)
    (hchk : checkG (lineB out) bs (k := k) out T₀ = true) (x y : Fin n) :
    zrB out T₀ (affO bs) x y = true ↔
      Bg (fun a => P.σ (gramB (lineB out) bs (k := k) out T₀ a)) (kv P x) (kv P y) = 0 := by
  have hβ : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k)
      (gramB (lineB out) bs (k := k) out T₀ a) :=
    gramB_base0 P.D out T₀
  have hβn : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k)
      (gramN (lineB out) bs (k := k) out T₀ a) :=
    gramN_base0 P.D out T₀
  have hneg : ∀ a, a < (k + 2) / 2 →
      P.σ (gramN (lineB out) bs (k := k) out T₀ a) =
        - P.σ (gramB (lineB out) bs (k := k) out T₀ a) :=
    fun a _ => gramN_neg P.D out T₀ a
  obtain ⟨-, -, hzr⟩ := checkG_unpack hchk
  rw [hzr x y]
  obtain ⟨-, hbf⟩ := σ_bformC' P.D hβ hβn hneg
    (fun j => acoord_base P x j) (fun j => acoord_base P y j)
  constructor
  · intro h
    have h1 : P.σ (bformC (lineB out) bs
        (gramB (lineB out) bs (k := k) out T₀) (gramN (lineB out) bs (k := k) out T₀)
        (acoord (k := k) (lineB out) bs x) (acoord (k := k) (lineB out) bs y)) = 0 := by
      rw [h, σ_zP P.D]
    rw [hbf] at h1
    exact h1
  · intro h
    have hbase := (bformC_spec P.D (k := k) hβ hβn
      (fun j => acoord_base P x j) (fun j => acoord_base P y j)).1
    apply P.D.inj _ _ hbase (zP_base P.D)
    have h1 : P.σ (bformC (lineB out) bs
        (gramB (lineB out) bs (k := k) out T₀) (gramN (lineB out) bs (k := k) out T₀)
        (acoord (k := k) (lineB out) bs x) (acoord (k := k) (lineB out) bs y)) = 0 := by
      rw [hbf]
      exact h
    rw [h1, σ_zP P.D]

/-- **The reconstructed form is a nonzero multiple of the transported form.** -/
theorem Bg_gramB_eq_smul_Btr (P : CoordPack (lineB out) bs (k := k) ι)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (hSp : SpTransPairs) (hout : OrbitOK G out) (hT : T₀.card = 3)
    (hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι)
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    (hchk : checkG (lineB out) bs (k := k) out T₀ = true) :
    ∃ c : K, c ≠ 0 ∧
      Bg (fun a => P.σ (gramB (lineB out) bs (k := k) out T₀ a)) = c • Btr P B := by
  have hA' : tr ι G ≤ AGammaL K (Fin (k + 2) → K) :=
    hA.trans (affineImage_mono _ _ (GaloisGroups.E2E.Geometry.GammaSp_le_GammaL K B))
  obtain ⟨hm, hnz, -⟩ := checkG_unpack hchk
  set β : ℕ → FeN (lineB out) bs := gramB (lineB out) bs (k := k) out T₀ with hβdef
  have hβ : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k) (β a) := gramB_base0 P.D out T₀
  have hβn : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k)
      (gramN (lineB out) bs (k := k) out T₀ a) :=
    gramN_base0 P.D out T₀
  have hneg : ∀ a, a < (k + 2) / 2 →
      P.σ (gramN (lineB out) bs (k := k) out T₀ a) = - P.σ (β a) :=
    fun a _ => gramN_neg P.D out T₀ a
  have hβ0 : ∀ a, a < (k + 2) / 2 → P.σ (β a) ≠ 0 := fun a ha h0 =>
    hnz a ha (P.D.inj _ _ (hβ a) (zP_base P.D) (by rw [h0, σ_zP P.D]))
  have hz : ∀ x y, zrB out T₀ (affO bs) x y = true ↔
      Bg (fun a => P.σ (β a)) (kv P x) (kv P y) = 0 :=
    fun x y => zrB_iff_Bg_gramB P hchk x y
  have hg0 : ∀ a, gS (k := k) P.σ β a ≠ 0 := gS_ne (k := k) hβ0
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
    have hkv : ∀ x, h (kv P x) = kv P (g x) := by
      intro x
      rw [← kvE_apply, ← kvE_apply]
      exact hgh x
    have h0 : h 0 = 0 := GammaL_map_zero K _ (GLV_le_GammaL K _ (Sp_le_GLV K _ _ hh))
    have ho : kv P (affO bs) = 0 := by
      rw [kv_eq]
      simp only [sub_self, map_zero]
      funext j
      simp [vmap]
    have hgo : g (affO bs) = affO bs := by
      apply kv_inj P
      rw [← hkv, ho, h0]
    obtain ⟨x, hx⟩ := kv_surj P u
    obtain ⟨y, hy⟩ := kv_surj P w
    have hxy : zrB out T₀ (affO bs) x y = true := (hz x y).2 (by rw [hx, hy]; exact huw)
    have hxy' := zrB_inv hout hT ι hι hA' hg (affO bs) x y hxy
    rw [hgo] at hxy'
    rw [← hx, ← hy, hkv, hkv]
    exact (hz (g x) (g y)).1 hxy'
  exact prop_of_inv hSp hB'a hB'n hB''a hB''n hinv

/-- **`zrB` is the orthogonality relation of the model form.** -/
theorem zrB_iff_model (P : CoordPack (lineB out) bs (k := k) ι)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt) (hBn : B.Nondegenerate)
    (hSp : SpTransPairs) (hout : OrbitOK G out) (hT : T₀.card = 3)
    (hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι)
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B)
    (hchk : checkG (lineB out) bs (k := k) out T₀ = true) (x y : Fin n) :
    zrB out T₀ (affO bs) x y = true ↔
      B (ι x - ι (affO bs)) (ι y - ι (affO bs)) = 0 := by
  obtain ⟨c, hc, hcB⟩ := Bg_gramB_eq_smul_Btr P hBa hBn hSp hout hT hι hS hA hchk
  rw [zrB_iff_Bg_gramB P hchk x y, hcB]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [form_kappa P B x y]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact absurd h1 hc
    · exact P.ρ.injective (by rw [h1, map_zero])
  · intro h
    rw [h, map_zero, mul_zero]


/-- A bilinear form on differences. -/
theorem bilin_sub_sub {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : LinearMap.BilinForm K V) (a b c d : V) :
    F (a - b) (c - d) = F a c - F a d - F b c + F b d := by
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  abel

/-- The transported form on differences of coordinates. -/
theorem form_kappa_diff {n k : ℕ} [NeZero n] {out : List (List (Finset (Fin n)))}
    {bs : ℕ → Fin n} {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}
    (P : CoordPack (lineB out) bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K))
    (a b c d : Fin n) :
    Btr P B (kv P a - kv P b) (kv P c - kv P d) =
      P.ρ (B (ι a - ι b) (ι c - ι d)) := by
  rw [bilin_sub_sub, form_kappa P B a c, form_kappa P B a d, form_kappa P B b c,
    form_kappa P B b d,
    bilin_sub_sub B (ι a) (ι (affO bs)) (ι c) (ι (affO bs)),
    bilin_sub_sub B (ι a) (ι (affO bs)) (ι d) (ι (affO bs)),
    bilin_sub_sub B (ι b) (ι (affO bs)) (ι c) (ι (affO bs)),
    bilin_sub_sub B (ι b) (ι (affO bs)) (ι d) (ι (affO bs)),
    bilin_sub_sub B (ι a) (ι b) (ι c) (ι d)]
  simp only [map_sub, map_add]
  abel


/-- The model form on differences of coordinates, solved for B. -/
theorem form_apply_diff {n k : ℕ} [NeZero n] {out : List (List (Finset (Fin n)))}
    {bs : ℕ → Fin n} {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}
    (P : CoordPack (lineB out) bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K))
    (a b c d : Fin n) :
    B (ι a - ι b) (ι c - ι d) =
      P.ρ.symm (Btr P B (kv P a - kv P b) (kv P c - kv P d)) := by
  rw [form_kappa_diff, P.ρ.symm_apply_apply]

end GaloisGroups.E2E.OuterSubs

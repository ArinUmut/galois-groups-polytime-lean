import GaloisGroups.E2E.Geometry.YNoForm
import GaloisGroups.E2E.Geometry.CompAff8

/-!
# Family (L): the (Y) check never passes (step 2)

`compL_reject`: for `G` in family (L) (`ASL ≤ ι G ι⁻¹ ≤ AΓL`, `k ≥ 1`, `|K| ≥ 3`), no affinely independent
`bs` and three-element `T₀` pass `checkG`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Finite K]
  {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem compL_reject (hSL : SLTransIndepPairs) (hout : OrbitOK G out) (hk : 1 ≤ k)
    (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (ι : Fin n ≃ (Fin (k + 2) → K))
    (hS : ASL K (Fin (k + 2) → K) ≤ tr ι G) (hA : tr ι G ≤ AGammaL K (Fin (k + 2) → K))
    {T₀ : Finset (Fin n)} (hT : T₀.card = 3)
    (hind : indepB (lineB out) bs (k + 2) = true) :
    checkG (lineB out) bs (k := k) out T₀ = false := by
  by_contra hne
  have hchk : checkG (lineB out) bs (k := k) out T₀ = true := by simpa using hne
  have hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  have hw := seq_aff_indep (lineB out) h3 hι bs ((indepB_iff _ _ _).1 hind) (k + 2) le_rfl
  obtain ⟨P⟩ := exists_coordPack (lineB out) bs h3 hι hw
  obtain ⟨hm, hnz, hzr⟩ := checkG_unpack hchk
  set β := gramB (lineB out) bs (k := k) out T₀ with hβdef
  set βn := gramN (lineB out) bs (k := k) out T₀ with hβndef
  have hβ : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k) (β a) := gramB_base0 P.D out T₀
  have hβn : ∀ a, Bse (Lb := lineB out) (bs := bs) (k := k) (βn a) := gramN_base0 P.D out T₀
  have hneg : ∀ a, a < (k + 2) / 2 → P.σ (βn a) = - P.σ (β a) := fun a _ => gramN_neg P.D out T₀ a
  have hβ0 : ∀ a, a < (k + 2) / 2 → P.σ (β a) ≠ 0 := fun a ha h0 =>
    hnz a ha (P.D.inj _ _ (hβ a) (zP_base P.D) (by rw [h0, σ_zP P.D]))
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
  -- `ASL` in the computed coordinates
  have hαAGL : alphaP P ∈ AGL K (Fin (k + 2) → K) :=
    (AGL K _).mul_mem (addRight_mem_affineImage _ _ _) (mem_affineImage_of_mem _ _ ⟨P.M, rfl⟩)
  have htr := (tr_kappa ι P.ρ (alphaP P) hαAGL).1
  rw [← kvE_eq] at htr
  have hS' : ASL K (Fin (k + 2) → K) ≤ tr (kvE P) G := by
    rw [tr_eq_iff, Equiv.symm_symm] at htr
    rw [htr]
    exact tr_mono (tr_le_iff.2 (by rw [Equiv.symm_symm]; exact hS))
  have ho : kvE P (affO bs) = 0 := by
    rw [kvE_apply, kv_eq]
    simp only [sub_self, map_zero]
    funext j
    simp [vmap]
  refine no_form_L0 hSL (by omega) (kvE P) hS' _ hB'a hB'n (affO bs) ho ?_
  intro g hg hgo y z hyz
  have hyz' : zrB out T₀ (affO bs) y z = true := (hz y z).2 hyz
  have h' := zrB_inv hout hT ι hι hA hg (affO bs) y z hyz'
  rw [hgo] at h'
  exact (hz _ _).1 h'

end GaloisGroups.E2E.Geometry

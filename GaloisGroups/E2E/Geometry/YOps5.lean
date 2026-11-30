import GaloisGroups.E2E.Geometry.YOps4

/-!
# Family (Y), computable layer: the coordinate maps are the model maps (step 2)

With `D : PData` for the computed closure, `κ x = σ ∘ acoord x`, scalars `β a`, `βn a` on the base line
with `σ (βn a) = - σ (β a)` for `a < (k+2)/2`, and `g a = σ (β a)`:
`opSymp_corr`, `opDiagB_corr`, `opFrobY_corr`: the coordinate maps induce `sympPerm (Bg g)`,
`dgPermS` and `frobPerm` on the `σ`-image.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}

section Corr

variable (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
  {β βn : ℕ → FeN Lb bs}
  (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
  (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
  (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))

include D hβ hβn hneg

theorem σ_bformC' {v w : Fin (k + 2) → FeN Lb bs}
    (hv : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (v j))
    (hw : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (w j)) :
    Bse (Lb := Lb) (bs := bs) (k := k) (bformC Lb bs β βn v w) ∧
      σ (bformC Lb bs β βn v w) =
        Bg (fun a => σ (β a)) (fun j => σ (v j)) (fun j => σ (w j)) := by
  obtain ⟨h1, h2⟩ := bformC_spec D (k := k) hβ hβn hv hw
  refine ⟨h1, ?_⟩
  rw [h2, Bg_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  have hent : ∀ (z : Fin (k + 2) → FeN Lb bs) (i : ℕ), σ (ent Lb bs z i) = pe (fun j => σ (z j)) i := by
    intro z i
    by_cases hi : i < k + 2
    · rw [σ_ent D i hi]; unfold pe; rw [dif_pos hi]
    · rw [σ_ent_ge D i hi]; unfold pe; rw [dif_neg hi]
  rw [hneg a ha, hent, hent, hent, hent]
  ring

variable {κ : Fin n ≃ (Fin (k + 2) → K)} (hκ : ∀ x, κ x = sva σ (acoord Lb bs x))

include hκ

theorem opSymp_corr (y : Fin n) {c : FeN Lb bs} (hc : Bse (Lb := Lb) (bs := bs) (k := k) c) (x : Fin n) :
    (∀ j, Bse (Lb := Lb) (bs := bs) (k := k)
      (opSymp Lb bs (k := k) β βn (acoord (k := k) Lb bs y) c (acoord (k := k) Lb bs x) j)) ∧
    sva σ (opSymp Lb bs (k := k) β βn (acoord (k := k) Lb bs y) c (acoord (k := k) Lb bs x)) =
      sympPerm (Bg (fun a => σ (β a))) (Bg_isAlt _) (κ y) (σ c) (κ x) := by
  have hy : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs y j) :=
    fun j => D.base (ptN Lb bs y) j.succ
  have hx : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs x j) :=
    fun j => D.base (ptN Lb bs x) j.succ
  obtain ⟨hB1, hB2⟩ := σ_bformC' D hβ hβn hneg hy hx
  refine ⟨fun j => ?_, ?_⟩
  · exact aP_base D (hx j) (mP_base D hc (mP_base D hB1 (hy j)))
  · funext j
    show σ (aP Lb bs (k := k) (acoord Lb bs x j)
      (mP Lb bs (k := k) c (mP Lb bs (k := k) (bformC Lb bs β βn (acoord Lb bs y) (acoord Lb bs x))
        (acoord Lb bs y j)))) = _
    rw [σ_aP D (hx j) (mP_base D hc (mP_base D hB1 (hy j))), σ_mP D hc (mP_base D hB1 (hy j)),
      σ_mP D hB1 (hy j), hB2, sympPerm_apply, hκ x, hκ y]
    rw [show sva σ (acoord (k := k) Lb bs y) = fun j => σ (acoord (k := k) Lb bs y j) from rfl,
      show sva σ (acoord (k := k) Lb bs x) = fun j => σ (acoord (k := k) Lb bs x j) from rfl]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sva]
    ring

theorem opDiagB_corr {c : FeN Lb bs} (hc : Bse (Lb := Lb) (bs := bs) (k := k) c) (hc0 : σ c ≠ 0)
    (x : Fin n) :
    (∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (opDiagB Lb bs (k := k) c (acoord (k := k) Lb bs x) j)) ∧
    sva σ (opDiagB Lb bs (k := k) c (acoord (k := k) Lb bs x)) =
      dgPermS (fun _ => σ c) (fun _ => hc0) (κ x) := by
  have hx : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs x j) :=
    fun j => D.base (ptN Lb bs x) j.succ
  refine ⟨fun j => ?_, ?_⟩
  · unfold opDiagB
    split_ifs
    · exact mP_base D hc (hx j)
    · exact hx j
  · funext j
    show σ (opDiagB Lb bs (k := k) c (acoord Lb bs x) j) = dgv (fun _ => σ c) (κ x) j
    unfold opDiagB dgv
    rw [hκ x]
    split_ifs
    · rw [σ_mP D hc (hx j)]; rfl
    · simp [sva]

end Corr

end GaloisGroups.E2E.Geometry

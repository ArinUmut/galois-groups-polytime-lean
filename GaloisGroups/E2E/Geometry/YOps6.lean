import GaloisGroups.E2E.Geometry.YOps5

/-!
# Family (Y), computable layer: the Frobenius map and the normalized scalars (step 3)

`gS σ β`: the scalars `σ (β a)` for `a < (k+2)/2` and `1` beyond (`Bg (gS) = Bg (σ ∘ β)`).
`opFrobY_corr`: `opFrobY β` induces `frobPerm p (gS σ β)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] [Finite K]

/-- The normalized scalars. -/
def gS (σ : FeN Lb bs → K) (β : ℕ → FeN Lb bs) (a : ℕ) : K :=
  if a < (k + 2) / 2 then σ (β a) else 1

theorem Bg_gS (σ : FeN Lb bs → K) (β : ℕ → FeN Lb bs) :
    Bg (m := k + 2) (gS (k := k) σ β) = Bg (fun a => σ (β a)) := by
  apply LinearMap.ext₂
  intro p q
  rw [Bg_apply, Bg_apply]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  unfold gS
  rw [if_pos ha]

theorem gS_ne {σ : FeN Lb bs → K} {β : ℕ → FeN Lb bs} (h : ∀ a, a < (k + 2) / 2 → σ (β a) ≠ 0) (a : ℕ) :
    gS (k := k) σ β a ≠ 0 := by
  unfold gS
  split_ifs with ha
  · exact h a ha
  · exact one_ne_zero

variable {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}

section Frob

variable (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
  (p : ℕ) [Fact p.Prime] [CharP K p]
  {β : ℕ → FeN Lb bs}
  (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
  (hβ0 : ∀ a, a < (k + 2) / 2 → σ (β a) ≠ 0) (hm : (k + 2) % 2 = 0)
  {κ : Fin n ≃ (Fin (k + 2) → K)} (hκ : ∀ x, κ x = sva σ (acoord Lb bs x))

include D hβ hβ0 hm hκ

theorem opFrobY_corr (x : Fin n) :
    (∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (opFrobY Lb bs (k := k) β (acoord (k := k) Lb bs x) j)) ∧
    sva σ (opFrobY Lb bs (k := k) β (acoord (k := k) Lb bs x)) =
      frobPerm p (gS (k := k) σ β) (gS_ne hβ0) (κ x) := by
  have hT := charT_eq D p
  have hx : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs x j) :=
    fun j => D.base (ptN Lb bs x) j.succ
  have hsF : ∀ a, a < (k + 2) / 2 →
      Bse (Lb := Lb) (bs := bs) (k := k) (sFac Lb bs (k := k) β a) ∧
        σ (sFac Lb bs (k := k) β a) = σ (β a) ^ p / σ (β a) := by
    intro a ha
    obtain ⟨hib, hiv⟩ := invP_spec D (hβ a) (hβ0 a ha)
    obtain ⟨hpb, hpv⟩ := powP_base D (hβ a) (charT (LHatB Lb (affO bs)) (affFrame Lb bs k))
    refine ⟨mP_base D hpb hib, ?_⟩
    unfold sFac
    rw [σ_mP D hpb hib, hpv, hiv, hT, div_eq_mul_inv]
  have hfac : ∀ j : Fin (k + 2), j.1 % 2 = 0 → j.1 / 2 < (k + 2) / 2 := fun j hj => by
    have := j.2; omega
  refine ⟨fun j => ?_, ?_⟩
  · unfold opFrobY
    refine mP_base D ?_ (powP_base D (hx j) _).1
    split_ifs with h
    · exact (hsF _ (hfac j h)).1
    · exact oP_base D
  · funext j
    show σ (opFrobY Lb bs (k := k) β (acoord Lb bs x) j) = dgv (fun a => (gS (k := k) σ β a) ^ p / gS (k := k) σ β a)
      (coordAut (k + 2) (frobAut K p) (κ x)) j
    unfold opFrobY dgv
    obtain ⟨hpb, hpv⟩ := powP_base D (hx j) (charT (LHatB Lb (affO bs)) (affFrame Lb bs k))
    have hf : (coordAut (k + 2) (frobAut K p) (κ x)) j = σ (acoord Lb bs x j) ^ p := by
      rw [hκ x]
      show frobAut K p (σ (acoord Lb bs x j)) = _
      simpa using frobAut_pow_apply p 1 (σ (acoord Lb bs x j))
    rw [hf]
    split_ifs with h
    · obtain ⟨hb, hv⟩ := hsF _ (hfac j h)
      rw [σ_mP D hb hpb, hv, hpv, hT]
      simp only [gS, if_pos (hfac j h)]
    · rw [σ_mP D (oP_base D) hpb, σ_oP D, hpv, hT, one_mul]

end Frob

end GaloisGroups.E2E.Geometry

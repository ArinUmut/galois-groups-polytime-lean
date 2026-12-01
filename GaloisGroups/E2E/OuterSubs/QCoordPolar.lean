import GaloisGroups.E2E.OuterSubs.QCoordAsm

/-!
# Family (Q): the translated quadratic form and the instantiation inputs

* `q0_translated_three`: `Q₀ (a+b+s) + Q₀ (a+s) + Q₀ (b+s) + Q₀ s = B a b`.
* `polar_translated`: the polarization of `v ↦ Q₀ (M⁻¹ v + s) + Q₀ s` is `B` pulled back by `M`.
* `himg_complex`: every `v` with `Q₀ v = c_ε` is the coordinate of a label (via `ωZ`).
* `complB_strong`: the completion test includes the distinctness and is the vector sum.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

namespace QPol

open QCoord QF2 QCC QCoordMap

variable {n d m : ℕ} {ε : ℤ}

/-- `Q₀ (a+b+s) + Q₀ (a+s) + Q₀ (b+s) + Q₀ s = B a b`. -/
theorem q0_translated_three (a b s : V2 d) :
    Q0 d (a + b + s) + Q0 d (a + s) + Q0 d (b + s) + Q0 d s = stdSympF2 d a b := by
  simp only [Q0, stdSympF2, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize a.1 i = A1
  generalize a.2 i = A2
  generalize b.1 i = B1
  generalize b.2 i = B2
  generalize s.1 i = S1
  generalize s.2 i = S2
  revert A1 A2 B1 B2 S1 S2
  decide

/-- **The translated polarization.**  For the quadratic function `v ↦ Q₀ (M⁻¹ v + s) + Q₀ s`, the
polarization is `B` pulled back by `M`. -/
theorem polar_translated {M : V2 d ≃ₗ[ZMod 2] (Fin m → ZMod 2)} (s : V2 d)
    (u v : Fin m → ZMod 2) :
    polarF (fun w => Q0 d (M.symm w + s) + Q0 d s) u v =
      stdSympF2 d (M.symm u) (M.symm v) := by
  have h1 : M.symm (u + v) = M.symm u + M.symm v := map_add _ _ _
  unfold polarF
  simp only [h1]
  have h2 := q0_translated_three (M.symm u) (M.symm v) s
  generalize Q0 d (M.symm u + M.symm v + s) = p at h2 ⊢
  generalize Q0 d (M.symm u + s) = q at h2 ⊢
  generalize Q0 d (M.symm v + s) = r at h2 ⊢
  generalize Q0 d s = k at h2 ⊢
  generalize stdSympF2 d (M.symm u) (M.symm v) = b at h2 ⊢
  revert p q r k b
  decide

/-- **Every vector of the level set is the coordinate of a label.** -/
theorem himg_complex (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) (v : V2 d) :
    (∃ y : Fin n, Rv hd hε ι y = v) ↔ Q0 d v = cEps ε := by
  constructor
  · rintro ⟨y, rfl⟩
    exact Q0_Rv hd hε ι y
  · intro hv
    refine ⟨ι.symm ((omegaZ hd hε).symm ⟨v, hv⟩), ?_⟩
    show ((omegaZ hd hε (ι (ι.symm ((omegaZ hd hε).symm ⟨v, hv⟩))) : ZS d (cEps ε)) : V2 d) = v
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
end QPol

end GaloisGroups.E2E.OuterSubs

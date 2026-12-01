import GaloisGroups.E2E.OuterSubs.OrderBounds

/-!
# The dimension in family (Q)

`FamQ` is stated for `d ≥ 3`, but the group acts on `Ω^ε` of size `2^{d-1}(2^d ± 1)`, which is at
most `36` for `d = 3`. Since `Prop45Hyp` gives `n > 3481`, the case `d = 3` cannot occur; the final
assembly can use the unconditional `d ≥ 4` form of (D), `mem_Sp2dOmega_of_tupleOrbits`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

theorem q_dim_ge_four {d : ℕ} {ε : ℤ} {n : ℕ} (hd : 3 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε) (hn : 3481 < n) : 4 ≤ d := by
  by_contra hlt
  have hd3 : d = 3 := by omega
  subst hd3
  have hncard : n = Nat.card (OmegaEps (stdSympF2 3) 3 ε) := by
    rw [← Nat.card_fin n, Nat.card_congr ι]
  rcases hε with rfl | rfl
  · rw [card_omegaPlus (by omega)] at hncard
    norm_num at hncard
    omega
  · rw [card_omegaMinus (by omega)] at hncard
    norm_num at hncard
    omega

end GaloisGroups.E2E.OuterSubs

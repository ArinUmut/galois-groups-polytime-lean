import GaloisGroups.E2E.Geometry.YGram2
import GaloisGroups.E2E.Geometry.RecognizeY

/-!
# Family (Y), computable layer: the coordinate package (step 3)

`CoordPack Lb bs ι`: for an affine frame `bs` of `AG(k + 2, K)` (`ι : Fin n ≃ K^{k+2}`), the computed
closure has a table isomorphism `σ` with `PData`, a field automorphism `ρ` and a linear bijection `M`
such that
* `σ (acoord x) = ρ (M (ι x - ι (bs 0)))` (`hco`),
* `M (ι (bs (j + 1)) - ι (bs 0)) = c_j e_j` with `c_j ≠ 0` (`hax`).
`exists_coordPack`: it exists when `bs` is affinely independent and `|K| ≥ 3`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {k : ℕ}

/-- The coordinate package. -/
structure CoordPack {K : Type} [Field K] (ι : Fin n ≃ (Fin (k + 2) → K)) where
  σ : FeN Lb bs → K
  ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)
  D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp
  ρ : K ≃+* K
  M : (Fin (k + 2) → K) ≃ₗ[K] (Fin (k + 2) → K)
  hco : ∀ x, (fun j => σ (acoord (k := k) Lb bs x j)) =
    vmap ρ (k + 2) (M (ι x - ι (affO bs)))
  hax : ∀ j : Fin (k + 2), ∃ c : K, c ≠ 0 ∧
    M (ι (bs (j.1 + 1)) - ι (affO bs)) = c • (Pi.single j 1 : Fin (k + 2) → K)

theorem exists_coordPack {K : Type} [Field K] [Finite K] {ι : Fin n ≃ (Fin (k + 2) → K)}
    (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι)
    (hw : LinearIndependent K (fun i : Fin (k + 2) => ι (bs (i.1 + 1)) - ι (bs 0))) :
    Nonempty (CoordPack Lb bs (k := k) ι) := by
  obtain ⟨σ, ιp, D, ρ, α, hα, hco, h0, hax⟩ := exists_adata Lb bs h3 hι hw
  obtain ⟨M, b, rfl⟩ := exists_lin_of_AGL hα
  have hb : b = - M (ι (affO bs)) := by
    have : M (ι (affO bs)) + b = 0 := h0
    exact eq_neg_of_add_eq_zero_right this
  have hα' : ∀ v, (Equiv.addRight b * linearToPerm K _ M) v = M (v - ι (affO bs)) := fun v => by
    show M v + b = _
    rw [hb, map_sub]; abel
  refine ⟨⟨σ, ιp, D, ρ, M, fun x => ?_, fun j => ?_⟩⟩
  · rw [hco x, hα']
  · obtain ⟨c, hc⟩ := hax j
    rw [hα'] at hc
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul, map_eq_zero_iff _ M.injective] at hc
    exact hw.ne_zero j (by simpa [affO] using hc)

end GaloisGroups.E2E.Geometry

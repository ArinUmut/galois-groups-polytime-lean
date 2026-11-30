import GaloisGroups.E2E.Geometry.Frame

/-!
# Lemma 4.7, projective case: completeness of the coordinatization

`coord_complete`: let `(Ω, L)` be isomorphic to `PG(d - 1, K)`, `d = k + 3`, by some `ψ`. For every
frame `(e, u)` of `(Ω, L)` and every admissible choice `yf` of third points there is `g ∈ GL_d(K)` such
that `ψ' = g⁻¹ ψ` carries the frame to the standard frame and

* the base line minus `e 1` is `τ(K)` for `τ t = ψ'⁻¹ (P t)`, with `τ 0 = e 0`, `τ 1 = u 1`;
* von Staudt's operations are the field operations: `vsAdd (τ s) (τ t) = τ (s + t)` and
  `vsMul (τ s) (τ t) = τ (s t)`;
* the computed coordinates are coordinates: `coordWith x i = τ (c_i)` for a vector `c` with
  `[c] = ψ' x`.

So the algorithm recovers `K` (as the base line with von Staudt's operations) and an isomorphism
`Ω ≅ PG(d - 1, K)` from any frame; the transitivity of `PGL_d(K)` on frames (`frame_transitive`)
reduces the proof to the standard frame, where the constructions were computed in coordinates.
Frames and third points exist in every such `(Ω, L)` (`exists_frame`, `exists_thirdPts'`).

`dim_eq`: the dimension is determined by `n = |Ω|` and the line size `q + 1`:
`d = log_q (n (q - 1) + 1)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {Ω : Type*} {L : Ω → Ω → Ω → Prop} {K : Type*} [Field K] {k : ℕ}

/-- **Lemma 4.7 (projective case), completeness.** -/
theorem coord_complete (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame L e u) {yf : Ω → Ω} (hyf : ThirdPts L e yf) :
    ∃ ψ' : Ω ≃ ℙ K (Fin (k + 3) → K), IsLineIso L OnLine ψ' ∧
      (∃ g : (Fin (k + 3) → K) ≃ₗ[K] (Fin (k + 3) → K), ψ' = ψ.trans (projPerm g).symm) ∧
      (∀ i, ψ' (e i) = stdE K k i) ∧ (∀ i, ψ' (u i) = stdU K k i) ∧
      (∀ s t, vsAdd L e u (ψ'.symm (stdP K k s)) (ψ'.symm (stdP K k t)) =
        ψ'.symm (stdP K k (s + t))) ∧
      (∀ s t, vsMul L e u (ψ'.symm (stdP K k s)) (ψ'.symm (stdP K k t)) =
        ψ'.symm (stdP K k (s * t))) ∧
      (∀ x, ∃ c : Fin (k + 3) → K, ∃ hc : c ≠ 0, mk K c hc = ψ' x ∧
        ∀ i, coordWith L e u yf x i = ψ'.symm (stdP K k (c i))) := by
  obtain ⟨g, hg⟩ := frame_transitive (hψ.isFrame hfr)
  set ψ' := ψ.trans (projPerm g).symm with hψ'def
  have hψ' : IsLineIso L OnLine ψ' := hψ.trans (isLineIso_projPerm g).symm
  have hE : ∀ i, ψ' (e i) = stdE K k i := fun i => by
    rw [hψ'def, Equiv.trans_apply, Equiv.symm_apply_eq]
    exact ((hg i).1).symm
  have hU : ∀ i, ψ' (u i) = stdU K k i := fun i => by
    rw [hψ'def, Equiv.trans_apply, Equiv.symm_apply_eq]
    exact ((hg i).2).symm
  have hEf : ψ' ∘ e = stdE K k := funext hE
  have hUf : ψ' ∘ u = stdU K k := funext hU
  refine ⟨ψ', hψ', ⟨g, rfl⟩, hE, hU, fun s t => ?_, fun s t => ?_, fun x => ?_⟩
  · apply ψ'.injective
    rw [hψ'.vsAdd, hEf, hUf, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, vsAdd_std]
  · apply ψ'.injective
    rw [hψ'.vsMul, hEf, hUf, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, vsMul_std]
  · have hy := hψ'.thirdPts hyf
    rw [hEf] at hy
    obtain ⟨c, hc, hcx, hcoord⟩ := coordWith_std hy (ψ' x)
    refine ⟨c, hc, hcx, fun i => ?_⟩
    rw [Equiv.eq_symm_apply, hψ'.coordWith, hEf, hUf, hcoord]

/-- Frames exist in every line structure isomorphic to `PG(d - 1, K)`. -/
theorem exists_frame (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ) :
    ∃ e u : Fin (k + 3) → Ω, IsFrame L e u := by
  have := hψ.symm.isFrame (isFrame_std (K := K) (k := k))
  exact ⟨_, _, this⟩

/-- Admissible third points exist for every frame of a line structure isomorphic to
`PG(d - 1, K)`. -/
theorem exists_thirdPts' (ψ : Ω ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso L OnLine ψ)
    {e u : Fin (k + 3) → Ω} (hfr : IsFrame L e u) : ∃ yf, ThirdPts L e yf := by
  refine exists_thirdPts hfr fun a b hab => ?_
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_third_point (ψ.injective.ne hab)
  refine ⟨ψ.symm c, (hψ.onJ _ _ _).2 ?_, fun h => hc2 ?_, fun h => hc3 ?_⟩
  · rw [Equiv.apply_symm_apply, onJ_proj_iff]
    exact hc1
  · rw [← h, Equiv.apply_symm_apply]
  · rw [← h, Equiv.apply_symm_apply]

/-- The dimension from the number of points and the line size: `q^d = n (q - 1) + 1`. -/
theorem dim_eq [Finite K] (d : ℕ) :
    Nat.log (Nat.card K) (Nat.card (ℙ K (Fin d → K)) * (Nat.card K - 1) + 1) = d := by
  have h := Projectivization.card K (Fin d → K)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at h
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hpos : 1 ≤ Nat.card K ^ d := Nat.one_le_pow _ _ (by omega)
  rw [← h, Nat.sub_add_cancel hpos, Nat.log_pow hq]

end GaloisGroups.E2E.Geometry

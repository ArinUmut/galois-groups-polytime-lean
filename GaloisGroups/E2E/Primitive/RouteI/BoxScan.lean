import GaloisGroups.E2E.Primitive.RouteI.MellinSLP
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.CameronGalois.ProgUtil
import GaloisGroups.E2E.Core.PairCheck

/-!
# Route I outer box scan (`GaloisGroups.E2E.Primitive.RouteI.BoxScan`)

Lemma L9 of the Route I blueprint (module 7). The outer scan runs the three-parameter box scan
`vdmBoxScanP` over the separators
`θ(u, w, t) = routeIThetaAt θ₁ (mellinFZ … u w t t₀) Λ` for all outer parameters `(t₀, Λ) ∈ [0,B]²`.

* `routeIScanBuild`: the separator family, indexed by `(t₀, Λ)` and the box coordinates `(u, w, t)`.
* `routeIScanP`: `firstSomeM` over `Core.idxPairs (B+1)` of `vdmBoxScanP … B B B`.
* `routeIScanP_sound`, `routeIScanP_complete`, `routeIScanP_cost`.

The invariance of the separator under the stabiliser `S` enters as the hypothesis `hinv`; it is
discharged in module 5 (`mellin_V_inv`) and in the invariance of `θ₁`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.RouteI

open Polynomial BigOperators Equiv
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.ComplexA4Bridge

/-! ## 1. Definitions -/

/-- The separator of the box scan at the outer parameters `(t₀, Λ)`, as a function of the box
coordinates `(u, w, t)`: `Q + Λ·θ₁` with `Q = mellinFZ … u w t t₀`. -/
def routeIScanBuild {n : ℕ} (vm : VarModel n) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
    (reps : List (Fin vm.N)) (θ₁ : SLP n) (t₀ Λ : ℕ) : ℤ → ℤ → ℤ → SLP n :=
  fun u w t => routeIThetaAt θ₁ (mellinFZ vm ptFn c₀ g reps u w t (t₀ : ℤ)) (Λ : ℤ)

/-- The outer scan: `firstSomeM` over `(t₀, Λ) ∈ [0,B]²` (`Core.idxPairs (B+1)`) of the box scan
`vdmBoxScanP` over `[0,B]³` in `(u, w, t)`. -/
def routeIScanP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cosets : List (Perm (Fin f.natDegree)))
    (vm : VarModel f.natDegree) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
    (reps : List (Fin vm.N)) (θ₁ : SLP f.natDegree) (B : ℕ) :
    GProg (Option (SLP f.natDegree)) :=
  firstSomeM (fun q : ℕ × ℕ => vdmBoxScanP f a cosets
    (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2) B B B) (Core.idxPairs (B + 1))

/-! ## 2. Soundness and completeness -/

/-- **Soundness of `routeIScanP`.** If the scan returns `θ`, then `θ` is the separator at some
point `(t₀, Λ, u, w, t)` of `[0,B]⁵`, `θ` is invariant under `S`, and its values are pairwise
distinct on `cosets`. -/
theorem routeIScanP_sound {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (vm : VarModel f.natDegree) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
    (reps : List (Fin vm.N)) (θ₁ : SLP f.natDegree) (B : ℕ)
    (hinv : ∀ (t₀ Λ : ℕ) (u w t : ℤ), ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t).relabel s).eval x =
        (routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t).eval x)
    (theta : SLP f.natDegree)
    (hrun : (routeIScanP f a cosets vm ptFn c₀ g reps θ₁ B).run O = some theta) :
    ∃ (t₀ Λ u w t : ℕ), t₀ ≤ B ∧ Λ ≤ B ∧ u ≤ B ∧ w ≤ B ∧ t ≤ B ∧
      theta = routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t ∧
      (∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x) ∧
      Function.Injective (fun j => slpVal ℓ (theta.relabel (cosets.get j))) := by
  unfold routeIScanP at hrun
  obtain ⟨q, hq, hrunq⟩ := firstSomeM_eq_some hrun
  obtain ⟨u, w, t, hu, hw, ht, hθ, hinj⟩ := vdmBoxScanP_sound hO hg S A hGA cosets hcos hcos_uniq
    (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2)
    (fun tr => hinv q.1 q.2 tr.1 tr.2.1 tr.2.2) B B B theta hrunq
  obtain ⟨hq1, hq2⟩ := Core.mem_idxPairs.1 hq
  refine ⟨q.1, q.2, u, w, t, by omega, by omega, hu, hw, ht, hθ, ?_, hinj⟩
  intro s hs x
  rw [hθ]
  exact hinv q.1 q.2 (u : ℤ) (w : ℤ) (t : ℤ) s hs x

/-- **Completeness of `routeIScanP`.** If some point `(t₀, Λ, u, w, t)` of `[0,B]⁵` gives a
separator injective on `cosets`, the scan returns a value. -/
theorem routeIScanP_complete {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (S A : Subgroup (Perm (Fin f.natDegree))) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (hcos : ∀ a ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ S, a * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ S,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (vm : VarModel f.natDegree) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
    (reps : List (Fin vm.N)) (θ₁ : SLP f.natDegree) (B : ℕ)
    (hinv : ∀ (t₀ Λ : ℕ) (u w t : ℤ), ∀ s ∈ S, ∀ x : Fin f.natDegree → ℂ,
      ((routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t).relabel s).eval x =
        (routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t).eval x)
    (hex : ∃ t₀ Λ u w t : ℕ, t₀ ≤ B ∧ Λ ≤ B ∧ u ≤ B ∧ w ≤ B ∧ t ≤ B ∧
      Function.Injective fun j =>
        slpVal ℓ ((routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ u w t).relabel (cosets.get j))) :
    ∃ theta, (routeIScanP f a cosets vm ptFn c₀ g reps θ₁ B).run O = some theta := by
  obtain ⟨t₀, Λ, u, w, t, ht₀, hΛ, hu, hw, ht, hinj⟩ := hex
  have hmem : (t₀, Λ) ∈ Core.idxPairs (B + 1) :=
    Core.mem_idxPairs.2 ⟨Nat.lt_succ_of_le ht₀, Nat.lt_succ_of_le hΛ⟩
  obtain ⟨θ, hθ⟩ := vdmBoxScanP_complete hO hg S A hGA cosets hcos hcos_uniq
    (routeIScanBuild vm ptFn c₀ g reps θ₁ t₀ Λ) (fun tr => hinv t₀ Λ tr.1 tr.2.1 tr.2.2) B B B
    ⟨u, w, t, hu, hw, ht, hinj⟩
  unfold routeIScanP
  exact firstSomeM_isSome hmem hθ

/-! ## 3. Cost -/

/-- **Cost of `routeIScanP`.** If every separator at every box point of `[0,B]⁵` has
`slpMeasure ≤ M`, the scan costs at most `K · Y^K`, where
`Y = (B+1)³ + deg f + |a| + |cosets| + M + 2`. -/
theorem routeIScanP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (cosets : List (Perm (Fin f.natDegree)))
      (vm : VarModel f.natDegree) (ptFn : Fin vm.N → ℕ → Fin vm.N) (c₀ g : ℕ)
      (reps : List (Fin vm.N)) (θ₁ : SLP f.natDegree) (B M : ℕ),
      (∀ q ∈ Core.idxPairs (B + 1), ∀ tr ∈ vdmBoxTriples B B B,
        slpMeasure (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2 tr.1 tr.2.1 tr.2.2) ≤ M) →
      (routeIScanP f a cosets vm ptFn c₀ g reps θ₁ B).cost O ≤
        K * ((B + 1) * (B + 1) * (B + 1) + f.natDegree + inSize f a + cosets.length + M + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := vdmBoxScanP_cost hO hA
  refine ⟨K₁ + 1, fun f a cosets vm ptFn c₀ g reps θ₁ B M hM => ?_⟩
  unfold routeIScanP
  set Y := (B + 1) * (B + 1) * (B + 1) + f.natDegree + inSize f a + cosets.length + M + 2 with hY
  have hbody : ∀ q ∈ Core.idxPairs (B + 1),
      (vdmBoxScanP f a cosets (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2) B B B).cost O ≤
        K₁ * Y ^ K₁ :=
    fun q hq => hK₁ f a cosets (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2) B B B M (hM q hq)
  refine (cost_firstSomeM_le O
    (fun q : ℕ × ℕ => vdmBoxScanP f a cosets (routeIScanBuild vm ptFn c₀ g reps θ₁ q.1 q.2) B B B)
    (Core.idxPairs (B + 1)) hbody).trans ?_
  rw [Core.length_idxPairs]
  have hYP : (B + 1) * (B + 1) ≤ Y := by
    have h1 : (B + 1) * (B + 1) ≤ (B + 1) * (B + 1) * (B + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos B)
    rw [hY]
    omega
  calc (B + 1) * (B + 1) * (K₁ * Y ^ K₁) ≤ Y * (K₁ * Y ^ K₁) := Nat.mul_le_mul_right _ hYP
    _ = K₁ * Y ^ (K₁ + 1) := by ring
    _ ≤ (K₁ + 1) * Y ^ (K₁ + 1) := Nat.mul_le_mul_right _ (Nat.le_succ K₁)

#assert_computable routeIScanP

end GaloisGroups.E2E.Primitive.RouteI

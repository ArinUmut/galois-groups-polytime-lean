import GaloisGroups.E2E.Geometry.YGram4

/-!
# Family (Y), computable layer: the Gram search finds the scalars (step 5)

For `P : CoordPack Lb bs ι` and `Btr P B = Bg b` (`b a = bcoef P B a`, `b a ≠ 0` for `a < m/2`):
`gramB_spec`: `σ (gramB a) = b a / b 0` for `a < m / 2`, provided `zrB out T₀ (bs 0)` is the zero set of `B`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}

theorem labelOfA_spec (w : Fin (k + 2) → FeN Lb bs) (h : ∃ y, acoord (k := k) Lb bs y = w) :
    acoord (k := k) Lb bs (labelOfA (k := k) Lb bs w) = w := by
  obtain ⟨y₀, hy₀⟩ := h
  unfold labelOfA
  rcases hf : (List.finRange n).find? fun y => decide (acoord (k := k) Lb bs y = w) with _ | y
  · exfalso
    have := List.find?_eq_none.1 hf y₀ (List.mem_finRange y₀)
    simp [hy₀] at this
  · have := List.find?_some hf
    simpa using this

section Search

variable (P : CoordPack Lb bs (k := k) ι)

include P

theorem kv_inj : Function.Injective (kv P) := by
  intro x y h
  rw [kv_eq, kv_eq] at h
  have h1 := (vmap P.ρ (k + 2)).injective h
  have h2 := P.M.injective h1
  exact ι.injective (sub_left_injective h2)

theorem kv_surj (q : Fin (k + 2) → K) : ∃ y, kv P y = q := by
  refine ⟨ι.symm (ι (affO bs) + P.M.symm ((vmap P.ρ (k + 2)).symm q)), ?_⟩
  rw [kv_eq]
  simp

theorem acoord_base (x : Fin n) (j : Fin (k + 2)) :
    Bse (Lb := Lb) (bs := bs) (k := k) (acoord (k := k) Lb bs x j) := P.D.base (ptN Lb bs x) j.succ

theorem acoord_of_kv (w : Fin (k + 2) → FeN Lb bs)
    (hw : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (w j)) (y : Fin n)
    (h : ∀ j, P.σ (w j) = kv P y j) : acoord (k := k) Lb bs y = w := by
  funext j
  exact P.D.inj _ _ (P.D.base (ptN Lb bs y) j.succ) (hw j) (by rw [h j]; rfl)

theorem ptVec_base (a : ℕ) (j : Fin (k + 2)) :
    Bse (Lb := Lb) (bs := bs) (k := k) (ptVec Lb bs (k := k) a j) := by
  unfold ptVec
  split_ifs
  · exact oP_base P.D
  · exact zP_base P.D

theorem σ_ptVec (a : ℕ) (j : Fin (k + 2)) :
    P.σ (ptVec Lb bs (k := k) a j) = pvec (k + 2) a j := by
  unfold ptVec pvec
  split_ifs
  · exact σ_oP P.D
  · exact σ_zP P.D

theorem acoord_ptVec (a : ℕ) {pS : Fin n} (h : kv P pS = pvec (k + 2) a) :
    labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a) = pS := by
  have h1 : acoord (k := k) Lb bs pS = ptVec Lb bs (k := k) a :=
    acoord_of_kv P _ (ptVec_base P a) pS fun j => by rw [σ_ptVec P a j, ← h]
  have h2 := labelOfA_spec (Lb := Lb) (bs := bs) (k := k) (ptVec Lb bs (k := k) a) ⟨pS, h1⟩
  apply kv_inj P
  funext j
  show P.σ (acoord (k := k) Lb bs _ j) = P.σ (acoord (k := k) Lb bs pS j)
  rw [h2, h1]

end Search

end GaloisGroups.E2E.Geometry

import GaloisGroups.E2E.Geometry.YOps8
import GaloisGroups.E2E.Geometry.YSound2
import GaloisGroups.E2E.Geometry.YSound1

/-!
# Family (Y), q ≥ 3: soundness of the computed generators (step 3)

`compY_sound`: for `G` with `V ⋊ Sp(B) ≤ ι G ι⁻¹ ≤ V ⋊ ΓSp(B)` and orbit data `out`, any affinely
independent `bs` (`indepB`) and any three-element `T₀` for which `checkG` passes, the lists
`gensSY`, `gensAY` generate `tr ι⁻¹ (ASp B)` and `tr ι⁻¹ (AΓSp B)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}

section Base0

variable {K : Type} [Field K] {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
  (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) (out : List (List (Finset (Fin n))))
  (T₀ : Finset (Fin n))

include D

theorem gramB_base0 (a : ℕ) : Bse (Lb := Lb) (bs := bs) (k := k) (gramB Lb bs (k := k) out T₀ a) := by
  unfold gramB
  split_ifs
  · exact oP_base D
  · exact negP_base D _

theorem gramN_base0 (a : ℕ) : Bse (Lb := Lb) (bs := bs) (k := k) (gramN Lb bs (k := k) out T₀ a) :=
  negP_base D _

theorem gramN_neg (a : ℕ) :
    σ (gramN Lb bs (k := k) out T₀ a) = - σ (gramB Lb bs (k := k) out T₀ a) := by
  unfold gramN
  exact (negP_spec D (gramB_base0 D out T₀ a)).2

end Base0

section Sound

variable {K : Type} [Field K] [Finite K] {G : Subgroup (Perm (Fin n))}
  {out : List (List (Finset (Fin n)))}

theorem checkG_unpack {T₀ : Finset (Fin n)} (h : checkG Lb bs (k := k) out T₀ = true) :
    (k + 2) % 2 = 0 ∧ (∀ a, a < (k + 2) / 2 → gramB Lb bs (k := k) out T₀ a ≠ zP Lb bs (k := k)) ∧
    ∀ x y, zrB out T₀ (affO bs) x y = true ↔
      bformC Lb bs (gramB Lb bs (k := k) out T₀) (gramN Lb bs (k := k) out T₀)
        (acoord (k := k) Lb bs x) (acoord (k := k) Lb bs y) = zP Lb bs (k := k) := by
  unfold checkG at h
  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨by simpa using h0, fun a ha => ?_, fun x y => ?_⟩
  · have := h1 a (List.mem_range.2 ha)
    simpa using this
  · have := h2 x (List.mem_finRange x)
    rw [List.all_eq_true] at this
    exact of_decide_eq_true (this y (List.mem_finRange y))

end Sound

end GaloisGroups.E2E.Geometry

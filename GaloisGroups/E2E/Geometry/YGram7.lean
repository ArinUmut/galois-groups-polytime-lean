import GaloisGroups.E2E.Geometry.YGram6

/-!
# Family (Y), computable layer: the check passes for the right candidate (step 7)

`checkG_complete`: under the hypotheses of `gramB_spec` (and `1 ≤ (k+2)/2`), `checkG Lb bs out T₀ = true`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}

section Base

variable {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
  (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
include D

theorem negP_base (a : FeN Lb bs) : Bse (Lb := Lb) (bs := bs) (k := k) (negP Lb bs (k := k) a) := by
  unfold negP
  rcases hf : (baseL Lb bs (k := k)).find? fun t => decide (aP Lb bs (k := k) a t = zP Lb bs (k := k)) with _ | t
  · exact zP_base D
  · exact (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).1 (List.mem_of_find?_eq_some hf)

theorem invP_base (a : FeN Lb bs) : Bse (Lb := Lb) (bs := bs) (k := k) (invP Lb bs (k := k) a) := by
  unfold invP
  rcases hf : (baseL Lb bs (k := k)).find? fun t => decide (mP Lb bs (k := k) a t = oP Lb bs (k := k)) with _ | t
  · exact zP_base D
  · exact (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).1 (List.mem_of_find?_eq_some hf)

end Base

section Check

variable (P : CoordPack Lb bs (k := k) ι) {B : LinearMap.BilinForm K (Fin (k + 2) → K)}
  (hBa : B.IsAlt) (hPart : PartialSymp B (fun i => ι (bs i) - ι (bs 0)) (k + 2))
  (hm : (k + 2) % 2 = 0) (out : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n))
  (hZ : ∀ x y, zrB out T₀ (affO bs) x y = true ↔
    B (ι x - ι (affO bs)) (ι y - ι (affO bs)) = 0)

include P hBa hPart hm hZ

theorem gramB_all (a : ℕ) (ha : a < (k + 2) / 2) :
    Bse (Lb := Lb) (bs := bs) (k := k) (gramB Lb bs (k := k) out T₀ a) ∧
      P.σ (gramB Lb bs (k := k) out T₀ a) = bcoef P B a / bcoef P B 0 := by
  by_cases h0 : a = 0
  · subst h0
    have hb0 : bcoef P B 0 ≠ 0 := bcoef_ne P hBa hPart hm ha
    unfold gramB
    rw [if_pos rfl]
    exact ⟨oP_base P.D, by rw [σ_oP P.D, div_self hb0]⟩
  · exact gramB_spec P hBa hPart hm out T₀ hZ (by omega) ha

theorem gramB_base (a : ℕ) : Bse (Lb := Lb) (bs := bs) (k := k) (gramB Lb bs (k := k) out T₀ a) := by
  unfold gramB
  split_ifs
  · exact oP_base P.D
  · exact negP_base P.D _

theorem gramN_base (a : ℕ) : Bse (Lb := Lb) (bs := bs) (k := k) (gramN Lb bs (k := k) out T₀ a) :=
  negP_base P.D _

theorem σ_bformC (x y : Fin n) :
    P.σ (bformC Lb bs (gramB Lb bs (k := k) out T₀) (gramN Lb bs (k := k) out T₀)
      (acoord (k := k) Lb bs x) (acoord (k := k) Lb bs y)) =
      (bcoef P B 0)⁻¹ * Bg (bcoef P B) (kv P x) (kv P y) := by
  obtain ⟨-, h⟩ := bformC_spec P.D (k := k) (gramB_base P hBa hPart hm out T₀ hZ)
    (gramN_base P hBa hPart hm out T₀ hZ) (fun j => acoord_base P x j) (fun j => acoord_base P y j)
  rw [h, Bg_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_range] at ha
  obtain ⟨-, hg⟩ := gramB_all P hBa hPart hm out T₀ hZ a ha
  have hn : P.σ (gramN Lb bs (k := k) out T₀ a) = - (bcoef P B a / bcoef P B 0) := by
    unfold gramN
    rw [(negP_spec P.D (gramB_base P hBa hPart hm out T₀ hZ a)).2, hg]
  have hent : ∀ (z : Fin n) (i : ℕ), P.σ (ent Lb bs (acoord (k := k) Lb bs z) i) = pe (kv P z) i := by
    intro z i
    by_cases hi : i < k + 2
    · rw [σ_ent P.D i hi]; unfold pe; rw [dif_pos hi]; rfl
    · rw [σ_ent_ge P.D i hi]; unfold pe; rw [dif_neg hi]
  rw [hn, hg, hent, hent, hent, hent]
  ring

theorem checkG_complete (hh : 1 ≤ (k + 2) / 2) : checkG Lb bs (k := k) out T₀ = true := by
  have hb0 : bcoef P B 0 ≠ 0 := bcoef_ne P hBa hPart hm (by omega)
  unfold checkG
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨by simpa using hm, ?_⟩, ?_⟩
  · rw [List.all_eq_true]
    intro a ha
    rw [List.mem_range] at ha
    simp only [decide_eq_true_eq]
    intro h0
    obtain ⟨-, hg⟩ := gramB_all P hBa hPart hm out T₀ hZ a ha
    rw [h0, σ_zP P.D] at hg
    exact div_ne_zero (bcoef_ne P hBa hPart hm ha) hb0 hg.symm
  · rw [List.all_eq_true]
    intro x _
    rw [List.all_eq_true]
    intro y _
    simp only [decide_eq_true_eq]
    rw [zr_iff_Bg P hBa hPart hm out T₀ hZ]
    have hbase := (bformC_spec P.D (k := k) (gramB_base P hBa hPart hm out T₀ hZ)
      (gramN_base P hBa hPart hm out T₀ hZ) (fun j => acoord_base P x j) (fun j => acoord_base P y j)).1
    constructor
    · intro h
      apply P.D.inj _ _ hbase (zP_base P.D)
      rw [σ_bformC P hBa hPart hm out T₀ hZ, h, mul_zero, σ_zP P.D]
    · intro h
      have := congrArg P.σ h
      rw [σ_bformC P hBa hPart hm out T₀ hZ, σ_zP P.D] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hb0)

end Check

end GaloisGroups.E2E.Geometry

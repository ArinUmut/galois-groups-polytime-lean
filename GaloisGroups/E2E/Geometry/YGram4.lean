import GaloisGroups.E2E.Geometry.YGram3
import GaloisGroups.E2E.Geometry.YBlock
import GaloisGroups.E2E.Geometry.FormTransport

/-!
# Family (Y), computable layer: the transported form is block diagonal (step 4)

Setting: `B` a nondegenerate alternating form on `K^m` (`m = k + 2`), `w i = ι (bs i) - ι (bs 0)`
a partial symplectic family of length `m` (`PartialSymp B w m`), `P : CoordPack Lb bs ι`, and
`B'' = formMap P.ρ (formComp B P.M)`.

* `form_kappa`: `B'' (κ x) (κ y) = ρ (B (ι x - ι o) (ι y - ι o))`;
* `form_block`: `B'' = Bg b` with `b a = B'' e_{2a} e_{2a+1}`, and `b a ≠ 0` for `a < m/2`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}

/-- The transported form. -/
def Btr (P : CoordPack Lb bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K)) :
    LinearMap.BilinForm K (Fin (k + 2) → K) :=
  formMap P.ρ (formComp B P.M)

/-- The coordinates of a label, as a vector over `K`. -/
def kv (P : CoordPack Lb bs (k := k) ι) (x : Fin n) : Fin (k + 2) → K :=
  fun j => P.σ (acoord (k := k) Lb bs x j)

theorem kv_eq (P : CoordPack Lb bs (k := k) ι) (x : Fin n) :
    kv P x = vmap P.ρ (k + 2) (P.M (ι x - ι (affO bs))) := P.hco x

theorem form_kappa (P : CoordPack Lb bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K))
    (x y : Fin n) :
    Btr P B (kv P x) (kv P y) = P.ρ (B (ι x - ι (affO bs)) (ι y - ι (affO bs))) := by
  rw [kv_eq, kv_eq]
  simp [Btr, formMap_apply]

theorem Btr_isAlt (P : CoordPack Lb bs (k := k) ι) {B : LinearMap.BilinForm K (Fin (k + 2) → K)}
    (hB : B.IsAlt) : (Btr P B).IsAlt := formMap_isAlt P.ρ (formComp_isAlt hB P.M)

theorem Btr_nondegenerate (P : CoordPack Lb bs (k := k) ι)
    {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hB : B.Nondegenerate) :
    (Btr P B).Nondegenerate := formMap_nondegenerate P.ρ (formComp_nondegenerate hB P.M)

/-- The coordinates of the frame point `bs (s + 1)`: `ρ (c_s) e_s`. -/
theorem kv_frame (P : CoordPack Lb bs (k := k) ι) (s : Fin (k + 2)) :
    ∃ c : K, c ≠ 0 ∧ kv P (bs (s.1 + 1)) = c • (Pi.single s 1 : Fin (k + 2) → K) := by
  obtain ⟨c, hc, h⟩ := P.hax s
  refine ⟨P.ρ c, fun h0 => hc (P.ρ.injective (by simpa using h0)), ?_⟩
  rw [kv_eq, h]
  funext j
  by_cases hj : j = s
  · subst hj; simp [vmap]
  · simp [vmap, Pi.single_apply, hj]

section Blocks

variable (P : CoordPack Lb bs (k := k) ι) {B : LinearMap.BilinForm K (Fin (k + 2) → K)}
  (hBa : B.IsAlt) (hPart : PartialSymp B (fun i => ι (bs i) - ι (bs 0)) (k + 2))

include hBa hPart

/-- `B''` on frame vectors. -/
theorem Btr_frame (s t : Fin (k + 2)) :
    ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ c * d * Btr P B (Pi.single s 1) (Pi.single t 1) =
      P.ρ (B (ι (bs (s.1 + 1)) - ι (bs 0)) (ι (bs (t.1 + 1)) - ι (bs 0))) := by
  obtain ⟨c, hc, hcs⟩ := kv_frame P s
  obtain ⟨d, hd, hdt⟩ := kv_frame P t
  refine ⟨c, d, hc, hd, ?_⟩
  have := form_kappa P B (bs (s.1 + 1)) (bs (t.1 + 1))
  rw [hcs, hdt, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  have e : bs 0 = affO bs := rfl
  rw [e]
  linear_combination this

/-- The scalars of the blocks. -/
def bcoef (P : CoordPack Lb bs (k := k) ι) (B : LinearMap.BilinForm K (Fin (k + 2) → K)) (a : ℕ) : K :=
  if h : 2 * a + 1 < k + 2 then
    Btr P B (Pi.single ⟨2 * a, by omega⟩ 1) (Pi.single ⟨2 * a + 1, h⟩ 1) else 0

theorem Btr_entry (s t : Fin (k + 2)) :
    Btr P B (Pi.single s 1) (Pi.single t 1) = blockEntry (bcoef P B) s.1 t.1 := by
  unfold blockEntry
  have hs := s.2
  have ht := t.2
  by_cases h1 : s.1 % 2 = 0 ∧ t.1 = s.1 + 1
  · rw [if_pos h1]
    have hlt : 2 * (s.1 / 2) + 1 < k + 2 := by have := t.2; omega
    unfold bcoef
    rw [dif_pos hlt]
    have e1 : (⟨2 * (s.1 / 2), by omega⟩ : Fin (k + 2)) = s := Fin.ext (by dsimp only; omega)
    have e2 : (⟨2 * (s.1 / 2) + 1, hlt⟩ : Fin (k + 2)) = t := Fin.ext (by dsimp only; omega)
    rw [e1, e2]
  · rw [if_neg h1]
    by_cases h2 : s.1 % 2 = 1 ∧ t.1 + 1 = s.1
    · rw [if_pos h2]
      have hlt : 2 * (s.1 / 2) + 1 < k + 2 := by have := s.2; omega
      unfold bcoef
      rw [dif_pos hlt]
      have e1 : (⟨2 * (s.1 / 2), by omega⟩ : Fin (k + 2)) = t := Fin.ext (by dsimp only; omega)
      have e2 : (⟨2 * (s.1 / 2) + 1, hlt⟩ : Fin (k + 2)) = s := Fin.ext (by dsimp only; omega)
      rw [e1, e2, ← LinearMap.BilinForm.IsAlt.neg_eq (Btr_isAlt P hBa) (Pi.single t 1) (Pi.single s 1)]
    · rw [if_neg h2]
      by_cases hst : s = t
      · subst hst
        exact Btr_isAlt P hBa _
      · obtain ⟨c, d, hc, hd, hcd⟩ := Btr_frame P hBa hPart s t
        have h0 : B (ι (bs (s.1 + 1)) - ι (bs 0)) (ι (bs (t.1 + 1)) - ι (bs 0)) = 0 := by
          have := partial_ortho hBa hPart (i := s.1 + 1) (j := t.1 + 1) (by omega) (by omega)
            (by have := s.2; omega) (by have := t.2; omega) (fun h => hst (Fin.ext (by omega)))
            (by unfold partner; split_ifs <;> omega)
          simpa using this
        rw [h0, map_zero] at hcd
        exact (mul_eq_zero.1 hcd).resolve_left (mul_ne_zero hc hd)

theorem Btr_eq_Bg (hm : (k + 2) % 2 = 0) : Btr P B = Bg (bcoef P B) := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun K (Fin (k + 2))) fun s t => ?_
  simp only [Pi.basisFun_apply]
  rw [Bg_basis _ hm, Btr_entry P hBa hPart]

theorem bcoef_ne (hm : (k + 2) % 2 = 0) {a : ℕ} (ha : a < (k + 2) / 2) : bcoef P B a ≠ 0 := by
  have hlt : 2 * a + 1 < k + 2 := by omega
  unfold bcoef
  rw [dif_pos hlt]
  obtain ⟨c, d, hc, hd, hcd⟩ := Btr_frame P hBa hPart ⟨2 * a, by omega⟩ ⟨2 * a + 1, hlt⟩
  intro h0
  rw [h0, mul_zero] at hcd
  have hne := partial_pair hBa hPart (j := 2 * a + 1) (by omega) (by omega) (by
    unfold partner; rw [if_pos (by omega)]; omega)
  have hp : partner (2 * a + 1) = 2 * a + 2 := by unfold partner; rw [if_pos (by omega)]
  rw [hp] at hne
  apply hne
  have := P.ρ.injective (hcd.symm.trans (map_zero P.ρ).symm)
  simpa using this
end Blocks

end GaloisGroups.E2E.Geometry

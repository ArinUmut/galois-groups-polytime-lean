import GaloisGroups.E2E.Geometry.CompBase
import GaloisGroups.E2E.Geometry.CoordAlg

/-!
# Computable von Staudt operations and homogeneous coordinates (computable layer, step 3)

Computable twins, for a Boolean line relation `Lb` on `Fin n`, of `vsAdd`, `vsMul`, `H0`, `projC`,
`center`, `ratio`, `coordWith`, each proved equal to the classical definition for `L = LR Lb`:
`vsAddC_eq`, `vsMulC_eq`, `mem_H0b_iff`, `projCC_eq`, `centerC_eq`, `ratioC_eq`, `coordWithC_eq`.

Uncharged local work: each function is a constant number of `meetC`, `spanC` and `uchooseC` calls.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups

variable {n k : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (e u : Fin (k + 3) → Fin n)

/-- Computable von Staudt addition. -/
def vsAddC (a b : Fin n) : Fin n :=
  meetC Lb (meetC Lb a (e (i2 k)) (u (i2 k)) (e (i1 k)) a)
    (meetC Lb (u (i2 k)) b (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i1 k)) a

/-- Computable von Staudt multiplication. -/
def vsMulC (a b : Fin n) : Fin n :=
  meetC Lb (meetC Lb b (meetC Lb (u (i1 k)) (u (i2 k)) (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i2 k)) a)
    (meetC Lb (u (i2 k)) a (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i1 k)) a

theorem vsAddC_eq (a b : Fin n) : vsAddC Lb e u a b = vsAdd (LR Lb) e u a b := by
  simp only [vsAddC, vsAdd, meetC_eq]

theorem vsMulC_eq (a b : Fin n) : vsMulC Lb e u a b = vsMul (LR Lb) e u a b := by
  simp only [vsMulC, vsMul, meetC_eq]

/-- The coordinate hyperplane. -/
def H0b : Finset (Fin n) := spanC Lb ((Finset.univ.filter fun i : Fin (k + 3) => i ≠ i0 k).image e)

theorem mem_H0b_iff (x : Fin n) : x ∈ H0b Lb e ↔ x ∈ H0 (LR Lb) e := by
  unfold H0b H0
  rw [← Finset.mem_coe, ← spanC_eq]
  simp [Finset.coe_image, Finset.coe_filter]

/-- Computable `projC`. -/
def projCC (j : Fin (k + 3)) (x : Fin n) : Fin n :=
  uchooseC (fun p => OnJb Lb (e (i0 k)) (e j) p &&
    decide (p ∈ spanC Lb ((Finset.univ.filter fun i : Fin (k + 3) => i ≠ i0 k ∧ i ≠ j).image e ∪ {x})))
    (e (i0 k))

theorem projCC_eq (j : Fin (k + 3)) (x : Fin n) : projCC Lb e j x = projC (LR Lb) e j x := by
  unfold projCC projC
  refine uchooseC_eq _ (fun p => ?_) _
  simp only [Bool.and_eq_true, OnJb_iff, decide_eq_true_eq]
  rw [← Finset.mem_coe, ← spanC_eq]
  simp [Finset.coe_image, Finset.coe_filter, Finset.coe_union]

/-- Computable `center`. -/
def centerC (j : Fin (k + 3)) : Fin n :=
  meetC Lb (e j) (e (i1 k)) (u j) (u (i1 k)) (e (i0 k))

theorem centerC_eq (j : Fin (k + 3)) : centerC Lb e u j = center (LR Lb) e u j := by
  simp only [centerC, center, meetC_eq]

/-- Computable `ratio`. -/
def ratioC (j : Fin (k + 3)) (x : Fin n) : Fin n :=
  if j = i1 k then projCC Lb e j x
  else meetC Lb (projCC Lb e j x) (centerC Lb e u j) (e (i0 k)) (e (i1 k)) (e (i0 k))

theorem ratioC_eq (j : Fin (k + 3)) (x : Fin n) : ratioC Lb e u j x = ratio (LR Lb) e u j x := by
  unfold ratioC ratio
  split_ifs
  · exact projCC_eq Lb e j x
  · rw [meetC_eq, projCC_eq, centerC_eq]

/-- Computable `coordWith`. -/
def coordWithC (yf : Fin n → Fin n) (x : Fin n) (i : Fin (k + 3)) : Fin n :=
  if x ∈ H0b Lb e then (if i = i0 k then e (i0 k) else ratioC Lb e u i (yf x))
  else (if i = i0 k then u (i1 k) else ratioC Lb e u i x)

theorem coordWithC_eq (yf : Fin n → Fin n) (x : Fin n) (i : Fin (k + 3)) :
    coordWithC Lb e u yf x i = coordWith (LR Lb) e u yf x i := by
  classical
  unfold coordWithC coordWith
  simp only [mem_H0b_iff, ratioC_eq]

end GaloisGroups.E2E.Geometry

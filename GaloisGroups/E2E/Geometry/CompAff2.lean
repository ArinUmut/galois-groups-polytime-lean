import GaloisGroups.E2E.Geometry.CompHat3
import GaloisGroups.E2E.Geometry.CompAff1
import GaloisGroups.E2E.Geometry.CompFrameC
import GaloisGroups.E2E.Geometry.AffineModel

/-!
# The affine frame in the computed closure (affine step 5)

Given a sequence of labels `bs : ℕ → Fin n` (an affinely independent sequence starting at the origin
`o = bs 0`), the closure has `N = hatN Lb o` points (`ptN a`: the point `a`, `dirOf b`: the direction of
the line `o b`). The frame `affE`: `e 0 = pt o`, `e i = dirOf (bs i)` for `i ≥ 1`; the unit and third
points are those of `frameU`, `yfC` for the line relation `LHatB`.

* `repPt b`: the canonical representative of the line `o b` (a search in `dirs`);
* `affFrame Lb bs k : FrameC N k`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)

/-- The origin. -/
def affO : Fin n := bs 0

instance : NeZero (hatN Lb (affO bs)) := ⟨by unfold hatN; have := NeZero.pos n; omega⟩

/-- The point `a` of the closure. -/
def ptN (a : Fin n) : Fin (hatN Lb (affO bs)) := ⟨a.1, by unfold hatN; omega⟩

/-- The canonical representative of the line `o b`. -/
def repPt (b : Fin n) : Fin n :=
  ((dirs Lb (affO bs)).find? fun r => OnJb Lb (affO bs) b r).getD (affO bs)

/-- The direction of the line `o b`. -/
def dirOf (b : Fin n) : Fin (hatN Lb (affO bs)) :=
  if h : repPt Lb bs b ∈ dirs Lb (affO bs) then
    ⟨dirIndex Lb (affO bs) (repPt Lb bs b), dirIndex_lt _ _ h⟩
  else ptN Lb bs (affO bs)

/-- The affine frame in the closure. -/
def affE (k : ℕ) : Fin (k + 3) → Fin (hatN Lb (affO bs)) := fun i =>
  if i = i0 k then ptN Lb bs (affO bs) else dirOf Lb bs (bs i.1)

/-- The computed frame record of the closure. -/
def affFrame (k : ℕ) : FrameC (hatN Lb (affO bs)) k :=
  ⟨affE Lb bs k, frameU (LHatB Lb (affO bs)) (affE Lb bs k),
    yfC (LHatB Lb (affO bs)) (affE Lb bs k)⟩

theorem decode_inj {i j : Fin (hatN Lb (affO bs))}
    (h : decode Lb (affO bs) i = decode Lb (affO bs) j) : i = j := by
  unfold decode at h
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · rw [dif_pos hi, dif_pos hj] at h
    exact Fin.ext (by simpa using congrArg (fun s => match s with | .inl a => a.1 | .inr a => a.1) h)
  · rw [dif_pos hi, dif_neg hj] at h; exact absurd h (by simp)
  · rw [dif_neg hi, dif_pos hj] at h; exact absurd h (by simp)
  · rw [dif_neg hi, dif_neg hj] at h
    have hi' : i.1 - n < (dirs Lb (affO bs)).length := by have := i.2; unfold hatN at this; omega
    have hj' : j.1 - n < (dirs Lb (affO bs)).length := by have := j.2; unfold hatN at this; omega
    simp only [Sum.inr.injEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hj', Option.getD_some] at h
    have := (nodup_dirs Lb (affO bs)).getElem_inj_iff.1 h
    exact Fin.ext (by omega)

end GaloisGroups.E2E.Geometry

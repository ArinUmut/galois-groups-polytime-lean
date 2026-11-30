import GaloisGroups.E2E.Geometry.CompFrame

/-!
# Frame data (computable layer)

`FrameC n k`: a computed frame `e`, unit points `u` and third points `yf` of the line structure on
`Fin n`, of dimension `k + 3`. `gFrame Lb k` is the greedy frame of `CompFrame` (projective case);
the affine case uses a frame adapted to the origin and the directions (`CompAffine`).
-/

namespace GaloisGroups.E2E.Geometry

/-- A computed frame with unit and third points. -/
structure FrameC (n k : ℕ) where
  e : Fin (k + 3) → Fin n
  u : Fin (k + 3) → Fin n
  yf : Fin n → Fin n

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (k : ℕ)

/-- The greedy frame. -/
def gFrame : FrameC n k :=
  ⟨frameE Lb k, frameU Lb (frameE Lb k), yfC Lb (frameE Lb k)⟩

end GaloisGroups.E2E.Geometry

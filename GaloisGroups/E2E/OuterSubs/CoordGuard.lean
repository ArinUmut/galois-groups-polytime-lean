import GaloisGroups.E2E.OuterSubs.SetBlocksDef
import GaloisGroups.E2E.Geometry.DispatchLine
import GaloisGroups.E2E.Geometry.RecognizeL2

/-!
# The dispatcher test of the coordinatization program

The program takes the polynomial projective branch exactly when `cstarNEB` and `vyB` both hold.
The affine families fail `vyB` (`not_vy_aff`), and the exceptional families (`Y` with `q = 2`, and
`Q`) have `C_* = ∅`, so in both cases the program falls back to the block search.
-/

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- An affine line structure fails the Veblen-Young test, so the projective branch is not taken. -/
theorem guard_false_aff {n : ℕ} [NeZero n] {K : Type} [Field K] [Finite K] {m : ℕ} (hm : 2 ≤ m)
    (hK : 3 ≤ Nat.card K) {out3 : List (List (Finset (Fin n)))}
    {ι : Fin n ≃ (Fin m → K)}
    (hι : IsLineIso (LR (lineB out3)) (AffOnLine (K := K)) ι) :
    (cstarNEB out3 && vyB (lineB out3)) = false := by
  have hvy : vyB (lineB out3) = false := by
    by_contra hne
    have hv := (vyB_iff _).1 (by simpa using hne)
    exact not_vy_aff (exists_three_of_card hK) hm ((hι.vy_iff).1 hv)
  rw [hvy]
  simp

/-- If no triple is collinear, the dispatcher does not take the affine branch, hence not the
projective one either. -/
theorem guard_false_cstar {n : ℕ} {out3 : List (List (Finset (Fin n)))}
    (h : cstarNEB out3 = false) :
    (cstarNEB out3 && vyB (lineB out3)) = false := by
  rw [h]
  simp

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.CoordYForm
import GaloisGroups.E2E.OuterSubs.CoordComp2
import GaloisGroups.E2E.OuterSubs.CoordFastAffDef
import GaloisGroups.E2E.OuterSubs.TableIsoExists2
import GaloisGroups.E2E.Interface.Computable

/-!
# The `(Y)` coordinate search: the affine reconstruction corrected by the symplectic form

The affine reconstruction `coordFastAff` uses only the line structure, so its output is an affine
coordinate change defined up to `AΓL` and is not in `AΓSp` in general. Family (Y) therefore needs the
symplectic data of the `3`-set orbit partition: the perpendicular block `T₀ = foundT …` and the Gram
scalars `gramB …` reconstruct the form in the base-line coordinates (`YAffine.compY_sound`,
`YGram7.checkG_complete`). `coordFastY` runs the same two-line table search as `coordFastAff`, then
composes the composed affine map with the diagonal map that scales the `2a`-th coordinate by
`φ (gramB R3 a) · (gramB O3 a)⁻¹`, the ratio of the two reconstructed block scalars. Since the two
reconstructed forms are nonzero multiples of the same transported form, that diagonal map is a
similitude between them, and the corrected coordinate change is in `AΓSp`.

Uncharged local work: `foundT`/`passY` scan the block heads (`checkG` is `n²` form evaluations);
`gramB` is `O(n² m²)`; `findTableIso2` is `O(q^4)` with `q ≤ n`; `permA` is `n` label searches and
`coordCompAff` `n` label searches of `m` entries each; the total is a fixed polynomial in `n`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- Multiplication of the even coordinates by the scalars `sc`. -/
def opDiagY {n : ℕ} {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
    (sc : ℕ → FeN Lb bs) (w : Fin (k + 2) → FeN Lb bs) : Fin (k + 2) → FeN Lb bs :=
  fun j => if j.1 % 2 = 0 then mP Lb bs (k := k) (sc (j.1 / 2)) (w j) else w j

/-- The ratio of the two reconstructed block scalars, in the complex table. -/
def yScale {n : ℕ} [NeZero n] (Lc Lr : Fin n → Fin n → Fin n → Bool) (bsc bsr : ℕ → Fin n)
    (O3 R3 : List (List (Finset (Fin n)))) (Tc Tr : Finset (Fin n)) (k : ℕ)
    (φ : FeN Lr bsr → FeN Lc bsc) (a : ℕ) : FeN Lc bsc :=
  if a < (k + 2) / 2 then
    mP Lc bsc (k := k) (φ (gramB Lr bsr (k := k) R3 Tr a))
      (invP Lc bsc (k := k) (gramB Lc bsc (k := k) O3 Tc a))
  else oP Lc bsc (k := k)

/-- **The `(Y)` coordinate search.** -/
def coordFastY {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n)))) :
    Option (Perm (Fin n)) :=
  let Lc := lineB O3
  let Lr := lineB R3
  let k := affK O3
  let oc := affO (gseq Lc)
  let or := affO (gseq Lr)
  match foundT O3 k oc, foundT R3 k or with
  | some Tc, some Tr =>
    let bsc := sseq (zrB O3 Tc oc) oc
    let bsr := sseq (zrB R3 Tr or) or
    (findTableIso2 (baseList (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (baseList (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (addP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (mulP (LHatB Lr (affO bsr)) (affFrame Lr bsr k))
      (zeroP (affFrame Lr bsr k)) (oneP (affFrame Lr bsr k))
      (addP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (mulP (LHatB Lc (affO bsc)) (affFrame Lc bsc k))
      (zeroP (affFrame Lc bsc k)) (oneP (affFrame Lc bsc k))).map fun φ =>
      permA Lc bsc (opDiagY (k := k) (yScale Lc Lr bsc bsr O3 R3 Tc Tr k φ))
        * coordCompAff (k := k) Lc Lr bsc bsr φ
  | _, _ => none

#assert_computable coordFastY
#assert_computable opDiagY
#assert_computable yScale

end GaloisGroups.E2E.OuterSubs

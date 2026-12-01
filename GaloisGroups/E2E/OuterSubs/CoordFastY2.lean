import GaloisGroups.E2E.OuterSubs.Y2CoordAux
import GaloisGroups.E2E.OuterSubs.YOrbit
import GaloisGroups.E2E.OuterSubs.SetBlocks
import GaloisGroups.E2E.OuterSubs.CoordBridge
import GaloisGroups.E2E.OuterSubs.Y2Fast
import GaloisGroups.E2E.Geometry.Y2Alg
import GaloisGroups.E2E.Geometry.Y2Comp5
import GaloisGroups.E2E.Geometry.Y2Sound2
import GaloisGroups.E2E.Geometry.Dispatch

/-!
# Family (Y) with `q = 2`: the polynomial coordinatization

The public recognition of (Y2) already reconstructs the affine coordinates from the completion
relation `complB` and the 3-set orbits: `coordsY2 cp o m x = M (ι x - ι o)` for a linear bijection
`M` (`exists_coordPack2`), and the Gram matrix `gramM` is the symplectic form in those coordinates
(`BD_gramM_eq_formComp`). The coordinatization runs the same reconstruction on the complex and on
the residue orbit structures; the two coordinate systems differ by a linear isometry of the
reconstructed forms, computed by `findIsom2` (`Y2CoordAux`).

The public `coordsY2`/`asgR` (`Geometry/Y2Comp2.lean`) is a depth-`m` recursive function that
re-evaluates the previous round at every label of every step, so evaluating it directly is
super-polynomial in `n`. The program computes the rounds once (`Y2Fast.roundsR`) as the memoized
assignment list `AsgL n m`, and uses the fast pieces `frameQL`, `ccL`, `gramML`, `check2L`,
`labelOf2L` and `y2Head3L`, whose `_eq` lemmas identify them with the public functions.
`coordFastY2_fast_eq_slow` identifies the program with its previous body `coordFastY2Slow`.

`y2Head3 out3 outT3 outT4 m o` is the first block head of `out3` with three elements whose Gram
form passes `check2`; `coordFastY2` returns the label permutation `x ↦ labelOf2 (T (cc x))`.

Uncharged local work, with `n` the number of labels, `m = Nat.log 2 n`, `h` the number of block
heads of the two orbit lists and `s` the total number of stored 3-sets:

* `roundsR`: `m` rounds, each a pass over the `n` labels for the first unassigned label and a pass
  for the completion witness, `O(m n³)` cell reads (`getL` reads a length-`n` list);
* `y2Head3L`: at most `h` block heads, each `check2L` an `n²` pass of an `m²`-term form plus the
  `zrB` scans: `O(h (n³ + n² m² + n² s))`;
* `gramML`: `m²` frame bits, `O(m² (n² + s))`;
* `findIsom2`: `m` Gram--Schmidt rounds over the `n²` pairs of vectors, `O(n² m⁴)`;
* the final label search: `n` searches over `Fin n` of a coordinate comparison, `O(n²(n + m))`.

Since `h, s ≤ n³` and `m = Nat.log 2 n`, the local work is a fixed polynomial in `n`. The program
does not evaluate the public `coordsY2`/`asgR` recursion.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-- The first block head of `out3` with three elements that passes `check2`.

Uncharged local steps: one pass over the block heads of `out3`, each `check2` an `n²` evaluation of
an `m²`-term form; `O(n³ m²)` ring operations. -/
def y2Head3 {n : ℕ} [NeZero n] (out3 : List (List (Finset (Fin n))))
    (outT3 : List (List (Fin 3 ↪ Fin n))) (outT4 : List (List (Fin 4 ↪ Fin n)))
    (m : ℕ) (o : Fin n) : Option (Finset (Fin n)) :=
  (out3.filterMap List.head?).find? fun T =>
    decide (T.card = 3) && check2 (complB outT3 outT4) o m out3 T

theorem y2Head3_spec {n : ℕ} [NeZero n] {out3 : List (List (Finset (Fin n)))}
    {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))} {m : ℕ}
    {o : Fin n} {T : Finset (Fin n)} (h : y2Head3 out3 outT3 outT4 m o = some T) :
    T ∈ out3.filterMap List.head? ∧ T.card = 3 ∧
      check2 (complB outT3 outT4) o m out3 T = true := by
  unfold y2Head3 at h
  have hmem := List.mem_of_find?_eq_some h
  have hpred := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  exact ⟨hmem, hpred.1, hpred.2⟩

theorem y2Head3_isSome {n : ℕ} [NeZero n] {out3 : List (List (Finset (Fin n)))}
    {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))} {m : ℕ}
    {o : Fin n} {T : Finset (Fin n)} (hmem : T ∈ out3.filterMap List.head?)
    (hcard : T.card = 3) (hchk : check2 (complB outT3 outT4) o m out3 T = true) :
    ∃ T', y2Head3 out3 outT3 outT4 m o = some T' := by
  unfold y2Head3
  rcases hf : (out3.filterMap List.head?).find? (fun T =>
      decide (T.card = 3) && check2 (complB outT3 outT4) o m out3 T) with _ | T'
  · exfalso
    have := List.find?_eq_none.1 hf T hmem
    simp [hcard, hchk] at this
  · exact ⟨T', hf⟩

/-- The fast block-head search agrees with `y2Head3` on the precomputed rounds. -/
theorem y2Head3L_eq {n m : ℕ} [NeZero n] (o : Fin n)
    (out3 : List (List (Finset (Fin n)))) (outT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 : List (List (Fin 4 ↪ Fin n))) :
    y2Head3L (roundsR (complB outT3 outT4) o m) out3 outT3 outT4 o =
      y2Head3 out3 outT3 outT4 m o := by
  unfold y2Head3L y2Head3
  simp only [check2L_eq (cp := complB outT3 outT4) (m := m)]

/-- The old body of `coordFastY2`, evaluating the public `coordsY2`/`asgR` recursion. -/
def coordFastY2Slow {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n))))
    (outT3 resT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 resT4 : List (List (Fin 4 ↪ Fin n))) : Option (Perm (Fin n)) :=
  let m := Nat.log 2 n
  let o : Fin n := dflt
  match y2Head3 O3 outT3 outT4 m o, y2Head3 R3 resT3 resT4 m o with
  | some Tc, some Tr =>
    match Y2Coord.findIsom2 m (gramM (complB outT3 outT4) o m O3 Tc)
        (gramM (complB resT3 resT4) o m R3 Tr) with
    | some T => some (permOfFun fun x =>
        labelOf2 (complB outT3 outT4) o m (T (cc (complB resT3 resT4) o m x)))
    | none => none
  | _, _ => none

/-- **The `(Y2)` coordinate search.**

The two round lists are computed once (`roundsR`) and read by the fast pieces; see the module
docstring for the polynomial bound. -/
def coordFastY2 {n : ℕ} [NeZero n] (O3 R3 : List (List (Finset (Fin n))))
    (outT3 resT3 : List (List (Fin 3 ↪ Fin n)))
    (outT4 resT4 : List (List (Fin 4 ↪ Fin n))) : Option (Perm (Fin n)) :=
  let m := Nat.log 2 n
  let o : Fin n := dflt
  let rsc := roundsR (complB outT3 outT4) o m
  let rsr := roundsR (complB resT3 resT4) o m
  match y2Head3L rsc O3 outT3 outT4 o, y2Head3L rsr R3 resT3 resT4 o with
  | some Tc, some Tr =>
    match Y2Coord.findIsom2 m (gramML rsc O3 o Tc) (gramML rsr R3 o Tr) with
    | some T => some (permOfFun fun x => labelOf2L rsc o (T (ccL rsr o x)))
    | none => none
  | _, _ => none

/-- **The program is the previous body.** -/
theorem coordFastY2_fast_eq_slow {n : ℕ} [NeZero n] :
    (coordFastY2 (n := n)) = (coordFastY2Slow (n := n)) := by
  funext O3 R3 outT3 resT3 outT4 resT4
  unfold coordFastY2 coordFastY2Slow
  simp only [y2Head3L_eq, gramML_eq, ccL_eq, labelOf2L_eq]

/-! ### The Gram matrix is the reconstructed form -/

/-- **The Gram matrix of a passing block head is the reconstructed form.** -/
theorem BD_gramM_eq_formComp {n m : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
    {outS : List (List (Finset (Fin n)))}
    {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}
    {B : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2)} {ι : Fin n ≃ (Fin m → ZMod 2)}
    (hSp : SpTransPairs) (houtS : OrbitOK G outS) (hm : 4 ≤ m) (hBa : B.IsAlt)
    (hBn : B.Nondegenerate) (hS : ASp (ZMod 2) B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp (ZMod 2) B) (o : Fin n) {T₀ : Finset (Fin n)} (hT : T₀.card = 3)
    (hchk : check2 (complB outT3 outT4) o m outS T₀ = true)
    (P : CoordPack2 (complB outT3 outT4) o ι) :
    BD (gramM (complB outT3 outT4) o m outS T₀) = formComp B P.M := by
  have hG : tr ι G = ASp (ZMod 2) B :=
    le_antisymm (hA.trans (AGammaSp_eq_ASp_two card_zmod2 B).le) hS
  obtain ⟨hnz, hzr⟩ := check2_unpack (outS := outS) hchk
  set Gm := gramM (complB outT3 outT4) o m outS T₀ with hGm
  have hnd : (BD Gm).Nondegenerate := by
    apply BD_nondegenerate_of
    intro u hu
    obtain ⟨x, rfl⟩ := cc_surjective P u
    have hxo : x ≠ o := fun e => hu (by rw [e]; exact cc_origin P)
    obtain ⟨y, hy⟩ := (hnz x).resolve_left hxo
    exact ⟨cc _ o m y, by rw [BD_apply, hy]; exact one_ne_zero⟩
  have hA' : tr ι G ≤ AGammaL (ZMod 2) (Fin m → ZMod 2) :=
    hA.trans (affineImage_mono _ _ (GammaSp_le_GammaL (K := ZMod 2) B))
  have hι : IsLineIso (LR (lineB outS)) (AffOnLine (K := ZMod 2)) ι := by
    rw [LR_lineB houtS]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp hm hBa hBn ι hS hA hxy hxz hyz
  have hinv : ∀ h ∈ Sp (ZMod 2) (Fin m → ZMod 2) (formComp B P.M), ∀ u w,
      BD Gm u w = 0 → BD Gm (h u) (h w) = 0 := by
    intro h hh u w huw
    have hhA : h ∈ ASp (ZMod 2) (formComp B P.M) := mem_affineImage_of_mem _ _ hh
    obtain ⟨g, hg, hgh⟩ := exists_of_mem_tr (ASp_le_tr2 P B hS hhA)
    have h0 : h 0 = 0 := GammaL_map_zero (ZMod 2) _ (GLV_le_GammaL _ _ (Sp_le_GLV _ _ _ hh))
    have ho : kvE2 P o = 0 := cc_origin P
    have hgo : g o = o := by
      apply (kvE2 P).injective
      rw [← hgh, ho, h0]
    obtain ⟨x, rfl⟩ := (kvE2 P).surjective u
    obtain ⟨y, rfl⟩ := (kvE2 P).surjective w
    have hxy : zrB outS T₀ o x y = true := (hzr x y).2 huw
    have hxy' := zrB_inv houtS hT ι hι hA' hg o x y hxy
    rw [hgo] at hxy'
    rw [hgh x, hgh y]
    exact (hzr _ _).1 hxy'
  obtain ⟨c, hc, hceq⟩ := prop_of_inv hSp (BD_isAlt Gm) hnd (formComp_isAlt hBa P.M)
    (formComp_nondegenerate hBn P.M) hinv
  have hc1 : c = 1 := by
    rcases eq_zero_or_one_of_card_two card_zmod2 c with h | h
    · exact absurd h hc
    · exact h
  rw [hceq, hc1, one_smul]

/-- The bridge between the two `TupOK` predicates. -/
theorem tupOK_bridge {n t : ℕ} {G : Subgroup (Perm (Fin n))}
    {out : List (List (Fin t ↪ Fin n))} :
    TupOK t G out ↔ Geometry.TupOK G t out := Iff.rfl

/-- Conjugation in the two conventions used in the development. -/
theorem conjSub_eq_tr {N : ℕ} (ι : Perm (Fin N)) (H : Subgroup (Perm (Fin N))) :
    NumberTheoryProg.conjSub ι H = tr ι H := by
  ext x
  rw [NumberTheoryProg.mem_conjSub, mem_tr]
  constructor <;> intro h <;> convert h using 1 <;> ext y <;>
    simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]

end GaloisGroups.E2E.OuterSubs

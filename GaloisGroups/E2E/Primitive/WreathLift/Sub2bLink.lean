import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase

/-!
# Case 2 nonabelian layer: linking of simple factors (`Sub2bLink`)

Blueprint `blueprint_wreathlift.md` §3.4, module 13, step (B2); `Full_B_Algorithm.md` §3.2, step 2.

Fix distinct `i = (c, a)`, `i' = (c', a') ∈ I₁`, a field `F = F_{i,i'}` and polynomials `gS = g_{c,a}`,
`gT = g_{c',a'}` over `F`, whose roots carry the labels `aS`, `aT` (both of length `B = |T|`).
For a label `x`, `linkBody` adjoins the root of `gS` to `F`, factors `gT` over the resulting field
`K₁`, and reads off the label of the root of a linear factor (`nfIsDegOne`). The pair is linked when
every label of `gS` is matched; `b2LinkP` then returns the label permutation `β_{i,i'}` (`permOfArr`).

This module is an instance of the shared giant-linking body at `m := B`. It proves the output
relation of `b2LinkP` to `linkBody`. The root-matching soundness of `linkBody`
(`GiantLinkingSound.lean`, private `testPairLinkP_linkBody_eq`) and the Galois-theoretic equivalence
"`K₁ = K₂` over `F` iff `gT` has a root in `K₁`" are not part of this file.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv

/-- Linking of two simple factors (B2). The output is `some β`, where `β` is the permutation of the
label set `Fin B` given by `linkBody` at every label, and `none` if some label is unmatched. -/
def b2LinkP (nf : NFSubProg) (B : ℕ) (F : NFData) (gS gT : NFPoly) (aS aT : List (ℚ × ℚ)) :
    GProg (Option (Perm (Fin B))) := do
  let imgs ← (List.finRange B).mapM (linkBody nf B F gS gT aS aT)
  if hB : 0 < B then
    if imgs.all Option.isSome then
      pure (permOfArr (imgs.map fun o => o.getD ⟨0, hB⟩).toArray)
    else pure none
  else pure none

#assert_computable GaloisGroups.E2E.Primitive.b2LinkP

/-- `permOfArr` returns the forward map of the array it is given. -/
private lemma permOfArr_apply_getD {n : ℕ} {fwd : Array (Fin n)} {σ : Perm (Fin n)}
    (h : permOfArr fwd = some σ) (x : Fin n) : σ x = fwd.getD x.1 x := by
  unfold permOfArr at h
  have hn : ¬ n = 0 := by have := x.isLt; omega
  simp only [hn, ↓reduceDIte] at h
  split at h
  · rename_i hsz
    split at h
    · rename_i hok
      cases h
      have hx : x.1 < fwd.size := by have := x.isLt; omega
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx]
    · simp at h
  · simp at h

/-- The `getD` of the array built from the `linkBody` results at a label `t` is the matched label. -/
private lemma getD_toArray_linkBody {B : ℕ} (g : Fin B → Option (Fin B)) (hB : 0 < B) (t y : Fin B)
    (hy : g t = some y) :
    (((List.finRange B).map g).map fun o => o.getD ⟨0, hB⟩).toArray.getD t.1 t = y := by
  have ht : t.1 < ((List.finRange B).map g).length := by simp
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  have hget : ((List.finRange B).map g)[t.1]? = some (g t) := by
    rw [List.getElem?_eq_getElem ht]
    simp
  rw [hget]
  simp [hy]

/-- When `b2LinkP` returns `some β`, every label `t` is matched by `linkBody` to a label `y`, and
`β t = y`. -/
theorem b2LinkP_some_apply (O : GOracle) (nf : NFSubProg) (B : ℕ) (F : NFData) (gS gT : NFPoly)
    (aS aT : List (ℚ × ℚ)) {β : Perm (Fin B)}
    (h : (b2LinkP nf B F gS gT aS aT).run O = some β) (t : Fin B) :
    ∃ y : Fin B, (linkBody nf B F gS gT aS aT t).run O = some y ∧ β t = y := by
  unfold b2LinkP at h
  simp only [Prog.run_bind, Prog.run_mapM] at h
  split at h
  · rename_i hB
    split at h
    · rename_i hall
      simp only [Prog.run_pure'] at h
      have hsome : ∀ x : Fin B, ∃ y, (linkBody nf B F gS gT aS aT x).run O = some y := by
        intro x
        have hx := List.all_eq_true.1 hall _ (List.mem_map_of_mem (List.mem_finRange x))
        exact Option.isSome_iff_exists.1 hx
      obtain ⟨y, hy⟩ := hsome t
      refine ⟨y, hy, ?_⟩
      rw [permOfArr_apply_getD h t]
      exact getD_toArray_linkBody _ hB t y hy
    · simp only [Prog.run_pure'] at h
      exact absurd h (by simp)
  · simp only [Prog.run_pure'] at h
    exact absurd h (by simp)

/-- If some label is unmatched by `linkBody`, then `b2LinkP` returns `none`. -/
theorem b2LinkP_none_of_unmatched (O : GOracle) (nf : NFSubProg) (B : ℕ) (F : NFData)
    (gS gT : NFPoly) (aS aT : List (ℚ × ℚ)) (t : Fin B)
    (ht : (linkBody nf B F gS gT aS aT t).run O = none) :
    (b2LinkP nf B F gS gT aS aT).run O = none := by
  unfold b2LinkP
  simp only [Prog.run_bind, Prog.run_mapM]
  split
  · split
    · rename_i hall
      exfalso
      have hx := List.all_eq_true.1 hall _ (List.mem_map_of_mem (List.mem_finRange t))
      simp [ht] at hx
    · simp
  · simp

end GaloisGroups.E2E.Primitive

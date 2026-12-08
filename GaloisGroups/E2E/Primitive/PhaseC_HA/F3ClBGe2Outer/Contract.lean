import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer

/-!
# `F3.cl b ≥ 2` QRH-free outer program: generator-length bound

Polynomial generator-length bound for the QRH-free outer program `f3ClBGe2QRHFreeP`
(`F3ClBGe2Outer/Defs.lean`). Every generator list returned by the program has at most
`n * n + 2 * n` entries, where `n = f.natDegree`.

The bound follows from the output shape `vTransGens ++ s0Gens ++ liftedQReps` of the final engine
`solveAffineOuterK0P` (`CyclotomicSLP/AffineK0.lean`) with `|liftedQReps| ≤ |cosetsA0|`, and from the
guards of `f3ClBGe2OuterCoreP`: `|transGens| ≤ e ≤ n`, `|cosetsA0| ≤ n`, `|s0Gens| ≤ n * n`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

noncomputable section

/-- Length bound for a successful `landauLabRelP` run: at most `b` permutations. -/
private theorem landauLabRelP_len_aux {O : GOracle} {K : NFData} {g : NFPoly}
    {a : List (ℚ × ℚ)} {b : ℕ} {qEls : List (Perm (Fin a.length))}
    (h : (landauLabRelP K g a b).run O = some qEls) : qEls.length ≤ b := by
  cases hL : ansLandau O K g b with
  | none => rw [run_landauLabRelP_none hL] at h; simp at h
  | some out =>
    rw [run_landauLabRelP_some hL] at h; unfold assembleRel at h
    by_cases h1 : out.roots.length = a.length
    · simp only [h1, ↓reduceDIte] at h
      split_ifs at h with h2
      rw [Option.some.injEq] at h; rw [← h, List.length_map]
      exact List.length_take_le b out.perms
    · simp only [h1, ↓reduceDIte, reduceCtorEq] at h

/-- Output length of `solveAffineOuterK0P`: the output is `vTransGens ++ s0Gens ++ liftedQReps`
with `|liftedQReps| ≤ |cosetsA0|`. -/
private theorem solveAffineOuterK0P_len_le {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ))
    (orig : Fin f.natDegree) (vTransGens s0Gens cosetsA0 : List (Perm (Fin f.natDegree)))
    (E0 : List (SLP f.natDegree)) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (solveAffineOuterK0P f a orig vTransGens s0Gens cosetsA0 E0).run O = some gens) :
    gens.length ≤ vTransGens.length + s0Gens.length + cosetsA0.length := by
  unfold solveAffineOuterK0P at hrun
  rw [Prog.run_bind] at hrun
  cases hfind : (List.finRange cosetsA0.length).find?
      (fun i => decide (cosetsA0[i.1]'i.2 = 1)) with
  | none => rw [hfind] at hrun; simp at hrun
  | some i0 =>
    rw [hfind] at hrun; dsimp only at hrun
    rw [Prog.run_bind, run_orbitP] at hrun
    by_cases hL : (orbit vTransGens orig).length = f.natDegree
    · simp only [hL, ↓reduceDIte, Prog.run_bind] at hrun
      cases hcomb : (combineSepSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).run O with
      | none => rw [hcomb] at hrun; simp at hrun
      | some θ =>
        rw [hcomb] at hrun; dsimp only at hrun
        simp only [Prog.run_bind] at hrun
        split at hrun
        · simp only [Prog.run_pure'] at hrun; cases hrun
        · next qEls hq =>
          have hqlen := landauLabRelP_len_aux hq
          split at hrun
          · simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun
            subst hrun
            simp only [List.length_append, List.length_map]
            omega
          · simp only [Prog.run_pure'] at hrun; cases hrun
    · simp only [hL, ↓reduceDIte, Prog.run_pure', reduceCtorEq] at hrun

/-- Generator-length bound for the outer program `f3ClBGe2QRHFreeP`: a returned list has at most
`n * n + 2 * n` entries, where `n = f.natDegree`. -/
theorem f3ClBGe2QRHFreeP_len_le {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ))
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f3ClBGe2QRHFreeP f a).run O = some gens) :
    gens.length ≤ f.natDegree * f.natDegree + 2 * f.natDegree := by
  have hrun' : (f3ClBGe2OuterCoreP none f a).run O = some gens := hrun
  unfold f3ClBGe2OuterCoreP at hrun'
  rw [Prog.run_bind] at hrun'
  cases hrec : (f3ClBGe2RecogP f a).run O with
  | none => rw [hrec] at hrun'; simp at hrun'
  | some M =>
    rw [hrec] at hrun'; dsimp only at hrun'
    by_cases hlen : M.transGens.length ≤ M.e ∧ M.e ≤ f.natDegree
    · rw [dite_eq_left hlen] at hrun'
      cases heTc : c2TensorPermTable? M with
      | none => rw [heTc] at hrun'; simp at hrun'
      | some eT =>
        cases hζc : ffPrimGen? (M.p ^ M.dQ) (c2FFOpsOfFieldData M.hp M.fqData) with
        | none => rw [heTc, hζc] at hrun'; simp at hrun'
        | some ζ =>
          rw [heTc, hζc] at hrun'; dsimp only at hrun'
          by_cases heven : (M.p == 2 && M.polar.xType == .orth) = true
          · simp [heven, Prog.run_pure'] at hrun'
          · simp only [heven, Bool.false_eq_true, ↓reduceIte] at hrun'
            cases hcosc : c2CosetsA0? eT M (c2FFOpsOfFieldData M.hp M.fqData)
                (c2BuildPGLB M.p M.dQ M.b M.hp M.fqData (c2FFOpsOfFieldData M.hp M.fqData)
                  (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData))) ζ with
            | none => rw [hcosc] at hrun'; simp at hrun'
            | some cosTriple =>
              rcases cosTriple with ⟨cosetsA0, dOrth, gSO?⟩
              rw [hcosc] at hrun'; dsimp only at hrun'
              by_cases hcos : cosetsA0.length ≤ f.natDegree ∧ 0 < cosetsA0.length
              · rw [dite_eq_left hcos] at hrun'
                cases hs0c : c2S0Gens? eT M (c2FFOpsOfFieldData M.hp M.fqData) ζ dOrth with
                | none => rw [hs0c] at hrun'; simp at hrun'
                | some s0Gens =>
                  rw [hs0c] at hrun'; dsimp only at hrun'
                  by_cases hs0 : s0Gens.length ≤ f.natDegree * f.natDegree
                  · rw [dite_eq_left hs0] at hrun'
                    by_cases hprs : (c2OuterSepPairs eT M (c2FFOpsOfFieldData M.hp M.fqData)
                        (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData)) ζ).length ≤
                          f.natDegree * f.natDegree ∧
                        maxPairLen (c2OuterSepPairs eT M (c2FFOpsOfFieldData M.hp M.fqData)
                          (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData)) ζ) ≤
                          f.natDegree
                    · rw [dite_eq_left hprs, Prog.run_bind] at hrun'
                      cases hmsc : (multilinearSepFamilyP f a 3 (f.natDegree ^ 3 + f.natDegree ^ 2)
                          (c2OuterSepPairs eT M (c2FFOpsOfFieldData M.hp M.fqData)
                            (c2SubElemsQ M.p M.dQ M.f₀ (c2FFOpsOfFieldData M.hp M.fqData)) ζ)).run O with
                      | none => rw [hmsc] at hrun'; simp at hrun'
                      | some ws =>
                        rw [hmsc] at hrun'; dsimp only at hrun'
                        rw [Prog.run_bind] at hrun'
                        split at hrun'
                        · simp only [Prog.run_pure'] at hrun'; cases hrun'
                        · next _E_spin _hexp =>
                          by_cases hl : (c2ProjLinesPV eT M (c2FFOpsOfFieldData M.hp M.fqData) ζ).length ≤
                              f.natDegree
                          · rw [dite_eq_left hl, Prog.run_bind] at hrun'
                            split at hrun'
                            · simp only [Prog.run_pure'] at hrun'; cases hrun'
                            · next E0 _hfc =>
                              have hsl := solveAffineOuterK0P_len_le f a _ M.transGens s0Gens
                                cosetsA0 E0 hrun'
                              calc gens.length ≤ M.transGens.length + s0Gens.length + cosetsA0.length :=
                                    hsl
                                _ ≤ f.natDegree + f.natDegree * f.natDegree + f.natDegree :=
                                    Nat.add_le_add (Nat.add_le_add (hlen.1.trans hlen.2) hs0) hcos.1
                                _ = f.natDegree * f.natDegree + 2 * f.natDegree := by ring
                          · rw [dite_eq_right hl] at hrun'; simp only [Prog.run_pure'] at hrun'
                            cases hrun'
                    · rw [dite_eq_right hprs] at hrun'; simp only [Prog.run_pure'] at hrun'
                      cases hrun'
                  · rw [dite_eq_right hs0] at hrun'; simp only [Prog.run_pure'] at hrun'
                    cases hrun'
              · rw [dite_eq_right hcos] at hrun'; simp only [Prog.run_pure'] at hrun'
                cases hrun'
    · rw [dite_eq_right hlen] at hrun'; simp only [Prog.run_pure'] at hrun'
      cases hrun'

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

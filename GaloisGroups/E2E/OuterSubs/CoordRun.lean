import GaloisGroups.E2E.OuterSubs.CoordMain
import GaloisGroups.E2E.OuterSubs.Coord

/-!
# The run of `coordMain`

The program computes the two complex orbit structures, the two separating constants and resolvents,
checks that both resolvents stay separable modulo `p`, dispatches on the geometry (`cstarNEB`,
`vyB`, the perpendicular candidate, `isPow2`) and returns the polynomial coordinate search of the
detected family (families (P), (Y), (L), (Y2)); the block search remains only for (Q).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg GaloisGroups.E2E.Geometry

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {M : OuterModel f.natDegree}
  {p : ℕ} {m : ℤ[X]} {R : List ℤ[X]}

/-- **The run of `coordMain` at a separable prime, block-search branch (family (Q))**: no collinear
triple and `n` not a power of two. -/
theorem coordMain_run (hn : f.natDegree ≠ 0) [NeZero f.natDegree]
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true)
    (hcstar : cstarNEB (setBlocks3 out3) = false) (hpow : isPow2 f.natDegree = false) :
    (coordMain f a M p m R).run O =
      coordFastQ (setBlocks3 out3) (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) out3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) out4
        (residueBlocksT 4 f.natDegree p (modBE p m) c4 R F4) := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, if_true, coordAnswer, hcstar,
    Bool.false_eq_true, if_false, hpow]

/-- **The run of `coordMain` at a separable prime, affine branch (family (L))**: the program returns
the polynomial affine coordinate search. -/
theorem coordMain_run_L (hn : f.natDegree ≠ 0) [NeZero f.natDegree]
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true)
    (hcstar : cstarNEB (setBlocks3 out3) = true)
    (hvy : vyB (lineB (setBlocks3 out3)) = false)
    (hfound : (foundT (setBlocks3 out3) (affK (setBlocks3 out3))
      (dflt : Fin f.natDegree)).isSome = false) :
    (coordMain f a M p m R).run O =
      coordFastAff (setBlocks3 out3) (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, if_true, coordAnswer, hcstar, if_true,
    hvy, Bool.false_eq_true, if_false, hfound]

/-- **The run of `coordMain` at a separable prime, (Y) branch**: the program returns the corrected
affine symplectic coordinate search. -/
theorem coordMain_run_Y (hn : f.natDegree ≠ 0) [NeZero f.natDegree]
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true)
    (hcstar : cstarNEB (setBlocks3 out3) = true)
    (hvy : vyB (lineB (setBlocks3 out3)) = false)
    (hfound : (foundT (setBlocks3 out3) (affK (setBlocks3 out3))
      (dflt : Fin f.natDegree)).isSome = true) :
    (coordMain f a M p m R).run O =
      coordFastY (setBlocks3 out3) (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, if_true, coordAnswer, hcstar, if_true,
    hvy, Bool.false_eq_true, if_false, hfound, if_true]

/-- **The run of `coordMain` at a separable prime, (Y2) branch**: no collinear triple and `n` a
power of two. -/
theorem coordMain_run_Y2 (hn : f.natDegree ≠ 0) [NeZero f.natDegree]
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true)
    (hcstar : cstarNEB (setBlocks3 out3) = false) (hpow : isPow2 f.natDegree = true) :
    (coordMain f a M p m R).run O =
      coordFastY2 (setBlocks3 out3) (setBlocks3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) out3
        (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3) out4
        (residueBlocksT 4 f.natDegree p (modBE p m) c4 R F4) := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, if_true, coordAnswer, hcstar,
    Bool.false_eq_true, if_false, hpow, if_true]

/-- **The run of `coordMain` at a separable prime, projective branch**: the program returns the
polynomial coordinate search on the 3-set orbit partitions. -/
theorem coordMain_run_proj (hn : f.natDegree ≠ 0) [NeZero f.natDegree]
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = true)
    (hcstar : cstarNEB (setBlocks3 out3) = true)
    (hvy : vyB (lineB (setBlocks3 out3)) = true) :
    (coordMain f a M p m R).run O =
      coordFastP (setBlocks3 out3)
        (setBlocks3 (residueBlocksT 3 f.natDegree p (modBE p m) c3 R F3)) := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, if_true, coordAnswer, hcstar, if_true, hvy]

/-- **The run of `coordMain` at a bad prime**: when one of the resolvents is not separable modulo
`p`, the program returns `none`. -/
theorem coordMain_run_none (hn : f.natDegree ≠ 0)
    (out3 : List (List (Fin 3 ↪ Fin f.natDegree)))
    (out4 : List (List (Fin 4 ↪ Fin f.natDegree))) (c3 c4 : ℕ) (R3c : ℤ[X]) (F3 : List ℤ[X])
    (R4c : ℤ[X]) (F4 : List ℤ[X])
    (h3 : (tupleOrbP f a 3).run O = out3) (h4 : (tupleOrbP f a 4).run O = out4)
    (hc3 : ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true))
    (hc4 : ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true))
    (hR3 : (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c)
    (hF3 : (factorQP R3c).run O = F3)
    (hR4 : (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c)
    (hF4 : (factorQP R4c).run O = F4)
    (hsep : (sepModB (coeffs R3c) p && sepModB (coeffs R4c) p) = false) :
    (coordMain f a M p m R).run O = none := by
  simp only [coordMain, dif_neg hn, Prog.run_bind, h3, h4, hc3, hc4, Prog.run_mapM,
    Prog.run_pure', hR3, hF3, hR4, hF4, hsep, Bool.false_eq_true, if_false]

end GaloisGroups.E2E.OuterSubs

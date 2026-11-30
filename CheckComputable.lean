import GaloisGroups

/-! Computability audit: every algorithm of the end-to-end development is compiled code, so it is a
genuine algorithm. `#assert_computable` (`GaloisGroups/E2E/Interface/Computable.lean`) fails on any
definition that the compiler did not accept. Programs that take subprograms as arguments are
instantiated with computable subprograms. Run with `lake env lean CheckComputable.lean`; CI fails on
any error. -/

-- Theorem A3 (`GaloisGroups/E2E/Three`)
open GaloisGroups.E2E Polynomial Equiv

/-- `algA3` with computable subprograms. -/
def algA3Inst (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  algA3 (fun _ _ _ => pure []) (fun _ _ _ => pure []) (fun _ _ => pure (false, false))
    (fun _ _ _ => pure none) f a

/-- `thmA3Prog` with computable subprograms. -/
def thmA3Inst : TheoremA3Prog :=
  thmA3Prog (fun f => pure (f, [], [])) (fun _ _ _ => pure []) (fun _ _ _ => pure [])
    (fun _ _ => pure (false, false)) (fun _ _ _ => pure none)

-- the programs
#assert_computable algA3Inst thmA3Inst algA3 step34 step4 thmA3Prog
-- step 4: output generators and the greedy basis
#assert_computable aglGens stdGens transvPerm greedyStep greedyRun greedyBasis encode allVecs
  decode encEquiv? addW
-- step 2: giants
#assert_computable giantGens swapGens dswapGens
-- loops and tables
#assert_computable stepAll transTest fixedTest selectFlags allTriples toFinMod complTable sameOrb4
  inBlock4 quadEmb

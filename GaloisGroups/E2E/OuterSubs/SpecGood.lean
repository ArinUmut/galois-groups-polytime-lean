import GaloisGroups.E2E.OuterSubs.CoordClause
import GaloisGroups.E2E.OuterSubs.ChebGood
import GaloisGroups.E2E.NumberTheoryProg.P49Spec

/-!
# The weakened outer contract at good primes

The public `ModelOK` (`NumberTheoryProg/P49Spec.lean`) asks for a coordinatization at every prime
`p ∤ disc f`. The residue-side proof (`CoordClauseP.lean`) needs the two tuple resolvent
discriminants of the separating constants `c3, c4` chosen by `candsP`, so the public contract is
false at primes dividing them.

The weakened contract carries a finite set `S` of primes to avoid, a proof-side object computed from
`f, a` and the oracle (for instance the union of the prime divisors of the resolvent discriminants
over the candidates of `candsP f a 3` and `candsP f a 4`). The coord clause is only required at
primes outside `S`; `S` is not an argument of any program.

* `ModelOKGood f ℓ M co S`: `ModelOK` with the coord clause guarded by `p ∉ S`;
* `OuterSubsSpecGood C model coord`: the model clause returns the model `M`, the finite set `S`, a
  proof that `coord` returns `none` at every prime of `S`, and a polynomial bound
  `chebSize f S ≤ C (2 deg f + polySize f + 2)^C`; the cost clause is the public one;
* `ScanBoundGood C K c`: the Chebotarev bound `K (chebSize f S)^K` is inside the scan bound
  `bound49 c f` for every `S` satisfying the size certificate;
* `SBad O f a S`: `p ∉ S` implies that `p` avoids the two runtime resolvent discriminants (the link
  between `S` and the explicit good-prime clause of `CoordClauseP.lean`).

The helper lemmas extract the injectivity of the separating constant from the `candsP` run
(`cands_injective`), the nonvanishing of the resolvent discriminant (`resolvent_discr_ne_zero`) and
the transfer from `p ∉ badSet` to `¬ p ∣ discr` (`not_dvd_discr_of_not_mem_badSet`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory
  GaloisGroups.E2E.NumberTheoryProg

variable {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}

/-- The primes dividing the discriminants of the two tuple resolvents. -/
noncomputable def badSet (R3c R4c : ℤ[X]) : Finset ℕ :=
  R3c.discr.natAbs.primeFactors ∪ R4c.discr.natAbs.primeFactors

/-- **`ModelOK` with the coordinatization clause only at primes outside `S`.** All the model
conditions of the public contract are kept; the last conjunct is the public coord clause with the
extra hypothesis `p ∉ S`. -/
def ModelOKGood (f : ℤ[X]) (ℓ : Labelling f) (M : OuterModel f.natDegree)
    (co : ℕ → ℤ[X] → List ℤ[X] → Option (Perm (Fin f.natDegree))) (S : Finset ℕ) : Prop :=
  ∃ (A : Subgroup (Perm (Fin f.natDegree))) (ι₀ : Perm (Fin f.natDegree)),
    1 ≤ M.e ∧ genGroup M.sGens ≤ A ∧
    (∀ g ∈ A, ∀ s ∈ genGroup M.sGens, g * s * g⁻¹ ∈ genGroup M.sGens) ∧
    (∀ x ∈ A, ∀ y ∈ A, M.psi (x * y) = M.psi x + M.psi y) ∧
    (∀ s ∈ genGroup M.sGens, M.psi s = 0) ∧
    (∃ z ∈ A, M.psi z = 0 ∧ ∀ x ∈ A, M.psi x = 0 → ∃ j : ℤ, x * (z ^ j)⁻¹ ∈ genGroup M.sGens) ∧
    (∀ x ∈ A, orderOf x ≤ f.natDegree ^ 2) ∧
    (genGroup M.sGens).relIndex A ≤ f.natDegree ∧
    genGroup M.sGens ≤ conjSub ι₀ (GalLab f ℓ) ∧ conjSub ι₀ (GalLab f ℓ) ≤ A ∧
    ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, co p m R = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A

/-- **The good contract of the WP-6 subroutines**, with a polynomial size parameter `C` for the
bad set. The model clause returns the model `M`, the finite set `S` of primes at which the
coordinatization is allowed to fail, a proof that `coord` indeed returns `none` at every prime of
`S`, and a polynomial bound on `chebSize f S`. The coord clause is only required at primes outside
`S`; the cost clause is the public one. -/
def OuterSubsSpecGood (C : ℕ) (model : ModelProg) (coord : CoordProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (Literature → ∀ f a ℓ, GoodInput f a ℓ → Prop45Hyp f ℓ →
      ∃ (M : OuterModel f.natDegree) (S : Finset ℕ),
        (model f a).run O = some M ∧
        ModelOKGood f ℓ M (fun p m R => (coord f a M p m R).run O) S ∧
        (∀ (p : ℕ) [Fact p.Prime], p ∈ S → ∀ m R,
          (coord f a M p m R).run O = none) ∧
        chebSize f S ≤ C * (2 * f.natDegree + polySize f + 2) ^ C) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (model f a).cost O ≤ K * (inSize f a + 2) ^ K ∧
      ∀ M p m R, (coord f a M p m R).cost O ≤
        K * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ K)

/-- **The scan bound from the size certificate.** If the bad set `S` satisfies
`chebSize f S ≤ C B^C` with `B = 2 deg f + polySize f + 2`, then the Chebotarev bound
`K (chebSize f S)^K` lies inside the scan bound `bound49 c f`. -/
def ScanBoundGood (C K c : ℕ) : Prop :=
  ∀ (f : ℤ[X]) (S : Finset ℕ),
    chebSize f S ≤ C * (2 * f.natDegree + polySize f + 2) ^ C →
    K * (chebSize f S) ^ K ≤ bound49 c f

/-- **The public contract implies the good-prime contract** at `C = 1`, with `S = ∅`: the public
coord clause applies at every prime `p ∤ disc f`, there is no bad prime, and
`chebSize f ∅ = 2 deg f + polySize f + 2`. -/
theorem outerSubsSpecGood_of_spec {model : ModelProg} {coord : CoordProg}
    (h : OuterSubsSpec model coord) : OuterSubsSpecGood 1 model coord := by
  intro O hO
  refine ⟨?_, (h O hO).2⟩
  intro lit f a ℓ hg h45
  obtain ⟨M, hrun, hMOK⟩ := (h O hO).1 lit f a ℓ hg h45
  obtain ⟨A, ι₀, he, hSA, hnorm, hψ, hψS, hcyc, hord, hidx, hSG, hGA, hco⟩ := hMOK
  refine ⟨M, ∅, hrun, ⟨A, ι₀, he, hSA, hnorm, hψ, hψS, hcyc, hord, hidx, hSG, hGA, ?_⟩,
    ?_, ?_⟩
  · intro p _ _ hp m R hR
    exact hco p hp m R hR
  · intro p _ hp
    simp at hp
  · rw [chebSize]
    simp

/-- **The link between `S` and the explicit good-prime clause.** If `p ∉ S`, then `p` avoids the
resolvent discriminants of the separating constants actually chosen by `candsP`. This is what turns
`coordClause_*_good` (`CoordClauseP.lean`) into the `p ∉ S` clause of `ModelOKGood`. -/
def SBad (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (S : Finset ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∉ S → ¬ (p : ℤ) ∣ f.discr →
    ∀ (c3 c4 : ℕ) (R3c R4c : ℤ[X]),
      ((candsP f a 3).run O).find? (fun q => q.2) = some (c3, true) →
      ((candsP f a 4).run O).find? (fun q => q.2) = some (c4, true) →
      (symPolySLPP f a ((tupleList 3 f.natDegree).map (tupleSLP c3))).run O = R3c →
      (symPolySLPP f a ((tupleList 4 f.natDegree).map (tupleSLP c4))).run O = R4c →
      ¬ (p : ℤ) ∣ R3c.discr ∧ ¬ (p : ℤ) ∣ R4c.discr

/-! ### Extracting the data of a `candsP` run -/

/-- **The run of `candsP`.** -/
theorem candsP_run (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    (candsP f a t).run O =
      (List.range (t * (tupleList t f.natDegree).length ^ 2 + 1)).map
        (fun k => (k + 1, (injCheckP f a t (k + 1)).run O)) := by
  simp only [candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]

/-- **The separating constant found by `candsP` is injective on its tuples.** -/
theorem cands_injective (hO : Level0Spec O) (hg : GoodInput f a ℓ) {t c : ℕ}
    (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true)) :
    Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x) := by
  classical
  have hmem : (c, true) ∈ (candsP f a t).run O := List.mem_of_find?_eq_some hc
  rw [candsP_run] at hmem
  obtain ⟨k, -, hk⟩ := List.mem_map.1 hmem
  have h1 : k + 1 = c := by
    have h := congrArg Prod.fst hk
    simp only at h
    omega
  have h2 : (injCheckP f a t (k + 1)).run O = true := by
    have h := congrArg Prod.snd hk
    simpa using h
  have hc1 : 1 ≤ c := by omega
  rw [h1] at h2
  exact (injCheck_spec hO hg t c hc1).1 h2

/-- **The separating constant lies in the search range.** -/
theorem cands_le_range {t c : ℕ}
    (hc : ((candsP f a t).run O).find? (fun q => q.2) = some (c, true)) :
    c ≤ t * (tupleList t f.natDegree).length ^ 2 + 1 := by
  have hmem : (c, true) ∈ (candsP f a t).run O := List.mem_of_find?_eq_some hc
  rw [candsP_run] at hmem
  obtain ⟨k, hk, hk'⟩ := List.mem_map.1 hmem
  have h1 : k + 1 = c := by
    have := congrArg Prod.fst hk'
    simpa using this
  have hklt : k < t * (tupleList t f.natDegree).length ^ 2 + 1 := List.mem_range.1 hk
  omega

/-- **The resolvent of an injective tuple value is separable, so its discriminant is nonzero.** -/
theorem resolvent_discr_ne_zero {t : ℕ} (hO : Level0Spec O) (hg : GoodInput f a ℓ)
    (ht : t ≤ f.natDegree) {c : ℕ} {Rc : ℤ[X]}
    (hRc : (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O = Rc)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) :
    Rc.discr ≠ 0 := by
  obtain ⟨hRm, hRsplit⟩ := resolvent_spec (t := t) hO hg c hRc
  have hsep : (Rc.map (Int.castRingHom ℂ)).Separable := by
    rw [hRsplit]
    exact separable_prod (pairwise_coprime_X_sub_C hinj) (fun x => separable_X_sub_C)
  have hpos : 0 < Rc.natDegree := by
    rw [resolvent_natDegree c hRsplit]
    exact Fintype.card_pos_iff.2
      ⟨⟨Fin.castLE ht, fun _ _ h => Fin.castLE_injective ht h⟩⟩
  intro h0
  have hne := discr_map_ne_zero_of_separable hRm (Int.castRingHom ℂ) hsep hpos
  rw [h0, map_zero] at hne
  exact hne rfl

/-- **A prime outside `primeFactors` does not divide the integer.** -/
theorem not_dvd_discr_of_not_mem_primeFactors {p : ℕ} (hp : p.Prime) {R : ℤ[X]}
    (hd : R.discr ≠ 0) (h : p ∉ R.discr.natAbs.primeFactors) :
    ¬ (p : ℤ) ∣ R.discr := by
  intro hdvd
  apply h
  rw [Nat.mem_primeFactors]
  exact ⟨hp, by simpa using Int.natAbs_dvd_natAbs.2 hdvd, Int.natAbs_ne_zero.2 hd⟩

/-- **A prime in `primeFactors` divides the integer.** -/
theorem dvd_discr_of_mem_primeFactors {p : ℕ} {R : ℤ[X]}
    (h : p ∈ R.discr.natAbs.primeFactors) : (p : ℤ) ∣ R.discr := by
  rw [Nat.mem_primeFactors] at h
  exact Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 h.2.1)

/-- **A prime outside `badSet` divides neither resolvent discriminant.** -/
theorem not_dvd_discr_of_not_mem_badSet {p : ℕ} (hp : p.Prime) {R3c R4c : ℤ[X]}
    (h3 : R3c.discr ≠ 0) (h4 : R4c.discr ≠ 0) (h : p ∉ badSet R3c R4c) :
    ¬ (p : ℤ) ∣ R3c.discr ∧ ¬ (p : ℤ) ∣ R4c.discr := by
  rw [badSet, Finset.mem_union, not_or] at h
  exact ⟨not_dvd_discr_of_not_mem_primeFactors hp h3 h.1,
    not_dvd_discr_of_not_mem_primeFactors hp h4 h.2⟩

end GaloisGroups.E2E.OuterSubs

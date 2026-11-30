import GaloisGroups.E2E.NumberTheoryProg.P49Final
import GaloisGroups.E2E.NumberTheoryProg.P12Cost2

/-!
# Proposition 4.9: the cost of `outerProg` and `IsOuterAlg`

With `I = inSize f a`, the scan bound is `B = c (2n + s + 2)^c ≤ c 3^c (I + 2)^c`. The program
charges `B + 1` steps, the model program, and at each of the at most `B + 1` scanned primes `p ≤ B`
at most `n²` pairs of queries `finiteField p κ`, `ffRoots p m f` and one run of the
coordinatization; the sizes of `m` and of the residue roots are polynomial in `B + I` by
`AnsSizeBound`. The bound `phi49` is polynomial in `I` (`polyB_phi49`).

**`isOuterAlg_outerProg`**: `OuterSubsSpec model coord → IsOuterAlg (outerProg model coord)`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem le_of_mem_scanPrimes {f : ℤ[X]} {B p : ℕ} (h : p ∈ scanPrimes f B) : p ≤ B := by
  unfold scanPrimes at h
  have := List.mem_range.1 (List.mem_filter.1 h).1
  omega

theorem length_scanPrimes_le (f : ℤ[X]) (B : ℕ) : (scanPrimes f B).length ≤ B + 1 := by
  unfold scanPrimes
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

theorem cost_resStep_le (f : ℤ[X]) (p : ℕ) (s : Option (ℤ[X] × List ℤ[X])) (κ : ℕ) :
    (resStep f p s κ).cost O ≤
      O.cost (.finiteField p (κ + 1)) + O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) := by
  cases s with
  | some r => simp [resStep]
  | none =>
    simp only [resStep, Prog.cost_bind, Prog.cost_ask, Prog.run_ask, Prog.cost_pure']
    omega

theorem cost_resRoots_le (f : ℤ[X]) (p : ℕ) {C : ℕ}
    (h : ∀ κ < f.natDegree ^ 2, O.cost (.finiteField p (κ + 1)) +
      O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤ C) :
    (resRoots f p).cost O ≤ f.natDegree ^ 2 * C := by
  unfold resRoots
  have := Prog.cost_foldlM_le (O := O) (c := C) (resStep f p) (List.range (f.natDegree ^ 2)) none
    (fun s κ hκ => (cost_resStep_le f p s κ).trans (h κ (List.mem_range.1 hκ)))
  rwa [List.length_range] at this

theorem cost_readingP_le (coord : CoordProg) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (M : OuterModel f.natDegree) (p : ℕ) {X Y : ℕ} (h1 : (resRoots f p).cost O ≤ X)
    (h2 : ∀ m R, (resRoots f p).run O = some (m, R) → (coord f a M p m R).cost O ≤ Y) :
    (readingP coord f a M p).cost O ≤ X + Y := by
  simp only [readingP, Prog.cost_bind]
  split
  · simp only [Prog.cost_pure']; omega
  · rename_i m R hres
    have h3 := h2 m R hres
    simp only [Prog.cost_bind]
    split <;> (simp only [Prog.cost_pure']; omega)

/-! ### The bound -/

/-- Bound of the scan: `B ≤ c 3^c (I + 2)^c`. -/
def bx49 (c X : ℕ) : ℕ := c * 3 ^ c * (X + 2) ^ c

/-- Bound of the size of the field polynomial `m`. -/
def pm49 (c KA X : ℕ) : ℕ := KA * (bx49 c X + X ^ 2 + 3) ^ KA

/-- Bound of the total size of the residue roots. -/
def pr49 (c KA X : ℕ) : ℕ := KA * (bx49 c X + pm49 c KA X + X + 2) ^ KA

/-- Bound of one step of the residue-root search. -/
def st49 (c K₀ KA X : ℕ) : ℕ :=
  K₀ * (bx49 c X + X ^ 2 + 3) ^ K₀ + K₀ * (bx49 c X + pm49 c KA X + X + 2) ^ K₀

/-- Bound of one reading. -/
def rd49 (c K₀ KA Km X : ℕ) : ℕ :=
  X ^ 2 * st49 c K₀ KA X + Km * (X + bx49 c X + pm49 c KA X + pr49 c KA X + 2) ^ Km

/-- Bound of the whole program. -/
def phi49 (c K₀ KA Km X : ℕ) : ℕ :=
  (bx49 c X + 1) * (K₀ * 3 ^ K₀) + Km * (X + 2) ^ Km + (bx49 c X + 1) * rd49 c K₀ KA Km X

theorem polyB_bx49 (c : ℕ) : PolyB (bx49 c) := by
  show PolyB fun X => c * 3 ^ c * (X + 2) ^ c
  exact polyB_mul (polyB_const _) (polyB_pow (polyB_add polyB_id (polyB_const 2)) c)

theorem polyB_pm49 (c KA : ℕ) : PolyB (pm49 c KA) := by
  show PolyB fun X => KA * (bx49 c X + X ^ 2 + 3) ^ KA
  exact polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_bx49 c)
    (polyB_pow polyB_id 2)) (polyB_const 3)) KA)

theorem polyB_pr49 (c KA : ℕ) : PolyB (pr49 c KA) := by
  show PolyB fun X => KA * (bx49 c X + pm49 c KA X + X + 2) ^ KA
  exact polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_bx49 c)
    (polyB_pm49 c KA)) polyB_id) (polyB_const 2)) KA)

theorem polyB_st49 (c K₀ KA : ℕ) : PolyB (st49 c K₀ KA) := by
  show PolyB fun X =>
    K₀ * (bx49 c X + X ^ 2 + 3) ^ K₀ + K₀ * (bx49 c X + pm49 c KA X + X + 2) ^ K₀
  exact polyB_add
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_bx49 c)
      (polyB_pow polyB_id 2)) (polyB_const 3)) K₀))
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_bx49 c)
      (polyB_pm49 c KA)) polyB_id) (polyB_const 2)) K₀))

theorem polyB_rd49 (c K₀ KA Km : ℕ) : PolyB (rd49 c K₀ KA Km) := by
  show PolyB fun X =>
    X ^ 2 * st49 c K₀ KA X + Km * (X + bx49 c X + pm49 c KA X + pr49 c KA X + 2) ^ Km
  exact polyB_add (polyB_mul (polyB_pow polyB_id 2) (polyB_st49 c K₀ KA))
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add polyB_id
      (polyB_bx49 c)) (polyB_pm49 c KA)) (polyB_pr49 c KA)) (polyB_const 2)) Km))

theorem polyB_phi49 (c K₀ KA Km : ℕ) : PolyB (phi49 c K₀ KA Km) := by
  show PolyB fun X => (bx49 c X + 1) * (K₀ * 3 ^ K₀) + Km * (X + 2) ^ Km +
    (bx49 c X + 1) * rd49 c K₀ KA Km X
  exact polyB_add (polyB_add (polyB_mul (polyB_add (polyB_bx49 c) (polyB_const 1)) (polyB_const _))
    (polyB_mul (polyB_const _) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Km)))
    (polyB_mul (polyB_add (polyB_bx49 c) (polyB_const 1)) (polyB_rd49 c K₀ KA Km))

theorem bound49_le (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) : bound49 c f ≤ bx49 c (inSize f a) := by
  unfold bound49 bx49
  have hn := natDegree_lt_polySize f
  have hs := inSize_ge_polySize f a
  calc c * (2 * f.natDegree + polySize f + 2) ^ c ≤ c * (3 * (inSize f a + 2)) ^ c := by
        gcongr <;> omega
    _ = c * 3 ^ c * (inSize f a + 2) ^ c := by rw [mul_pow]; ring

/-! ### The cost of a reading and of the program -/

theorem cost_readingP_bound {K₀ KA Km : ℕ} (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ KA * (q.size + 2) ^ KA) {coord : CoordProg}
    (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (hKm : ∀ M p m R, (coord f a M p m R).cost O ≤
      Km * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ Km)
    (M : OuterModel f.natDegree) {p : ℕ} (hp : p ∈ scanPrimes f (bound49 c f)) :
    (readingP coord f a M p).cost O ≤ rd49 c K₀ KA Km (inSize f a) := by
  set I := inSize f a
  have hnI : f.natDegree ≤ I := (natDegree_lt_polySize f).le.trans (inSize_ge_polySize f a)
  have hsI : polySize f ≤ I := inSize_ge_polySize f a
  have hpB : p ≤ bx49 c I := (le_of_mem_scanPrimes hp).trans (bound49_le c f a)
  have hn2 : f.natDegree ^ 2 ≤ I ^ 2 := Nat.pow_le_pow_left hnI 2
  have hm : ∀ κ < f.natDegree ^ 2, polySize (O.ans (.finiteField p (κ + 1))) ≤ pm49 c KA I := by
    intro κ hκ
    have h1 : polySize (O.ans (.finiteField p (κ + 1))) ≤ KA * (p + (κ + 1) + 2) ^ KA :=
      hKA (.finiteField p (κ + 1))
    refine h1.trans ?_
    unfold pm49
    gcongr <;> linarith
  have hst : ∀ κ < f.natDegree ^ 2, O.cost (.finiteField p (κ + 1)) +
      O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤ st49 c K₀ KA I := by
    intro κ hκ
    have c1 : O.cost (.finiteField p (κ + 1)) ≤ K₀ * (p + (κ + 1) + 2) ^ K₀ := hK₀ _
    have c2 : O.cost (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) ≤
        K₀ * (p + polySize (O.ans (.finiteField p (κ + 1))) + polySize f + 2) ^ K₀ := hK₀ _
    have hmκ := hm κ hκ
    unfold st49
    refine Nat.add_le_add (c1.trans ?_) (c2.trans ?_)
    · gcongr <;> linarith
    · gcongr <;> linarith
  have hres := cost_resRoots_le (O := O) f p hst
  refine (cost_readingP_le coord f a M p (hres.trans (Nat.mul_le_mul_right _ hn2))
    (Y := Km * (I + bx49 c I + pm49 c KA I + pr49 c KA I + 2) ^ Km) ?_).trans (le_of_eq rfl)
  intro m R hmR
  obtain ⟨κ, hκ, hr, -⟩ := (foldl_resStep_none (O := O) f p _).1 _ hmR
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
  have hκ' := List.mem_range.1 hκ
  have hmκ := hm κ hκ'
  have hR : ((O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).map polySize).sum + 1
      ≤ KA * (p + polySize (O.ans (.finiteField p (κ + 1))) + polySize f + 2) ^ KA :=
    hKA (.ffRoots p (O.ans (.finiteField p (κ + 1))) f)
  have hR' : ((O.ans (.ffRoots p (O.ans (.finiteField p (κ + 1))) f) : List ℤ[X]).map polySize).sum
      ≤ pr49 c KA I := by
    have : KA * (p + polySize (O.ans (.finiteField p (κ + 1))) + polySize f + 2) ^ KA ≤
        pr49 c KA I := by
      unfold pr49; gcongr <;> linarith
    omega
  refine (hKm M p _ _).trans ?_
  gcongr <;> linarith

theorem outerProg_cost_le {K₀ KA Km : ℕ} (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (hKA : ∀ q : Query, ansSize q (O.ans q) ≤ KA * (q.size + 2) ^ KA) {model : ModelProg}
    {coord : CoordProg} (c : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (hmod : (model f a).cost O ≤ Km * (inSize f a + 2) ^ Km)
    (hKm : ∀ M p m R, (coord f a M p m R).cost O ≤
      Km * (inSize f a + p + polySize m + (R.map polySize).sum + 2) ^ Km) :
    (outerProg model coord c f a).cost O ≤ phi49 c K₀ KA Km (inSize f a) := by
  set I := inSize f a
  have hB : bound49 c f ≤ bx49 c I := bound49_le c f a
  have h1 : (stepsP (bound49 c f + 1)).cost O ≤ (bx49 c I + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have hrd : ∀ M : OuterModel f.natDegree,
      ((scanPrimes f (bound49 c f)).mapM (readingP coord f a M)).cost O ≤
        (bx49 c I + 1) * rd49 c K₀ KA Km I := by
    intro M
    refine (Prog.cost_mapM_le O _ _ fun p hp =>
      cost_readingP_bound hK₀ hKA c f a hKm M hp).trans (Nat.mul_le_mul_right _ ?_)
    have := length_scanPrimes_le f (bound49 c f)
    omega
  simp only [outerProg, Prog.cost_bind]
  split
  · simp only [Prog.cost_pure']
    unfold phi49
    have := Nat.zero_le ((bx49 c I + 1) * rd49 c K₀ KA Km I)
    linarith
  · rename_i M _
    have h3 := hrd M
    simp only [Prog.cost_bind]
    split <;> (simp only [Prog.cost_pure']; unfold phi49; linarith)

/-- **The cost of `outerProg`.** -/
theorem outerProg_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {model : ModelProg}
    {coord : CoordProg} (hspec : OuterSubsSpec model coord) (c : ℕ) :
    ∃ K : ℕ, ∀ f a, (outerProg model coord c f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨Km, hKm⟩ := (hspec O hO).2 ⟨KA, hKA⟩
  obtain ⟨K, hK⟩ := polyB_phi49 c K₀ KA Km
  exact ⟨K, fun f a => (outerProg_cost_le hK₀ hKA c f a (hKm f a).1 (hKm f a).2).trans (hK _)⟩

/-- **Proposition 4.9**: the program family `outerProg model coord` meets `IsOuterAlg`, given the
WP-6 contract `OuterSubsSpec model coord`. The cutoff `c` is the constant of `cheb49` when `QRH δ`
and the analytic literature hold, and `0` otherwise (the correctness clause is then vacuous). -/
theorem isOuterAlg_outerProg {model : ModelProg} {coord : CoordProg}
    (hspec : OuterSubsSpec model coord) : IsOuterAlg (outerProg model coord) := by
  intro δ hδ hδ'
  classical
  by_cases hq : QRH δ ∧ AnalyticLiterature
  · obtain ⟨c, hc⟩ := exists_cheb49 hδ hδ' hq.1 hq.2
    exact ⟨c, fun O hO => ⟨fun _ _ hLit f a ℓ hg h45 => outerProg_correct hO hspec hLit hc hg h45,
      fun hA => outerProg_cost hO hA hspec c⟩⟩
  · exact ⟨0, fun O hO => ⟨fun hQ hAL => absurd ⟨hQ, hAL⟩ hq,
      fun hA => outerProg_cost hO hA hspec 0⟩⟩

end GaloisGroups.E2E.NumberTheoryProg

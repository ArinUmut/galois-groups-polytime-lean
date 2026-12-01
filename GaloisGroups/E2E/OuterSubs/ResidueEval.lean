import GaloisGroups.E2E.OuterSubs.Coord
import GaloisGroups.E2E.NumberTheoryProg.P49Arith
import GaloisGroups.E2E.NumberTheoryProg.P49Read

/-!
# Semantics of the residue polynomial arithmetic (`𝔽_p[x]/(m)`)

`GaloisGroups.E2E.OuterSubs.Coord` evaluates a resolvent factor `H` at a tuple value `θ` with
`evalMod p mB θ H`. Its docstring says that `H` is constant term first, but the definition reverses
the coefficient list (`evalModAux ... H.reverse`), so it evaluates the *reciprocal* polynomial of
`H`. This file isolates the intended computation (`evalModC`, no reversal) and proves its semantics:

* `sem_padd`, `sem_pscale`, `sem_pmul`: `sem` (the value in `𝔽_p[x]/(m)`) is a ring homomorphism on
  the list operations;
* `sem_evalModAux`, `sem_evalModC`: `sem (evalModC p mB θ H) = aeval (sem θ) (H mod p)`, so the
  corrected test `evalModC p mB θ (coeffs h)` is exactly `h(θ) = 0`;
* `sem_tupleValModT`: the tuple value `Σ_i c^i R_{x i}` of `Coord.tupleValModT` in `𝔽_p[x]/(m)`.

The definitions `evalModC`, `orbIndexTC`, `residueBlocksTC` mirror the ones of `Coord` with the
corrected evaluation.
-/

open Polynomial

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ} {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]}

/-! ### `sem` is a ring homomorphism on the list operations -/

@[simp] theorem sem_nil : sem p m ([] : List ℤ) = 0 := by
  show AdjoinRoot.mk (mP p m) ((0 : ℤ[X]).map (Int.castRingHom (ZMod p))) = 0
  simp

/-- The two `ℤ`-algebra structures on `AdjoinRoot (mP p m)` agree. -/
theorem intCast_eq_algebraMap_intCast (a : ℤ) :
    (a : AdjoinRoot (mP p m)) =
      algebraMap (ZMod p) (AdjoinRoot (mP p m)) (Int.castRingHom (ZMod p) a) := by
  have h : (algebraMap (ZMod p) (AdjoinRoot (mP p m))).comp (Int.castRingHom (ZMod p)) =
      Int.castRingHom (AdjoinRoot (mP p m)) := RingHom.ext_int _ _
  exact (congrArg (fun f => f a) h).symm

theorem sem_padd (a b : List ℤ) : sem p m (padd a b) = sem p m a + sem p m b := by
  simp only [sem, toPoly_padd, Polynomial.map_add, map_add]

theorem sem_cons (a : ℤ) (l : List ℤ) :
    sem p m (a :: l) = (a : AdjoinRoot (mP p m)) + AdjoinRoot.root (mP p m) * sem p m l := by
  simp only [sem, toPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, map_add, map_mul]
  rw [AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rfl

theorem sem_pscale (k : ℤ) (a : List ℤ) :
    sem p m (pscale k a) = (k : AdjoinRoot (mP p m)) * sem p m a := by
  simp only [sem, toPoly_pscale, Polynomial.map_mul, Polynomial.map_C, map_mul]
  rw [AdjoinRoot.mk_C]
  rfl

theorem sem_pmul (hm : (mP p m).Monic) (a b : List ℤ) :
    sem p m (pmul a b) = sem p m a * sem p m b := by
  rw [← sem_remLE hm (pmul a b)]
  exact sem_mulMod hm a b

theorem sem_foldl_padd (l : List (List ℤ)) (acc : List ℤ) :
    sem p m (l.foldl padd acc) = sem p m acc + (l.map (sem p m)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih (padd acc a), sem_padd, List.map_cons, List.sum_cons]
    abel

/-! ### The corrected evaluation -/

/-- **Corrected evaluation**: Horner evaluation at `x` of the polynomial with coefficient list `H`
(constant term first), in `𝔽_p[x]/(m)`. -/
def evalModC (p : ℕ) (mB x H : List ℤ) : List ℤ := evalModAux p mB x H

/-- The evaluation performed by `Coord.evalMod` is the corrected one on the reversed list. -/
theorem evalMod_eq_evalModC (p : ℕ) (mB x H : List ℤ) :
    evalMod p mB x H = evalModC p mB x H := rfl

theorem sem_evalModAux (hm : (mP p m).Monic) (θ : List ℤ) :
    ∀ H : List ℤ, sem p m (evalModAux p (modBE p m) θ H) =
      aeval (sem p m θ) ((toPoly H).map (Int.castRingHom (ZMod p)))
  | [] => by simp [evalModAux]
  | a :: l => by
    simp only [evalModAux]
    rw [sem_remLE hm, sem_padd, sem_pmul hm, sem_evalModAux hm θ l, sem_cons,
      toPoly_cons, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      aeval_add, aeval_mul, aeval_C, aeval_X, sem_nil, mul_zero, add_zero,
      intCast_eq_algebraMap_intCast]
    ring

/-- **Semantics of the corrected evaluation.** -/
theorem sem_evalModC (hm : (mP p m).Monic) (θ H : List ℤ) :
    sem p m (evalModC p (modBE p m) θ H) =
      aeval (sem p m θ) ((toPoly H).map (Int.castRingHom (ZMod p))) :=
  sem_evalModAux hm θ H

/-- The corrected test on a factor `h ∈ ℤ[X]`: `h(sem θ) = 0`. -/
theorem sem_evalModC_coeffs (hm : (mP p m).Monic) (θ : List ℤ) (h : ℤ[X]) :
    sem p m (evalModC p (modBE p m) θ (NumberTheoryProg.coeffs h)) =
      aeval (sem p m θ) (h.map (Int.castRingHom (ZMod p))) := by
  rw [sem_evalModC hm, toPoly_coeffs]

/-- **The corrected test is the vanishing of the factor.** -/
theorem eqMod_evalModC_coeffs_iff (hm : (mP p m).Monic) (θ : List ℤ) (h : ℤ[X]) :
    eqMod p (modBE p m) (evalModC p (modBE p m) θ (NumberTheoryProg.coeffs h)) [] = true ↔
      aeval (sem p m θ) (h.map (Int.castRingHom (ZMod p))) = 0 := by
  rw [eqMod_iff hm, sem_evalModC_coeffs hm, sem_nil]

/-! ### The tuple value of `Coord.tupleValModT` -/

/-- The value in `𝔽_p[x]/(m)` of the tuple expression `Σ_i c^i R_{x i}`. -/
theorem sem_tupleValModT (hm : (mP p m).Monic) (t : ℕ) (c : ℕ)
    (R : List ℤ[X]) (x : Fin t ↪ Fin n) (hlen : ∀ i, (x i : ℕ) < R.length) :
    sem p m (tupleValModT t n p (modBE p m) c R x) =
      ∑ i : Fin t, ((c : AdjoinRoot (mP p m)) ^ (i : ℕ)) *
        sem p m (NumberTheoryProg.coeffs (R.getD (x i) 0)) := by
  unfold tupleValModT
  rw [sem_remLE hm]
  have hstep : ∀ i : Fin t,
      sem p m (pscale ((c : ℤ) ^ (i : ℕ)) ((R.map NumberTheoryProg.coeffs).getD (x i) [])) =
        ((c : AdjoinRoot (mP p m)) ^ (i : ℕ)) *
          sem p m (NumberTheoryProg.coeffs (R.getD (x i) 0)) := by
    intro i
    rw [sem_pscale, getD_map_coeffs (hlen i)]
    norm_cast
  calc sem p m ((List.ofFn fun i : Fin t =>
        pscale ((c : ℤ) ^ (i : ℕ)) ((R.map NumberTheoryProg.coeffs).getD (x i) [])).foldl padd [])
      = sem p m ([] : List ℤ) +
          ((List.ofFn fun i : Fin t =>
            pscale ((c : ℤ) ^ (i : ℕ)) ((R.map NumberTheoryProg.coeffs).getD (x i) [])).map
              (sem p m)).sum :=
        sem_foldl_padd _ []
    _ = ∑ i : Fin t, ((c : AdjoinRoot (mP p m)) ^ (i : ℕ)) *
          sem p m (NumberTheoryProg.coeffs (R.getD (x i) 0)) := by
        rw [sem_nil, zero_add, List.map_ofFn, List.sum_ofFn]
        exact Finset.sum_congr rfl fun i _ => hstep i

/-! ### The corrected block index -/

/-- The index of the first resolvent factor vanishing at the `t`-tuple value, with the corrected
evaluation. -/
def orbIndexTC (t n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X]) (Hs : List ℤ[X])
    (x : Fin t ↪ Fin n) : ℕ :=
  let θ := tupleValModT t n p mB c R x
  let Hc := Hs.map NumberTheoryProg.coeffs
  ((List.range Hs.length).find? fun j =>
    eqMod p mB (evalModC p mB θ (Hc.getD j [])) []).getD 0

/-- The residue blocks of the injective `t`-tuples, with the corrected evaluation. -/
def residueBlocksTC (t n : ℕ) (p : ℕ) (mB : List ℤ) (c : ℕ) (R : List ℤ[X])
    (Hs : List ℤ[X]) : List (List (Fin t ↪ Fin n)) :=
  (List.range Hs.length).filterMap fun j =>
    let B := (tupleList t n).filter fun x => orbIndexTC t n p mB c R Hs x == j
    if B.isEmpty then none else some B

/-- **`orbIndexTC` is the first vanishing factor index.** -/
theorem orbIndexTC_eq_of_first {t : ℕ} {mB : List ℤ} {c : ℕ} {R : List ℤ[X]} {Hs : List ℤ[X]}
    {x : Fin t ↪ Fin n} {j : ℕ} (hj : j < Hs.length)
    (htest : eqMod p mB (evalModC p mB (tupleValModT t n p mB c R x)
      ((Hs.map NumberTheoryProg.coeffs).getD j [])) [] = true)
    (hprev : ∀ k < j, eqMod p mB (evalModC p mB (tupleValModT t n p mB c R x)
      ((Hs.map NumberTheoryProg.coeffs).getD k [])) [] = false) :
    orbIndexTC t n p mB c R Hs x = j := by
  have hfind : (List.range Hs.length).find? (fun j =>
      eqMod p mB (evalModC p mB (tupleValModT t n p mB c R x)
        ((Hs.map NumberTheoryProg.coeffs).getD j [])) []) = some j := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨htest, j, by rwa [List.length_range], by rw [List.getElem_range], ?_⟩
    intro k hk
    rw [List.getElem_range]
    simpa using hprev k hk
  simp only [orbIndexTC]
  rw [hfind]
  rfl

/-- `filterMap` of blocks: an `all` over the blocks reduces to a pointwise condition on the
filter functions. -/
theorem all_filterMap_eq_true {α β : Type*} (l : List α) (f : α → Option β) (g : β → Bool) :
    (l.filterMap f).all g = true ↔ ∀ a ∈ l, ∀ b, f a = some b → g b = true := by
  rw [List.all_eq_true]
  constructor
  · intro h a ha b hb
    exact h b (by rw [List.mem_filterMap]; exact ⟨a, ha, hb⟩)
  · intro h b hb
    rw [List.mem_filterMap] at hb
    obtain ⟨a, ha, hb'⟩ := hb
    exact h a ha b hb'

/-- **Membership in a residue block.** -/
theorem mem_residueBlocksTC {t : ℕ} {mB : List ℤ} {c : ℕ} {R : List ℤ[X]} {Hs : List ℤ[X]}
    {B : List (Fin t ↪ Fin n)} :
    B ∈ residueBlocksTC t n p mB c R Hs ↔ ∃ j < Hs.length,
      B = (tupleList t n).filter (fun x => orbIndexTC t n p mB c R Hs x == j) ∧ B ≠ [] := by
  rw [residueBlocksTC, List.mem_filterMap]
  constructor
  · rintro ⟨j, hj, hB⟩
    rw [List.mem_range] at hj
    by_cases h : ((tupleList t n).filter (fun x => orbIndexTC t n p mB c R Hs x == j)).isEmpty
    · rw [if_pos h] at hB
      exact absurd hB (by simp)
    · rw [if_neg h, Option.some.injEq] at hB
      refine ⟨j, hj, hB.symm, ?_⟩
      intro hnil
      apply h
      rw [hB, hnil]
      rfl
  · rintro ⟨j, hj, rfl, hne⟩
    refine ⟨j, List.mem_range.2 hj, ?_⟩
    rw [if_neg]
    intro hh
    exact hne (by simpa using hh)

end GaloisGroups.E2E.OuterSubs

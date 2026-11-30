import GaloisGroups.E2E.NumberTheoryProg.P49Cost
import GaloisGroups.E2E.Main.TheoremA4

/-!
# Proposition 4.9 in the form used by Theorem A4

`IsOuterAlgA4` (`Main/TheoremA4`) adds two clauses to `IsOuterAlg`: some labelling is compatible
with the returned residue labels, and `p₀` is bounded by a polynomial in the input size.

* `outerProg_run_some`: every output of `outerProg` is `outerOut M rs r₀` for a reading `r₀` of the
  prime scan;
* `outerProg_p₀_le`: `out.p₀ ≤ c · 3^c · (inSize f a + 2)^c`;
* `outerProg_labelsOK`: for monic `f` with a labelling, some labelling `ℓ'` has `out.LabelsOK ℓ'`;
* `outerProg_cost_p₀`: one polynomial bounds the cost and `p₀`;
* **`isOuterAlgA4_outerProg`**: `OuterSubsSpec model coord → IsOuterAlgA4 (outerProg model coord)`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

/-- **Outputs of `outerProg`.** -/
theorem outerProg_run_some {model : ModelProg} {coord : CoordProg} {c : ℕ} {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {out : OuterOut f.natDegree}
    (h : (outerProg model coord c f a).run O = some out) :
    ∃ (M : OuterModel f.natDegree) (rs : List (Reading f.natDegree)),
      rs = ((scanPrimes f (bound49 c f)).map fun p => (readingP coord f a M p).run O).filterMap id ∧
      ∃ r₀ ∈ rs, out = outerOut M rs r₀ := by
  simp only [outerProg, Prog.run_bind, Prog.run_mapM] at h
  split at h
  · simp at h
  · rename_i M _
    try simp only [Prog.run_bind, Prog.run_mapM] at h
    split at h
    · simp at h
    · rename_i r₀ hfind
      simp only [Prog.run_pure', Option.some.injEq] at h
      exact ⟨M, _, rfl, r₀, List.mem_of_find?_eq_some hfind, h.symm⟩

/-- **The bound on `p₀`.** -/
theorem outerProg_p₀_le {model : ModelProg} {coord : CoordProg} {c : ℕ} {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {out : OuterOut f.natDegree}
    (h : (outerProg model coord c f a).run O = some out) : out.p₀ ≤ bx49 c (inSize f a) := by
  obtain ⟨M, rs, hrs, r₀, hr₀, rfl⟩ := outerProg_run_some h
  rw [hrs] at hr₀
  obtain ⟨p, hpS, hpr⟩ := mem_readings.1 hr₀
  show r₀.p ≤ _
  rw [(readingP_some coord f a M hpr).1]
  exact (le_of_mem_scanPrimes hpS).trans (bound49_le c f a)

/-- **Some labelling is compatible with the residue labels** of an output. -/
theorem outerProg_labelsOK (hO : Level0Spec O) {model : ModelProg} {coord : CoordProg} {c : ℕ}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {out : OuterOut f.natDegree} (hf : f.Monic) (ℓ : Labelling f)
    (hpos : 0 < f.natDegree) (h : (outerProg model coord c f a).run O = some out) :
    ∃ ℓ' : Labelling f, out.LabelsOK ℓ' := by
  obtain ⟨M, rs, hrs, r₀, hr₀, rfl⟩ := outerProg_run_some h
  rw [hrs] at hr₀
  obtain ⟨p, hpS, hpr⟩ := mem_readings.1 hr₀
  obtain ⟨-, hpp, hd⟩ := (mem_scanPrimes hf hpos _ p).1 hpS
  obtain ⟨hrp, hres, -, -⟩ := readingP_some coord f a M hpr
  rw [← hrp] at hpp hd hres
  haveI : Fact r₀.p.Prime := ⟨hpp⟩
  have hok : ResRootsOK f r₀.p r₀.m r₀.R := resRoots_ok hO hf hres
  obtain ⟨π, -, 𝔓, h𝔓, hp𝔓, -⟩ := exists_frobLab hf ℓ hd
  haveI := h𝔓
  haveI := isMaximal_quot hf 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) r₀.p := charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod r₀.p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl r₀.p) _).toAlgebra
  obtain ⟨φ, ℓ', -, hcomp⟩ := exists_compat hf ℓ hd 𝔓 hp𝔓 hok
  exact ⟨ℓ', ‹Fact r₀.p.Prime›, φ, hcomp⟩

/-- **One polynomial bounds the cost of `outerProg` and `p₀`.** -/
theorem outerProg_cost_p₀ (hO : Level0Spec O) (hA : AnsSizeBound O) {model : ModelProg}
    {coord : CoordProg} (hspec : OuterSubsSpec model coord) (c : ℕ) :
    ∃ K : ℕ, (∀ f a, (outerProg model coord c f a).cost O ≤ K * (inSize f a + 2) ^ K) ∧
      ∀ f a out, (outerProg model coord c f a).run O = some out →
        out.p₀ ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := outerProg_cost hO hA hspec c
  refine ⟨K + c * 3 ^ c + c, fun f a => (hK f a).trans ?_,
    fun f a out h => (outerProg_p₀_le h).trans ?_⟩
  · gcongr <;> omega
  · unfold bx49
    gcongr <;> omega

/-- **Proposition 4.9 for Theorem A4**: given the contract `OuterSubsSpec model coord` of the model
and coordinatization programs, the family `outerProg model coord` meets `IsOuterAlgA4`. The cutoff
`c` is the constant of `cheb49` when `QRH δ ∧ AnalyticLiterature` holds and `0` otherwise. -/
theorem isOuterAlgA4_outerProg {model : ModelProg} {coord : CoordProg}
    (hspec : OuterSubsSpec model coord) : IsOuterAlgA4 (outerProg model coord) := by
  intro δ hδ hδ'
  classical
  by_cases hq : QRH δ ∧ AnalyticLiterature
  · obtain ⟨c, hc⟩ := exists_cheb49 hδ hδ' hq.1 hq.2
    refine ⟨c, fun O hO => ⟨fun _ _ hLit f a ℓ hg h45 => ?_,
      fun hA => outerProg_cost_p₀ hO hA hspec c⟩⟩
    obtain ⟨out, hrun, hall⟩ := outerProg_correct hO hspec hLit hc hg h45
    have hpos : 0 < f.natDegree := by have := h45.2.2.1; omega
    exact ⟨out, hrun, outerProg_labelsOK hO hg.1 ℓ hpos hrun, hall⟩
  · exact ⟨0, fun O hO => ⟨fun hQ hAL => absurd ⟨hQ, hAL⟩ hq,
      fun hA => outerProg_cost_p₀ hO hA hspec 0⟩⟩

end GaloisGroups.E2E.NumberTheoryProg

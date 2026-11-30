import GaloisGroups.E2E.Geometry.YSound4

/-!
# Family (Y), q ≥ 3: completeness of the candidate search (step 5)

`compY_complete`: for `G` with `V ⋊ Sp(B) ≤ ι G ι⁻¹ ≤ V ⋊ ΓSp(B)` (`k ≥ 2`, `|K| ≥ 3`) and orbit data
`out`, some block head `T₀` makes the greedy symplectic sequence `sseq (zrB out T₀ o) o` pass both the
independence test and `checkG`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {k : ℕ} {K : Type} [Field K] [Finite K]
  {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}

theorem compY_complete (hSp : SpTransPairs) (hout : OrbitOK G out) (hk : 2 ≤ k)
    (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) {B : LinearMap.BilinForm K (Fin (k + 2) → K)} (hBa : B.IsAlt)
    (hBn : B.Nondegenerate) (ι : Fin n ≃ (Fin (k + 2) → K)) (hS : ASp K B ≤ tr ι G)
    (hA : tr ι G ≤ AGammaSp K B) (o : Fin n) :
    ∃ T₀ ∈ out.filterMap List.head?, T₀.card = 3 ∧
      indepB (lineB out) (sseq (zrB out T₀ o) o) (k + 2) = true ∧
      checkG (lineB out) (sseq (zrB out T₀ o) o) (k := k) out T₀ = true := by
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨T₀, hT₀, hzr⟩ := zr_spec hSp (by omega : 4 ≤ k + 2) hBa hBn ι hS hA hout o
  refine ⟨T₀, hT₀, ?_⟩
  obtain ⟨B0, hB0, hhead⟩ := List.mem_filterMap.1 hT₀
  have hT : T₀.card = 3 := by
    cases B0 with
    | nil => simp at hhead
    | cons h t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact hout.1 _ hB0 _ List.mem_cons_self
  refine ⟨hT, ?_⟩
  set bs : ℕ → Fin n := sseq (zrB out T₀ o) o with hbs
  have hbs0 : bs 0 = o := rfl
  have hZ : ∀ x y, zrB out T₀ o x y = true ↔ B (ι x - ι o) (ι y - ι o) = 0 := hzr
  have hι : IsLineIso (LR (lineB out)) (AffOnLine (K := K)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have hPart := sseq_partial (zrB out T₀ o) o hBa hBn ι hZ (k + 2) (by rw [Module.finrank_fin_fun])
  have hw := li_of_partial hBa hPart
  have hind := indep_of_li (lineB out) h3 hι bs hw
  refine ⟨hind, ?_⟩
  obtain ⟨P⟩ := exists_coordPack (lineB out) bs h3 hι hw
  have hm : (k + 2) % 2 = 0 := by
    have := even_finrank hBa hBn
    rwa [Module.finrank_fin_fun] at this
  exact checkG_complete P hBa hPart hm out T₀ hZ (by omega)

end GaloisGroups.E2E.Geometry

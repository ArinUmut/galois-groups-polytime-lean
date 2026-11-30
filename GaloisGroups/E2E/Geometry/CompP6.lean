import GaloisGroups.E2E.Geometry.CompP5
import GaloisGroups.E2E.Geometry.CompLine
import GaloisGroups.E2E.Geometry.Quotient

/-!
# Family (P): the computable generator lists are correct (computable layer, step 11)

`compP_correct`: for `G ≤ Sym(n)` with `PSL_d(q) ≤ ψ G ψ⁻¹ ≤ PΓL_d(q)`, `d = k + 3`, and the orbit data
`out` of the orbits of `G` on `3`-subsets, the lists `transvList (lineB out) k` and
`gensA (lineB out) k` generate groups `S`, `A` with `S ≤ G ≤ A`, `S ⊴ G`, and `S ⊴ A`, `A/S` solvable
of index at most `n`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

/-- `lineB out` is the relation `lineRel G`. -/
theorem LR_lineB {n : ℕ} {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))}
    (h : OrbitOK G out) : LR (lineB out) = lineRel G :=
  funext fun x => funext fun y => funext fun z => propext (lineB_iff h x y z)

theorem compP_correct (hPSL : PSLTransNoncollinear) (hOQ : OuterQuotientSpec) {n : ℕ} [NeZero n]
    {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) {k : ℕ}
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin (k + 3) → GaloisField p e))
    (hS : PSL _ _ ≤ tr ψ G) (hA : tr ψ G ≤ PGammaL _ _) :
    ∃ S A : Subgroup (Perm (Fin n)), genGroup (transvList (lineB out) (gFrame (lineB out) k)) = S ∧
      genGroup (gensA (lineB out) (gFrame (lineB out) k)) = A ∧ S ≤ G ∧ G ≤ A ∧
      (S.subgroupOf G).Normal ∧
      GoodPair S A n := by
  have : Finite (GaloisField p e) := inferInstance
  have hψ : IsLineIso (LR (lineB out)) OnLine ψ := by
    rw [LR_lineB hout]
    exact isLineIso_P hPSL (by omega) ψ hS hA
  obtain ⟨σ, ι, D, hS', hA'⟩ := exists_pdata (F := gFrame (lineB out) k) ψ hψ
    (isFrame_greedy _ hψ) (thirdPts_yfC _ hψ)
  have h1 := genGroup_transvList D
  have h2 := genGroup_gensA D p
  rw [hS'] at h1
  rw [hA'] at h2
  have hg := goodPair_tr ψ.symm (goodPair_PSL hOQ p he (by omega : 2 ≤ k + 3))
  rw [← Nat.card_congr ψ, Nat.card_eq_fintype_card, Fintype.card_fin] at hg
  have hSG : tr ψ.symm (PSL _ _) ≤ G := by rw [tr_le_iff, Equiv.symm_symm]; exact hS
  have hGA : G ≤ tr ψ.symm (PGammaL _ _) := by rw [le_tr_iff, Equiv.symm_symm]; exact hA
  exact ⟨_, _, h1, h2, hSG, hGA, normal_of_le hg.1 hSG hGA, hg⟩

end GaloisGroups.E2E.Geometry

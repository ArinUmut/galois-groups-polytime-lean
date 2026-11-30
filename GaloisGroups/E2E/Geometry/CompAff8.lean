import GaloisGroups.E2E.Geometry.CompAff7
import GaloisGroups.E2E.Geometry.CompP6
import GaloisGroups.E2E.Geometry.RecognizePLY

/-!
# Family (L): the computable generator lists are correct (affine step 11)

`compL_correct`: for `G ≤ Sym(n)` with `ASL_a(q) ≤ ι G ι⁻¹ ≤ AΓL_a(q)`, `a = k + 2`, `q ≥ 3`, and orbit
data `out` of `G` on `3`-subsets, `gensSA (lineB out)` and `gensAA (lineB out)` generate `S`, `A` with
`S ≤ G ≤ A`, `S ⊴ G`, `S ⊴ A`, `A/S` solvable of index at most `n`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

theorem tr_kappa {K : Type} [Field K] [Finite K] {n m : ℕ} (ι : Fin n ≃ (Fin m → K))
    (ρ : K ≃+* K) (α : Perm (Fin m → K)) (hα : α ∈ AGL K (Fin m → K)) :
    tr ((ι.trans α).trans (vmap ρ m)).symm (ASL K (Fin m → K)) = tr ι.symm (ASL K (Fin m → K)) ∧
    tr ((ι.trans α).trans (vmap ρ m)).symm (AGammaL K (Fin m → K)) =
      tr ι.symm (AGammaL K (Fin m → K)) := by
  have hs : ((ι.trans α).trans (vmap ρ m)).symm =
      (vmap ρ.symm m).trans (α.symm.trans ι.symm) := Equiv.ext fun v => rfl
  have hαs : α.symm ∈ AGL K (Fin m → K) := (AGL K _).inv_mem hα
  refine ⟨?_, ?_⟩
  · rw [hs, ← tr_trans, tr_vmap_ASL ρ.symm m, ← tr_trans, tr_ASL_of_AGL hαs]
  · rw [hs, ← tr_trans, tr_vmap_AGammaL ρ.symm m, ← tr_trans, tr_AGammaL_of_AGL hαs]

theorem compL_correct (hSL : SLTransIndepPairs) (hOQ : OuterQuotientSpec) {n : ℕ} [NeZero n]
    {G : Subgroup (Perm (Fin n))} {out : List (List (Finset (Fin n)))} (hout : OrbitOK G out)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) {k : ℕ} (hk : 1 ≤ k)
    (hK : 3 ≤ Nat.card (GaloisField p e)) (ι : Fin n ≃ (Fin (k + 2) → GaloisField p e))
    (hS : ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e) ≤ tr ι G)
    (hA : tr ι G ≤ AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) :
    ∃ S A : Subgroup (Perm (Fin n)), genGroup (gensSA (lineB out) (gseq (lineB out)) (k := k)) = S ∧
      genGroup (gensAA (lineB out) (gseq (lineB out)) (k := k)) = A ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A n := by
  have : Finite (GaloisField p e) := inferInstance
  have hι : IsLineIso (LR (lineB out)) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  have h3 := exists_three_of_card hK
  obtain ⟨σ, ιp, D, ρ, α, hα, hco, h0, hax⟩ := exists_adata (lineB out) (gseq (lineB out)) (K := GaloisField p e) (k := k) (ι := ι) h3 hι (gseq_aff_indep (lineB out) h3 hι (k + 2) le_rfl)
  set κ := (ι.trans α).trans (vmap ρ (k + 2)) with hκdef
  have hκ : ∀ x, κ x = sva σ (acoord (lineB out) (gseq (lineB out)) x) := fun x => (hco x).symm
  have h1 := genGroup_gensSA D κ hκ
  have h2 := genGroup_gensAA D κ hκ p
  obtain ⟨t1, t2⟩ := tr_kappa ι ρ α hα
  rw [t1] at h1
  rw [t2] at h2
  have hg := goodPair_tr ι.symm (goodPair_ASL hOQ p he (by omega : 2 ≤ k + 2))
  have hn : (p ^ e) ^ (k + 2) = n := by
    rw [← Fintype.card_fin n, ← Nat.card_eq_fintype_card, Nat.card_congr ι, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin (k + 2)), Fintype.card_fin, GaloisField.card p e (by omega)]
  rw [hn] at hg
  have hSG : tr ι.symm (ASL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) ≤ G := by rw [tr_le_iff, Equiv.symm_symm]; exact hS
  have hGA : G ≤ tr ι.symm (AGammaL (GaloisField p e) (Fin (k + 2) → GaloisField p e)) := by rw [le_tr_iff, Equiv.symm_symm]; exact hA
  exact ⟨_, _, h1, h2, hSG, hGA, normal_of_le hg.1 hSG hGA, hg⟩

end GaloisGroups.E2E.Geometry

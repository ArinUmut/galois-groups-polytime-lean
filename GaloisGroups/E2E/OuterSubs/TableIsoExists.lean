import GaloisGroups.E2E.OuterSubs.TableIsoComplete
import GaloisGroups.E2E.OuterSubs.PDataGen

/-!
# The base-line table isomorphism exists at a good prime

Two `PData` structures identify the two base lines with the same field `K`; the transported map
`σc⁻¹ ∘ σr` is a table isomorphism. Combined with the generator of the residue base line
(`pdata_generator_n`), this discharges the hypotheses of `findTableIso_complete`: the table search
succeeds.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

open scoped LinearAlgebra.Projectivization

variable {n k : ℕ} [NeZero n] {Lc Lr : Fin n → Fin n → Fin n → Bool}
  {Fc Fr : FrameC n k} {K : Type} [Field K] [Finite K] [Fintype K]

/-- The table map `σc⁻¹ ∘ σr` read on the residue base line. -/
noncomputable def tableIsoOfPData {σc σr : Fin n → K}
    {ιc : Fin n ≃ ℙ K (Fin (k + 3) → K)} {ιr : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) : Fin n → Fin n :=
  fun x => if h : x ∈ baseList Lr Fr then (Dc.surj (σr x)).choose else x

/-- **The table search succeeds at a good prime.** -/
theorem findTableIso_exists_of_pdata {σc σr : Fin n → K}
    {ιc : Fin n ≃ ℙ K (Fin (k + 3) → K)} {ιr : Fin n ≃ ℙ K (Fin (k + 3) → K)}
    (Dc : PData Lc Fc σc ιc) (Dr : PData Lr Fr σr ιr) :
    ∃ φ, findTableIso (baseList Lr Fr) (baseList Lc Fc)
        (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
        (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) = some φ ∧
      IsTableIso (baseList Lr Fr) (baseList Lc Fc)
        (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
        (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc) φ := by
  classical
  have hzeroR : zeroP Fr ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 Dr.zeroB
  have honeR : oneP Fr ∈ baseList Lr Fr := (mem_baseList Lr Fr).2 Dr.oneB
  have hbaseR : ∀ x, x ∈ baseList Lr Fr → OnBase (LR Lr) Fr.e x :=
    fun x hx => (mem_baseList Lr Fr).1 hx
  have hbaseC : ∀ x, x ∈ baseList Lc Fc → OnBase (LR Lc) Fc.e x :=
    fun x hx => (mem_baseList Lc Fc).1 hx
  have haddR : ∀ x, x ∈ baseList Lr Fr → ∀ y, y ∈ baseList Lr Fr →
      addP Lr Fr x y ∈ baseList Lr Fr :=
    fun x hx y hy => (mem_baseList Lr Fr).2 (Dr.closed x y (hbaseR x hx) (hbaseR y hy)).1
  have hmulR : ∀ x, x ∈ baseList Lr Fr → ∀ y, y ∈ baseList Lr Fr →
      mulP Lr Fr x y ∈ baseList Lr Fr :=
    fun x hx y hy => (mem_baseList Lr Fr).2 (Dr.closed x y (hbaseR x hx) (hbaseR y hy)).2
  set ψ := tableIsoOfPData Dc Dr with hψdef
  have hψbase : ∀ x, x ∈ baseList Lr Fr → ψ x ∈ baseList Lc Fc := by
    intro x hx
    have hψx : ψ x = (Dc.surj (σr x)).choose := by
      simp [ψ, tableIsoOfPData, hx]
    rw [hψx]
    exact (mem_baseList Lc Fc).2 (Dc.surj (σr x)).choose_spec.1
  have hψσ : ∀ x, x ∈ baseList Lr Fr → σc (ψ x) = σr x := by
    intro x hx
    have hψx : ψ x = (Dc.surj (σr x)).choose := by
      simp [ψ, tableIsoOfPData, hx]
    rw [hψx]
    exact (Dc.surj (σr x)).choose_spec.2
  have hψ0 : ψ (zeroP Fr) = zeroP Fc := by
    apply Dc.inj _ _ (hbaseC _ (hψbase _ hzeroR)) Dc.zeroB
    rw [hψσ _ hzeroR, Dr.zero, Dc.zero]
  have hψ1 : ψ (oneP Fr) = oneP Fc := by
    apply Dc.inj _ _ (hbaseC _ (hψbase _ honeR)) Dc.oneB
    rw [hψσ _ honeR, Dr.one, Dc.one]
  have hψadd : ∀ x, x ∈ baseList Lr Fr → ∀ y, y ∈ baseList Lr Fr →
      ψ (addP Lr Fr x y) = addP Lc Fc (ψ x) (ψ y) := by
    intro x hx y hy
    apply Dc.inj _ _ (hbaseC _ (hψbase _ (haddR x hx y hy)))
      (Dc.closed (ψ x) (ψ y) (hbaseC _ (hψbase x hx)) (hbaseC _ (hψbase y hy))).1
    rw [hψσ _ (haddR x hx y hy), Dr.add x y (hbaseR x hx) (hbaseR y hy),
      Dc.add (ψ x) (ψ y) (hbaseC _ (hψbase x hx)) (hbaseC _ (hψbase y hy)),
      hψσ x hx, hψσ y hy]
  have hψmul : ∀ x, x ∈ baseList Lr Fr → ∀ y, y ∈ baseList Lr Fr →
      ψ (mulP Lr Fr x y) = mulP Lc Fc (ψ x) (ψ y) := by
    intro x hx y hy
    apply Dc.inj _ _ (hbaseC _ (hψbase _ (hmulR x hx y hy)))
      (Dc.closed (ψ x) (ψ y) (hbaseC _ (hψbase x hx)) (hbaseC _ (hψbase y hy))).2
    rw [hψσ _ (hmulR x hx y hy), Dr.mul x y (hbaseR x hx) (hbaseR y hy),
      Dc.mul (ψ x) (ψ y) (hbaseC _ (hψbase x hx)) (hbaseC _ (hψbase y hy)),
      hψσ x hx, hψσ y hy]
  have hψinj : ∀ x, x ∈ baseList Lr Fr → ∀ y, y ∈ baseList Lr Fr →
      ψ x = ψ y → x = y := by
    intro x hx y hy h
    apply Dr.inj x y (hbaseR x hx) (hbaseR y hy)
    rw [← hψσ x hx, ← hψσ y hy, h]
  obtain ⟨g, hg, hgen⟩ := pdata_generator_n Dr
  exact findTableIso_complete (baseList Lr Fr) (baseList Lc Fc)
    (addP Lr Fr) (mulP Lr Fr) (zeroP Fr) (oneP Fr)
    (addP Lc Fc) (mulP Lc Fc) (zeroP Fc) (oneP Fc)
    hzeroR honeR haddR hmulR hψ0 hψ1 hψbase hψadd hψmul hψinj ⟨g, hg, hgen⟩

end GaloisGroups.E2E.OuterSubs

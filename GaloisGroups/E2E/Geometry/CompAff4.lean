import GaloisGroups.E2E.Geometry.CompAff3
import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.Geometry.AffCoord2

/-!
# Affine coordinate data (affine step 7)

`acoord x`: the coordinates `1, …, k + 2` of the point `ptN x` of the closure (points of the base line,
vectors of length `k + 2`). `exists_adata`: in `AG(k + 2, K)` (`|K| ≥ 3`) there are a table
isomorphism `σ` of the closure's base line with `K`, the `PData` of the closure (`pdata_of_table`) and
`ρ ∈ Aut K`, `α ∈ AGL_{k+2}(K)` with `σ ∘ acoord x = ρ (α (ι x))` for every point `x`
(`affMap_eq` for the abstract closure, transported along `φ`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

theorem IsTableIso.map {Ω Ω' F₀ : Type} [Field F₀] {L : Ω → Ω → Ω → Prop}
    {L' : Ω' → Ω' → Ω' → Prop} {φ : Ω ≃ Ω'} (hφ : IsLineIso L L' φ) {k : ℕ}
    {e u : Fin (k + 3) → Ω} {σ : Ω → F₀} (hσ : IsTableIso L e u σ) :
    IsTableIso L' (φ ∘ e) (φ ∘ u) (σ ∘ φ.symm) := by
  have hB : ∀ z, OnBase L' (φ ∘ e) (φ z) ↔ OnBase L e z := fun z => by
    unfold OnBase
    simp only [Function.comp_apply]
    rw [← hφ.onJ, φ.injective.ne_iff]
  have hB' : ∀ z', OnBase L' (φ ∘ e) z' ↔ OnBase L e (φ.symm z') := fun z' => by
    rw [← hB, Equiv.apply_symm_apply]
  refine ⟨⟨fun z _ => Set.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
  · intro z1 hz1 z2 hz2 h
    have := hσ.bij.injOn ((hB' z1).1 hz1) ((hB' z2).1 hz2) h
    exact φ.symm.injective this
  · intro c _
    obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
    exact ⟨φ z, (hB z).2 hz, by simpa using hzc⟩
  · intro a b ha hb
    have h1 := hσ.add (φ.symm a) (φ.symm b) ((hB' a).1 ha) ((hB' b).1 hb)
    have h2 := hφ.vsAdd e u (φ.symm a) (φ.symm b)
    simp only [Equiv.apply_symm_apply] at h2
    simp only [Function.comp_apply]
    rw [← h2, Equiv.symm_apply_apply]
    exact h1
  · intro a b ha hb
    have h1 := hσ.mul (φ.symm a) (φ.symm b) ((hB' a).1 ha) ((hB' b).1 hb)
    have h2 := hφ.vsMul e u (φ.symm a) (φ.symm b)
    simp only [Equiv.apply_symm_apply] at h2
    simp only [Function.comp_apply]
    rw [← h2, Equiv.symm_apply_apply]
    exact h1

section Model

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {K : Type} [Field K]
  [Finite K]
  {k : ℕ} {ι : Fin n ≃ (Fin (k + 2) → K)}

/-- The affine coordinates of a point: coordinates `1, …, k + 2` in the closure's frame. -/
def acoord (x : Fin n) : Fin (k + 2) → Fin (hatN Lb (affO bs)) :=
  fun j => cvec (LHatB Lb (affO bs)) (affFrame Lb bs k) (ptN Lb bs x) j.succ

theorem bs_ne_affO (hw : LinearIndependent K (fun i : Fin (k + 2) => ι (bs (i.1 + 1)) - ι (bs 0)))
    (j : Fin (k + 2)) : bs (j.1 + 1) ≠ affO bs := by
  intro h
  apply hw.ne_zero j
  simp [affO, h]

/-- **The affine coordinate data.** -/
theorem exists_adata (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι)
    (hw : LinearIndependent K (fun i : Fin (k + 2) => ι (bs (i.1 + 1)) - ι (bs 0))) :
    ∃ (σ : Fin (hatN Lb (affO bs)) → K) (ιp : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K)),
      PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp ∧
      ∃ (ρ : K ≃+* K) (α : Perm (Fin (k + 2) → K)), α ∈ AGL K (Fin (k + 2) → K) ∧
        (∀ x, (fun j => σ (acoord Lb bs x j)) = vmap ρ (k + 2) (α (ι x))) ∧ α (ι (affO bs)) = 0 ∧
          ∀ j : Fin (k + 2), ∃ c : K, α (ι (bs (j.1 + 1))) = c • (Pi.single j 1 : Fin (k + 2) → K) := by
  classical
  obtain ⟨φ, Ψ, hφiso, hφpt, hφS, hΨeq, hΨ, hΨ1, hΨ2⟩ := exists_psi Lb bs h3 hι (k := k)
  have hli := affE_li Lb bs hw Ψ hΨ1 hΨ2
  have hfr := isFrame_of_li _ hΨ _ hli
  have hyf := thirdPts_of_li _ hΨ _ hli
  -- the frame in the abstract closure
  have hφsymm : IsLineIso (LR (LHatB Lb (affO bs))) (LHat (LR Lb) (affO bs)) φ.symm := hφiso.symm
  set eh : Fin (k + 3) → Hat (LR Lb) (affO bs) := φ.symm ∘ affE Lb bs k with heh
  set uh : Fin (k + 3) → Hat (LR Lb) (affO bs) := φ.symm ∘ frameU (LHatB Lb (affO bs)) (affE Lb bs k) with huh
  set yh : Hat (LR Lb) (affO bs) → Hat (LR Lb) (affO bs) :=
    φ.symm ∘ yfC (LHatB Lb (affO bs)) (affE Lb bs k) ∘ φ with hyh
  have hfrh : IsFrame (LHat (LR Lb) (affO bs)) eh uh := hφsymm.isFrame hfr
  have hyfh : ThirdPts (LHat (LR Lb) (affO bs)) eh yh := hφsymm.thirdPts hyf
  have hafr : IsAffFrame (LR Lb) (affO bs) eh uh := by
    refine ⟨hfrh, ⟨(affO bs), ?_⟩, fun j hj => ?_⟩
    · show φ.symm (affE Lb bs k (i0 k)) = _
      have : affE Lb bs k (i0 k) = ptN Lb bs (affO bs) := by simp [affE]
      rw [this, Equiv.symm_apply_eq]
      exact (hφpt (affO bs)).symm
    · show ∃ S, φ.symm (affE Lb bs k j) = _
      have hj' : j.1 ≠ 0 := fun h => hj (Fin.ext h)
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 (show j ≠ 0 from hj)
      have hne := bs_ne_affO bs hw j'
      obtain ⟨S, hS, -⟩ := hφS _ hne
      refine ⟨S, ?_⟩
      have : affE Lb bs k j'.succ = dirOf Lb bs (bs (j'.1 + 1)) := by
        simp [affE, i0, Fin.succ_ne_zero]
      rw [this, Equiv.symm_apply_eq]
      exact hS.symm
  -- a table isomorphism for the abstract closure
  have : Fintype (Hat (LR Lb) (affO bs)) := Fintype.ofFinite _
  have hΦ : IsLineIso (LHat (LR Lb) (affO bs)) OnLine
      ((hι.hatMap (affO bs)).trans (psiHat (o := ι (affO bs)))) :=
    (hι.isLineIso_hat (affO bs)).trans (isLineIso_psiHat h3)
  obtain ⟨σh, hσh⟩ := exists_tableIso ((hι.hatMap (affO bs)).trans (psiHat (o := ι (affO bs)))) hΦ hfrh
    (RingEquiv.refl K)
  have he0 : eh (i0 k) = Sum.inl (affO bs) := by
    show φ.symm (affE Lb bs k (i0 k)) = _
    have : affE Lb bs k (i0 k) = ptN Lb bs (affO bs) := by simp [affE]
    rw [this, Equiv.symm_apply_eq]
    exact (hφpt (affO bs)).symm
  obtain ⟨ρ, α, hα, hcoord, hα0, hax⟩ := affMap_axis h3 ι hι (affO bs) hafr he0 hyfh hσh
  -- transport the table isomorphism to `Fin N`
  have hσ : IsTableIso (LR (LHatB Lb (affO bs))) (affE Lb bs k) (frameU (LHatB Lb (affO bs)) (affE Lb bs k)) (σh ∘ φ.symm) := by
    have := IsTableIso.map hφiso hσh
    have e1 : φ ∘ eh = affE Lb bs k := funext fun i => by simp [heh]
    have e2 : φ ∘ uh = frameU (LHatB Lb (affO bs)) (affE Lb bs k) := funext fun i => by simp [huh]
    rwa [e1, e2] at this
  obtain ⟨ιp, hD, -, -⟩ := pdata_of_table (F := affFrame Lb bs k) Ψ hΨ hfr hyf hσ
  refine ⟨σh ∘ φ.symm, ιp, hD, ρ, α, hα, ⟨fun x => ?_, hα0, fun j => ?_⟩⟩
  swap
  · have hne := bs_ne_affO bs hw j
    obtain ⟨S, hS, hbS⟩ := hφS _ hne
    have hej : eh j.succ = Sum.inr S := by
      show φ.symm (affE Lb bs k j.succ) = _
      have : affE Lb bs k j.succ = dirOf Lb bs (bs (j.1 + 1)) := by
        simp [affE, i0, Fin.succ_ne_zero]
      rw [this, Equiv.symm_apply_eq]
      exact hS.symm
    exact hax j S hej _ hbS
  rw [← hcoord x]
  funext j
  show σh (φ.symm (coordWithC (LHatB Lb (affO bs)) (affE Lb bs k) (frameU (LHatB Lb (affO bs)) (affE Lb bs k))
    (yfC (LHatB Lb (affO bs)) (affE Lb bs k)) (ptN Lb bs x) j.succ)) = σh (coordWith (LHat (LR Lb) (affO bs)) eh uh yh
      (Sum.inl x) j.succ)
  rw [coordWithC_eq]
  congr 1
  have e1 : φ ∘ eh = affE Lb bs k := funext fun i => by simp [heh]
  have e2 : φ ∘ uh = frameU (LHatB Lb (affO bs)) (affE Lb bs k) := funext fun i => by simp [huh]
  have e3 : φ ∘ yh ∘ φ.symm = yfC (LHatB Lb (affO bs)) (affE Lb bs k) := funext fun i => by simp [hyh]
  have h := hφiso.coordWith (e := eh) (u := uh) yh (Sum.inl x) j.succ
  rw [e1, e2, e3, hφpt x] at h
  rw [← h, Equiv.symm_apply_apply]
end Model

end GaloisGroups.E2E.Geometry
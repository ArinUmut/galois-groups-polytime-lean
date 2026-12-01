import GaloisGroups.E2E.OuterSubs.ModelDecompP
import GaloisGroups.E2E.Geometry.CompAff8

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

/-!
# List-level `ModelDecomp`: family (L)

The list-level decomposition for the affine recognition lists
`gensSA = transA ++ tlistA` and `gensAA = gensSA ++ diagA ++ frobA` (`CompAff6.lean`).

The witnesses are the literal list elements
`z₁ = permA (opDiagA 0 a)` with `σ a` a generator of `Kˣ` and `z₀ = permA (opPowA charT)`.
`permA_diag` and `permA_frob` (`CompAff7.lean`) identify them with the transported `dgPerm 0 ζ`
and `coordAut (frobAut K p)`, and `AGL_eq_closure` / `AGammaL_eq_closure` (`Decomp.lean`) give
`⟨ASL, z₁⟩ = AGL` and `⟨AGL, z₀⟩ = AΓL`. The checks then follow from `modelDecomp_of_groups`
and the normality `AGL ⊴ AΓL` (`Decomp.lean`).
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

variable {n : ℕ}

/-- **Family (L) at the list level**: the recognition lists `gensSA` and `gensAA` satisfy
`ModelDecomp`. -/
theorem modelDecompL_concrete {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Finite K]
    {σ : Fin (hatN Lb (affO bs)) → K}
    {ιp : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {κ : Fin n ≃ (Fin (k + 2) → K)} (hκ : ∀ x, κ x = sva σ (acoord Lb bs x))
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ModelDecomp (gensSA Lb bs (k := k)) (gensAA Lb bs (k := k)) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : NeZero (k + 2) := ⟨by omega⟩
  haveI : Nontrivial (Fin (k + 2) → K) := by
    have : Nonempty (Fin (k + 2)) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨ζ, hζ0⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hζ : ∀ a : Kˣ, ∃ m : ℤ, ζ ^ m = a := fun a =>
    Subgroup.mem_zpowers_iff.1 (hζ0 a)
  obtain ⟨a, haB, haσ⟩ := D.surj (ζ : K)
  have hσ0 : σ a ≠ 0 := by rw [haσ]; exact ζ.ne_zero
  have haz : a ≠ zeroP (affFrame Lb bs k) := fun h => hσ0 (by rw [h]; exact D.zero)
  have hbase : a ∈ baseList (LHatB Lb (affO bs)) (affFrame Lb bs k) :=
    (mem_baseList _ _).2 haB
  set z1 : Perm (Fin n) := permA Lb bs (opDiagA Lb bs (0 : Fin (k + 2)) a) with hz1
  set z0 : Perm (Fin n) := permA Lb bs (opPowA (k := k) Lb bs
    (charT (LHatB Lb (affO bs)) (affFrame Lb bs k))) with hz0
  have hunit : Units.mk0 (σ a) hσ0 = ζ := Units.ext haσ
  have hz1eq : z1 = κ.symm.permCongr (dgPerm (0 : Fin (k + 2)) ζ) := by
    rw [hz1, permA_diag D κ hκ 0 haB hσ0, hunit]
  have hz0eq : z0 = κ.symm.permCongr (coordAut (k + 2) (frobAut K p)) := by
    rw [hz0, permA_frob D κ hκ p]
  -- `⟨ASL, z₁⟩ = AGL`
  have hH : genGroup (gensSA Lb bs (k := k) ++ [z1]) =
      tr κ.symm (AGL K (Fin (k + 2) → K)) := by
    have hcl := AGL_eq_closure (K := K) (d := k + 2) (by omega) (0 : Fin (k + 2)) hζ
    calc genGroup (gensSA Lb bs (k := k) ++ [z1])
        = Subgroup.closure ((tr κ.symm (ASL K (Fin (k + 2) → K)) : Set _) ∪ {z1}) := by
          rw [genGroup_append_singleton_closure, genGroup_gensSA D κ hκ]
      _ = Subgroup.closure ((tr κ.symm (ASL K (Fin (k + 2) → K)) : Set _) ∪
            {κ.symm.permCongr (dgPerm (0 : Fin (k + 2)) ζ)}) := by rw [hz1eq]
      _ = tr κ.symm (AGL K (Fin (k + 2) → K)) := by
          rw [hcl, tr_closure_subgroup_union_singleton]
  have hA : genGroup (gensAA Lb bs (k := k)) = tr κ.symm (AGammaL K (Fin (k + 2) → K)) :=
    genGroup_gensAA D κ hκ p
  -- `⟨AGL, z₀⟩ = AΓL`
  have h2 : genGroup (gensSA Lb bs (k := k) ++ [z1, z0]) =
      tr κ.symm (AGammaL K (Fin (k + 2) → K)) := by
    have hcl := AGammaL_eq_closure (K := K) (d := k + 2) (by omega) (0 : Fin (k + 2)) p
    calc genGroup (gensSA Lb bs (k := k) ++ [z1, z0])
        = Subgroup.closure ((genGroup (gensSA Lb bs (k := k) ++ [z1]) : Set _) ∪ {z0}) := by
          rw [show gensSA Lb bs (k := k) ++ [z1, z0] =
              (gensSA Lb bs (k := k) ++ [z1]) ++ [z0] from by simp,
            genGroup_append_singleton_closure]
      _ = Subgroup.closure ((tr κ.symm (AGL K (Fin (k + 2) → K)) : Set _) ∪ {z0}) := by
          rw [hH]
      _ = Subgroup.closure ((tr κ.symm (AGL K (Fin (k + 2) → K)) : Set _) ∪
            {κ.symm.permCongr (coordAut (k + 2) (frobAut K p))}) := by rw [hz0eq]
      _ = tr κ.symm (AGammaL K (Fin (k + 2) → K)) := by
          rw [hcl, tr_closure_subgroup_union_singleton]
  have hN : ((tr κ.symm (AGL K (Fin (k + 2) → K))).subgroupOf
      (tr κ.symm (AGammaL K (Fin (k + 2) → K)))).Normal :=
    normal_subgroupOf_map AGL_le_AGammaL AGL_normal_AGammaL
      (Equiv.permCongrHom κ.symm)
  -- both witnesses are list elements
  have hz1mem : z1 ∈ gensAA Lb bs (k := k) := by
    have hd : z1 ∈ diagA Lb bs (k := k) := by
      rw [mem_diagA]
      exact ⟨a, hbase, haz, rfl⟩
    rw [gensAA]
    exact List.mem_append_left _ (List.mem_append_right _ hd)
  have hz0mem : z0 ∈ gensAA Lb bs (k := k) := by
    have hf : z0 ∈ frobA Lb bs (k := k) := by
      simp only [frobA, List.mem_singleton]
      exact hz0.symm
    rw [gensAA]
    exact List.mem_append_right _ hf
  exact modelDecomp_of_groups hz1mem hz0mem hH hA h2 hN

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.ModelDecompYModel

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

/-!
# List-level `ModelDecomp`: family (Y)

The list-level decomposition for the affine symplectic lists
`gensSY = tlistA ++ sympL` and `gensAY = gensSY ++ dgBL ++ frobYL` (`YOps4.lean`).

The witnesses are the literal list elements `z₁ = permA (opDiagB c)`, where `σ c` generates
`Kˣ`, and `z₀ = permA (opFrobY β)`. `permA_dgB` and `permA_frobY` (`YOps7.lean`) identify them
with `dgPermS (fun _ => σ c)` and `frobPerm p (gS σ β)`; the model-level closure theorems of
`ModelDecompYModel.lean` give `⟨ASp, z₁⟩ = AffGSp` and `⟨AffGSp, z₀⟩ = AΓSp`.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

variable {n : ℕ}

/-- **Family (Y) at the list level**: the recognition lists `gensSY` and `gensAY` satisfy
`ModelDecomp`. -/
theorem modelDecompY_concrete {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool}
    {bs : ℕ → Fin n} {k : ℕ} {K : Type} [Field K] [Finite K]
    {σ : FeN Lb bs → K} {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}
    (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {β βn : ℕ → FeN Lb bs}
    (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    (hneg : ∀ a, a < (k + 2) / 2 → σ (βn a) = - σ (β a))
    (hβ0 : ∀ a, a < (k + 2) / 2 → σ (β a) ≠ 0)
    (hm : (k + 2) % 2 = 0)
    {κ : Fin n ≃ (Fin (k + 2) → K)} (hκ : ∀ x, κ x = sva σ (acoord Lb bs x))
    (hSp : SymplecticTransvectionsGenerate)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ModelDecomp (gensSY Lb bs (k := k) β βn) (gensAY Lb bs (k := k) β βn) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial (Fin (k + 2) → K) := by
    have : Nonempty (Fin (k + 2)) := ⟨⟨0, by omega⟩⟩
    infer_instance
  obtain ⟨ζ, hζ0⟩ := IsCyclic.exists_generator (α := Kˣ)
  obtain ⟨a, haB, haσ⟩ := D.surj (ζ : K)
  have hσ0 : σ a ≠ 0 := by rw [haσ]; exact ζ.ne_zero
  have hunit : Units.mk0 (σ a) hσ0 = ζ := Units.ext haσ
  have hgen : Subgroup.zpowers (Units.mk0 (σ a) hσ0) = ⊤ := by
    rw [hunit]
    exact eq_top_iff.2 fun x _ => hζ0 x
  set z1 : Perm (Fin n) := permA Lb bs (opDiagB Lb bs (k := k) a) with hz1
  set z0 : Perm (Fin n) := permA Lb bs (opFrobY Lb bs (k := k) β) with hz0
  -- the two transported model witnesses
  have hz1eq : z1 = κ.symm.permCongr
      (dgPermS (m := k + 2) (fun _ => σ a) (fun _ => hσ0)) := by
    rw [hz1, permA_dgB D hβ hβn hneg hβ0 hm hκ haB hσ0]
  have hz0eq : z0 = κ.symm.permCongr
      (frobPerm (m := k + 2) p (gS (k := k) σ β) (gS_ne hβ0)) := by
    rw [hz0, permA_frobY D hβ hβn hneg hβ0 hm hκ p]
  -- `⟨ASp, z₁⟩ = AffGSp`
  have hH : genGroup (gensSY Lb bs (k := k) β βn ++ [z1]) =
      tr κ.symm (AffGSp (K := K) (V := Fin (k + 2) → K) (Bg (m := k + 2) (gS (k := k) σ β))) := by
    have hcl := AffGSp_eq_closure_dgPermS (m := k + 2) (g := gS (k := k) σ β) hm
      (gS_ne hβ0) hσ0 hgen
    calc genGroup (gensSY Lb bs (k := k) β βn ++ [z1])
        = Subgroup.closure ((tr κ.symm (ASp (K := K) (V := Fin (k + 2) → K)
              (Bg (m := k + 2) (gS (k := k) σ β))) : Set _) ∪ {z1}) := by
          rw [genGroup_append_singleton_closure,
            genGroup_gensSY D hβ hβn hneg hβ0 hm hκ hSp]
      _ = Subgroup.closure ((tr κ.symm (ASp (K := K) (V := Fin (k + 2) → K)
              (Bg (m := k + 2) (gS (k := k) σ β))) : Set _) ∪
            {κ.symm.permCongr (dgPermS (m := k + 2) (fun _ => σ a) (fun _ => hσ0))}) := by
          rw [hz1eq]
      _ = tr κ.symm (AffGSp (K := K) (V := Fin (k + 2) → K)
            (Bg (m := k + 2) (gS (k := k) σ β))) := by
          rw [hcl, tr_closure_subgroup_union_singleton]
  have hA : genGroup (gensAY Lb bs (k := k) β βn) =
      tr κ.symm (AGammaSp K (Bg (m := k + 2) (gS (k := k) σ β))) :=
    genGroup_gensAY D hβ hβn hneg hβ0 hm hκ hSp p
  -- `⟨AffGSp, z₀⟩ = AΓSp`
  have h2 : genGroup (gensSY Lb bs (k := k) β βn ++ [z1, z0]) =
      tr κ.symm (AGammaSp K (Bg (m := k + 2) (gS (k := k) σ β))) := by
    have hcl := AGammaSp_eq_closure_frobPerm (m := k + 2) (g := gS (k := k) σ β)
      (gS_ne hβ0) p
    calc genGroup (gensSY Lb bs (k := k) β βn ++ [z1, z0])
        = Subgroup.closure ((genGroup (gensSY Lb bs (k := k) β βn ++ [z1]) : Set _) ∪ {z0}) := by
          rw [show gensSY Lb bs (k := k) β βn ++ [z1, z0] =
              (gensSY Lb bs (k := k) β βn ++ [z1]) ++ [z0] from by simp,
            genGroup_append_singleton_closure]
      _ = Subgroup.closure ((tr κ.symm (AffGSp (K := K) (V := Fin (k + 2) → K)
              (Bg (m := k + 2) (gS (k := k) σ β))) : Set _) ∪ {z0}) := by
          rw [hH]
      _ = Subgroup.closure ((tr κ.symm (AffGSp (K := K) (V := Fin (k + 2) → K)
              (Bg (m := k + 2) (gS (k := k) σ β))) : Set _) ∪
            {κ.symm.permCongr (frobPerm (m := k + 2) p (gS (k := k) σ β) (gS_ne hβ0))}) := by
          rw [hz0eq]
      _ = tr κ.symm (AGammaSp K (Bg (m := k + 2) (gS (k := k) σ β))) := by
          rw [hcl, tr_closure_subgroup_union_singleton]
  have hN : ((tr κ.symm (AffGSp (K := K) (V := Fin (k + 2) → K)
      (Bg (m := k + 2) (gS (k := k) σ β)))).subgroupOf
      (tr κ.symm (AGammaSp K (Bg (m := k + 2) (gS (k := k) σ β))))).Normal :=
    normal_subgroupOf_map (AffGSp_le_AGammaSp (Bg (m := k + 2) (gS (k := k) σ β)))
      (AffGSp_normal_AGammaSp (g := gS (k := k) σ β)) (Equiv.permCongrHom κ.symm)
  -- both witnesses are list elements
  have hz1mem : z1 ∈ gensAY Lb bs (k := k) β βn := by
    have hd : z1 ∈ dgBL Lb bs (k := k) := by
      rw [mem_dgBL]
      exact ⟨a, (mem_baseList _ _).2 haB, fun h => hσ0 (by rw [h]; exact D.zero), rfl⟩
    rw [gensAY]
    exact List.mem_append_left _ (List.mem_append_right _ hd)
  have hz0mem : z0 ∈ gensAY Lb bs (k := k) β βn := by
    have hf : z0 ∈ frobYL Lb bs (k := k) β := by
      simp only [frobYL, List.mem_singleton]
      exact hz0.symm
    rw [gensAY]
    exact List.mem_append_right _ hf
  exact modelDecomp_of_groups hz1mem hz0mem hH hA h2 hN

end GaloisGroups.E2E.OuterSubs

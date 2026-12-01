import GaloisGroups.E2E.OuterSubs.DecompP
import GaloisGroups.E2E.OuterSubs.ModelDecomp
import GaloisGroups.E2E.OuterSubs.ModelSearch
import GaloisGroups.E2E.Geometry.CompP5

set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

/-!
# List-level `ModelDecomp`: the general reduction and family (P)

`ModelDecomp gS gA` asks for two elements of the polynomial candidate set `modelCandidates gA`
that pass the Boolean normality and generation checks (`ModelDecomp.lean`). This file proves the
list-level statement for family (P), for the concrete generator lists of the recognition
(`transvList` and `gensA = transvList ++ diagList ++ frobList`, `CompP4.lean`).

The proof has two layers.

* `modelDecomp_of_groups` turns subgroup equalities into the Boolean checks: if
  `⟨gS, z₁⟩ = H`, `⟨gA⟩ = A`, `⟨gS, z₁, z₀⟩ = A` and `H ⊴ A`, and both witnesses occur in `gA`,
  then `ModelDecomp gS gA`. The checks are then the pointwise conditions of `normCheck_eq_true`
  and `genCheck_eq_true`, and the only input is `conj_mem_of_normal`.
* `tr_closure_subgroup_union_singleton` transports a closure `⟨H, z⟩` along a bijection, so that
  the model-level equalities `PGL = ⟨PSL, z₁⟩` and `PΓL = ⟨PGL, z₀⟩` (`Decomp.lean`,
  `DecompP.lean`) carry over to the computed label permutations.

For (P) the witnesses are the literal list elements
`z₁ = permV (opDiag i₀ a)` with `σ a` a generator of `Kˣ` and `z₀ = permV (opPow charT)`;
`mem_diagList` puts `z₁` in `diagList` and hence in `gensA`, `permV_diag` and `permV_frob`
identify them with the transported projective diagonal and Frobenius.
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

variable {n : ℕ}

/-! ### From subgroup equalities to the Boolean checks -/

/-- **The Boolean checks from subgroup equalities.** If the generators of `A` are `gA`, the
subgroup `H = ⟨gS, z₁⟩` is normal in `A = ⟨gA⟩`, `z₀` together with `H` generates `A`, and both
witnesses occur among the generators of `A`, then `ModelDecomp gS gA` holds. -/
theorem modelDecomp_of_groups {gS gA : List (Perm (Fin n))} {z1 z0 : Perm (Fin n)}
    {H A : Subgroup (Perm (Fin n))}
    (hz1 : z1 ∈ gA) (hz0 : z0 ∈ gA)
    (hH : genGroup (gS ++ [z1]) = H) (hA : genGroup gA = A)
    (h2 : genGroup (gS ++ [z1, z0]) = A) (hN : (H.subgroupOf A).Normal) :
    ModelDecomp gS gA := by
  have hHA : H ≤ A := by
    rw [← hH, ← h2]
    refine genGroup_mono ?_
    intro x hx
    rw [List.mem_append] at hx ⊢
    rw [List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr (by simp)
  haveI := hN
  refine ⟨z1, z0, mem_modelCandidates_of_mem hz1, mem_modelCandidates_of_mem hz0, ?_, ?_⟩
  · rw [normCheck_eq_true]
    intro a ha g hg
    rw [memGenP_iff]
    change a * g * a⁻¹ ∈ genGroup (gS ++ [z1])
    rw [hH]
    have hgH : g ∈ H := by rw [← hH]; exact Subgroup.subset_closure hg
    have haA : a ∈ A := by rw [← hA]; exact Subgroup.subset_closure ha
    exact conj_mem_of_normal hHA haA hgH
  · rw [genCheck_eq_true]
    intro g hg
    rw [memGenP_iff]
    change g ∈ genGroup (gS ++ [z1, z0])
    rw [h2, ← hA]
    exact Subgroup.subset_closure hg

/-! ### Transport of closures along a bijection -/

/-- The image of a subgroup under a homomorphism is the closure of the image of its carrier. -/
theorem subgroup_map_eq_closure {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (H : Subgroup G) : Subgroup.map f H = Subgroup.closure (f '' (H : Set G)) := by
  rw [← Subgroup.closure_eq H, MonoidHom.map_closure, Subgroup.closure_eq]

/-- `tr ι` sends the closure of `S ∪ {z}` to the closure of the image of `S` together with `ι z`. -/
theorem tr_closure_insert {Ω Ω' : Type*} (ι : Ω ≃ Ω') (S : Set (Perm Ω)) (z : Perm Ω) :
    tr ι (Subgroup.closure (S ∪ {z})) =
      Subgroup.closure (((permCongrHom ι).toMonoidHom '' S) ∪
        {(permCongrHom ι).toMonoidHom z}) := by
  rw [tr, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy | rfl, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨y, hy, rfl⟩ | rfl)
    · exact ⟨y, Or.inl hy, rfl⟩
    · exact ⟨z, Or.inr rfl, rfl⟩

/-- **`⟨H, z⟩` transported along a bijection**: `tr ι ⟨H, z⟩ = ⟨tr ι H, ι z⟩`. -/
theorem tr_closure_subgroup_union_singleton {Ω Ω' : Type*} (ι : Ω ≃ Ω')
    (H : Subgroup (Perm Ω)) (z : Perm Ω) :
    tr ι (Subgroup.closure ((H : Set (Perm Ω)) ∪ {z})) =
      Subgroup.closure ((tr ι H : Set (Perm Ω')) ∪ {ι.permCongr z}) := by
  rw [tr_closure_insert, tr, subgroup_map_eq_closure, closure_closure_union]
  rfl

/-- The closure of a list with one extra element, as a subgroup closure. -/
theorem genGroup_append_singleton_closure (l : List (Perm (Fin n))) (z : Perm (Fin n)) :
    genGroup (l ++ [z]) =
      Subgroup.closure ((genGroup l : Set (Perm (Fin n))) ∪ {z}) := by
  rw [genGroup, genGroup, closure_append_singleton]

/-! ### Family (P) -/

/-- **Family (P) at the list level**: the recognition lists `transvList` and
`gensA = transvList ++ diagList ++ frobList` satisfy `ModelDecomp`. The witnesses are the diagonal
`permV (opDiag i₀ a)`, where `σ a` generates `Kˣ`, and the Frobenius `permV (opPow charT)`. -/
theorem modelDecompP_concrete {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {k : ℕ}
    {F : FrameC n k} {K : Type} [Field K] [Finite K] {σ : Fin n → K}
    {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)} (D : PData Lb F σ ι)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ModelDecomp (transvList Lb F) (gensA Lb F) := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  haveI : NeZero (k + 3) := ⟨by omega⟩
  haveI : Nonempty (Fin (k + 3)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ζ, hζ0⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hζ : ∀ a : Kˣ, ∃ m : ℤ, ζ ^ m = a := fun a =>
    Subgroup.mem_zpowers_iff.1 (hζ0 a)
  obtain ⟨a, haB, haσ⟩ := D.surj (ζ : K)
  have hσ0 : σ a ≠ 0 := by rw [haσ]; exact ζ.ne_zero
  have haz : a ≠ zeroP F := fun h => hσ0 (by rw [h]; exact D.zero)
  have hbase : a ∈ baseList Lb F := (mem_baseList Lb F).2 haB
  set z1 : Perm (Fin n) := permV Lb F (opDiag Lb F (i0 k) a) with hz1
  set z0 : Perm (Fin n) := permV Lb F (opPow Lb F (charT Lb F)) with hz0
  have hunit : Units.mk0 (σ a) hσ0 = ζ := Units.ext haσ
  -- the two transported model witnesses, written in the exact form of the closures
  have hz1eq : z1 = ι.symm.permCongr (projHom K (Fin (k + 3) → K)
      (⟨dgPerm (i0 k) ζ, dgPerm_mem_Gamma (i0 k) ζ⟩ : GammaL K (Fin (k + 3) → K))) := by
    rw [hz1, permV_diag D haB hσ0, hunit]
  have hz0eq : z0 = ι.symm.permCongr (projHom K (Fin (k + 3) → K)
      (⟨coordAut (k + 3) (frobAut K p), coordAut_mem _ _⟩ : GammaL K (Fin (k + 3) → K))) := by
    rw [hz0, permV_frob D p]
  -- the subgroup generated by `transvList` and the diagonal is the transported `PGL`
  have hH : genGroup (transvList Lb F ++ [z1]) = tr ι.symm (PGL K (Fin (k + 3) → K)) := by
    have hcl := PGL_eq_closure (K := K) (d := k + 3) (by omega) (i0 k) hζ
    have hgc : (⟨dgPerm (i0 k) ζ, dgPerm_mem_Gamma (i0 k) ζ⟩ : GammaL K (Fin (k + 3) → K)) =
        ⟨dgPerm (i0 k) ζ, GLV_le_GammaL K _ ⟨dgLin (i0 k) ζ, rfl⟩⟩ := Subtype.ext rfl
    calc genGroup (transvList Lb F ++ [z1])
        = Subgroup.closure ((tr ι.symm (PSL K (Fin (k + 3) → K)) : Set _) ∪ {z1}) := by
          rw [genGroup_append_singleton_closure, genGroup_transvList D]
      _ = Subgroup.closure ((tr ι.symm (PSL K (Fin (k + 3) → K)) : Set _) ∪
            {ι.symm.permCongr (projHom K (Fin (k + 3) → K)
              (⟨dgPerm (i0 k) ζ, dgPerm_mem_Gamma (i0 k) ζ⟩ : GammaL K (Fin (k + 3) → K)))}) := by
          rw [hz1eq]
      _ = tr ι.symm (PGL K (Fin (k + 3) → K)) := by
          rw [hcl, tr_closure_subgroup_union_singleton, ← hgc]
          rfl
  -- the subgroup generated by all three is the transported `PΓL`
  have hA : genGroup (gensA Lb F) = tr ι.symm (PGammaL K (Fin (k + 3) → K)) :=
    genGroup_gensA D p
  have h2 : genGroup (transvList Lb F ++ [z1, z0]) =
      tr ι.symm (PGammaL K (Fin (k + 3) → K)) := by
    have hcl := PGammaL_eq_closure (K := K) (d := k + 3) (by omega) p
    have hgc : (⟨coordAut (k + 3) (frobAut K p), coordAut_mem (k + 3) (frobAut K p)⟩ :
        GammaL K (Fin (k + 3) → K)) =
        ⟨coordAut (k + 3) (frobAut K p), coordAut_mem _ _⟩ := Subtype.ext rfl
    calc genGroup (transvList Lb F ++ [z1, z0])
        = Subgroup.closure ((genGroup (transvList Lb F ++ [z1]) : Set _) ∪ {z0}) := by
          rw [show transvList Lb F ++ [z1, z0] = (transvList Lb F ++ [z1]) ++ [z0] from by simp,
            genGroup_append_singleton_closure]
      _ = Subgroup.closure ((tr ι.symm (PGL K (Fin (k + 3) → K)) : Set _) ∪ {z0}) := by
          rw [hH]
      _ = Subgroup.closure ((tr ι.symm (PGL K (Fin (k + 3) → K)) : Set _) ∪
            {ι.symm.permCongr (projHom K (Fin (k + 3) → K)
              (⟨coordAut (k + 3) (frobAut K p), coordAut_mem _ _⟩ :
                GammaL K (Fin (k + 3) → K)))}) := by
          rw [hz0eq]
      _ = tr ι.symm (PGammaL K (Fin (k + 3) → K)) := by
          rw [hcl, tr_closure_subgroup_union_singleton, ← hgc]
          rfl
  have hN : ((tr ι.symm (PGL K (Fin (k + 3) → K))).subgroupOf
      (tr ι.symm (PGammaL K (Fin (k + 3) → K)))).Normal :=
    normal_subgroupOf_map (PGL_le_PGammaL (K := K) (d := k + 3)) PGL_normal_PGammaL
      (Equiv.permCongrHom ι.symm)
  -- both witnesses are list elements
  have hz1mem : z1 ∈ gensA Lb F := by
    have hd : z1 ∈ diagList Lb F := mem_diagList.2 ⟨a, hbase, haz, rfl⟩
    rw [gensA]
    exact List.mem_append_left _ (List.mem_append_right _ hd)
  have hz0mem : z0 ∈ gensA Lb F := by
    have hf : z0 ∈ frobList Lb F := by
      simp only [frobList, List.mem_singleton]
      exact hz0.symm
    rw [gensA]
    exact List.mem_append_right _ hf
  exact modelDecomp_of_groups hz1mem hz0mem hH hA h2 hN

end GaloisGroups.E2E.OuterSubs

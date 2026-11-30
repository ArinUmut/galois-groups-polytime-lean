import GaloisGroups.E2E.Geometry.Y2Alg
import GaloisGroups.E2E.Geometry.YOps1
import GaloisGroups.E2E.Geometry.CompAff7

/-!
# Family (Y), q = 2: the generated group (step 2)

`kvE2 P`: the coordinates as an equivalence. `perm2_eq`: a coordinate map `Op` with
`Op (cc x) = M' (cc x)` induces `κ⁻¹ ∘ M' ∘ κ`. `genGroup_gens2`: for a nondegenerate `BD gramM`,
`genGroup gens2 = tr κ⁻¹ (ASp (BD gramM))` (under `SymplecticTransvectionsGenerate`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n m : ℕ} [NeZero n] {cp : Fin n → Fin n → Fin n → Fin n → Bool} {o : Fin n}
  {ι : Fin n ≃ (Fin m → ZMod 2)}

theorem cc_injective (P : CoordPack2 cp o ι) : Function.Injective (cc cp o m) := by
  intro x y h
  unfold cc at h
  rw [P.hco, P.hco] at h
  exact ι.injective (sub_left_injective (P.M.injective h))

theorem cc_surjective (P : CoordPack2 cp o ι) : Function.Surjective (cc cp o m) := by
  intro w
  refine ⟨ι.symm (ι o + P.M.symm w), ?_⟩
  unfold cc
  rw [P.hco]
  simp

/-- The coordinates as an equivalence. -/
noncomputable def kvE2 (P : CoordPack2 cp o ι) : Fin n ≃ (Fin m → ZMod 2) :=
  Equiv.ofBijective (cc cp o m) ⟨cc_injective P, cc_surjective P⟩

theorem kvE2_apply (P : CoordPack2 cp o ι) (x : Fin n) : kvE2 P x = cc cp o m x := rfl

theorem labelOf2_cc (P : CoordPack2 cp o ι) (y : Fin n) :
    labelOf2 cp o m (cc cp o m y) = y := by
  unfold labelOf2
  rcases hf : (List.finRange n).find? fun z => decide (cc cp o m z = cc cp o m y) with _ | z
  · exfalso
    have := List.find?_eq_none.1 hf y (List.mem_finRange y)
    simp at this
  · have := List.find?_some hf
    simp only [decide_eq_true_eq] at this
    exact cc_injective P this

theorem perm2_eq (P : CoordPack2 cp o ι) (M' : Perm (Fin m → ZMod 2))
    (Op : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (hOp : ∀ x, Op (cc cp o m x) = M' (cc cp o m x)) :
    perm2 cp o m Op = (kvE2 P).symm.permCongr M' := by
  have hf : ∀ x, labelOf2 cp o m (Op (cc cp o m x)) = (kvE2 P).symm (M' (kvE2 P x)) := by
    intro x
    rw [hOp x]
    have : M' (cc cp o m x) = cc cp o m ((kvE2 P).symm (M' (kvE2 P x))) := by
      exact ((kvE2 P).apply_symm_apply (M' (kvE2 P x))).symm
    rw [this, labelOf2_cc P]
  have hinj : Function.Injective fun x => labelOf2 cp o m (Op (cc cp o m x)) := fun x y h => by
    simp only [hf] at h
    exact (kvE2 P).injective (M'.injective ((kvE2 P).symm.injective h))
  refine Equiv.ext fun x => ?_
  unfold perm2
  rw [permOfFun_apply hinj]
  simp only [hf, Equiv.permCongr_apply, Equiv.symm_symm]

theorem unitV_eq_single (i : Fin m) : unitV m i.1 = (Pi.single i 1 : Fin m → ZMod 2) := by
  funext j
  by_cases h : j = i
  · subst h; simp [unitV]
  · have : j.1 ≠ i.1 := fun e => h (Fin.ext e)
    simp [unitV, Pi.single_apply, h, this]

theorem genGroup_gens2 (hSG : SymplecticTransvectionsGenerate) (P : CoordPack2 cp o ι)
    (outS : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n))
    (hnd : (BD (gramM cp o m outS T₀)).Nondegenerate) :
    genGroup (gens2 cp o m outS T₀) =
      tr (kvE2 P).symm (ASp (ZMod 2) (BD (gramM cp o m outS T₀))) := by
  classical
  set Gm := gramM cp o m outS T₀ with hGm
  set B := BD Gm with hB
  have hBa : B.IsAlt := BD_isAlt Gm
  have hSpEq := hSG (ZMod 2) m B hBa hnd
  set Sfull : Set (Perm (Fin m → ZMod 2)) := {g | ∃ (v : Fin m → ZMod 2) (c : ZMod 2),
    ∀ x, g x = x + (c * B v x) • v} with hSfull
  set L : Set (Perm (Fin n)) := (permCongrHom (kvE2 P).symm).toMonoidHom '' (Sfull ∪ transSet (ZMod 2) m)
    with hL
  have hlist : {g | g ∈ gens2 cp o m outS T₀} ⊆ L := by
    intro g hg
    simp only [gens2, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      Set.mem_setOf_eq] at hg
    rcases hg with ⟨i, rfl⟩ | ⟨y, rfl⟩
    · refine ⟨Equiv.addRight (Pi.single i 1 : Fin m → ZMod 2), Or.inr ⟨i, 1, rfl⟩, ?_⟩
      rw [perm2_eq P (Equiv.addRight (Pi.single i 1 : Fin m → ZMod 2)) _ (fun x => by
        simp [unitV_eq_single])]
      rfl
    · refine ⟨sympPerm B hBa (cc cp o m y) 1, Or.inl ⟨cc cp o m y, 1, fun x => rfl⟩, ?_⟩
      rw [perm2_eq P (sympPerm B hBa (cc cp o m y) 1) _ (fun x => by
        simp [sympPerm_apply, hB, BD_apply, hGm])]
      rfl
  have hback : L ⊆ Subgroup.closure {g | g ∈ gens2 cp o m outS T₀} := by
    rintro _ ⟨π, hπ, rfl⟩
    rcases hπ with ⟨v, c, hv⟩ | ⟨i, t, rfl⟩
    · rcases eq_zero_or_one_of_card_two card_zmod2 c with rfl | rfl
      · have : π = 1 := Equiv.ext fun x => by simp [hv]
        subst this
        rw [map_one]
        exact Subgroup.one_mem _
      · obtain ⟨y, rfl⟩ := cc_surjective P v
        refine Subgroup.subset_closure ?_
        have : π = sympPerm B hBa (cc cp o m y) 1 := Equiv.ext fun x => hv x
        subst this
        simp only [gens2, List.mem_append, List.mem_map, List.mem_finRange, true_and, Set.mem_setOf_eq]
        refine Or.inr ⟨y, ?_⟩
        rw [perm2_eq P (sympPerm B hBa (cc cp o m y) 1) _ (fun x => by
          simp [sympPerm_apply, hB, BD_apply, hGm])]
        rfl
    · rcases eq_zero_or_one_of_card_two card_zmod2 t with rfl | rfl
      · have : (Equiv.addRight (Pi.single i 0 : Fin m → ZMod 2)) = 1 := Equiv.ext fun x => by simp
        rw [this, map_one]
        exact Subgroup.one_mem _
      · refine Subgroup.subset_closure ?_
        simp only [gens2, List.mem_append, List.mem_map, List.mem_finRange, true_and, Set.mem_setOf_eq]
        refine Or.inl ⟨i, ?_⟩
        rw [perm2_eq P (Equiv.addRight (Pi.single i 1 : Fin m → ZMod 2)) _ (fun x => by
          simp [unitV_eq_single])]
        rfl
  have hcl : Subgroup.closure {g | g ∈ gens2 cp o m outS T₀} = Subgroup.closure L :=
    le_antisymm (Subgroup.closure_mono hlist) ((Subgroup.closure_le _).2 hback)
  unfold genGroup
  rw [hcl, hL, ← MonoidHom.map_closure]
  unfold tr
  congr 1
  exact (affineImage_eq_closure _ (S := Sfull) (fun g ⟨v, c, hv⟩ => by
      have : g = sympPerm B hBa v c := Equiv.ext fun x => hv x
      rw [this]; exact sympPerm_mem_Sp B hBa v c) hSpEq).symm

end GaloisGroups.E2E.Geometry
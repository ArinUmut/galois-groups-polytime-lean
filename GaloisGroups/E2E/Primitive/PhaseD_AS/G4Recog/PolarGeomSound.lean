import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds
import GaloisGroups.E2E.Primitive.ClassicalCertPart4

/-!
# Soundness of Projective Polar-Space Reconstruction & QRH-Free Certification
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarGeomSound`)

Given `G : VerifiedProjPolarGeom n M perpS D` and a primitive subgroup `H_M ≤ Perm (Fin M)`
preserving `perpS` with `g4Cutoff n < Nat.card H_M`:
1. `extend_perm_to_PG_of_verified`: canonically extends every `σ ∈ Aut(Fin M, perpS)` to a
   collineation `extPG σ : Perm (Fin D.N_pg)` restricting to `σ` on `Fin M` and preserving
   `D.linePG`, forming an injective group homomorphism `H_M →* Perm (Fin D.N_pg)`.
2. `cert_PSX_PGammaX_of_verified`: conjugates `extPG(H_M)` via `G.ιPG` to obtain
   `H ≤ Perm (ℙ K V)` with `Nat.card H = Nat.card H_M`, proves `H ≤ PΓ{Sp,O,U}` via
   `hLit.ftpgProjective`, `mem_gammaSp_of_preserves_perp`, and `PhaseC_HA.g0_le_Gamma{O,U}V_of_unique_vanish`,
   and proves `PS{p,Ω,U} ≤ H` (QRH-free, ZERO `SymplecticTransvectionsGenerate` parameter) via
   `ClassicalCertPart4.{psp,pomega,psu}_cert_of_aschbacher` + `not_isPreprimitive_of_preservesC3FieldExt`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4PolarGeomSound

/-! ## 1. Equivariant Extension of `Aut(Fin M, perpS)` to `Fin D.N_pg` -/

private theorem tsLineB_equivariant {M : ℕ} {perpS : Fin M → Fin M → Bool}
    {σ : Perm (Fin M)} (hσ : ∀ x y, perpS (σ x) (σ y) = perpS x y) (x y s : Fin M) :
    tsLineB perpS (σ x) (σ y) (σ s) = tsLineB perpS x y s := by
  apply Bool.eq_iff_iff.2
  simp only [tsLineB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, hσ]
  refine and_congr (and_congr ⟨fun h hxy => h (congrArg σ hxy), fun h hxy => h (σ.injective hxy)⟩ Iff.rfl) ?_
  constructor
  · intro h u; have := h (σ u); rwa [hσ, hσ, hσ] at this
  · intro h u; have := h (σ⁻¹ u); have h1 := hσ x (σ⁻¹ u); have h2 := hσ y (σ⁻¹ u); have h3 := hσ s (σ⁻¹ u)
    rw [perm_apply_inv_self] at h1 h2 h3; rwa [h1, h2, h3]

private theorem tsCloseStep_equivariant {M : ℕ} {perpS : Fin M → Fin M → Bool}
    {σ : Perm (Fin M)} (hσ : ∀ x y, perpS (σ x) (σ y) = perpS x y)
    (A : Fin M → Bool) (s : Fin M) :
    tsCloseStep perpS (fun u => A (σ⁻¹ u)) s = tsCloseStep perpS A (σ⁻¹ s) := by
  apply Bool.eq_iff_iff.2
  simp only [tsCloseStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a, ha, b, ⟨⟨⟨hab, hb⟩, hp⟩, hts⟩⟩
    refine ⟨σ⁻¹ a, ha, σ⁻¹ b, ⟨⟨⟨fun h => hab (σ⁻¹.injective h), hb⟩, ?_⟩, ?_⟩⟩
    · have h1 := hσ (σ⁻¹ a) (σ⁻¹ b); rw [perm_apply_inv_self, perm_apply_inv_self] at h1; exact h1.symm.trans hp
    · have h1 := tsLineB_equivariant hσ (σ⁻¹ a) (σ⁻¹ b) (σ⁻¹ s)
      rw [perm_apply_inv_self, perm_apply_inv_self, perm_apply_inv_self] at h1; exact h1.symm.trans hts
  · rintro ⟨a, ha, b, ⟨⟨⟨hab, hb⟩, hp⟩, hts⟩⟩
    refine ⟨σ a, by simpa using ha, σ b, ⟨⟨⟨fun h => hab (σ.injective h), by simpa using hb⟩, ?_⟩, ?_⟩⟩
    · rw [hσ]; exact hp
    · have h1 := tsLineB_equivariant hσ a b (σ⁻¹ s); rw [perm_apply_inv_self] at h1; rw [h1]; exact hts

private theorem tsClose3_equivariant {M : ℕ} {perpS : Fin M → Fin M → Bool}
    {σ : Perm (Fin M)} (hσ : ∀ x y, perpS (σ x) (σ y) = perpS x y)
    (A : Fin M → Bool) (s : Fin M) :
    tsClose3 perpS (fun u => A (σ⁻¹ u)) s = tsClose3 perpS A (σ⁻¹ s) := by
  unfold tsClose3
  have h1 : tsCloseStep perpS (fun u => A (σ⁻¹ u)) = fun u => tsCloseStep perpS A (σ⁻¹ u) :=
    funext fun u => tsCloseStep_equivariant hσ A u
  have h2 : tsCloseStep perpS (fun u => tsCloseStep perpS A (σ⁻¹ u)) =
      fun u => tsCloseStep perpS (tsCloseStep perpS A) (σ⁻¹ u) :=
    funext fun u => tsCloseStep_equivariant hσ (tsCloseStep perpS A) u
  rw [h1, h2, tsCloseStep_equivariant hσ]

private theorem finRange_filter_eq_iff {M : ℕ} (f g : Fin M → Bool) :
    (List.finRange M).filter f = (List.finRange M).filter g ↔ ∀ s : Fin M, f s = g s := by
  constructor
  · intro h s
    have hmem := iff_of_eq (congrArg (s ∈ ·) h)
    simp only [List.mem_filter, List.mem_finRange, true_and] at hmem
    exact Bool.eq_iff_iff.2 hmem
  · intro h; congr 1; exact funext h

/-- Equivariance of `buildAmbientPG_OU?`: any `σ ∈ Aut(Fin M, perpS)` induces a unique
collineation `extOU σ : Perm (Fin N')` extending `σ` on `Fin M`. -/
theorem buildAmbientPG_OU?_equivariant {M N' : ℕ} {perpS : Fin M → Fin M → Bool}
    {perps' : Fin N' → List (Fin M)} {line' : Fin N' → Fin N' → Fin N' → Bool}
    (hamb : buildAmbientPG_OU? M perpS = some ⟨N', perps', line'⟩) :
    ∃ hMle : M ≤ N',
      (∀ P Q : Fin N', perps' P = perps' Q → P = Q) ∧
      (∀ P : Fin N', perps' P = (List.finRange M).filter fun s => decide (s ∈ perps' P)) ∧
      (∀ x : Fin M, ∀ s : Fin M, s ∈ perps' ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ ↔ perpS x s = true) ∧
      ∀ (σ : Perm (Fin M)), (∀ x y, perpS (σ x) (σ y) = perpS x y) →
        ∃ τ : Perm (Fin N'),
          (∀ P : Fin N', ∀ s : Fin M, s ∈ perps' (τ P) ↔ σ⁻¹ s ∈ perps' P) ∧
          (∀ x : Fin M, τ ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = ⟨(σ x).1, Nat.lt_of_lt_of_le (σ x).2 hMle⟩) ∧
          (∀ P P' R : Fin N', line' (τ P) (τ P') (τ R) = line' P P' R) := by
  set sPerps : List (List (Fin M)) := (List.finRange M).map fun x => (List.finRange M).filter (perpS x)
  set extraRaw : List (List (Fin M)) :=
    (List.finRange M).flatMap fun x =>
      ((List.finRange M).filter fun z => !perpS x z).flatMap fun z =>
        ((List.finRange M).filter fun w => !perpS x w && !perpS z w).map fun w =>
          let init : Fin M → Bool := fun s => (perpS x s && perpS z s) || (s == w)
          (List.finRange M).filter (tsClose3 perpS init)
  set extraPerps := (extraRaw.filter fun L => !(L ∈ sPerps)).eraseDups
  set allList := sPerps ++ extraPerps
  change (if M < 4 then none else if !decide sPerps.Nodup then none else
    if !(decide (M ≤ allList.length) && decide (allList.length ≤ M * M) && decide allList.Nodup) then none else
    some (⟨allList.length, (fun P : Fin allList.length => allList[P.1]'P.2,
      fun P P' R => if P == P' then R == P else (List.finRange M).all fun s =>
        !(decide (s ∈ allList[P.1]'P.2) && decide (s ∈ allList[P'.1]'P'.2)) || decide (s ∈ allList[R.1]'R.2))⟩ :
      Σ N_pg : ℕ, (Fin N_pg → List (Fin M)) × (Fin N_pg → Fin N_pg → Fin N_pg → Bool))) =
    some (⟨N', perps', line'⟩ : Σ N_pg : ℕ, (Fin N_pg → List (Fin M)) × (Fin N_pg → Fin N_pg → Fin N_pg → Bool)) at hamb
  by_cases hM4 : M < 4
  · simp [hM4] at hamb
  simp only [hM4, ↓reduceIte] at hamb
  by_cases hsnd : (!decide sPerps.Nodup) = true
  · simp [hsnd] at hamb
  simp only [hsnd, Bool.false_eq_true, ↓reduceIte] at hamb
  by_cases hall : (!(decide (M ≤ allList.length) && decide (allList.length ≤ M * M) && decide allList.Nodup)) = true
  · simp [hall] at hamb
  simp only [hall, Bool.false_eq_true, ↓reduceIte] at hamb
  have hsig : (⟨allList.length, (fun P : Fin allList.length => allList[P.1]'P.2,
      fun P P' R => if P == P' then R == P else (List.finRange M).all fun s =>
        !(decide (s ∈ allList[P.1]'P.2) && decide (s ∈ allList[P'.1]'P'.2)) || decide (s ∈ allList[R.1]'R.2))⟩ :
      Σ N_pg : ℕ, (Fin N_pg → List (Fin M)) × (Fin N_pg → Fin N_pg → Fin N_pg → Bool)) = ⟨N', perps', line'⟩ :=
    Option.some.inj hamb
  obtain ⟨rfl, hpair⟩ := Sigma.mk.inj_iff.1 hsig
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hpair)
  have hall_ok : M ≤ allList.length ∧ allList.length ≤ M * M ∧ allList.Nodup := by
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or, not_not] at hall
    exact ⟨hall.1.1, hall.1.2, hall.2⟩
  have hMle : M ≤ allList.length := hall_ok.1
  have hall_nd : allList.Nodup := hall_ok.2.2
  have hperps_inj : ∀ P Q : Fin allList.length, allList[P.1]'P.2 = allList[Q.1]'Q.2 → P = Q :=
    fun P Q h => Fin.ext ((List.Nodup.getElem_inj_iff hall_nd).1 h)
  have hmem_sPerps : ∀ x : Fin M, allList[x.1]'(Nat.lt_of_lt_of_le x.2 hMle) = (List.finRange M).filter (perpS x) := by
    intro x
    have hlen : sPerps.length = M := by simp [sPerps]
    rw [List.getElem_append_left (by omega : x.1 < sPerps.length)]
    simp [sPerps]
  have hmem_M : ∀ x s : Fin M, s ∈ allList[x.1]'(Nat.lt_of_lt_of_le x.2 hMle) ↔ perpS x s = true := by
    intro x s; rw [hmem_sPerps x, List.mem_filter]; simp
  have hmem_all_filter : ∀ L ∈ allList, ∃ f : Fin M → Bool, L = (List.finRange M).filter f := by
    intro L hL
    rcases List.mem_append.1 hL with hs | he
    · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hs; exact ⟨perpS x, rfl⟩
    · have h1 := (List.mem_filter.1 (List.mem_eraseDups.1 he)).1
      simp only [extraRaw, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, List.mem_map] at h1
      obtain ⟨x, z, -, w, -, rfl⟩ := h1
      exact ⟨tsClose3 perpS fun s => (perpS x s && perpS z s) || (s == w), rfl⟩
  have hperps_fil : ∀ P : Fin allList.length,
      allList[P.1]'P.2 = (List.finRange M).filter fun s => decide (s ∈ allList[P.1]'P.2) := by
    intro P
    obtain ⟨f, hf⟩ := hmem_all_filter _ (List.getElem_mem P.2)
    rw [hf, finRange_filter_eq_iff]; intro s; apply Bool.eq_iff_iff.2; simp
  refine ⟨hMle, hperps_inj, hperps_fil, hmem_M, fun σ hσ => ?_⟩
  have hact_in_all : ∀ (τ : Perm (Fin M)), (∀ x y, perpS (τ x) (τ y) = perpS x y) →
      ∀ L ∈ allList, ((List.finRange M).filter fun s => decide (τ⁻¹ s ∈ L)) ∈ allList := by
    intro τ hτ L hL
    have hτinv : ∀ x y, perpS (τ⁻¹ x) (τ⁻¹ y) = perpS x y := fun x y => by
      have := hτ (τ⁻¹ x) (τ⁻¹ y); rw [perm_apply_inv_self, perm_apply_inv_self] at this; exact this.symm
    have hsP_fwd : ∀ (π : Perm (Fin M)), (∀ x y, perpS (π x) (π y) = perpS x y) →
        ∀ A ∈ sPerps, ((List.finRange M).filter fun s => decide (π⁻¹ s ∈ A)) ∈ sPerps := by
      intro π hπ A hA
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hA
      refine List.mem_map.2 ⟨π x, List.mem_finRange _, ?_⟩
      rw [finRange_filter_eq_iff]; intro s
      apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, List.mem_filter, List.mem_finRange, true_and]
      have h1 := hπ x (π⁻¹ s); rw [perm_apply_inv_self] at h1; rw [h1]
    rcases List.mem_append.1 hL with hs | he
    · exact List.mem_append_left extraPerps (hsP_fwd τ hτ L hs)
    · apply List.mem_append_right sPerps
      rw [List.mem_eraseDups, List.mem_filter]
      have h1 := List.mem_filter.1 (List.mem_eraseDups.1 he)
      refine ⟨?_, ?_⟩
      · simp only [extraRaw, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filter, List.mem_map] at h1 ⊢
        obtain ⟨⟨x, z, hxz, w, hxw, rfl⟩, -⟩ := h1
        refine ⟨τ x, τ z, by rwa [hτ], τ w, by rwa [hτ, hτ], ?_⟩
        rw [finRange_filter_eq_iff]; intro s
        have hinit : (fun u => (perpS (τ x) u && perpS (τ z) u) || (u == τ w)) =
            (fun u => (perpS x (τ⁻¹ u) && perpS z (τ⁻¹ u)) || (τ⁻¹ u == w)) := by
          funext u
          have h1' := hτ x (τ⁻¹ u); have h2' := hτ z (τ⁻¹ u)
          rw [perm_apply_inv_self] at h1' h2'
          rw [h1', h2']
          congr 1; apply Bool.eq_iff_iff.2
          simp only [beq_iff_eq]
          exact ⟨fun h => by rw [h]; simp, fun h => by rw [← h, perm_apply_inv_self]⟩
        rw [hinit]
        rw [tsClose3_equivariant hτ (fun u => (perpS x u && perpS z u) || (u == w)) s]
        apply Bool.eq_iff_iff.2; simp
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hmem
        have hback := hsP_fwd τ⁻¹ hτinv _ hmem
        obtain ⟨f, rfl⟩ := hmem_all_filter L hL
        have heq : ((List.finRange M).filter fun s =>
            decide ((τ⁻¹)⁻¹ s ∈ (List.finRange M).filter fun u => decide (τ⁻¹ u ∈ (List.finRange M).filter f))) =
            (List.finRange M).filter f := by
          rw [finRange_filter_eq_iff]; intro s
          apply Bool.eq_iff_iff.2; simp
        rw [heq] at hback
        have hnot := h1.2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
        exact hnot hback
  have hσinv : ∀ x y, perpS (σ⁻¹ x) (σ⁻¹ y) = perpS x y := fun x y => by
    have := hσ (σ⁻¹ x) (σ⁻¹ y); rw [perm_apply_inv_self, perm_apply_inv_self] at this; exact this.symm
  let actL : List (Fin M) → List (Fin M) := fun L => (List.finRange M).filter fun s => decide (σ⁻¹ s ∈ L)
  have hactL_mem : ∀ (L : List (Fin M)) (s : Fin M), s ∈ actL L ↔ σ⁻¹ s ∈ L := fun L s => by
    simp [actL]
  have hact_mem : ∀ P : Fin allList.length, actL (allList[P.1]'P.2) ∈ allList := fun P =>
    hact_in_all σ hσ _ (List.getElem_mem P.2)
  let actLinv : List (Fin M) → List (Fin M) := fun L => (List.finRange M).filter fun s => decide (σ s ∈ L)
  have hactInv_mem : ∀ P : Fin allList.length, actLinv (allList[P.1]'P.2) ∈ allList := fun P => by
    have h := hact_in_all σ⁻¹ hσinv _ (List.getElem_mem P.2)
    simpa [actLinv] using h
  let τ : Perm (Fin allList.length) :=
    { toFun := fun P => ⟨allList.idxOf (actL (allList[P.1]'P.2)), List.idxOf_lt_length_of_mem (hact_mem P)⟩
      invFun := fun P => ⟨allList.idxOf (actLinv (allList[P.1]'P.2)), List.idxOf_lt_length_of_mem (hactInv_mem P)⟩
      left_inv := fun P => Fin.ext (by
        have h1 : allList[allList.idxOf (actL (allList[P.1]'P.2))]'(List.idxOf_lt_length_of_mem (hact_mem P)) =
            actL (allList[P.1]'P.2) := List.getElem_idxOf _
        change allList.idxOf (actLinv (allList[allList.idxOf (actL (allList[P.1]'P.2))]'_)) = P.1
        rw [h1]
        obtain ⟨f, hf⟩ := hmem_all_filter _ (List.getElem_mem P.2)
        have h2 : actLinv (actL (allList[P.1]'P.2)) = allList[P.1]'P.2 := by
          rw [hf]; simp only [actLinv, actL]; rw [finRange_filter_eq_iff]; intro s
          apply Bool.eq_iff_iff.2; simp
        rw [h2]; exact List.Nodup.idxOf_getElem hall_nd P.1 P.2)
      right_inv := fun P => Fin.ext (by
        have h1 : allList[allList.idxOf (actLinv (allList[P.1]'P.2))]'(List.idxOf_lt_length_of_mem (hactInv_mem P)) =
            actLinv (allList[P.1]'P.2) := List.getElem_idxOf _
        change allList.idxOf (actL (allList[allList.idxOf (actLinv (allList[P.1]'P.2))]'_)) = P.1
        rw [h1]
        obtain ⟨f, hf⟩ := hmem_all_filter _ (List.getElem_mem P.2)
        have h2 : actL (actLinv (allList[P.1]'P.2)) = allList[P.1]'P.2 := by
          rw [hf]; simp only [actLinv, actL]; rw [finRange_filter_eq_iff]; intro s
          apply Bool.eq_iff_iff.2; simp
        rw [h2]; exact List.Nodup.idxOf_getElem hall_nd P.1 P.2) }
  have hτ_perps : ∀ P : Fin allList.length, allList[(τ P).1]'(τ P).2 = actL (allList[P.1]'P.2) :=
    fun P => List.getElem_idxOf _
  have hτ_mem : ∀ P : Fin allList.length, ∀ s : Fin M, s ∈ allList[(τ P).1]'(τ P).2 ↔ σ⁻¹ s ∈ allList[P.1]'P.2 :=
    fun P s => by rw [hτ_perps P]; exact hactL_mem _ s
  have hτ_M : ∀ x : Fin M, τ ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = ⟨(σ x).1, Nat.lt_of_lt_of_le (σ x).2 hMle⟩ := by
    intro x; apply hperps_inj
    rw [hτ_perps, hmem_sPerps x, hmem_sPerps (σ x)]
    simp only [actL]; rw [finRange_filter_eq_iff]; intro s
    apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq, List.mem_filter, List.mem_finRange, true_and]
    have h1 := hσ x (σ⁻¹ s); rw [perm_apply_inv_self] at h1; rw [h1]
  have hτ_line : ∀ P P' R : Fin allList.length,
      (if τ P == τ P' then τ R == τ P else (List.finRange M).all fun s =>
        !(decide (s ∈ allList[(τ P).1]'(τ P).2) && decide (s ∈ allList[(τ P').1]'(τ P').2)) ||
          decide (s ∈ allList[(τ R).1]'(τ R).2)) =
      (if P == P' then R == P else (List.finRange M).all fun s =>
        !(decide (s ∈ allList[P.1]'P.2) && decide (s ∈ allList[P'.1]'P'.2)) ||
          decide (s ∈ allList[R.1]'R.2)) := by
    intro P P' R
    by_cases hPP' : P = P'
    · subst hPP'; simp
    · have hne : τ P ≠ τ P' := fun h => hPP' (τ.injective h)
      simp only [beq_iff_eq, hPP', hne, ↓reduceIte]
      apply Bool.eq_iff_iff.2
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, hτ_mem]
      constructor
      · intro h s; simpa using h (σ s)
      · intro h s; exact h (σ⁻¹ s)
  exact ⟨τ, hτ_mem, hτ_M, hτ_line⟩

/-- For any `G : VerifiedProjPolarGeom n M perpS D` and subgroup `H_M ≤ Perm (Fin M)` preserving
`perpS`, there is an injective homomorphism `extPG : H_M →* Perm (Fin D.N_pg)` restricting to `H_M`
on `Fin M` and preserving `D.linePG`. -/
theorem extend_perm_to_PG_of_verified {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (H_M : Subgroup (Perm (Fin M)))
    (hperp : ∀ σ ∈ H_M, ∀ x y : Fin M, perpS (σ x) (σ y) = perpS x y) :
    ∃ extPG : H_M →* Perm (Fin D.N_pg),
      Function.Injective extPG ∧
      (∀ (σ : H_M) (x : Fin M), extPG σ ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩ =
        ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩) ∧
      (∀ (σ : H_M) (P P' R : Fin D.N_pg), D.linePG (extPG σ P) (extPG σ P') (extPG σ R) = D.linePG P P' R) := by
  classical
  cases hkind : D.kind with
  | sp =>
    have hsp := G.hKindSpec; rw [hkind] at hsp
    obtain ⟨hNM, -, -, -, -, -, hline_sp⟩ := hsp
    let eNM : Fin M ≃ Fin D.N_pg := finCongr hNM.symm
    let extPG : H_M →* Perm (Fin D.N_pg) := (Equiv.permCongrHom eNM).toMonoidHom.comp H_M.subtype
    have hinj : Function.Injective extPG := fun a b hab => Subtype.ext ((Equiv.permCongrHom eNM).injective hab)
    refine ⟨extPG, hinj, fun σ x => Fin.ext (by simp [extPG, eNM]), fun σ P P' R => ?_⟩
    have hline_eq : ∀ a b c : Fin D.N_pg, D.linePG a b c = buildLineRelM perpS (eNM.symm a) (eNM.symm b) (eNM.symm c) :=
      fun a b c => by
        have h1 := hline_sp (eNM.symm a) (eNM.symm b) (eNM.symm c)
        have ha : (⟨(eNM.symm a).1, by have := (eNM.symm a).2; omega⟩ : Fin D.N_pg) = a := Fin.ext rfl
        have hb : (⟨(eNM.symm b).1, by have := (eNM.symm b).2; omega⟩ : Fin D.N_pg) = b := Fin.ext rfl
        have hc : (⟨(eNM.symm c).1, by have := (eNM.symm c).2; omega⟩ : Fin D.N_pg) = c := Fin.ext rfl
        rwa [ha, hb, hc] at h1
    rw [hline_eq, hline_eq]
    have hσ := hperp σ.1 σ.2
    have hact : ∀ X : Fin D.N_pg, eNM.symm (extPG σ X) = σ.1 (eNM.symm X) := fun X => by
      change eNM.symm (eNM (σ.1 (eNM.symm X))) = σ.1 (eNM.symm X)
      exact eNM.symm_apply_apply _
    rw [hact P, hact P', hact R]
    generalize eNM.symm P = a; generalize eNM.symm P' = b; generalize eNM.symm R = c
    apply Bool.eq_iff_iff.2
    unfold buildLineRelM
    by_cases hab : a = b
    · subst hab; simp [σ.1.injective.eq_iff]
    · have hne' : σ.1 a ≠ σ.1 b := fun h => hab (σ.1.injective h)
      simp only [beq_eq_false_iff_ne.2 hab, beq_eq_false_iff_ne.2 hne', Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff]
      constructor
      · intro h u; have := h (σ.1 u); rwa [hσ, hσ, hσ] at this
      · intro h u; have := h (σ.1⁻¹ u)
        have h1 := hσ a (σ.1⁻¹ u); have h2 := hσ b (σ.1⁻¹ u); have h3 := hσ c (σ.1⁻¹ u)
        rw [perm_apply_inv_self] at h1 h2 h3; rwa [h1, h2, h3]
  | orth =>
    have ho := G.hKindSpec; rw [hkind] at ho
    obtain ⟨-, ⟨N', perps', line', hamb, hN, hperps_eq, hline_eq⟩, -⟩ := ho
    obtain ⟨hMle', hperps_inj, hperps_fil, -, hequiv⟩ := buildAmbientPG_OU?_equivariant hamb
    let eN : Fin D.N_pg ≃ Fin N' := finCongr hN
    have hD_inj : ∀ P Q : Fin D.N_pg, D.allPerps P = D.allPerps Q → P = Q := fun P Q h => by
      rw [hperps_eq P, hperps_eq Q] at h; exact eN.injective (hperps_inj _ _ h)
    have hD_fil : ∀ Q : Fin D.N_pg, D.allPerps Q = (List.finRange M).filter fun s => decide (s ∈ D.allPerps Q) :=
      fun Q => by rw [hperps_eq Q]; exact hperps_fil _
    have hex : ∀ σ : H_M, ∃ τ : Perm (Fin D.N_pg),
        (∀ P s, s ∈ D.allPerps (τ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) ∧
        (∀ x : Fin M, τ ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩ = ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩) ∧
        (∀ P P' R : Fin D.N_pg, D.linePG (τ P) (τ P') (τ R) = D.linePG P P' R) := fun σ => by
      obtain ⟨τ', hτ'm, hτ'M, hτ'l⟩ := hequiv σ.1 (hperp σ.1 σ.2)
      refine ⟨Equiv.permCongr eN.symm τ', fun P s => ?_, fun x => ?_, fun P P' R => ?_⟩
      · rw [hperps_eq, hperps_eq]
        have h1 : (⟨((Equiv.permCongr eN.symm τ') P).1, hN ▸ ((Equiv.permCongr eN.symm τ') P).2⟩ : Fin N') =
            τ' ⟨P.1, hN ▸ P.2⟩ := Fin.ext (by
          simp only [Equiv.permCongr_apply, eN, finCongr_symm, finCongr_apply, Fin.val_cast]
          exact congrArg (fun q => (τ' q).1) (Fin.ext rfl))
        rw [h1]; exact hτ'm ⟨P.1, hN ▸ P.2⟩ s
      · apply Fin.ext
        have h1 := congrArg Fin.val (hτ'M x)
        simpa [Equiv.permCongr_apply, eN] using h1
      · rw [hline_eq, hline_eq]
        have h1 : ∀ Q : Fin D.N_pg,
            (⟨((Equiv.permCongr eN.symm τ') Q).1, hN ▸ ((Equiv.permCongr eN.symm τ') Q).2⟩ : Fin N') =
            τ' ⟨Q.1, hN ▸ Q.2⟩ := fun Q => Fin.ext (by
          simp only [Equiv.permCongr_apply, eN, finCongr_symm, finCongr_apply, Fin.val_cast]
          exact congrArg (fun q => (τ' q).1) (Fin.ext rfl))
        rw [h1 P, h1 P', h1 R]; exact hτ'l _ _ _
    have huniq : ∀ (σ : H_M) (τ₁ τ₂ : Perm (Fin D.N_pg)),
        (∀ P s, s ∈ D.allPerps (τ₁ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) →
        (∀ P s, s ∈ D.allPerps (τ₂ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) → τ₁ = τ₂ := fun σ τ₁ τ₂ h1 h2 => by
      apply Equiv.ext; intro P; apply hD_inj
      have hsame : ∀ s : Fin M, s ∈ D.allPerps (τ₁ P) ↔ s ∈ D.allPerps (τ₂ P) := fun s => (h1 P s).trans (h2 P s).symm
      rw [hD_fil (τ₁ P), hD_fil (τ₂ P), finRange_filter_eq_iff]
      intro s; apply Bool.eq_iff_iff.2; simpa using hsame s
    let extPG : H_M →* Perm (Fin D.N_pg) :=
      { toFun := fun σ => Classical.choose (hex σ)
        map_one' := huniq 1 _ 1 (Classical.choose_spec (hex 1)).1 (fun P s => by simp)
        map_mul' := fun a b => huniq (a * b) _ (Classical.choose (hex a) * Classical.choose (hex b))
          (Classical.choose_spec (hex (a * b))).1
          (fun P s => by
            rw [Perm.mul_apply, (Classical.choose_spec (hex a)).1, (Classical.choose_spec (hex b)).1]
            change b.1⁻¹ (a.1⁻¹ s) ∈ D.allPerps P ↔ (a.1 * b.1)⁻¹ s ∈ D.allPerps P
            rw [mul_inv_rev, Perm.mul_apply]) }
    refine ⟨extPG, fun a b hab => Subtype.ext (Equiv.ext fun x => Fin.ext (by
      have h1 : (Classical.choose (hex a) ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1 =
          (Classical.choose (hex b) ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1 :=
        congrArg (fun τ : Perm (Fin D.N_pg) => (τ ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1) hab
      rw [(Classical.choose_spec (hex a)).2.1 x, (Classical.choose_spec (hex b)).2.1 x] at h1
      exact h1)), fun σ x => (Classical.choose_spec (hex σ)).2.1 x, fun σ => (Classical.choose_spec (hex σ)).2.2⟩
  | su =>
    have hu := G.hKindSpec; rw [hkind] at hu
    obtain ⟨_, _, _, _, ⟨N', perps', line', hamb, hN, hperps_eq, hline_eq⟩, -⟩ := hu
    obtain ⟨hMle', hperps_inj, hperps_fil, -, hequiv⟩ := buildAmbientPG_OU?_equivariant hamb
    let eN : Fin D.N_pg ≃ Fin N' := finCongr hN
    have hD_inj : ∀ P Q : Fin D.N_pg, D.allPerps P = D.allPerps Q → P = Q := fun P Q h => by
      rw [hperps_eq P, hperps_eq Q] at h; exact eN.injective (hperps_inj _ _ h)
    have hD_fil : ∀ Q : Fin D.N_pg, D.allPerps Q = (List.finRange M).filter fun s => decide (s ∈ D.allPerps Q) :=
      fun Q => by rw [hperps_eq Q]; exact hperps_fil _
    have hex : ∀ σ : H_M, ∃ τ : Perm (Fin D.N_pg),
        (∀ P s, s ∈ D.allPerps (τ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) ∧
        (∀ x : Fin M, τ ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩ = ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩) ∧
        (∀ P P' R : Fin D.N_pg, D.linePG (τ P) (τ P') (τ R) = D.linePG P P' R) := fun σ => by
      obtain ⟨τ', hτ'm, hτ'M, hτ'l⟩ := hequiv σ.1 (hperp σ.1 σ.2)
      refine ⟨Equiv.permCongr eN.symm τ', fun P s => ?_, fun x => ?_, fun P P' R => ?_⟩
      · rw [hperps_eq, hperps_eq]
        have h1 : (⟨((Equiv.permCongr eN.symm τ') P).1, hN ▸ ((Equiv.permCongr eN.symm τ') P).2⟩ : Fin N') =
            τ' ⟨P.1, hN ▸ P.2⟩ := Fin.ext (by
          simp only [Equiv.permCongr_apply, eN, finCongr_symm, finCongr_apply, Fin.val_cast]
          exact congrArg (fun q => (τ' q).1) (Fin.ext rfl))
        rw [h1]; exact hτ'm ⟨P.1, hN ▸ P.2⟩ s
      · apply Fin.ext
        have h1 := congrArg Fin.val (hτ'M x)
        simpa [Equiv.permCongr_apply, eN] using h1
      · rw [hline_eq, hline_eq]
        have h1 : ∀ Q : Fin D.N_pg,
            (⟨((Equiv.permCongr eN.symm τ') Q).1, hN ▸ ((Equiv.permCongr eN.symm τ') Q).2⟩ : Fin N') =
            τ' ⟨Q.1, hN ▸ Q.2⟩ := fun Q => Fin.ext (by
          simp only [Equiv.permCongr_apply, eN, finCongr_symm, finCongr_apply, Fin.val_cast]
          exact congrArg (fun q => (τ' q).1) (Fin.ext rfl))
        rw [h1 P, h1 P', h1 R]; exact hτ'l _ _ _
    have huniq : ∀ (σ : H_M) (τ₁ τ₂ : Perm (Fin D.N_pg)),
        (∀ P s, s ∈ D.allPerps (τ₁ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) →
        (∀ P s, s ∈ D.allPerps (τ₂ P) ↔ σ.1⁻¹ s ∈ D.allPerps P) → τ₁ = τ₂ := fun σ τ₁ τ₂ h1 h2 => by
      apply Equiv.ext; intro P; apply hD_inj
      have hsame : ∀ s : Fin M, s ∈ D.allPerps (τ₁ P) ↔ s ∈ D.allPerps (τ₂ P) := fun s => (h1 P s).trans (h2 P s).symm
      rw [hD_fil (τ₁ P), hD_fil (τ₂ P), finRange_filter_eq_iff]
      intro s; apply Bool.eq_iff_iff.2; simpa using hsame s
    let extPG : H_M →* Perm (Fin D.N_pg) :=
      { toFun := fun σ => Classical.choose (hex σ)
        map_one' := huniq 1 _ 1 (Classical.choose_spec (hex 1)).1 (fun P s => by simp)
        map_mul' := fun a b => huniq (a * b) _ (Classical.choose (hex a) * Classical.choose (hex b))
          (Classical.choose_spec (hex (a * b))).1
          (fun P s => by
            rw [Perm.mul_apply, (Classical.choose_spec (hex a)).1, (Classical.choose_spec (hex b)).1]
            change b.1⁻¹ (a.1⁻¹ s) ∈ D.allPerps P ↔ (a.1 * b.1)⁻¹ s ∈ D.allPerps P
            rw [mul_inv_rev, Perm.mul_apply]) }
    refine ⟨extPG, fun a b hab => Subtype.ext (Equiv.ext fun x => Fin.ext (by
      have h1 : (Classical.choose (hex a) ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1 =
          (Classical.choose (hex b) ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1 :=
        congrArg (fun τ : Perm (Fin D.N_pg) => (τ ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩).1) hab
      rw [(Classical.choose_spec (hex a)).2.1 x, (Classical.choose_spec (hex b)).2.1 x] at h1
      exact h1)), fun σ x => (Classical.choose_spec (hex σ)).2.1 x, fun σ => (Classical.choose_spec (hex σ)).2.2⟩

/-! ## 2. QRH-Free Polar Certification (`PSX ≤ H ≤ PΓX`) -/

/-- Main soundness certification for a verified projective polar space `G`:
any primitive `H_M ≤ Perm (Fin M)` preserving `perpS` with `g4Cutoff n < Nat.card H_M`
lifts to `H ≤ Perm (ℙ K V)` satisfying `PSX ≤ H ≤ PΓX` (QRH-free, ZERO `SymplecticTransvectionsGenerate`!). -/
theorem cert_PSX_PGammaX_of_verified (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (H_M : Subgroup (Perm (Fin M)))
    (hprim : IsPreprimitive H_M (Fin M))
    (hperp : ∀ σ ∈ H_M, ∀ x y : Fin M, perpS (σ x) (σ y) = perpS x y)
    (hbig : g4Cutoff n < Nat.card H_M) :
    haveI : Fact D.p.Prime := G.hp
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
    ∃ H : Subgroup (Perm (ℙ K V)),
      Nat.card H = Nat.card H_M ∧
      (∀ (σ : H_M), ∃ π ∈ H, ∀ x : Fin M, π (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
        G.ιPG ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩) ∧
      (∀ π ∈ H, ∃ σ : H_M, ∀ x : Fin M, π (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
        G.ιPG ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩) ∧
      match D.kind with
      | .sp =>
        let B := altFormOfMat ρ D.formMat
        PSp K V B ≤ H ∧ H ≤ PGammaSp K V B
      | .orth =>
        let Q := PhaseC_HA.quadFormOfMat ρ D.formMat
        POmega K V Q ≤ H ∧ H ≤ PGammaO K V Q
      | .su =>
        ∃ σ : K ≃+* K, σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧ (∀ x, σ (ρ x) = ρ (D.frob x)) ∧
          let B := PhaseC_HA.hermFormOfMat σ ρ D.formMat
          IsHermitianForm σ B ∧ PSU K V B ≤ H ∧ H ≤ PGammaU K V B := by
  classical
  have : Fact D.p.Prime := G.hp
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
  let ρ : Fin D.q → K := fun x => G.eF ⟨x⟩
  obtain ⟨extPG, hext_inj, hext_M, hext_line⟩ := extend_perm_to_PG_of_verified G H_M hperp
  let φ : H_M →* Perm (ℙ K V) := (Equiv.permCongrHom G.ιPG).toMonoidHom.comp extPG
  have hφ_inj : Function.Injective φ := (Equiv.permCongrHom G.ιPG).injective.comp hext_inj
  let H : Subgroup (Perm (ℙ K V)) := φ.range
  have hcardH : Nat.card H = Nat.card H_M :=
    (Nat.card_congr (Equiv.ofBijective (fun σ : H_M => (⟨φ σ, σ, rfl⟩ : H))
      ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), fun ⟨_, σ, h⟩ => ⟨σ, Subtype.ext h⟩⟩)).symm
  have hH_PG : H ≤ PGammaL K V := by
    rintro _ ⟨σ, rfl⟩
    refine hLit.ftpgProjective K D.d (by have := G.hd9; omega) (φ σ) fun p q r => ?_
    have hφ_eq : ∀ P : ℙ K V, φ σ P = G.ιPG (extPG σ (G.ιPG.symm P)) := fun _ => rfl
    rw [hφ_eq p, hφ_eq q, hφ_eq r]
    conv_lhs => rw [← G.ιPG.apply_symm_apply p, ← G.ιPG.apply_symm_apply q, ← G.ιPG.apply_symm_apply r]
    rw [← G.hline, ← G.hline, hext_line σ]
  have hM8_lt : M ^ 8 < Nat.card H := by
    rw [hcardH]
    have h1 : M ^ 8 ≤ g4Cutoff n := by
      unfold g4Cutoff
      exact (Nat.pow_le_pow_left G.hM6n 8).trans (Nat.pow_le_pow_right (by have := G.hM4; have := G.hM6n; omega) (by norm_num))
    exact lt_of_le_of_lt h1 hbig
  have hfwd : ∀ σ : H_M, ∃ π ∈ H, ∀ x : Fin M, π (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
      G.ιPG ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩ := fun σ =>
    ⟨φ σ, ⟨σ, rfl⟩, fun x => by simp [φ, hext_M σ x]⟩
  have hbwd : ∀ π ∈ H, ∃ σ : H_M, ∀ x : Fin M, π (G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩) =
      G.ιPG ⟨(σ.1 x).1, Nat.lt_of_lt_of_le (σ.1 x).2 G.hMleN⟩ := by
    rintro _ ⟨σ, rfl⟩; exact ⟨σ, fun x => by simp [φ, hext_M σ x]⟩
  refine ⟨H, hcardH, hfwd, hbwd, ?_⟩
  cases hkind : D.kind with
  | sp =>
    have hsp := G.hKindSpec; rw [hkind] at hsp
    obtain ⟨hNM, -, -, hBalt, hBnd, hperp_sp, -⟩ := hsp
    let B := altFormOfMat ρ D.formMat
    have hH_PGSp : H ≤ PGammaSp K V B := by
      rintro π hπ
      obtain ⟨σ, hσeq⟩ := hbwd π hπ
      obtain ⟨gV, hgVL, hπg⟩ := hH_PG hπ
      have hv_ne : ∃ e₀ f₀ : V, B e₀ f₀ = 1 := by
        let i0 : Fin D.d := ⟨0, by have := G.hd9; omega⟩
        let e0 : V := Pi.single i0 (1 : K)
        have h0 : e0 ≠ 0 := fun h => one_ne_zero (by have h1 := congrFun h i0; simp only [e0, Pi.single_eq_same] at h1; exact h1)
        obtain ⟨y, hy⟩ : ∃ y : V, B e0 y ≠ 0 := by
          by_contra h; push Not at h; exact h0 (hBnd.1 _ h)
        exact ⟨e0, (B e0 y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
      have hg_perp : ∀ x y : V, B x y = 0 ↔ B (gV x) (gV y) = 0 := fun x y => by
        by_cases hx : x = 0
        · subst hx; rw [GammaL_map_zero K V hgVL]; simp
        · by_cases hy : y = 0
          · subst hy; rw [GammaL_map_zero K V hgVL]; simp
          · obtain ⟨hgx, hpx⟩ := hπg x hx; obtain ⟨hgy, hpy⟩ := hπg y hy
            let ix : Fin M := ⟨(G.ιPG.symm (Projectivization.mk K x hx)).1,
              Nat.lt_of_lt_of_eq (G.ιPG.symm (Projectivization.mk K x hx)).2 hNM⟩
            let iy : Fin M := ⟨(G.ιPG.symm (Projectivization.mk K y hy)).1,
              Nat.lt_of_lt_of_eq (G.ιPG.symm (Projectivization.mk K y hy)).2 hNM⟩
            have hix : G.ιPG ⟨ix.1, Nat.lt_of_lt_of_le ix.2 G.hMleN⟩ = Projectivization.mk K x hx := by
              have : (⟨ix.1, Nat.lt_of_lt_of_le ix.2 G.hMleN⟩ : Fin D.N_pg) = G.ιPG.symm (Projectivization.mk K x hx) := Fin.ext rfl
              rw [this, G.ιPG.apply_symm_apply]
            have hiy : G.ιPG ⟨iy.1, Nat.lt_of_lt_of_le iy.2 G.hMleN⟩ = Projectivization.mk K y hy := by
              have : (⟨iy.1, Nat.lt_of_lt_of_le iy.2 G.hMleN⟩ : Fin D.N_pg) = G.ιPG.symm (Projectivization.mk K y hy) := Fin.ext rfl
              rw [this, G.ιPG.apply_symm_apply]
            have hgx_p : G.ιPG ⟨(σ.1 ix).1, Nat.lt_of_lt_of_le (σ.1 ix).2 G.hMleN⟩ = Projectivization.mk K (gV x) hgx := by
              rw [← hσeq ix, hix, hpx]
            have hgy_p : G.ιPG ⟨(σ.1 iy).1, Nat.lt_of_lt_of_le (σ.1 iy).2 G.hMleN⟩ = Projectivization.mk K (gV y) hgy := by
              rw [← hσeq iy, hiy, hpy]
            have hB_mk : ∀ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
                B u v = 0 ↔ B (Projectivization.mk K u hu).rep (Projectivization.mk K v hv).rep = 0 := fun u v hu hv => by
              obtain ⟨cu, hcu⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K u hu).rep u
                (Projectivization.rep_ne_zero _) hu).1 (Projectivization.mk_rep _)
              obtain ⟨cv, hcv⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K v hv).rep v
                (Projectivization.rep_ne_zero _) hv).1 (Projectivization.mk_rep _)
              rw [← hcu, ← hcv, Units.smul_def, Units.smul_def,
                LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
              simp [cu.ne_zero, cv.ne_zero]
            rw [hB_mk x y hx hy, hB_mk (gV x) (gV y) hgx hgy, ← hix, ← hiy, ← hgx_p, ← hgy_p,
              ← hperp_sp ix iy, ← hperp_sp (σ.1 ix) (σ.1 iy), hperp σ.1 σ.2 ix iy]
      exact ⟨gV, mem_gammaSp_of_preserves_perp hBalt hBnd hv_ne hgVL hg_perp, hπg⟩
    have hH_prim : IsPreprimitive H (ℙ K V) := by
      let ιM : Fin M ≃ ℙ K V := (finCongr hNM.symm).trans G.ιPG
      have hmap : H_M.map (Equiv.permCongrHom ιM).toMonoidHom = H := by
        ext π; constructor
        · rintro ⟨σ, hσ, rfl⟩; refine ⟨⟨σ, hσ⟩, Equiv.ext fun P => ?_⟩
          obtain ⟨x, rfl⟩ := ιM.surjective P
          have h2 : extPG ⟨σ, hσ⟩ (finCongr hNM.symm x) = finCongr hNM.symm (σ x) := by
            have := hext_M ⟨σ, hσ⟩ x; exact Fin.ext (congrArg Fin.val this)
          change G.ιPG (extPG ⟨σ, hσ⟩ (G.ιPG.symm (ιM x))) = ιM (σ (ιM.symm (ιM x)))
          simp only [Equiv.symm_apply_apply]
          simp only [ιM, Equiv.trans_apply, Equiv.symm_apply_apply, h2]
        · rintro ⟨⟨σ, hσ⟩, rfl⟩; refine ⟨σ, hσ, Equiv.ext fun P => ?_⟩
          obtain ⟨x, rfl⟩ := ιM.surjective P
          have h2 : extPG ⟨σ, hσ⟩ (finCongr hNM.symm x) = finCongr hNM.symm (σ x) := by
            have := hext_M ⟨σ, hσ⟩ x; exact Fin.ext (congrArg Fin.val this)
          change ιM (σ (ιM.symm (ιM x))) = G.ιPG (extPG ⟨σ, hσ⟩ (G.ιPG.symm (ιM x)))
          simp only [Equiv.symm_apply_apply]
          simp only [ιM, Equiv.trans_apply, Equiv.symm_apply_apply, h2]
      rw [← hmap]; exact PhaseC_HA.isPreprimitive_tr ιM hprim
    have hcard_PG : Nat.card (ℙ K V) = M := by
      rw [← Nat.card_congr ((finCongr hNM.symm).trans G.ιPG), Nat.card_eq_fintype_card, Fintype.card_fin]
    have hPSp : PSp K V B ≤ H := by
      rcases psp_cert_of_aschbacher hPrimLit D.p D.e D.d B G.he G.hd9 hBalt hBnd H
          hH_PGSp hH_prim (hcard_PG.symm ▸ hM8_lt) with hok | hc3
      · exact hok
      · exact absurd hH_prim (not_isPreprimitive_of_preservesC3FieldExt H hc3)
    exact ⟨hPSp, hH_PGSp⟩
  | orth =>
    have ho := G.hKindSpec; rw [hkind] at ho
    obtain ⟨-, -, hQnd, hSing, -, hQuniq⟩ := ho
    let Q := PhaseC_HA.quadFormOfMat ρ D.formMat
    let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
    have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; have := G.hd9; omega) hH_PG
    have hinv_S : ∀ π ∈ H, ∀ P : {P : ℙ K V // Q P.rep = 0}, Q (π P.1).rep = 0 := by
      intro π hπ ⟨P, hP⟩
      obtain ⟨σ, hσeq⟩ := hbwd π hπ
      let i := G.ιPG.symm P
      have hi_lt : i.1 < M := (hSing i).1 (by rwa [G.ιPG.apply_symm_apply])
      have hP_eq : P = G.ιPG ⟨i.1, Nat.lt_of_lt_of_le hi_lt G.hMleN⟩ := by
        have : (⟨i.1, Nat.lt_of_lt_of_le hi_lt G.hMleN⟩ : Fin D.N_pg) = i := Fin.ext rfl
        rw [this, G.ιPG.apply_symm_apply]
      dsimp only
      rw [hP_eq, hσeq ⟨i.1, hi_lt⟩]
      exact (hSing _).2 (σ.1 ⟨i.1, hi_lt⟩).2
    have hG₀_O : G₀ ≤ GammaOV K V Q := by
      let Z : Set V := {v | Q v = 0}
      refine PhaseC_HA.g0_le_GammaOV_of_unique_vanish (by have := G.hd9; omega) Q hQnd
        (by rintro _ ⟨g, -, rfl⟩; exact g.2) Z ?_ (fun _ hz => hz) (fun Q' hQ' => hQuniq Q' fun s => hQ' _ ((hSing _).2 s.2))
      rintro _ ⟨g, hgH, rfl⟩ v hv
      by_cases hv0 : v = 0
      · subst hv0; change Q (g.1 0) = 0; rw [GammaL_map_zero K V g.2, map_zero]
      · have hgv0 : g.1 v ≠ 0 := fun h0 => hv0 (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm))
        let P : {P : ℙ K V // Q P.rep = 0} := ⟨Projectivization.mk K v hv0, by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K v hv0).rep v
            (Projectivization.rep_ne_zero _) hv0).1 (Projectivization.mk_rep _)
          rw [← hc, Units.smul_def, QuadraticMap.map_smul, hv, smul_zero]⟩
        have h1 := hinv_S (projHom K V g) hgH P
        have hmk : projHom K V g P.1 = Projectivization.mk K (g.1 v) hgv0 := rfl
        rw [hmk] at h1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K (g.1 v) hgv0).rep (g.1 v)
          (Projectivization.rep_ne_zero _) hgv0).1 (Projectivization.mk_rep _)
        rw [← hc, Units.smul_def, QuadraticMap.map_smul, smul_eq_mul] at h1
        exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero c.ne_zero c.ne_zero)
    have hH_PGO : H ≤ PGammaO K V Q := by
      rw [← hlift.2]; rintro _ ⟨g, hg, rfl⟩
      exact ⟨g.1, hG₀_O hg,
        fun v hv => ⟨fun h0 => hv (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm)), rfl⟩⟩
    let eS : Fin M ≃ {P : ℙ K V // Q P.rep = 0} :=
      Equiv.ofBijective (fun x => ⟨G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩, (hSing _).2 x.2⟩)
        ⟨fun a b h => Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective (congrArg Subtype.val h))),
         fun ⟨P, hP⟩ =>
           let i := G.ιPG.symm P
           have hi : i.1 < M := (hSing i).1 (by rwa [G.ιPG.apply_symm_apply])
           ⟨⟨i.1, hi⟩, Subtype.ext (by
             have : (⟨i.1, Nat.lt_of_lt_of_le hi G.hMleN⟩ : Fin D.N_pg) = i := Fin.ext rfl
             dsimp only; rw [this, G.ιPG.apply_symm_apply])⟩⟩
    let H_S : Subgroup (Perm {P : ℙ K V // Q P.rep = 0}) := H_M.map (Equiv.permCongrHom eS).toMonoidHom
    have hprimS : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1) ∧ IsPreprimitive H_S {P : ℙ K V // Q P.rep = 0} := by
      refine ⟨fun π hπ => ?_, fun πs hπs => ?_, PhaseC_HA.isPreprimitive_tr eS hprim⟩
      · obtain ⟨σ, hσeq⟩ := hbwd π hπ
        refine ⟨Equiv.permCongr eS σ.1, ⟨σ.1, σ.2, rfl⟩, fun P => ?_⟩
        obtain ⟨x, rfl⟩ := eS.surjective P
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact (hσeq x).symm
      · obtain ⟨σ, hσ, rfl⟩ := hπs
        obtain ⟨π, hπH, hπeq⟩ := hfwd ⟨σ, hσ⟩
        refine ⟨π, hπH, fun P => ?_⟩
        obtain ⟨x, rfl⟩ := eS.surjective P
        change (eS (σ (eS.symm (eS x)))).1 = π (eS x).1
        rw [Equiv.symm_apply_apply]
        exact (hπeq x).symm
    have hcardS : Nat.card {P : ℙ K V // Q P.rep = 0} = M := by
      rw [← Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hPOm : POmega K V Q ≤ H :=
      pomega_cert_of_aschbacher hPrimLit D.p D.e D.d Q G.he G.hd9 hQnd H hH_PGO hinv_S
        ⟨H_S, hprimS⟩ (hcardS.symm ▸ hM8_lt)
    exact ⟨hPOm, hH_PGO⟩
  | su =>
    have hu := G.hKindSpec; rw [hkind] at hu
    obtain ⟨f, he2f, hf1, -, -, σ, hσσ, hσne, hσρ, hBherm, hSing, -, hBuniq⟩ := hu
    let B := PhaseC_HA.hermFormOfMat σ ρ D.formMat
    let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
    have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; have := G.hd9; omega) hH_PG
    have hinv_S : ∀ π ∈ H, ∀ P : {P : ℙ K V // B P.rep P.rep = 0}, B (π P.1).rep (π P.1).rep = 0 := by
      intro π hπ ⟨P, hP⟩
      obtain ⟨τ, hτeq⟩ := hbwd π hπ
      let i := G.ιPG.symm P
      have hi_lt : i.1 < M := (hSing i).1 (by rwa [G.ιPG.apply_symm_apply])
      have hP_eq : P = G.ιPG ⟨i.1, Nat.lt_of_lt_of_le hi_lt G.hMleN⟩ := by
        have : (⟨i.1, Nat.lt_of_lt_of_le hi_lt G.hMleN⟩ : Fin D.N_pg) = i := Fin.ext rfl
        rw [this, G.ιPG.apply_symm_apply]
      dsimp only
      rw [hP_eq, hτeq ⟨i.1, hi_lt⟩]
      exact (hSing _).2 (τ.1 ⟨i.1, hi_lt⟩).2
    have hG₀_U : G₀ ≤ GammaUV K V B := by
      let Z : Set V := {v | B v v = 0}
      refine PhaseC_HA.g0_le_GammaUV_of_unique_vanish (by have := G.hd9; omega) hBherm
        (by rintro _ ⟨g, -, rfl⟩; exact g.2) Z ?_ (fun _ hz => hz)
        (fun B' hB' hB'Z => hBuniq B' hB' fun s => hB'Z _ ((hSing _).2 s.2))
      rintro _ ⟨g, hgH, rfl⟩ v hv
      by_cases hv0 : v = 0
      · subst hv0; change B (g.1 0) (g.1 0) = 0
        rw [GammaL_map_zero K V g.2]; exact hermitian_zero_left hBherm 0
      · have hgv0 : g.1 v ≠ 0 := fun h0 => hv0 (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm))
        let P : {P : ℙ K V // B P.rep P.rep = 0} := ⟨Projectivization.mk K v hv0, by
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K v hv0).rep v
            (Projectivization.rep_ne_zero _) hv0).1 (Projectivization.mk_rep _)
          dsimp only [B]
          rw [← hc, Units.smul_def, hermitian_smul_left hBherm, hBherm.2.1, show PhaseC_HA.hermFormOfMat σ ρ D.formMat v v = 0 from hv, mul_zero, mul_zero]⟩
        have h1 := hinv_S (projHom K V g) hgH P
        have hmk : projHom K V g P.1 = Projectivization.mk K (g.1 v) hgv0 := rfl
        rw [hmk] at h1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K (g.1 v) hgv0).rep (g.1 v)
          (Projectivization.rep_ne_zero _) hgv0).1 (Projectivization.mk_rep _)
        dsimp only [B] at h1
        rw [← hc, Units.smul_def, hermitian_smul_left hBherm, hBherm.2.1] at h1
        have hσc : σ c ≠ 0 := fun h0 => c.ne_zero (σ.injective (h0.trans (map_zero σ).symm))
        exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hσc)).resolve_left c.ne_zero
    have hH_PGU : H ≤ PGammaU K V B := by
      rw [← hlift.2]; rintro _ ⟨g, hg, rfl⟩
      exact ⟨g.1, hG₀_U hg,
        fun v hv => ⟨fun h0 => hv (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm)), rfl⟩⟩
    let eS : Fin M ≃ {P : ℙ K V // B P.rep P.rep = 0} :=
      Equiv.ofBijective (fun x => ⟨G.ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 G.hMleN⟩, (hSing _).2 x.2⟩)
        ⟨fun a b h => Fin.ext (congrArg (Fin.val : Fin D.N_pg → ℕ) (G.ιPG.injective (congrArg Subtype.val h))),
         fun ⟨P, hP⟩ =>
           let i := G.ιPG.symm P
           have hi : i.1 < M := (hSing i).1 (by rwa [G.ιPG.apply_symm_apply])
           ⟨⟨i.1, hi⟩, Subtype.ext (by
             have : (⟨i.1, Nat.lt_of_lt_of_le hi G.hMleN⟩ : Fin D.N_pg) = i := Fin.ext rfl
             dsimp only; rw [this, G.ιPG.apply_symm_apply])⟩⟩
    let H_S : Subgroup (Perm {P : ℙ K V // B P.rep P.rep = 0}) := H_M.map (Equiv.permCongrHom eS).toMonoidHom
    have hprimS : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
        (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1) ∧ IsPreprimitive H_S {P : ℙ K V // B P.rep P.rep = 0} := by
      refine ⟨fun π hπ => ?_, fun πs hπs => ?_, PhaseC_HA.isPreprimitive_tr eS hprim⟩
      · obtain ⟨τ, hτeq⟩ := hbwd π hπ
        refine ⟨Equiv.permCongr eS τ.1, ⟨τ.1, τ.2, rfl⟩, fun P => ?_⟩
        obtain ⟨x, rfl⟩ := eS.surjective P
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact (hτeq x).symm
      · obtain ⟨τ, hτ, rfl⟩ := hπs
        obtain ⟨π, hπH, hπeq⟩ := hfwd ⟨τ, hτ⟩
        refine ⟨π, hπH, fun P => ?_⟩
        obtain ⟨x, rfl⟩ := eS.surjective P
        change (eS (τ (eS.symm (eS x)))).1 = π (eS x).1
        rw [Equiv.symm_apply_apply]
        exact (hπeq x).symm
    have hcardS : Nat.card {P : ℙ K V // B P.rep P.rep = 0} = M := by
      rw [← Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hPSU : PSU K V B ≤ H := by
      have haux : ∀ {e' : ℕ} (heq : e' = 2 * f)
          (σ' : GaloisField D.p e' ≃+* GaloisField D.p e')
          (B' : (Fin D.d → GaloisField D.p e') → (Fin D.d → GaloisField D.p e') → GaloisField D.p e')
          (H' : Subgroup (Perm (ℙ (GaloisField D.p e') (Fin D.d → GaloisField D.p e')))),
          σ'.symm = σ' → σ' ≠ RingEquiv.refl _ → IsHermitianForm σ' B' →
          H' ≤ PGammaU (GaloisField D.p e') (Fin D.d → GaloisField D.p e') B' →
          (∀ π ∈ H', ∀ P : {P : ℙ (GaloisField D.p e') (Fin D.d → GaloisField D.p e') // B' P.rep P.rep = 0},
            B' (π P.1).rep (π P.1).rep = 0) →
          (∃ H_S' : Subgroup (Perm {P : ℙ (GaloisField D.p e') (Fin D.d → GaloisField D.p e') // B' P.rep P.rep = 0}),
            (∀ π ∈ H', ∃ πs ∈ H_S', ∀ P, (πs P).1 = π P.1) ∧
            (∀ πs ∈ H_S', ∃ π ∈ H', ∀ P, (πs P).1 = π P.1) ∧
            IsPreprimitive H_S' {P : ℙ (GaloisField D.p e') (Fin D.d → GaloisField D.p e') // B' P.rep P.rep = 0}) →
          Nat.card {P : ℙ (GaloisField D.p e') (Fin D.d → GaloisField D.p e') // B' P.rep P.rep = 0} ^ 8 < Nat.card H' →
          PSU (GaloisField D.p e') (Fin D.d → GaloisField D.p e') B' ≤ H' := by
        intro e' heq; subst heq; intro σ' B' H' h1 h2 h3 h4 h5 h6 h7
        exact psu_cert_of_aschbacher hPrimLit D.p f D.d σ' B' hf1 G.hd9 h1 h2 h3 H' h4 h5 h6 h7
      exact haux he2f σ B H hσσ hσne hBherm hH_PGU hinv_S ⟨H_S, hprimS⟩ (hcardS.symm ▸ hM8_lt)
    exact ⟨σ, hσσ, hσne, hσρ, hBherm, hPSU, hH_PGU⟩

end G4PolarGeomSound

end GaloisGroups.E2E.Primitive


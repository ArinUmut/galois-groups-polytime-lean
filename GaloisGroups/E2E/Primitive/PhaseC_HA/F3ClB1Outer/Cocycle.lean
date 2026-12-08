import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCore
import GaloisGroups.E2E.Three.Basic
import GaloisGroups.E2E.Primitive.OuterShared

/-!
# `F3.cl b = 1` Affine Outer Solver (`PhaseC_HA/F3ClB1Outer.lean`)

End-to-end proofs for the `F3.cl b = 1` affine outer solvers (`unitaryOuterP`, `orthOddOuterP`,
`orthEvenOuterP`, and `f3ClB1OuterCoreP`):
* Section 1: `formFamAndPairs` stability, nonemptiness of distinct nonzero buckets, and
  `multilinearSepFamilyP` completeness/cost (`E_mult`).
* Section 2: Projective/orthogonal parity separators (`vandermondeListSLP`, `deltaProjSLP`),
  `projLineReps` determinant-scaling cocycle, and `findFThetaU_P` completeness/cost (`F_θ`).
* Section 3: `AffineOuterSpec` instances, per-branch `_sound`/`_complete`/`_cost` theorems, and
  `f3ClB1OuterCoreP_isHABranchQRHFreeAlg_of_dickson`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement

noncomputable section

/-! ## Section 1: `formFamAndPairs` and `multilinearSepFamilyP` (`E_mult`) -/

section FormFamAndPairs

lemma list_finRange_filter_ne_length {m : ℕ} (z : Fin m) :
    ((List.finRange m).filter fun c => c != z).length = m - 1 := by
  have hnd : ((List.finRange m).filter fun c => c != z).Nodup := (List.nodup_finRange m).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((List.finRange m).filter fun c => c != z).toFinset = Finset.univ.erase z := by
    ext c; simp [bne_iff_ne]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_fin]

lemma formFamAndPairs_complete_aux {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClB1Model f.natDegree} {O : GOracle} (hO : Level0Spec O)
    (hg : GoodInput f a ℓ) (hq2 : 2 ≤ M.q)
    (hnonempty : ∀ c : Fin M.q, M.ops.zero ≠ c → ∃ u, u ∈ formBucket M M.origin c)
    (hdisj : ∀ c₁ c₂ : Fin M.q, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
      ∀ u, u ∈ formBucket M M.origin c₁ → u ∉ formBucket M M.origin c₂)
    (hlen_eq : ∀ (o : Fin f.natDegree) (c : Fin M.q), (formBucket M o c).length = (formBucket M M.origin c).length)
    (hfam_stable : ∀ π ∈ GalLab f ℓ, TupleFamilyStable (formFamAndPairs M).1 π) :
    ∃ ws : List (ℤ × (Fin 2 → Fin f.natDegree)),
      (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O = some ws ∧
      ws.length = (formFamAndPairs M).2.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ (formFamAndPairs M).2.length) ∧
      ∀ c₁ c₂ : Fin M.q, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
        (formBucket M M.origin c₁, formBucket M M.origin c₂) ∈ (formFamAndPairs M).2 ∧
        slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₁)) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₂)) := by
  let nzs := (List.finRange M.q).filter fun c => c != M.ops.zero
  let fam0 := nzs.map (formBucket M M.origin)
  have hnz_len : nzs.length = M.q - 1 := list_finRange_filter_ne_length M.ops.zero
  have hmem_nzs : ∀ c : Fin M.q, c ∈ nzs ↔ M.ops.zero ≠ c := fun c => by
    simp only [nzs, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]; exact ne_comm
  have hbucket_ne : ∀ c₁ c₂, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
      (formBucket M M.origin c₁).toFinset ≠ (formBucket M M.origin c₂).toFinset ∧
      (formBucket M M.origin c₁ != formBucket M M.origin c₂) = true := by
    intro c₁ c₂ hc1 hc2 hne
    obtain ⟨u, hu⟩ := hnonempty c₁ hc1
    refine ⟨fun hfin => hdisj c₁ c₂ hc1 hc2 hne u hu ?_, bne_iff_ne.2 fun hl => hdisj c₁ c₂ hc1 hc2 hne u hu (hl ▸ hu)⟩
    rw [← List.mem_toFinset, ← hfin, List.mem_toFinset]; exact hu
  have hpairs_mem_nz : ∀ c₁ c₂, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
      (formBucket M M.origin c₁, formBucket M M.origin c₂) ∈ (formFamAndPairs M).2 := by
    intro c₁ c₂ hc1 hc2 hne
    rw [formFamAndPairs_eq]
    refine List.mem_flatMap.2 ⟨formBucket M M.origin c₁, List.mem_map.2 ⟨c₁, (hmem_nzs c₁).2 hc1, rfl⟩,
      List.mem_filterMap.2 ⟨formBucket M M.origin c₂, List.mem_map.2 ⟨c₂, (hmem_nzs c₂).2 hc2, rfl⟩, ?_⟩⟩
    rw [ite_eq_left (hbucket_ne c₁ c₂ hc1 hc2 hne).2]
  by_cases hq3 : 3 ≤ M.q
  · have hfam_nd : ∀ S ∈ (formFamAndPairs M).1, S.Nodup := by
      intro S hS; rw [formFamAndPairs_eq] at hS
      obtain ⟨o, _, hS'⟩ := List.mem_flatMap.1 hS; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hS'
      exact formBucket_nodup M o c
    have hfam_le : ∀ S ∈ (formFamAndPairs M).1, S.length ≤ maxPairLen (formFamAndPairs M).2 := by
      intro S hS; rw [formFamAndPairs_eq] at hS
      obtain ⟨o, _, hS'⟩ := List.mem_flatMap.1 hS; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS'
      have hother : ∃ c' ∈ nzs, c' ≠ c := by
        by_contra hall; push Not at hall
        have hsub : nzs.toFinset ⊆ ({c} : Finset (Fin M.q)) := fun x hx =>
          Finset.mem_singleton.2 (hall x (List.mem_toFinset.1 hx))
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_singleton c).le
        rw [List.toFinset_card_of_nodup ((List.nodup_finRange M.q).filter _), hnz_len] at hcard; omega
      obtain ⟨c', hc', hne⟩ := hother
      have hpm := hpairs_mem_nz c c' ((hmem_nzs c).1 hc) ((hmem_nzs c').1 hc') hne.symm
      exact (le_of_eq (hlen_eq o c)).trans (maxPairLen_spec (formFamAndPairs M).2 _ hpm).1
    have hpairs_mem : ∀ p ∈ (formFamAndPairs M).2, p.1 ∈ (formFamAndPairs M).1 ∧ p.2 ∈ (formFamAndPairs M).1 := by
      intro p hp; rw [formFamAndPairs_eq] at hp ⊢
      obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
      obtain ⟨B, hBm, hif⟩ := List.mem_filterMap.1 hB
      split_ifs at hif; cases hif
      obtain ⟨c₁, hc1, rfl⟩ := List.mem_map.1 hA; obtain ⟨c₂, hc2, rfl⟩ := List.mem_map.1 hBm
      exact ⟨List.mem_flatMap.2 ⟨M.origin, List.mem_finRange _, List.mem_map.2 ⟨c₁, hc1, rfl⟩⟩,
        List.mem_flatMap.2 ⟨M.origin, List.mem_finRange _, List.mem_map.2 ⟨c₂, hc2, rfl⟩⟩⟩
    have hne : ∀ p ∈ (formFamAndPairs M).2, p.1.toFinset ≠ p.2.toFinset := by
      intro p hp; rw [formFamAndPairs_eq] at hp
      obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
      obtain ⟨B, hBm, hif⟩ := List.mem_filterMap.1 hB
      split_ifs at hif with hba; cases hif
      obtain ⟨c₁, hc1, rfl⟩ := List.mem_map.1 hA; obtain ⟨c₂, hc2, rfl⟩ := List.mem_map.1 hBm
      have hne_c : c₁ ≠ c₂ := fun heq => by subst heq; simp at hba
      exact (hbucket_ne c₁ c₂ ((hmem_nzs c₁).1 hc1) ((hmem_nzs c₂).1 hc2) hne_c).1
    obtain ⟨ws, hws, hlen, hbd, hsep⟩ := multilinearSepFamilyP_complete hO hg 2 (formFamAndPairs M).1.length
      (formFamAndPairs M).1 (formFamAndPairs M).2 le_rfl hfam_nd hfam_le hpairs_mem hne hfam_stable
    refine ⟨ws, hws, hlen, hbd, fun c₁ c₂ hc1 hc2 hne_c => ?_⟩
    have hpm := hpairs_mem_nz c₁ c₂ hc1 hc2 hne_c
    exact ⟨hpm, hsep _ hpm⟩
  · have hpairs_nil : (formFamAndPairs M).2 = [] := by
      rw [formFamAndPairs_eq]; refine List.eq_nil_iff_forall_not_mem.2 fun p hp => ?_
      obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
      obtain ⟨B, hBm, hif⟩ := List.mem_filterMap.1 hB
      split_ifs at hif with hba; cases hif
      obtain ⟨c₁, hc1, rfl⟩ := List.mem_map.1 hA; obtain ⟨c₂, hc2, rfl⟩ := List.mem_map.1 hBm
      have hne_c : c₁ ≠ c₂ := fun heq => by subst heq; simp at hba
      have hsub : ({c₁, c₂} : Finset (Fin M.q)) ⊆ nzs.toFinset := by
        intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact List.mem_toFinset.2 hc1
        · rw [Finset.mem_singleton.1 hx]; exact List.mem_toFinset.2 hc2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_c, List.toFinset_card_of_nodup ((List.nodup_finRange M.q).filter _), hnz_len] at hcard
      omega
    refine ⟨[], ?_, by simp [hpairs_nil], fun _ hq => False.elim (List.not_mem_nil hq), ?_⟩
    · simp [hpairs_nil, multilinearSepFamilyP, multilinearSepWithPrecP, multilinearSepFromApproxP]
    · intro c₁ c₂ hc1 hc2 hne_c; exfalso
      have hsub : ({c₁, c₂} : Finset (Fin M.q)) ⊆ nzs.toFinset := by
        intro x hx; rcases Finset.mem_insert.1 hx with hxc | hx
        · rw [hxc]; exact List.mem_toFinset.2 ((hmem_nzs c₁).2 hc1)
        · rw [Finset.mem_singleton.1 hx]; exact List.mem_toFinset.2 ((hmem_nzs c₂).2 hc2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne_c, List.toFinset_card_of_nodup ((List.nodup_finRange M.q).filter _), hnz_len] at hcard
      omega

lemma formFamAndPairs_unitary_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClB1Model f.natDegree} {O : GOracle} (hO : Level0Spec O)
    (hg : GoodInput f a ℓ) (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .unitary) :
    ∃ (ws : List (ℤ × (Fin 2 → Fin f.natDegree))),
      (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O = some ws ∧
      ws.length = (formFamAndPairs M).2.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ (formFamAndPairs M).2.length) ∧
      ∀ c₁ c₂ : Fin M.q, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
        (formBucket M M.origin c₁, formBucket M M.origin c₂) ∈ (formFamAndPairs M).2 ∧
        slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₁)) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₂)) := by
  obtain ⟨hFact, C, hVT⟩ := ctx_of_valid_unitary hV hk
  have hq2 : 2 ≤ M.q := by rw [C.hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ hFact.out.one_lt (by have := C.hfDeg; omega))
  refine formFamAndPairs_complete_aux hO hg hq2
    (fun c hc0 => formBucket_nonempty_unitary C hk c (fun h => hc0 (C.ρ.injective (C.h0.trans h.symm))))
    (fun c₁ c₂ _ _ hne u hu1 hu2 => by
      rw [mem_formBucket_unitary C hk M.origin c₁] at hu1; rw [mem_formBucket_unitary C hk M.origin c₂] at hu2
      exact hne (C.ρ.injective (hu1.2.2.symm.trans hu2.2.2)))
    (fun o c => formBucket_length_eq_unitary C hk o c)
    (fun π hπ => ?_)
  obtain ⟨w, gV, hgV, hdecomp⟩ := unitary_gal_decomp C hVT hπ
  obtain ⟨σ', sc, hsc0, hmap⟩ := formBucket_unitary_map C hk w hgV hdecomp
  intro S hS; rw [formFamAndPairs_eq] at hS
  obtain ⟨o, _, hS'⟩ := List.mem_flatMap.1 hS; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS'
  have hc0 : C.ρ c ≠ 0 := fun h => by
    simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hc
    exact hc (C.ρ.injective (h.trans C.h0.symm))
  let c' := C.ρ.symm (sc * σ' (C.ρ c))
  have hc' : c' ∈ (List.finRange M.q).filter (fun x => x != M.ops.zero) := by
    simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
    intro h; apply mul_ne_zero hsc0 (fun h0 => hc0 (σ'.injective (h0.trans (map_zero σ').symm)))
    rw [← Equiv.apply_symm_apply C.ρ (sc * σ' (C.ρ c)), show C.ρ.symm (sc * σ' (C.ρ c)) = c' from rfl, h, C.h0]
  refine ⟨formBucket M (π o) c', ?_, hmap o c c' (Equiv.apply_symm_apply _ _)⟩
  rw [formFamAndPairs_eq]
  exact List.mem_flatMap.2 ⟨π o, List.mem_finRange _, List.mem_map.2 ⟨c', hc', rfl⟩⟩

lemma formFamAndPairs_orth_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClB1Model f.natDegree} {O : GOracle} (hO : Level0Spec O)
    (hg : GoodInput f a ℓ) (hV : F3ClB1Model.Valid f ℓ M) (hk : M.kind = .orth) :
    ∃ (ws : List (ℤ × (Fin 2 → Fin f.natDegree))),
      (multilinearSepFamilyP f a 2 (formFamAndPairs M).1.length (formFamAndPairs M).2).run O = some ws ∧
      ws.length = (formFamAndPairs M).2.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ (formFamAndPairs M).2.length) ∧
      ∀ c₁ c₂ : Fin M.q, M.ops.zero ≠ c₁ → M.ops.zero ≠ c₂ → c₁ ≠ c₂ →
        (formBucket M M.origin c₁, formBucket M M.origin c₂) ∈ (formFamAndPairs M).2 ∧
        slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₁)) ≠
          slpVal ℓ (comboMultilinearSLP f.natDegree 2 ws (formBucket M M.origin c₂)) := by
  obtain ⟨hFact, C, hVT⟩ := ctx_of_valid_orth hV hk
  have hq2 : 2 ≤ M.q := by rw [C.hq]; exact Nat.succ_le_of_lt (one_lt_pow₀ hFact.out.one_lt (by have := C.hfDeg; omega))
  refine formFamAndPairs_complete_aux hO hg hq2
    (fun c _ => by
      by_cases hp2 : M.p = 2
      · exact formBucket_nonempty_orthEven C hk hp2 c
      · exact formBucket_nonempty_orthOdd C hk hp2 c)
    (fun c₁ c₂ _ _ hne u hu1 hu2 => by
      rw [mem_formBucket_orth C hk M.origin c₁] at hu1; rw [mem_formBucket_orth C hk M.origin c₂] at hu2
      exact hne (C.ρ.injective (hu1.2.2.symm.trans hu2.2.2)))
    (fun o c => formBucket_length_eq_orth C hk o c)
    (fun π hπ => ?_)
  obtain ⟨w, gV, hgV, hdecomp⟩ := orth_gal_decomp C hVT hπ
  obtain ⟨σ', sc, hsc0, hmap⟩ := formBucket_orth_map C hk w hgV hdecomp
  intro S hS; rw [formFamAndPairs_eq] at hS
  obtain ⟨o, _, hS'⟩ := List.mem_flatMap.1 hS; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hS'
  have hc0 : C.ρ c ≠ 0 := fun h => by
    simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hc
    exact hc (C.ρ.injective (h.trans C.h0.symm))
  let c' := C.ρ.symm (sc * σ' (C.ρ c))
  have hc' : c' ∈ (List.finRange M.q).filter (fun x => x != M.ops.zero) := by
    simp only [List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
    intro h; apply mul_ne_zero hsc0 (fun h0 => hc0 (σ'.injective (h0.trans (map_zero σ').symm)))
    rw [← Equiv.apply_symm_apply C.ρ (sc * σ' (C.ρ c)), show C.ρ.symm (sc * σ' (C.ρ c)) = c' from rfl, h, C.h0]
  refine ⟨formBucket M (π o) c', ?_, hmap o c c' (Equiv.apply_symm_apply _ _)⟩
  rw [formFamAndPairs_eq]
  exact List.mem_flatMap.2 ⟨π o, List.mem_finRange _, List.mem_map.2 ⟨c', hc', rfl⟩⟩

lemma formFamAndPairs_bounds {n : ℕ} (M : F3ClB1Model n) :
    (formFamAndPairs M).1.length ≤ n * M.q ∧
    (formFamAndPairs M).2.length ≤ M.q ^ 2 ∧
    maxPairLen (formFamAndPairs M).2 ≤ n ^ 2 := by
  rw [formFamAndPairs_eq]
  set nzs := (List.finRange M.q).filter fun c => c != M.ops.zero
  have hnzs : nzs.length ≤ M.q := by simpa [List.length_finRange] using List.length_filter_le _ (List.finRange M.q)
  have h1 : ((List.finRange n).flatMap fun o => nzs.map (formBucket M o)).length ≤ n * M.q := by
    rw [List.length_flatMap]
    calc ((List.finRange n).map fun o => (nzs.map (formBucket M o)).length).sum
        ≤ ((List.finRange n).map fun _ => M.q).sum := List.sum_le_sum fun _ _ => by simpa using hnzs
      _ = n * M.q := by simp [List.map_const', List.sum_replicate, smul_eq_mul]
  have h2 : ((nzs.map (formBucket M M.origin)).flatMap fun A =>
      (nzs.map (formBucket M M.origin)).filterMap fun B => if A != B then some (A, B) else none).length ≤ M.q ^ 2 := by
    rw [List.length_flatMap]
    calc ((nzs.map (formBucket M M.origin)).map fun A =>
          ((nzs.map (formBucket M M.origin)).filterMap _).length).sum
        ≤ ((nzs.map (formBucket M M.origin)).map fun _ => M.q).sum :=
          List.sum_le_sum fun _ _ => (List.length_filterMap_le _ _).trans (by simpa using hnzs)
      _ = (nzs.map (formBucket M M.origin)).length * M.q := by
          have hrep : ((nzs.map (formBucket M M.origin)).map fun _ => M.q) =
              List.replicate (nzs.map (formBucket M M.origin)).length M.q :=
            List.eq_replicate_iff.2 ⟨by simp, fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; rfl⟩
          rw [hrep, List.sum_replicate, smul_eq_mul]
      _ ≤ M.q * M.q := Nat.mul_le_mul_right _ (by simpa using hnzs)
      _ = M.q ^ 2 := by rw [sq]
  have h3 : maxPairLen ((nzs.map (formBucket M M.origin)).flatMap fun A =>
      (nzs.map (formBucket M M.origin)).filterMap fun B => if A != B then some (A, B) else none) ≤ n ^ 2 := by
    have hfold : ∀ (l : List (List (Fin 2 → Fin n) × List (Fin 2 → Fin n))) (m0 : ℕ),
        m0 ≤ n ^ 2 → (∀ p ∈ l, p.1.length ≤ n ^ 2 ∧ p.2.length ≤ n ^ 2) →
        l.foldl (fun m p => max m (max p.1.length p.2.length)) m0 ≤ n ^ 2 := by
      intro l; induction l with
      | nil => intro m0 hm _; exact hm
      | cons p l ih =>
        intro m0 hm hp; rw [List.foldl_cons]
        have hp0 := hp p List.mem_cons_self
        exact ih _ (max_le hm (max_le hp0.1 hp0.2)) fun q hq => hp q (List.mem_cons_of_mem _ hq)
    apply hfold _ 0 (Nat.zero_le _)
    intro p hp
    obtain ⟨A, hA, hB⟩ := List.mem_flatMap.1 hp
    obtain ⟨B, hBm, hif⟩ := List.mem_filterMap.1 hB
    split_ifs at hif; cases hif
    obtain ⟨c₁, _, rfl⟩ := List.mem_map.1 hA; obtain ⟨c₂, _, rfl⟩ := List.mem_map.1 hBm
    exact ⟨formBucket_length_le M M.origin c₁, formBucket_length_le M M.origin c₂⟩
  exact ⟨h1, h2, h3⟩

end FormFamAndPairs

/-! ## Section 2: `projLineReps` Determinant Cocycle & `findFThetaU_P` (`F_θ`) -/

section FThetaCocycle

lemma projLineReps_cocycle_slv_triv {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q) (ha2 : 2 ≤ M.a0) (hq3 : 3 ≤ M.q)
    (χ : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg) →* (GaloisField p fDeg)ˣ)
    {s : Perm (Fin M.a0 → GaloisField p fDeg)} (hs : s ∈ SLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) :
    χ ⟨s, SLV_le_GLV _ _ hs⟩ = 1 := by
  classical
  let K := GaloisField p fDeg; let V := Fin M.a0 → K
  letI : Fintype K := Fintype.ofFinite K
  have hSL_sub : ∀ s : Perm V, s ∈ Subgroup.closure
      {g : Perm V | ∃ (i j : Fin M.a0) (hij : i ≠ j) (t : K), g = elemTransv K M.a0 hij t} →
      ∀ hs : s ∈ GLV K V, χ ⟨s, hs⟩ = 1 := by
    intro s hs
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      intro hxg
      obtain ⟨i, j, hij, t, rfl⟩ := hx
      have hq_card : Fintype.card K = M.q := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq, ← hqa]
      have hu_gt : 1 < Fintype.card Kˣ := by rw [Fintype.card_units, hq_card]; omega
      obtain ⟨α, hα1⟩ : ∃ α : Kˣ, α ≠ 1 := by
        obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.1 hu_gt
        by_cases hu1 : u = 1
        · exact ⟨v, fun h => huv (hu1.trans h.symm)⟩
        · exact ⟨u, hu1⟩
      have hαsub : (α : K) - 1 ≠ 0 := sub_ne_zero.2 fun h => hα1 (Units.ext h)
      let u : K := t / ((α : K) - 1)
      let gA : GLV K V := ⟨(Geometry.dgLin i α).toEquiv, Geometry.dgLin i α, rfl⟩
      have hgT_slv : elemTransv K M.a0 hij u ∈ SLV K V := by
        rw [SLV_eq_closure_elemTransvections ha2]
        exact Subgroup.subset_closure ⟨i, j, hij, u, rfl⟩
      have hgT_mem : elemTransv K M.a0 hij u ∈ GLV K V := SLV_le_GLV K V hgT_slv
      let gT : GLV K V := ⟨elemTransv K M.a0 hij u, hgT_mem⟩
      have hcomm : ⁅gA, gT⁆ = (⟨elemTransv K M.a0 hij t, hxg⟩ : GLV K V) := by
        apply Subtype.ext; apply Equiv.ext; intro x; ext k
        change gA.1 (gT.1 (gA.1.symm (gT.1.symm x))) k = elemTransv K M.a0 hij t x k
        have hTinv : ∀ y : V, gT.1.symm y = elemTransv K M.a0 hij (-u) y := fun y =>
          gT.1.injective (by
            ext r; rw [Equiv.apply_symm_apply]; symm
            change elemTransv K M.a0 hij u (elemTransv K M.a0 hij (-u) y) r = y r
            simp only [elemTransv_apply_coord]; split_ifs with hri hji
            · exact absurd hji.symm hij
            · rw [hri]; ring
            · rfl)
        have hAinv : ∀ y : V, gA.1.symm y = (Geometry.dgLin i α⁻¹).toEquiv y := fun y =>
          gA.1.injective (by
            ext r; rw [Equiv.apply_symm_apply]; symm
            change Geometry.dgLin i α (Geometry.dgLin i α⁻¹ y) r = y r
            simp only [Geometry.dgLin_apply]; split_ifs with hri
            · rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ α.ne_zero, one_mul]
            · rfl)
        rw [hTinv, hAinv]
        change Geometry.dgLin i α (elemTransv K M.a0 hij u (Geometry.dgLin i α⁻¹ (elemTransv K M.a0 hij (-u) x))) k =
          elemTransv K M.a0 hij t x k
        simp only [Geometry.dgLin_apply, elemTransv_apply_coord]
        split_ifs with hki hji
        · exact absurd hji.symm hij
        · dsimp only [u]
          simp only [Units.val_inv_eq_inv_val]
          field_simp [α.ne_zero, hαsub]
          ring
        · rfl
      have hχ := congrArg χ hcomm
      rw [map_commutatorElement, commutatorElement_def, mul_comm (χ gA) (χ gT), mul_assoc (χ gT),
        mul_inv_cancel, mul_one, mul_inv_cancel] at hχ
      exact hχ.symm
    | one => intro _; exact map_one χ
    | mul x y hx hy ihx ihy =>
      intro hxy
      have hxG : x ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hx)
      have hyG : y ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hy)
      have hmul_eq : (⟨x * y, hxy⟩ : GLV K V) = ⟨x, hxG⟩ * ⟨y, hyG⟩ := rfl
      rw [hmul_eq, map_mul, ihx hxG, ihy hyG, mul_one]
    | inv x hx ih =>
      intro hxinv
      have hxG : x ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hx)
      have hinv_eq : (⟨x⁻¹, hxinv⟩ : GLV K V) = (⟨x, hxG⟩)⁻¹ := rfl
      rw [hinv_eq, map_inv, ih hxG, inv_one]
  refine hSL_sub s ?_ (SLV_le_GLV K V hs)
  change s ∈ Subgroup.closure (elemTransvections K M.a0)
  rw [← SLV_eq_closure_elemTransvections (K := K) ha2]; exact hs

lemma projLineReps_cocycle {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q) (ha2 : 2 ≤ M.a0) (hq3 : 3 ≤ M.q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hadd : ∀ x y, ρ (M.ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x) :
    let K := GaloisField p fDeg
    let V := Fin M.a0 → K
    let ps := projLineReps M ζ
    ∃ χ : GLV K V →* Kˣ,
      (∀ (g : GLV K V), ∃ (π : Perm (Fin ps.length)) (k : Fin ps.length → ℕ),
        (∏ a : Fin ps.length, (Units.mk0 (ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin ps.length) (r : Fin (M.q - 1))
          (h1' : r.1 < ps[a.1].2.length) (h2' : (r.1 + k a) % (M.q - 1) < ps[(π a).1].2.length),
          (ι.symm.permCongr g.1) (ps[a.1].2[r.1]'h1') = ps[(π a).1].2[(r.1 + k a) % (M.q - 1)]'h2') ∧
      ∀ (L : V ≃ₗ[K] V), χ ⟨L.toEquiv, L, rfl⟩ = (LinearEquiv.det L) ^ (M.q ^ (M.a0 - 1)) := by
  intro K V ps
  classical
  letI : Fintype K := Fintype.ofFinite K
  haveI : Nonempty (Fin M.a0) := ⟨⟨0, by omega⟩⟩
  have g_smul : ∀ (g : GLV K V) (c : K) (v : V), g.1 (c • v) = c • g.1 v := fun g c v => by
    obtain ⟨L, hL⟩ := g.2
    calc g.1 (c • v) = L (c • v) := congrArg (fun p : Perm V => p (c • v)) hL.symm
      _ = c • L v := L.map_smul c v
      _ = c • g.1 v := congrArg (c • ·) (congrArg (fun p : Perm V => p v) hL)
  have hspec := projLineReps_spec hf hq M hqa ρ h0 h1 hmul ι hι hUn hζ0 hζ
  obtain ⟨hps_nd, hps_pts, hps_uniq⟩ := hspec
  let sVec : Fin ps.length → V := fun a => vecOf ρ (ps[a.1]'a.2).1
  have hsVec0 : ∀ a, sVec a ≠ 0 := fun a => (hps_pts _ _ (List.getElem_mem a.2)).1
  have hstep : ∀ (g : GLV K V) (a : Fin ps.length),
      ∃! b : Fin ps.length, ∃ c : Kˣ, g.1 (sVec a) = (c : K) • sVec b := fun g a => by
    have hne : g.1 (sVec a) ≠ 0 := GammaL_apply_ne_zero (g := (⟨g.1, GLV_le_GammaL K V g.2⟩ : GammaL K V)) (hsVec0 a)
    obtain ⟨sp, ⟨hsp, c, hc0, heq⟩, huniq⟩ := hps_uniq (g.1 (sVec a)) hne
    obtain ⟨b, hb, hsp_eq⟩ := List.getElem_of_mem hsp
    refine ⟨⟨b, hb⟩, ⟨Units.mk0 c hc0, ?_⟩, ?_⟩
    · dsimp only [sVec]; rw [hsp_eq]; exact heq
    rintro b' ⟨c', heq'⟩
    have hmem : ps[b'.1]'b'.2 ∈ ps := List.getElem_mem b'.2
    have hsp' := huniq (ps[b'.1]'b'.2) ⟨hmem, c', c'.ne_zero, heq'⟩
    have hfst : (ps[b'.1]'b'.2).1 = sp.1 := congrArg Prod.fst hsp'
    have hfst' : (List.map Prod.fst (projLineReps M ζ))[b'.1]'(by simpa [ps] using b'.2) =
        (List.map Prod.fst (projLineReps M ζ))[b]'(by simpa [ps] using hb) := by
      simpa [List.getElem_map, ps] using hfst.trans (congrArg Prod.fst hsp_eq.symm)
    exact Fin.ext (hps_nd.getElem_inj_iff.1 hfst')
  let πFun : GLV K V → Fin ps.length → Fin ps.length := fun g a => Classical.choose (hstep g a).exists
  let cFun : GLV K V → Fin ps.length → Kˣ := fun g a =>
    Classical.choose (Classical.choose_spec (hstep g a).exists)
  have hact : ∀ g a, g.1 (sVec a) = (cFun g a : K) • sVec (πFun g a) := fun g a =>
    Classical.choose_spec (Classical.choose_spec (hstep g a).exists)
  have huniq_act : ∀ g a b (c : Kˣ), g.1 (sVec a) = (c : K) • sVec b → b = πFun g a ∧ c = cFun g a := by
    intro g a b c heq
    have hb : b = πFun g a := (hstep g a).unique ⟨c, heq⟩ (Classical.choose_spec (hstep g a).exists)
    subst hb; refine ⟨rfl, Units.ext ?_⟩
    have hsm : ((c : K) - (cFun g a : K)) • sVec (πFun g a) = 0 := by
      rw [sub_smul, ← heq, ← hact, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsm).resolve_right (hsVec0 _))
  have hπ_bij : ∀ g : GLV K V, Function.Bijective (πFun g) := fun g =>
    (Fintype.bijective_iff_injective_and_card (πFun g)).2 ⟨fun a₁ a₂ ha => by
      have h1 := hact g a₁; have h2 := hact g a₂; rw [ha] at h1
      have hinj : sVec a₁ = ((cFun g a₁ * (cFun g a₂)⁻¹ : Kˣ) : K) • sVec a₂ := by
        apply g.1.injective
        rw [g_smul g, h1, h2, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]
        congr 1; rw [mul_assoc, inv_mul_cancel₀ (cFun g a₂).ne_zero, mul_one]
      obtain ⟨_, _, hmem_u⟩ := hps_uniq (sVec a₁) (hsVec0 a₁)
      have ha_eq := hmem_u (ps[a₂.1]'a₂.2) ⟨List.getElem_mem a₂.2, _, Units.ne_zero _, hinj⟩
      have ha1 := hmem_u (ps[a₁.1]'a₁.2) ⟨List.getElem_mem a₁.2, 1, one_ne_zero, by simp [sVec]⟩
      have ha_fst : (List.map Prod.fst (projLineReps M ζ))[a₁.1]'(by simpa [ps] using a₁.2) =
          (List.map Prod.fst (projLineReps M ζ))[a₂.1]'(by simpa [ps] using a₂.2) := by
        simpa [List.getElem_map, ps] using congrArg Prod.fst (ha1.trans ha_eq.symm)
      exact Fin.ext (hps_nd.getElem_inj_iff.1 ha_fst), rfl⟩
  let χ : GLV K V →* Kˣ :=
    { toFun := fun g => ∏ a : Fin ps.length, cFun g a
      map_one' := by
        refine Finset.prod_eq_one fun a _ => ?_
        exact (huniq_act 1 a a 1 (by simp)).2.symm
      map_mul' := fun g₁ g₂ => by
        have hmul_act : ∀ a, πFun (g₁ * g₂) a = πFun g₁ (πFun g₂ a) ∧
            cFun (g₁ * g₂) a = cFun g₁ (πFun g₂ a) * cFun g₂ a := fun a => by
          have heq : (g₁ * g₂).1 (sVec a) = ((cFun g₁ (πFun g₂ a) * cFun g₂ a : Kˣ) : K) •
              sVec (πFun g₁ (πFun g₂ a)) := by
            change g₁.1 (g₂.1 (sVec a)) = _
            rw [hact g₂ a, g_smul g₁, hact g₁ (πFun g₂ a), smul_smul, ← Units.val_mul, mul_comm]
          obtain ⟨hb, hc⟩ := huniq_act (g₁ * g₂) a (πFun g₁ (πFun g₂ a)) (cFun g₁ (πFun g₂ a) * cFun g₂ a) heq
          exact ⟨hb.symm, hc.symm⟩
        simp only [funext fun a => (hmul_act a).2, Finset.prod_mul_distrib]
        congr 1
        exact (Equiv.ofBijective (πFun g₂) (hπ_bij g₂)).prod_comp (cFun g₁) }
  refine ⟨χ, fun g => ?_, fun L => ?_⟩
  · have hq2 : 2 ≤ M.q := by omega
    let π := Equiv.ofBijective (πFun g) (hπ_bij g)
    have hk : ∀ a : Fin ps.length, ∃ k < M.q - 1, (ρ ζ) ^ k = (cFun g a : K) :=
      fun a => hζ (cFun g a : K) (cFun g a).ne_zero
    let k : Fin ps.length → ℕ := fun a => Classical.choose (hk a)
    refine ⟨π, k, ?_, fun a r h1' h2' => ?_⟩
    · have hpow : ∀ a, (Units.mk0 (ρ ζ) hζ0) ^ (k a) = cFun g a := fun a =>
        Units.ext (Classical.choose_spec (hk a)).2
      simp only [hpow]; rfl
    · have hpt1 := (hps_pts _ _ (List.getElem_mem a.2)).2.2.2 r h1'
      have hpt2 := (hps_pts _ _ (List.getElem_mem (π a).2)).2.2.2
        ⟨(r.1 + k a) % (M.q - 1), Nat.mod_lt _ (by omega)⟩ h2'
      change ps[a.1].2[r.1] = _ at hpt1
      change ps[(π a).1].2[(r.1 + k a) % (M.q - 1)] = _ at hpt2
      rw [hpt1, hpt2]
      simp only [Equiv.permCongr_apply, Equiv.symm_symm]
      rw [Equiv.apply_symm_apply]
      congr 1
      change g.1 ((ρ ζ) ^ r.1 • sVec a) = (ρ ζ) ^ ((r.1 + k a) % (M.q - 1)) • sVec (π a)
      rw [g_smul g, hact g a, smul_smul]
      have hkc := (Classical.choose_spec (hk a)).2
      have hord : (ρ ζ) ^ (M.q - 1) = 1 := by
        have hcard : M.q = Fintype.card K := by
          rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq, ← hqa]
        conv_lhs => arg 2; rw [hcard]
        exact FiniteField.pow_card_sub_one_eq_one (ρ ζ) hζ0
      have hpow_mod : (ρ ζ) ^ (r.1 + k a) = (ρ ζ) ^ ((r.1 + k a) % (M.q - 1)) := by
        conv_lhs => rw [← Nat.div_add_mod (r.1 + k a) (M.q - 1), pow_add, pow_mul, hord, one_pow, one_mul]
      rw [← hkc, ← pow_add, hpow_mod]; rfl
  · have ha2 : 2 ≤ M.a0 := by omega
    have hSL_triv : ∀ s : GLV K V, s.1 ∈ SLV K V → χ s = 1 := fun s hs =>
      projLineReps_cocycle_slv_triv hf hq M hqa ha2 hq3 χ hs
    let i0 : Fin M.a0 := ⟨0, by omega⟩
    let c := LinearEquiv.det L
    let D := Geometry.dgLin i0 c
    let gD : GLV K V := ⟨D.toEquiv, D, rfl⟩
    let S := D⁻¹ * L
    have hS_mem : S.toEquiv ∈ SLV K V := by
      refine ⟨S, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Geometry.det_dgLin i0 c]
      exact inv_mul_cancel c
    have hL_eq : (⟨L.toEquiv, L, rfl⟩ : GLV K V) = gD * ⟨S.toEquiv, SLV_le_GLV K V hS_mem⟩ :=
      Subtype.ext (Equiv.ext fun v => by simp [gD, S, D])
    rw [hL_eq, map_mul, hSL_triv ⟨S.toEquiv, SLV_le_GLV K V hS_mem⟩ hS_mem, mul_one]
    have hnorm_i0 : ∀ a : Fin ps.length, sVec a i0 ≠ 0 → sVec a i0 = 1 := fun a hne => by
      have ha_mem := List.getElem_mem a.2
      dsimp only [ps, projLineReps] at ha_mem
      obtain ⟨x, _, hx⟩ := List.mem_filterMap.1 ha_mem
      have hx0 : (if (match (List.finRange M.a0).find? (fun i => M.coord x i != M.ops.zero) with
            | none => false
            | some j => M.coord x j == M.ops.one) = true then
          some (M.coord x, List.map (fun k => M.uncoord (vScale M.ops (M.ops.pow ζ k) (M.coord x))) (List.range (M.q - 1)))
          else none) = some (ps[a.1]'a.2) := hx
      cases hfind : (List.finRange M.a0).find? (fun i => M.coord x i != M.ops.zero) with
      | none => simp [hfind] at hx0
      | some j =>
        simp only [hfind] at hx0
        by_cases h1j : (M.coord x j == M.ops.one) = true
        · rw [ite_eq_left h1j] at hx0
          have hx_fst : (ps[a.1]'a.2).1 = M.coord x := (congrArg Prod.fst (Option.some.inj hx0)).symm
          have hne0 : (M.coord x i0 != M.ops.zero) = true := bne_iff_ne.2 fun h0' =>
            hne (by change ρ ((ps[a.1]'a.2).1 i0) = 0; rw [hx_fst, h0', h0])
          have hf_eq : (List.finRange M.a0).find? (fun i => M.coord x i != M.ops.zero) = some i0 := by
            cases hfr : List.finRange M.a0 with
            | nil => exact absurd (congrArg List.length hfr) (by simp; omega)
            | cons hd tl =>
              have h0_eq : (List.finRange M.a0)[0]'(by simp; omega) = i0 := Fin.ext (by simp [i0])
              simp only [hfr, List.getElem_cons_zero] at h0_eq
              rw [List.find?_cons]; simp [h0_eq, hne0]
          have hji0 : j = i0 := Option.some.inj (hfind.symm.trans hf_eq)
          subst hji0
          change ρ ((ps[a.1]'a.2).1 i0) = 1; rw [hx_fst, beq_iff_eq.1 h1j, h1]
        · rw [ite_eq_right h1j] at hx0; simp at hx0
    have hc_val : ∀ a : Fin ps.length, cFun gD a = if sVec a i0 = 0 then 1 else c := fun a => by
      split_ifs with h0a
      · have hfix : gD.1 (sVec a) = (1 : Kˣ).1 • sVec a := by
          ext j
          change Geometry.dgLin i0 c (sVec a) j = (1 : K) * sVec a j
          rw [Geometry.dgLin_apply]
          split_ifs with hji <;> simp [hji, h0a]
        exact (huniq_act gD a a 1 hfix).2.symm
      · have ha1 := hnorm_i0 a h0a
        have hact0 := congrFun (hact gD a) i0
        change Geometry.dgLin i0 c (sVec a) i0 = (cFun gD a : K) * sVec (πFun gD a) i0 at hact0
        rw [Geometry.dgLin_apply, if_pos rfl, ha1, mul_one] at hact0
        have hpi0 : sVec (πFun gD a) i0 ≠ 0 := fun hz => c.ne_zero (by rw [hact0, hz, mul_zero])
        rw [hnorm_i0 (πFun gD a) hpi0, mul_one] at hact0
        exact Units.ext hact0.symm
    have hcard_nz : (#{a : Fin ps.length | sVec a i0 ≠ 0}) = M.q ^ (M.a0 - 1) := by
      let tail2v : (Fin (M.a0 - 1) → K) → V := fun w k => if hk : k = i0 then 1 else w ⟨k.1 - 1, by omega⟩
      have hbij : #{a : Fin ps.length | sVec a i0 ≠ 0} = Fintype.card (Fin (M.a0 - 1) → K) := by
        refine Finset.card_bij (fun a _ => fun j : Fin (M.a0 - 1) => sVec a ⟨j.1 + 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ h => ?_) (fun w _ => ?_)
        · have h1 := hnorm_i0 a₁ (Finset.mem_filter.1 ha₁).2
          have h2 := hnorm_i0 a₂ (Finset.mem_filter.1 ha₂).2
          have hveq : sVec a₁ = sVec a₂ := funext fun k => by
            by_cases hk : k = i0
            · rw [hk, h1, h2]
            · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0' => hk (Fin.ext h0')
              have hlt : k.1 - 1 + 1 < M.a0 := by have := k.isLt; omega
              have hfin : (⟨k.1 - 1 + 1, hlt⟩ : Fin M.a0) = k := Fin.ext (Nat.sub_add_cancel hkpos)
              simpa [hfin] using congrFun h ⟨k.1 - 1, by have := k.isLt; omega⟩
          have ha_mem := (hps_uniq (sVec a₁) (hsVec0 a₁)).unique
            ⟨List.getElem_mem a₁.2, 1, one_ne_zero, by simp [sVec]⟩
            ⟨List.getElem_mem a₂.2, 1, one_ne_zero, by simp [sVec, hveq]⟩
          have ha_fst : (List.map Prod.fst (projLineReps M ζ))[a₁.1]'(by simpa [ps] using a₁.2) =
              (List.map Prod.fst (projLineReps M ζ))[a₂.1]'(by simpa [ps] using a₂.2) := by
            simpa [List.getElem_map, ps] using congrArg Prod.fst ha_mem
          exact Fin.ext (hps_nd.getElem_inj_iff.1 ha_fst)
        · have hne0 : tail2v w ≠ 0 := fun h => one_ne_zero (α := K) (by
            have h0' := congrFun h i0
            change (if i0 = i0 then (1 : K) else _) = (0 : K) at h0'
            simpa using h0')
          obtain ⟨sp, ⟨hsp, sc, hsc0, heq⟩, _⟩ := hps_uniq (tail2v w) hne0
          obtain ⟨a, ha, hsp_eq⟩ := List.getElem_of_mem hsp
          rw [← hsp_eq] at heq
          have hsa0 : sVec ⟨a, ha⟩ i0 ≠ 0 := fun hz => by
            have h0' := congrFun heq i0; dsimp only [tail2v] at h0'
            rw [dif_pos rfl, Pi.smul_apply, smul_eq_mul] at h0'
            change (1 : K) = sc * sVec ⟨a, ha⟩ i0 at h0'
            rw [hz, mul_zero] at h0'; exact one_ne_zero h0'
          have hsc1 : sc = 1 := by
            have h0' := congrFun heq i0; dsimp only [tail2v] at h0'
            rw [dif_pos rfl, Pi.smul_apply, smul_eq_mul] at h0'
            change (1 : K) = sc * sVec ⟨a, ha⟩ i0 at h0'
            rw [hnorm_i0 ⟨a, ha⟩ hsa0, mul_one] at h0'; exact h0'.symm
          subst hsc1; simp only [one_smul] at heq
          refine ⟨⟨a, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsa0⟩, funext fun j => ?_⟩
          have hj := congrFun heq ⟨j.1 + 1, by omega⟩
          have hne_i0 : (⟨j.1 + 1, by omega⟩ : Fin M.a0) ≠ i0 := by intro h; simp [Fin.ext_iff, i0] at h
          simpa [tail2v, hne_i0, sVec] using hj.symm
      rw [hbij, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq, ← hqa]
    change (∏ a : Fin ps.length, cFun gD a) = c ^ (M.q ^ (M.a0 - 1))
    simp only [hc_val, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hflt : (Finset.univ.filter fun a : Fin ps.length => ¬ sVec a i0 = 0) =
        Finset.univ.filter fun a : Fin ps.length => sVec a i0 ≠ 0 := rfl
    rw [hflt, hcard_nz]

lemma isPrimitiveRoot_linearIndependent_rat {m : ℕ} (hm : 0 < m)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    LinearIndependent ℚ (fun j : Fin m.totient => ξ ^ j.1) := by
  have hirr : Irreducible (Polynomial.cyclotomic m ℚ) := Polynomial.cyclotomic.irreducible_rat hm
  have hcyc : Polynomial.aeval ξ (Polynomial.cyclotomic m ℚ) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact hξ.isRoot_cyclotomic hm
  have hmin : minpoly ℚ ξ = Polynomial.cyclotomic m ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr hcyc (Polynomial.cyclotomic.monic m ℚ)).symm
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let P : ℚ[X] := ∑ k : Fin m.totient, Polynomial.C (g k) * Polynomial.X ^ k.1
  have hP_aeval : Polynomial.aeval ξ P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simpa [Algebra.smul_def, mul_comm] using hg
  have hdvd : Polynomial.cyclotomic m ℚ ∣ P := hmin ▸ minpoly.dvd ℚ ξ hP_aeval
  have hP_zero : P = 0 := by
    by_contra hne
    have hle : m.totient ≤ P.natDegree := by
      rw [← Polynomial.natDegree_cyclotomic m ℚ]
      exact Polynomial.natDegree_le_of_dvd hdvd hne
    have hm_tot : 0 < m.totient := Nat.totient_pos.2 hm
    have hdeg_le : P.natDegree ≤ m.totient - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
      calc (Polynomial.C (g k) * Polynomial.X ^ k.1).natDegree
          ≤ (Polynomial.C (g k)).natDegree + (Polynomial.X ^ k.1).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 0 + k.1 := Nat.add_le_add (by simp) (Polynomial.natDegree_X_pow_le k.1)
        _ ≤ m.totient - 1 := by have := k.2; omega
    omega
  have hcoeff := congrArg (fun Q : ℚ[X] => Q.coeff j.1) hP_zero
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro k _ hkj; simp [Fin.val_ne_of_ne hkj.symm]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

lemma slp_eq_of_eval_int_eq {n : ℕ} (P Q : SLP n)
    (h : ∀ x : Fin n → ℤ, P.eval x = Q.eval x) (x : Fin n → ℂ) :
    P.eval x = Q.eval x := by
  have hpoly : P.toMvPolynomial = Q.toMvPolynomial :=
    OuterShared.mvPolynomial_eq_of_eval_int_eq _ _ fun y => by
      rw [SLP.eval_toMvPolynomial, SLP.eval_toMvPolynomial]; exact h y
  rw [← SLP.aeval_toMvPolynomial P x, hpoly, SLP.aeval_toMvPolynomial Q x]

lemma primGen_dvd_of_pow_eq_one {q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    {ζ : GaloisField p fDeg} (hζ0 : ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < q - 1, ζ ^ k = x)
    {s : ℕ} (hs : (Units.mk0 ζ hζ0) ^ s = 1) : (q - 1) ∣ s := by
  classical
  let K := GaloisField p fDeg; letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card Kˣ = q - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq]
  let u := Units.mk0 ζ hζ0
  have hle : q - 1 ≤ orderOf u := by
    have hsub : (Finset.univ : Finset Kˣ) ⊆ (Finset.range (orderOf u)).image (fun k => u ^ k) := fun w _ => by
      obtain ⟨k, _, hkw⟩ := hζ w.1 w.ne_zero
      refine Finset.mem_image.2 ⟨k % orderOf u, Finset.mem_range.2 (Nat.mod_lt _ (orderOf_pos u)), ?_⟩
      rw [← pow_mod_orderOf, Units.ext_iff]; simpa [u] using hkw
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    simpa [hcard, Finset.card_range] using hc
  have hdvd : orderOf u ∣ q - 1 := by rw [← hcard]; exact orderOf_dvd_card
  have hq2 : 2 ≤ q := hq ▸ Nat.succ_le_of_lt (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  have hord : orderOf u = q - 1 := Nat.le_antisymm (Nat.le_of_dvd (by omega) hdvd) hle
  rw [← hord]; exact orderOf_dvd_of_pow_eq_one hs

lemma fThetaCycSLPP_inv_of_chi_eq_one {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q) (hq3 : 3 ≤ M.q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x)
    (O : GOracle) (u : ℕ)
    {χ : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg) →* (GaloisField p fDeg)ˣ}
    (hcyc : ∀ g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg),
      ∃ (π : Perm (Fin (projLineReps M ζ).length)) (k : Fin (projLineReps M ζ).length → ℕ),
        (∏ a : Fin (projLineReps M ζ).length, (Units.mk0 (ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin (projLineReps M ζ).length) (r : Fin (M.q - 1))
          (h1' : r.1 < (projLineReps M ζ)[a.1].2.length)
          (h2' : (r.1 + k a) % (M.q - 1) < (projLineReps M ζ)[(π a).1].2.length),
          (ι.symm.permCongr g.1) ((projLineReps M ζ)[a.1].2[r.1]'h1') =
            (projLineReps M ζ)[(π a).1].2[(r.1 + k a) % (M.q - 1)]'h2')
    (g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) (hg1 : χ g = 1) :
    ∀ Q ∈ (fThetaCycSLPP n (M.q - 1) ((projLineReps M ζ).map Prod.snd) u).run O,
      ∀ x : Fin n → ℂ, Q.eval (x ∘ ⇑(ι.symm.permCongr g.1)) = Q.eval x := by
  let ps := projLineReps M ζ
  let linesPV := ps.map Prod.snd
  have hspec := projLineReps_spec hf hq M hqa ρ h0 h1 hmul ι hι hUn hζ0 hζ
  have hm : 1 ≤ M.q - 1 := by omega
  have hlen : ∀ P ∈ linesPV, P.length = M.q - 1 := fun P hP => by
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP
    exact (hspec.2.1 sp.1 sp.2 hsp).2.1
  obtain ⟨π, k, hprod, hact⟩ := hcyc g
  have hdvd : (M.q - 1) ∣ ∑ a : Fin ps.length, k a := by
    apply primGen_dvd_of_pow_eq_one hf (hqa ▸ hq) hζ0 hζ
    rw [Finset.prod_pow_eq_pow_sum] at hprod
    exact hprod.trans hg1
  let ξ := Complex.exp (2 * Real.pi * Complex.I / ((M.q - 1 : ℕ) : ℂ))
  have hξ : IsPrimitiveRoot ξ (M.q - 1) := Complex.isPrimitiveRoot_exp (M.q - 1) (by omega)
  have hξ_pow1 : ξ ^ (∑ a : Fin ps.length, k a) = 1 := by
    obtain ⟨t, ht⟩ := hdvd; rw [ht, pow_mul, hξ.pow_eq_one, one_pow]
  have hlin := isPrimitiveRoot_linearIndependent_rat (by omega : 0 < M.q - 1) hξ
  let g' : Perm (Fin n) := ι.symm.permCongr g.1
  let π' : Perm (Fin linesPV.length) := (finCongr (List.length_map Prod.snd)).symm.permCongr π
  let k' : Fin linesPV.length → ℕ := k ∘ (finCongr (List.length_map Prod.snd))
  have hact' : ∀ (a : Fin linesPV.length) (r : Fin (M.q - 1)),
      g' (linesPV[a.1][r.1]'(by rw [hlen _ (List.getElem_mem a.2)]; exact r.2)) =
        linesPV[(π' a).1][(r.1 + k' a) % (M.q - 1)]'(by rw [hlen _ (List.getElem_mem (π' a).2)]; exact Nat.mod_lt _ hm) := by
    intro a r
    let a0 : Fin ps.length := finCongr (List.length_map Prod.snd) a
    have h1' : r.1 < (projLineReps M ζ)[a0.1].2.length := by
      change r.1 < ps[a0.1].2.length
      rw [show ps[a0.1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem a0.2)).2.1]; exact r.2
    have h2' : (r.1 + k a0) % (M.q - 1) < (projLineReps M ζ)[(π a0).1].2.length := by
      change (r.1 + k a0) % (M.q - 1) < ps[(π a0).1].2.length
      rw [show ps[(π a0).1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem (π a0).2)).2.1]
      exact Nat.mod_lt _ hm
    simpa [linesPV, g', a0, π', k'] using hact a0 r h1' h2'
  have hsum_k : ∑ a : Fin linesPV.length, k' a = ∑ a : Fin ps.length, k a :=
    Fintype.sum_equiv (finCongr (List.length_map Prod.snd)) _ _ fun _ => rfl
  have hint_eq : ∀ j < (M.q - 1).totient, ∀ y : Fin n → ℤ,
      ((((fThetaCycSLPP n (M.q - 1) linesPV u).run O).getD j ⟨[]⟩).relabel ⇑g').eval y =
        (((fThetaCycSLPP n (M.q - 1) linesPV u).run O).getD j ⟨[]⟩).eval y := by
    intro j hj y
    let yC : Fin n → ℂ := fun i => (y i : ℂ)
    have hsc := (fThetaCycSLPP_scaling_hom O hm linesPV hlen u hξ yC g' π' k' hact').1
    rw [hsum_k, hξ_pow1, one_mul] at hsc
    let F := (fThetaCycSLPP n (M.q - 1) linesPV u).run O
    have hcast : ∀ (P : SLP n) (z : Fin n → ℤ), P.eval (fun i => (z i : ℂ)) = ((P.eval z : ℤ) : ℂ) := fun P z =>
      (SLP.eval_map (Int.castRingHom ℂ) P z).symm
    have hsum0 : ∑ k : Fin (M.q - 1).totient,
        ((((((F.getD k.1 ⟨[]⟩).relabel ⇑g').eval y - (F.getD k.1 ⟨[]⟩).eval y : ℤ) : ℚ) : ℂ)) * ξ ^ k.1 = 0 := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hsc
      have hsub : ∑ k : Fin (M.q - 1).totient,
          (((F.getD k.1 ⟨[]⟩).eval (yC ∘ ⇑g') - (F.getD k.1 ⟨[]⟩).eval yC) * ξ ^ k.1) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.2 hsc
      convert hsub using 2 with k
      rw [SLP.eval_relabel]
      have hl1 : (((F.getD k.1 ⟨[]⟩).eval (y ∘ ⇑g') : ℤ) : ℂ) = (F.getD k.1 ⟨[]⟩).eval (yC ∘ ⇑g') :=
        (hcast _ (y ∘ ⇑g')).symm
      have hl2 : (((F.getD k.1 ⟨[]⟩).eval y : ℤ) : ℂ) = (F.getD k.1 ⟨[]⟩).eval yC :=
        (hcast _ y).symm
      rw [Int.cast_sub, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast, hl1, hl2]
    have hlin0 := Fintype.linearIndependent_iff.1 hlin (fun k =>
      ((((F.getD k.1 ⟨[]⟩).relabel ⇑g').eval y - (F.getD k.1 ⟨[]⟩).eval y : ℤ) : ℚ))
      (by simpa [Algebra.smul_def, mul_comm] using hsum0) ⟨j, hj⟩
    exact sub_eq_zero.1 (Int.cast_injective (α := ℚ) hlin0)
  intro Q hQ x
  have hF_len : ((fThetaCycSLPP n (M.q - 1) linesPV u).run O).length = (M.q - 1).totient := by
    rw [run_fThetaCycSLPP]; exact fThetaCycSLPs_length n (M.q - 1) hm linesPV u
  obtain ⟨j, hj, hQj⟩ := List.getElem_of_mem hQ
  have hQeq : ((fThetaCycSLPP n (M.q - 1) linesPV u).run O).getD j ⟨[]⟩ = Q := by
    rw [List.getD_eq_getElem _ _ hj, hQj]
  rw [← hQeq, ← SLP.eval_relabel]
  exact slp_eq_of_eval_int_eq _ _ (hint_eq j (hF_len ▸ hj)) x

lemma fThetaCycSLPP_exists_nonzero_prod_u {n m : ℕ} (hm : 1 ≤ m)
    (lines : List (List (Fin n))) (hne : lines ≠ [])
    (hlen : ∀ P ∈ lines, P.length = m ∧ P.Nodup)
    (ℓ : Fin n → ℂ) (hℓ : Function.Injective ℓ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ m) :
    ∃ u ≤ lines.length * n, (lines.map (lineEvalFactor ℓ u ξ)).prod ≠ 0 := by
  have hm_le_n : m ≤ n := by
    obtain ⟨P₀, hP₀⟩ := List.exists_mem_of_ne_nil lines hne
    simpa [(hlen P₀ hP₀).1] using (hlen P₀ hP₀).2.length_le_card
  let linePoly : List (Fin n) → Polynomial ℂ := fun P =>
    ∑ e ∈ Finset.range n, Polynomial.C (P.zipIdx.map fun p => ξ ^ p.2 * (ℓ p.1) ^ e).sum * Polynomial.X ^ e
  have heval_poly : ∀ (P : List (Fin n)) (u : ℕ), (linePoly P).eval (u : ℂ) = lineEvalFactor ℓ u ξ P := fun P u => by
    dsimp [linePoly, lineEvalFactor]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    clear * -
    induction P.zipIdx with
    | nil => simp
    | cons p L ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
  have hdeg_poly : ∀ P, (linePoly P).natDegree ≤ n - 1 := fun P =>
    Polynomial.natDegree_sum_le_of_forall_le (Finset.range n) _ fun e he =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (Finset.mem_range.1 he))
  have hne_poly : ∀ P ∈ lines, linePoly P ≠ 0 := fun P hP hzero => by
    obtain ⟨hPlen, hPnod⟩ := hlen P hP
    let α : Fin m → ℂ := fun k => ℓ (P[k.1]'(by rw [hPlen]; exact k.2))
    have hVdet : (Matrix.vandermonde α).transpose.det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun heq => ?_
      exact (Finset.mem_Ioi.1 hj).ne' (Fin.ext (by simpa [hPlen] using hPnod.getElem_inj_iff.1 (hℓ heq)))
    let v : Fin m → ℂ := fun k => ξ ^ k.1
    have hmul0 : (Matrix.vandermonde α).transpose.mulVec v = 0 := by
      ext e
      have he_lt : e.1 < n := lt_of_lt_of_le e.2 hm_le_n
      have hc := congrArg (fun g : Polynomial ℂ => g.coeff e.1) hzero
      dsimp [linePoly] at hc; rw [← Polynomial.lcoeff_apply, map_sum] at hc
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
      rw [Finset.sum_eq_single e.1 (fun b _ hbe => if_neg hbe.symm) (fun hm' => absurd (Finset.mem_range.2 he_lt) hm'),
        if_pos rfl] at hc
      have hzip : ∀ (Q : List (Fin n)) (off : ℕ),
          (Q.zipIdx off |>.map fun p => ξ ^ p.2 * (ℓ p.1) ^ e.1).sum =
            ∑ k : Fin Q.length, ξ ^ (off + k.1) * (ℓ (Q[k.1]'k.2)) ^ e.1 := fun Q => by
        induction Q with
        | nil => intro off; simp
        | cons a Q ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
            Fin.val_zero, add_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          rw [ih (off + 1)]; congr 1; refine Finset.sum_congr rfl fun k _ => by ring_nf
      have hsum_eq : (P.zipIdx.map fun p => ξ ^ p.2 * (ℓ p.1) ^ e.1).sum = ∑ k : Fin m, α k ^ e.1 * ξ ^ k.1 := by
        rw [hzip P 0]; let eqv : Fin P.length ≃ Fin m := (Fin.castOrderIso hPlen).toEquiv
        rw [← Equiv.sum_comp eqv.symm]; refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [α, eqv]; rw [zero_add, mul_comm]; rfl
      simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, v, hsum_eq] using hc
    have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hVdet hmul0
    have h0 := congrFun hv0 ⟨0, hm⟩; simp [v] at h0
  let S : Finset ℂ := (Finset.range (lines.length * n + 1)).image (Nat.cast : ℕ → ℂ)
  let bad : List (Fin n) → Finset ℂ := fun P => S.filter fun z => (linePoly P).eval z = 0
  have hunion : (lines.toFinset.biUnion bad).card ≤ lines.length * n := by
    calc (lines.toFinset.biUnion bad).card ≤ ∑ P ∈ lines.toFinset, (bad P).card := Finset.card_biUnion_le
      _ ≤ ∑ _P ∈ lines.toFinset, (n - 1) := Finset.sum_le_sum fun P hP =>
          (Finset.card_le_card fun z hz => by
            rw [Finset.mem_filter] at hz; exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hne_poly P (List.mem_toFinset.1 hP))).2 hz.2)).trans
            ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (linePoly P)).trans (hdeg_poly P)))
      _ ≤ lines.length * n := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul (List.toFinset_card_le _) (by omega)
  have hS_card : S.card = lines.length * n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hne_diff : (S \ lines.toFinset.biUnion bad).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_sdiff_add_card_inter S (lines.toFinset.biUnion bad)
    have hinter := Finset.card_le_card (Finset.inter_subset_right : S ∩ lines.toFinset.biUnion bad ⊆ _)
    omega
  obtain ⟨z, hz⟩ := hne_diff
  rw [Finset.mem_sdiff, Finset.mem_image] at hz
  obtain ⟨⟨u, hu_range, rfl⟩, hz_not⟩ := hz
  refine ⟨u, by have := Finset.mem_range.1 hu_range; omega, List.prod_ne_zero fun hy => ?_⟩
  obtain ⟨P, hP, hPz⟩ := List.mem_map.1 hy
  rw [← heval_poly P u] at hPz
  exact hz_not (Finset.mem_biUnion.2 ⟨P, List.mem_toFinset.2 hP,
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨u, hu_range, rfl⟩, hPz⟩⟩)

lemma fThetaCycSLPP_sep_of_chi_ne_one {n q p fDeg : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg)
    (M : F3ClB1Model n) (hqa : M.q = q) (hq3 : 3 ≤ M.q)
    (ρ : Fin M.q ≃ GaloisField p fDeg) (h0 : ρ M.ops.zero = 0) (h1 : ρ M.ops.one = 1)
    (hmul : ∀ x y, ρ (M.ops.mul x y) = ρ x * ρ y)
    (ι : Fin n ≃ (Fin M.a0 → GaloisField p fDeg))
    (hι : ∀ x j, ι x j = ρ (M.coord x j)) (hUn : ∀ v, M.uncoord v = ι.symm (vecOf ρ v))
    {ζ : Fin M.q} (hζ0 : ρ ζ ≠ 0) (hζ : ∀ x : GaloisField p fDeg, x ≠ 0 → ∃ k < M.q - 1, (ρ ζ) ^ k = x)
    (O : GOracle) {f : ℤ[X]} (hn_eq : f.natDegree = n) (ℓ : Labelling f)
    {χ : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg) →* (GaloisField p fDeg)ˣ}
    (hcyc : ∀ g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg),
      ∃ (π : Perm (Fin (projLineReps M ζ).length)) (k : Fin (projLineReps M ζ).length → ℕ),
        (∏ a : Fin (projLineReps M ζ).length, (Units.mk0 (ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin (projLineReps M ζ).length) (r : Fin (M.q - 1))
          (h1' : r.1 < (projLineReps M ζ)[a.1].2.length)
          (h2' : (r.1 + k a) % (M.q - 1) < (projLineReps M ζ)[(π a).1].2.length),
          (ι.symm.permCongr g.1) ((projLineReps M ζ)[a.1].2[r.1]'h1') =
            (projLineReps M ζ)[(π a).1].2[(r.1 + k a) % (M.q - 1)]'h2')
    (u : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.q - 1))
    (hu : ((projLineReps M ζ).map Prod.snd |>.map (lineEvalFactor (fun i => (ℓ (finCongr hn_eq.symm i) : ℂ)) u ξ)).prod ≠ 0)
    (g₁ g₂ : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) (hne : χ g₁ ≠ χ g₂) :
    ∃ Q ∈ (fThetaCycSLPP n (M.q - 1) ((projLineReps M ζ).map Prod.snd) u).run O,
      Q.eval ((fun i => (ℓ (finCongr hn_eq.symm i) : ℂ)) ∘ ⇑(ι.symm.permCongr g₁.1)) ≠
        Q.eval ((fun i => (ℓ (finCongr hn_eq.symm i) : ℂ)) ∘ ⇑(ι.symm.permCongr g₂.1)) := by
  let ps := projLineReps M ζ
  let linesPV := ps.map Prod.snd
  have hspec := projLineReps_spec hf hq M hqa ρ h0 h1 hmul ι hι hUn hζ0 hζ
  have hm : 1 ≤ M.q - 1 := by omega
  have hlen : ∀ P ∈ linesPV, P.length = M.q - 1 := fun P hP => by
    obtain ⟨sp, hsp, rfl⟩ := List.mem_map.1 hP
    exact (hspec.2.1 sp.1 sp.2 hsp).2.1
  let x : Fin n → ℂ := fun i => (ℓ (finCongr hn_eq.symm i) : ℂ)
  let F := (fThetaCycSLPP n (M.q - 1) linesPV u).run O
  have hF_len : F.length = (M.q - 1).totient := by
    dsimp only [F]; rw [run_fThetaCycSLPP]; exact fThetaCycSLPs_length n (M.q - 1) hm linesPV u
  let S_of (g : GLV (GaloisField p fDeg) (Fin M.a0 → GaloisField p fDeg)) :
      ∃ ksum : ℕ, (Units.mk0 (ρ ζ) hζ0) ^ ksum = χ g ∧
        ξ ^ ksum * ∑ j ∈ Finset.range (M.q - 1).totient,
          (F.getD j ⟨[]⟩).eval (x ∘ ⇑(ι.symm.permCongr g.1)) * ξ ^ j =
        ∑ j ∈ Finset.range (M.q - 1).totient, (F.getD j ⟨[]⟩).eval x * ξ ^ j := by
    obtain ⟨π, k, hprod, hact⟩ := hcyc g
    let π' : Perm (Fin linesPV.length) := (finCongr (List.length_map Prod.snd)).symm.permCongr π
    let k' : Fin linesPV.length → ℕ := k ∘ (finCongr (List.length_map Prod.snd))
    have hact' : ∀ (a : Fin linesPV.length) (r : Fin (M.q - 1)),
        (ι.symm.permCongr g.1) (linesPV[a.1][r.1]'(by rw [hlen _ (List.getElem_mem a.2)]; exact r.2)) =
          linesPV[(π' a).1][(r.1 + k' a) % (M.q - 1)]'(by rw [hlen _ (List.getElem_mem (π' a).2)]; exact Nat.mod_lt _ hm) := by
      intro a r
      let a0 : Fin ps.length := finCongr (List.length_map Prod.snd) a
      have h1' : r.1 < ps[a0.1].2.length := by
        rw [show ps[a0.1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem a0.2)).2.1]; exact r.2
      have h2' : (r.1 + k a0) % (M.q - 1) < ps[(π a0).1].2.length := by
        rw [show ps[(π a0).1].2.length = M.q - 1 from (hspec.2.1 _ _ (List.getElem_mem (π a0).2)).2.1]
        exact Nat.mod_lt _ hm
      simpa [linesPV, a0, π', k'] using hact a0 r h1' h2'
    have hsum_k : ∑ a : Fin linesPV.length, k' a = ∑ a : Fin ps.length, k a :=
      Fintype.sum_equiv (finCongr (List.length_map Prod.snd)) _ _ fun _ => rfl
    refine ⟨∑ a : Fin linesPV.length, k' a, ?_, (fThetaCycSLPP_scaling_hom O hm linesPV hlen u hξ x _ π' k' hact').1⟩
    rw [hsum_k, ← Finset.prod_pow_eq_pow_sum]; exact hprod
  obtain ⟨s₁, hs₁, hsc₁⟩ := S_of g₁
  obtain ⟨s₂, hs₂, hsc₂⟩ := S_of g₂
  have hRHS_ne : ∑ j ∈ Finset.range (M.q - 1).totient, (F.getD j ⟨[]⟩).eval x * ξ ^ j ≠ 0 := by
    dsimp only [F]; rw [fThetaCycSLPP_eval O hm linesPV u hξ x]; exact hu
  by_contra hall; push Not at hall
  have hsum_eq : ∑ j ∈ Finset.range (M.q - 1).totient, (F.getD j ⟨[]⟩).eval (x ∘ ⇑(ι.symm.permCongr g₁.1)) * ξ ^ j =
      ∑ j ∈ Finset.range (M.q - 1).totient, (F.getD j ⟨[]⟩).eval (x ∘ ⇑(ι.symm.permCongr g₂.1)) * ξ ^ j :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : j < F.length := hF_len ▸ Finset.mem_range.1 hj
      have hq_eq : (F[j]'hj').eval (x ∘ ⇑(ι.symm.permCongr g₁.1)) =
          (F[j]'hj').eval (x ∘ ⇑(ι.symm.permCongr g₂.1)) := hall _ (List.getElem_mem hj')
      rw [List.getD_eq_getElem _ _ hj', hq_eq]
  have hval_ne : ∑ j ∈ Finset.range (M.q - 1).totient, (F.getD j ⟨[]⟩).eval (x ∘ ⇑(ι.symm.permCongr g₁.1)) * ξ ^ j ≠ 0 := by
    intro h0'; rw [h0', mul_zero] at hsc₁; exact hRHS_ne hsc₁.symm
  have hξ_eq : ξ ^ s₁ = ξ ^ s₂ := by
    apply mul_right_cancel₀ hval_ne
    rw [hsc₁, hsum_eq, hsc₂]
  have hmod : s₁ % (M.q - 1) = s₂ % (M.q - 1) := by
    have hpow_div : (M.q - 1) ∣ (max s₁ s₂ - min s₁ s₂) := by
      rcases le_total s₁ s₂ with h | h
      · rw [Nat.max_eq_right h, Nat.min_eq_left h]
        have h1 : ξ ^ (s₂ - s₁) = 1 := mul_left_cancel₀ (pow_ne_zero s₁ (hξ.ne_zero (by omega)))
          (by rw [← pow_add, Nat.add_sub_cancel' h, mul_one, hξ_eq])
        exact hξ.dvd_of_pow_eq_one (s₂ - s₁) h1
      · rw [Nat.max_eq_left h, Nat.min_eq_right h]
        have h1 : ξ ^ (s₁ - s₂) = 1 := mul_left_cancel₀ (pow_ne_zero s₂ (hξ.ne_zero (by omega)))
          (by rw [← pow_add, Nat.add_sub_cancel' h, mul_one, hξ_eq])
        exact hξ.dvd_of_pow_eq_one (s₁ - s₂) h1
    rcases le_total s₁ s₂ with h | h
    · rw [Nat.max_eq_right h, Nat.min_eq_left h] at hpow_div
      obtain ⟨t, ht⟩ := hpow_div
      rw [show s₂ = s₁ + (M.q - 1) * t by omega, Nat.add_mul_mod_self_left]
    · rw [Nat.max_eq_left h, Nat.min_eq_right h] at hpow_div
      obtain ⟨t, ht⟩ := hpow_div
      rw [show s₁ = s₂ + (M.q - 1) * t by omega, Nat.add_mul_mod_self_left]
  have hunit_ord : (Units.mk0 (ρ ζ) hζ0) ^ (M.q - 1) = 1 := by
    classical
    let K := GaloisField p fDeg; letI : Fintype K := Fintype.ofFinite K
    have hcard : Fintype.card Kˣ = M.q - 1 := by
      rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq, ← hqa]
    rw [← hcard]; exact pow_card_eq_one
  have hχ_eq : χ g₁ = χ g₂ := by
    rw [← hs₁, ← hs₂]
    have hp1 : (Units.mk0 (ρ ζ) hζ0) ^ s₁ = (Units.mk0 (ρ ζ) hζ0) ^ (s₁ % (M.q - 1)) := by
      conv_lhs => rw [← Nat.div_add_mod s₁ (M.q - 1), pow_add, pow_mul, hunit_ord, one_pow, one_mul]
    have hp2 : (Units.mk0 (ρ ζ) hζ0) ^ s₂ = (Units.mk0 (ρ ζ) hζ0) ^ (s₂ % (M.q - 1)) := by
      conv_lhs => rw [← Nat.div_add_mod s₂ (M.q - 1), pow_add, pow_mul, hunit_ord, one_pow, one_mul]
    rw [hp1, hp2, hmod]
  exact hne hχ_eq

lemma conjClosed_of_galLab_closed {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree)))
    (hv_le : genGroup vTransGens ≤ GalLab f ℓ)
    (hv_trans : ∀ v : Fin f.natDegree, ∃ t ∈ genGroup vTransGens, t orig = v)
    (S₀ A₀ : Subgroup (Perm (Fin f.natDegree)))
    (hg0 : ∀ g ∈ GalLab f ℓ, g orig = orig → g ∈ A₀)
    (cosetsA0 : List (Perm (Fin f.natDegree)))
    (hmem : ∀ c ∈ cosetsA0, c ∈ A₀)
    (hcover : ∀ g ∈ A₀, ∃ c ∈ cosetsA0, ∃ s ∈ S₀, g = c * s)
    (Q : SLP f.natDegree) (hQ_inv : ∀ s ∈ S₀, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x) :
    ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
      R.card ≤ f.natDegree * cosetsA0.length ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q * (polySize f + 2))) ∧
      ∀ σ ∈ cosetsA0, slpVal ℓ (Q.relabel ⇑σ) ∈ R := by
  classical
  let L := rootField (fQ f) ℂ
  have hsep : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  haveI : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  let orb := orbit vTransGens orig
  have horb_len : orb.length = f.natDegree := by
    have hall : (orbKeys orb).toFinset = Finset.univ := by
      ext v; simp [orb, mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _), hv_trans v]
    have h1 := List.toFinset_card_of_nodup (nodup_orbit vTransGens orig)
    rw [hall, Finset.card_univ, Fintype.card_fin, length_orbKeys] at h1; exact h1.symm
  let allSLPs := orb.flatMap fun (p : Fin f.natDegree × Perm (Fin f.natDegree)) =>
    cosetsA0.map fun (c : Perm (Fin f.natDegree)) => (Q.relabel ⇑c).relabel ⇑p.2
  let R : Finset ℂ := (allSLPs.map (slpVal ℓ)).toFinset
  have hRL : ∀ e ∈ R, e ∈ L := fun e he => by
    obtain ⟨S, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ S.toMvPolynomial
  have hcc : ConjClosed R := by
    rw [conjClosed_iff_galStable L hRL]
    intro φ x hx
    obtain ⟨S, hS, hSx⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨p, hp, hSp⟩ := List.mem_flatMap.1 hS
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hSp
    have hxe : x = MvPolynomial.aeval (labL ℓ) ((Q.relabel ⇑c).relabel ⇑p.2).toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]; exact hSx.symm
    let τ := permOfAut (fQ f) ℂ ℓ φ
    have hτ_gal : τ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ φ
    obtain ⟨htV, _⟩ := oValid_orbit vTransGens orig p hp
    have hx_val : ((φ x : L) : ℂ) = slpVal ℓ (((Q.relabel ⇑c).relabel ⇑p.2).relabel ⇑τ) := by
      rw [hxe, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
    have hp'_ex : ∃ p' ∈ orb, p'.1 = (τ * p.2) orig := by
      obtain ⟨t', ht'V, ht'act⟩ := hv_trans ((τ * p.2) orig)
      have hm := (mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _) _).2 ⟨t', ht'V, ht'act⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hm; exact ⟨q, hq, hq1⟩
    obtain ⟨p', hp', hp'1⟩ := hp'_ex
    obtain ⟨hp'V, hp'act⟩ := oValid_orbit vTransGens orig p' hp'
    have hg0_mem : p'.2⁻¹ * (τ * p.2) ∈ A₀ := by
      refine hg0 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hv_le hp'V)) (Subgroup.mul_mem _ hτ_gal (hv_le htV))) ?_
      simp [Perm.mul_apply, ← hp'1, ← hp'act]
    obtain ⟨c', hc', s, hs, hcs⟩ := hcover ((p'.2⁻¹ * (τ * p.2)) * c) (A₀.mul_mem hg0_mem (hmem c hc))
    have hprod_eq : τ * p.2 * c = p'.2 * c' * s := by
      calc τ * p.2 * c = p'.2 * ((p'.2⁻¹ * (τ * p.2)) * c) := by group
        _ = p'.2 * (c' * s) := by rw [hcs]
        _ = p'.2 * c' * s := by group
    rw [hx_val, slpVal_relabel_comp, slpVal_relabel_comp, hprod_eq]
    have hval_eq : slpVal ℓ (Q.relabel ⇑(p'.2 * c' * s)) = slpVal ℓ ((Q.relabel ⇑c').relabel ⇑p'.2) := by
      rw [slpVal_relabel_comp]; simp only [slpVal, SLP.eval_relabel]
      exact hQ_inv s hs (fun k => (ℓ ((p'.2 * c') k) : ℂ))
    rw [hval_eq]
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨(Q.relabel ⇑c').relabel ⇑p'.2,
      List.mem_flatMap.2 ⟨p', hp', List.mem_map.2 ⟨c', hc', rfl⟩⟩, rfl⟩)
  refine ⟨R, hcc, fun e he => by
      obtain ⟨S, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      exact slpVal_isIntegral hg.1 ℓ S,
    (List.toFinset_card_le _).trans (by
      rw [List.length_map, List.length_flatMap]
      have hlen_all : (orb.map fun (p : Fin f.natDegree × Perm (Fin f.natDegree)) =>
          (cosetsA0.map fun (c : Perm (Fin f.natDegree)) => (Q.relabel ⇑c).relabel ⇑p.2).length) =
          List.replicate orb.length cosetsA0.length :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [hlen_all, List.sum_replicate, smul_eq_mul, horb_len]),
    fun e he => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      obtain ⟨p, _, hSp⟩ := List.mem_flatMap.1 hS; obtain ⟨c, _, rfl⟩ := List.mem_map.1 hSp
      simpa [slpVal, slpΔ_relabel] using slp_val_le ((Q.relabel ⇑c).relabel ⇑p.2)
        (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hg.1 (ℓ k).2),
    fun σ hσ => by
      have h0 := (prefix_orbit vTransGens orig).subset (List.mem_singleton_self _)
      refine List.mem_toFinset.2 (List.mem_map.2 ⟨(Q.relabel ⇑σ).relabel ⇑(1 : Perm (Fin f.natDegree)),
        List.mem_flatMap.2 ⟨(orig, 1), h0, List.mem_map.2 ⟨σ, hσ, rfl⟩⟩, by rw [slp_relabel_one]⟩)⟩

lemma conjClosed_of_pm_galLab_closed {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (orig : Fin f.natDegree)
    (vTransGens : List (Perm (Fin f.natDegree)))
    (hv_le : genGroup vTransGens ≤ GalLab f ℓ)
    (hv_trans : ∀ v : Fin f.natDegree, ∃ t ∈ genGroup vTransGens, t orig = v)
    (A₀ : Subgroup (Perm (Fin f.natDegree)))
    (hg0 : ∀ g ∈ GalLab f ℓ, g orig = orig → g ∈ A₀)
    (gSO : Perm (Fin f.natDegree)) (Q : SLP f.natDegree)
    (hgSO_neg : ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑gSO) = -Q.eval x)
    (hA₀_pm : ∀ g ∈ A₀, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑g) = Q.eval x ∨ Q.eval (x ∘ ⇑g) = -Q.eval x) :
    ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
      R.card ≤ 2 * f.natDegree ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q * (polySize f + 2))) ∧
      ∀ σ ∈ [1, gSO], slpVal ℓ (Q.relabel ⇑σ) ∈ R := by
  classical
  let L := rootField (fQ f) ℂ
  have hsep : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  haveI : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  let orb := orbit vTransGens orig
  have horb_len : orb.length = f.natDegree := by
    have hall : (orbKeys orb).toFinset = Finset.univ := by
      ext v; simp [orb, mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _), hv_trans v]
    have h1 := List.toFinset_card_of_nodup (nodup_orbit vTransGens orig)
    rw [hall, Finset.card_univ, Fintype.card_fin, length_orbKeys] at h1; exact h1.symm
  let allSLPs := orb.flatMap fun (p : Fin f.natDegree × Perm (Fin f.natDegree)) =>
    [Q.relabel ⇑p.2, (Q.relabel ⇑gSO).relabel ⇑p.2]
  let R : Finset ℂ := (allSLPs.map (slpVal ℓ)).toFinset
  have hRL : ∀ e ∈ R, e ∈ L := fun e he => by
    obtain ⟨S, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ S.toMvPolynomial
  have hcc : ConjClosed R := by
    rw [conjClosed_iff_galStable L hRL]
    intro φ x hx
    obtain ⟨S, hS, hSx⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨p, hp, hSp⟩ := List.mem_flatMap.1 hS
    obtain ⟨htV, _⟩ := oValid_orbit vTransGens orig p hp
    let τ := permOfAut (fQ f) ℂ ℓ φ
    have hτ_gal : τ ∈ GalLab f ℓ := permOfAut_mem (fQ f) ℂ ℓ φ
    have hp'_ex : ∃ p' ∈ orb, p'.1 = (τ * p.2) orig := by
      obtain ⟨t', ht'V, ht'act⟩ := hv_trans ((τ * p.2) orig)
      have hm := (mem_orbKeys_iff (oValid_orbit _ _) (orbit_closed _ _) (prefix_orbit _ _) _).2 ⟨t', ht'V, ht'act⟩
      obtain ⟨q, hq, hq1⟩ := List.mem_map.1 hm; exact ⟨q, hq, hq1⟩
    obtain ⟨p', hp', hp'1⟩ := hp'_ex
    obtain ⟨hp'V, hp'act⟩ := oValid_orbit vTransGens orig p' hp'
    have hg0_mem : p'.2⁻¹ * (τ * p.2) ∈ A₀ := by
      refine hg0 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hv_le hp'V)) (Subgroup.mul_mem _ hτ_gal (hv_le htV))) ?_
      simp [Perm.mul_apply, ← hp'1, ← hp'act]
    have hxe : x = MvPolynomial.aeval (labL ℓ) S.toMvPolynomial := by
      apply Subtype.ext; rw [coe_aeval_labL, ← slpVal_eq_exprVal]; exact hSx.symm
    have hx_val : ((φ x : L) : ℂ) = slpVal ℓ (S.relabel ⇑τ) := by
      rw [hxe, algEquiv_aeval_labL, coe_aeval_labL, ← slpVal_relabel_eq_exprVal_rename]
    have hpm : slpVal ℓ (S.relabel ⇑τ) = slpVal ℓ (Q.relabel ⇑p'.2) ∨
        slpVal ℓ (S.relabel ⇑τ) = slpVal ℓ ((Q.relabel ⇑gSO).relabel ⇑p'.2) := by
      have hdecomp : τ * p.2 = p'.2 * (p'.2⁻¹ * (τ * p.2)) := by group
      have hg0_pm := hA₀_pm _ hg0_mem (fun k => (ℓ (p'.2 k) : ℂ))
      have hgSO_ev : slpVal ℓ ((Q.relabel ⇑gSO).relabel ⇑p'.2) = -slpVal ℓ (Q.relabel ⇑p'.2) := by
        simp only [slpVal, SLP.eval_relabel]; exact hgSO_neg _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSp
      rcases hSp with rfl | rfl
      · have h1 : slpVal ℓ ((Q.relabel ⇑p.2).relabel ⇑τ) = Q.eval ((fun k => (ℓ (p'.2 k) : ℂ)) ∘ ⇑(p'.2⁻¹ * (τ * p.2))) := by
          rw [slpVal_relabel_comp, hdecomp]; simp [slpVal, SLP.eval_relabel, Perm.coe_mul, Function.comp_def]
        rcases hg0_pm with hpos | hneg
        · left; rw [h1, hpos]; simp [slpVal, SLP.eval_relabel]; rfl
        · right; rw [h1, hneg, hgSO_ev]; simp [slpVal, SLP.eval_relabel]; rfl
      · have h1 : slpVal ℓ (((Q.relabel ⇑gSO).relabel ⇑p.2).relabel ⇑τ) =
            -Q.eval ((fun k => (ℓ (p'.2 k) : ℂ)) ∘ ⇑(p'.2⁻¹ * (τ * p.2))) := by
          rw [slpVal_relabel_comp, slpVal_relabel_comp]
          simp only [slpVal, SLP.eval_relabel]
          change Q.eval (((fun i => (ℓ i : ℂ)) ∘ ⇑(τ * p.2)) ∘ ⇑gSO) = _
          rw [hgSO_neg, hdecomp]; simp [Perm.coe_mul, Function.comp_def]
        rcases hg0_pm with hpos | hneg
        · right; rw [h1, hpos, hgSO_ev]; simp [slpVal, SLP.eval_relabel]; rfl
        · left; rw [h1, hneg, neg_neg]; simp [slpVal, SLP.eval_relabel]; rfl
    rw [hx_val]
    rcases hpm with h1 | h2
    · rw [h1]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨p', hp', by simp⟩, rfl⟩)
    · rw [h2]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨p', hp', by simp⟩, rfl⟩)
  refine ⟨R, hcc, fun e he => by
      obtain ⟨S, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      exact slpVal_isIntegral hg.1 ℓ S,
    (List.toFinset_card_le _).trans (by
      rw [List.length_map, List.length_flatMap]
      have hlen_all : (orb.map fun (p : Fin f.natDegree × Perm (Fin f.natDegree)) =>
          ([Q.relabel ⇑p.2, (Q.relabel ⇑gSO).relabel ⇑p.2]).length) =
          List.replicate orb.length 2 := List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [hlen_all, List.sum_replicate, smul_eq_mul, horb_len, mul_comm]),
    fun e he => by
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 he)
      obtain ⟨p, _, hSp⟩ := List.mem_flatMap.1 hS
      have hval := slp_val_le S (fun k => (ℓ k : ℂ)) (fun k => norm_root_le hg.1 (ℓ k).2)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hSp
      rcases hSp with rfl | rfl <;> simpa [slpVal, slpΔ_relabel] using hval,
    fun σ hσ => by
      have h0 := (prefix_orbit vTransGens orig).subset (List.mem_singleton_self _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with hσ1 | hσg
      · rw [hσ1, slp_relabel_one]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨Q.relabel ⇑(1 : Perm (Fin f.natDegree)),
          List.mem_flatMap.2 ⟨(orig, 1), h0, by simp⟩, by rw [slp_relabel_one]⟩)
      · rw [hσg]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨(Q.relabel ⇑gSO).relabel ⇑(1 : Perm (Fin f.natDegree)),
          List.mem_flatMap.2 ⟨(orig, 1), h0, by simp⟩, by rw [slp_relabel_one]⟩)⟩

lemma findFThetaU_P_sound (O : GOracle) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (q : ℕ) (linesPV : List (List (Fin f.natDegree)))
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E_base : List (SLP f.natDegree)) (uBound : ℕ)
    {E0 : List (SLP f.natDegree)}
    (hrun : (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).run O = some E0) :
    ∃ u < uBound, let Fu := (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O
      E0 = E_base ++ Fu ∧ (sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0 E0).run O = true := by
  unfold findFThetaU_P at hrun
  obtain ⟨u, hu, hp⟩ := firstSomeM_eq_some hrun
  simp only [Prog.run_bind, Prog.run_pure'] at hp
  split_ifs at hp with hok
  cases hp
  exact ⟨u, List.mem_range.1 hu, rfl, hok⟩

lemma findFThetaU_P_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (q : ℕ) (linesPV : List (List (Fin f.natDegree)))
    (cosetsA0 : List (Perm (Fin f.natDegree))) (E_base : List (SLP f.natDegree)) (uBound u₀ : ℕ)
    (hu₀ : u₀ < uBound)
    (hconj : ∀ Q ∈ E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u₀).run O,
      ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
        R.card ≤ f.natDegree * cosetsA0.length ∧
        (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q * (polySize f + 2))) ∧
        ∀ σ ∈ cosetsA0, slpVal ℓ (Q.relabel ⇑σ) ∈ R)
    (hsep : ∀ i j : Fin cosetsA0.length, i ≠ j →
      ∃ Q ∈ E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u₀).run O,
        slpVal ℓ (Q.relabel ⇑(cosetsA0[i.1]'i.2)) ≠ slpVal ℓ (Q.relabel ⇑(cosetsA0[j.1]'j.2))) :
    ∃ E0, (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).run O = some E0 := by
  have hok : (sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0
      (E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u₀).run O)).run O = true :=
    sepTestSLPsP_complete hO hg (f.natDegree * cosetsA0.length) cosetsA0 _ hconj hsep
  unfold findFThetaU_P
  exact firstSomeM_isSome (List.mem_range.2 hu₀) (by
    simp only [Prog.run_bind, Prog.run_pure', run_fThetaCycSLPP]
    have hok' : (sepTestSLPsP f a (f.natDegree * cosetsA0.length) cosetsA0
        (E_base ++ fThetaCycSLPs f.natDegree (q - 1) linesPV u₀)).run O = true := by
      simpa [run_fThetaCycSLPP] using hok
    rw [hok']; rfl)

lemma findFThetaU_P_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (q : ℕ) (hq : 2 ≤ q)
      (linesPV : List (List (Fin f.natDegree))) (hlen : ∀ P ∈ linesPV, P.length = q - 1)
      (cosetsA0 : List (Perm (Fin f.natDegree))) (E_base : List (SLP f.natDegree)) (uBound : ℕ),
      (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).cost O ≤
        K * (f.natDegree + inSize f a + q + linesPV.length + cosetsA0.length +
             E_base.length + (E_base.map slpMeasure).sum + uBound + 2) ^ K ∧
      ∀ E0, (findFThetaU_P f a q linesPV cosetsA0 E_base uBound).run O = some E0 →
        E0.length + (E0.map slpMeasure).sum ≤
          K * (f.natDegree + inSize f a + q + linesPV.length + cosetsA0.length +
               E_base.length + (E_base.map slpMeasure).sum + uBound + 2) ^ K := by
  obtain ⟨Cf, hCf⟩ := fThetaCycSLPP_cost hO polyB_id polyB_id polyB_id polyB_id
  obtain ⟨Cs, hCs⟩ := sepTestSLPsP_cost hO hA
  let GLb : ℕ → ℕ := fun X => X * (X * (2 * X + 5) + 1 + 10 * X ^ 2 + 4 * X) + 2
  let PM : ℕ → ℕ := fun X => GLb X + GLb X * (X + 2 + (X + 1) + 1) + (X + 1) * (3 * X + 1 + 5 * X) + 1
  let FuM : ℕ → ℕ := fun X => X + X * PM X
  let StepC : ℕ → ℕ := fun X =>
    Cf * (X + 2) ^ Cf + Cs * (X + X + X * X + X + (X + FuM X) + 2) ^ Cs
  have hGL : PolyB GLb :=
    polyB_add (polyB_mul polyB_id (polyB_add (polyB_add (polyB_add (polyB_mul polyB_id (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_const 5))) (polyB_const 1))
      (polyB_mul (polyB_const 10) (polyB_pow polyB_id 2))) (polyB_mul (polyB_const 4) polyB_id))) (polyB_const 2)
  have hPM : PolyB PM :=
    polyB_add (polyB_add (polyB_add hGL (polyB_mul hGL (polyB_add (polyB_add (polyB_add polyB_id (polyB_const 2)) (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))))
      (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add (polyB_add (polyB_mul (polyB_const 3) polyB_id) (polyB_const 1)) (polyB_mul (polyB_const 5) polyB_id)))) (polyB_const 1)
  have hFuM : PolyB FuM := polyB_add polyB_id (polyB_mul polyB_id hPM)
  have hStep : PolyB StepC :=
    polyB_add (polyB_mul (polyB_const Cf) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Cf))
      (polyB_mul (polyB_const Cs) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) (polyB_mul polyB_id polyB_id)) polyB_id) (polyB_add polyB_id hFuM)) (polyB_const 2)) Cs))
  obtain ⟨K1, hK1⟩ := polyB_mul polyB_id hStep
  obtain ⟨K2, hK2⟩ := polyB_add polyB_id hFuM
  let K := max K1 K2 + 1
  refine ⟨K, fun f a q hq linesPV hlen cosetsA0 E_base uBound => ?_⟩
  set X := f.natDegree + inSize f a + q + linesPV.length + cosetsA0.length +
    E_base.length + (E_base.map slpMeasure).sum + uBound
  have hmeas_u : ∀ u ≤ uBound,
      let Fu := (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O
      Fu.length + (Fu.map slpMeasure).sum ≤ FuM X := fun u hu => by
    have hm1 : 1 ≤ q - 1 := by omega
    have hFl : ((fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O).length ≤ X := by
      rw [run_fThetaCycSLPP, fThetaCycSLPs_length f.natDegree (q - 1) hm1 linesPV u]
      exact (Nat.totient_le _).trans (by omega)
    have hbit : bitLen (u : ℤ) ≤ X + 1 := (bitLen_le_natAbs_add_one (u : ℤ)).trans (by simp; omega)
    have hm_each : ∀ P ∈ (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O, slpMeasure P ≤ PM X := fun P hP => by
      obtain ⟨hg1, hsz1, hdg1⟩ := fThetaCycSLPP_measure_le O hm1 linesPV hlen u P hP
      have hgl_inner : linesPV.length * ((q - 1) * (2 * f.natDegree + 5) + 1 + 10 * (q - 1) ^ 2 + 4 * (q - 1)) + 2 ≤ GLb X := by
        dsimp [GLb]
        have h1 : (q - 1) * (2 * f.natDegree + 5) ≤ X * (2 * X + 5) := Nat.mul_le_mul (by omega) (by omega)
        have h2 : 10 * (q - 1) ^ 2 ≤ 10 * X ^ 2 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (by omega) 2)
        have h4 := Nat.mul_le_mul (by omega : linesPV.length ≤ X)
          (by omega : (q - 1) * (2 * f.natDegree + 5) + 1 + 10 * (q - 1) ^ 2 + 4 * (q - 1) ≤ X * (2 * X + 5) + 1 + 10 * X ^ 2 + 4 * X)
        omega
      have hgl : P.gates.length ≤ GLb X := hg1.trans hgl_inner
      have hsz : P.size ≤ GLb X * (X + 2 + (X + 1) + 1) :=
        hsz1.trans (Nat.mul_le_mul hgl_inner (by omega))
      have hdg : P.deg ≤ (X + 1) * (3 * X + 1 + 5 * X) + 1 := hdg1.trans (by
        have := Nat.mul_le_mul (by omega : linesPV.length + 1 ≤ X + 1) (by omega : 3 * f.natDegree + 1 + 5 * (q - 1) ≤ 3 * X + 1 + 5 * X)
        omega)
      unfold slpMeasure; dsimp [PM]; omega
    have hsum_le : ∀ (L : List (SLP f.natDegree)), (∀ P ∈ L, slpMeasure P ≤ PM X) →
        (L.map slpMeasure).sum ≤ L.length * PM X := fun L => by
      induction L with
      | nil => intro _; simp
      | cons P L ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hL P List.mem_cons_self
        have h2 := ih fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ)
        omega
    have hsum : (((fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O).map slpMeasure).sum ≤ X * PM X :=
      (hsum_le _ hm_each).trans (Nat.mul_le_mul_right _ hFl)
    dsimp [FuM]; omega
  refine ⟨?_, fun E0 hE0 => ?_⟩
  · unfold findFThetaU_P
    have hK1' : X * StepC X ≤ K * (X + 2) ^ K := by
      have h1 : X * StepC X ≤ K1 * (X + 2) ^ K1 := hK1 X
      exact h1.trans (Nat.mul_le_mul (by omega : K1 ≤ K) (Nat.pow_le_pow_right (by omega) (by omega : K1 ≤ K)))
    refine (cost_firstSomeM_le O _ _ (c := StepC X) fun u hu => ?_).trans
      (by rw [List.length_range]; exact (Nat.mul_le_mul_right _ (by omega : uBound ≤ X)).trans hK1')
    simp only [Prog.cost_bind, Prog.cost_pure']
    have hu_le : u ≤ uBound := by rw [List.mem_range] at hu; omega
    have h1 := hCf X f.natDegree (q - 1) linesPV u (by omega) (by omega) (by omega) (by omega)
    have hm := hmeas_u u hu_le
    have h2 := hCs f a (f.natDegree * cosetsA0.length) cosetsA0
      (E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O)
    have harg : f.natDegree + inSize f a + f.natDegree * cosetsA0.length + cosetsA0.length +
        (E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O).length +
        ((E_base ++ (fThetaCycSLPP f.natDegree (q - 1) linesPV u).run O).map slpMeasure).sum + 2 ≤
        X + X + X * X + X + (X + FuM X) + 2 := by
      simp only [List.length_append, List.map_append, List.sum_append]
      have hmul : f.natDegree * cosetsA0.length ≤ X * X := Nat.mul_le_mul (by omega) (by omega)
      omega
    dsimp only [StepC]
    exact Nat.add_le_add h1 ((h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))).trans (by simp))
  · obtain ⟨u, hu, rfl, _⟩ := findFThetaU_P_sound O q linesPV cosetsA0 E_base uBound hE0
    have hm := hmeas_u u hu.le
    simp only [List.length_append, List.map_append, List.sum_append]
    have hK2' : X + FuM X ≤ K * (X + 2) ^ K := by
      have h2 : X + FuM X ≤ K2 * (X + 2) ^ K2 := hK2 X
      exact h2.trans (Nat.mul_le_mul (by omega : K2 ≤ K) (Nat.pow_le_pow_right (by omega) (by omega : K2 ≤ K)))
    exact (by omega : _ ≤ X + FuM X).trans hK2'

end FThetaCocycle

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

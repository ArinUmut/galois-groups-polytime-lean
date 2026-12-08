import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.BasisComplete

/-!
# Basis Builder Completeness: Unitary & Span-3 Singular Helper (`PhaseD_AS.G4Outer.BasisComplete2`)

Proves `full_rank_of_indep_list`, `inv_eF_eq`, `buildUnitaryBasis?_complete`,
and `findSingularInSpan3?_spec` for `VerifiedProjPolarGeom`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA

noncomputable section

/-! ## 1. Shared helpers -/

theorem full_rank_of_indep_list {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (E : List (Fin d → Fin q)) (hElen : E.length = d)
    (hLI_E : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      LinearIndependent K (fun i : Fin E.length => fun k : Fin d => eF ⟨(E[i.1]'i.2) k⟩)) :
    matRank ops d (E.map Array.ofFn) = d := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let ρ : Fin q → K := fun x => eF ⟨x⟩
  have hrank_iff := matRank_full_iff (M := d) ops hOps (E.map Array.ofFn)
  dsimp only at hrank_iff
  rw [hrank_iff]
  intro w hw
  let eVec : Fin d → (Fin d → K) := fun i k => ρ ((E[i.1]'(by omega : i.1 < E.length)) k)
  have hLI_d : LinearIndependent K eVec := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := Fintype.linearIndependent_iff.1 hLI_E (fun j => c (Fin.cast hElen j)) (by
      rw [← hc]
      exact Finset.sum_equiv (Fin.castOrderIso hElen).toEquiv (fun _ => by simp)
        (fun j _ => by rfl)) (Fin.cast hElen.symm i)
    simpa using h0
  have hspan_top : Submodule.span K (Set.range eVec) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hLI_d, Fintype.card_fin, Module.finrank_fin_fun])
  funext k
  have hwk_0 : ρ (w k).val = 0 := by
    have hmem : (Pi.single k (1 : K)) ∈ Submodule.span K (Set.range eVec) := by
      rw [hspan_top]; trivial
    have hsum_single := Submodule.span_induction
      (p := fun v _ => ∑ j : Fin d, v j * ρ (w j).val = 0)
      (by
        rintro _ ⟨i, rfl⟩
        have hrow := hw (Array.ofFn (E[i.1]'(by omega : i.1 < E.length)))
          (List.mem_map.2 ⟨_, List.getElem_mem (by omega : i.1 < E.length), rfl⟩)
        have hrow' := congrArg eF hrow
        rw [map_zero, map_sum] at hrow'
        rw [← hrow']
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [PhaseC_HA.getD_ofFn _ j ops.zero, map_mul])
      (by simp) (fun u v _ _ hu hv => by simp [add_mul, Finset.sum_add_distrib, hu, hv])
      (fun c u _ hu => by simp [mul_assoc, ← Finset.mul_sum, hu]) hmem
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hsum_single
    exact hsum_single
  exact eF.injective (hwk_0.trans (map_zero eF).symm)

theorem inv_eF_eq {p fDeg q : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    {x : Fin q} (hx : x ≠ ops.zero) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    eF ⟨ops.inv x⟩ = (eF ⟨x⟩)⁻¹ := by
  letI : Field (FFCarrier q ops) := ops.toField hOps
  have hxK : eF ⟨x⟩ ≠ 0 := fun h0 =>
    hx (congrArg FFCarrier.val (eF.injective (h0.trans (map_zero eF).symm)))
  have h1 := congrArg (fun z : Fin q => eF ⟨z⟩) (checkFieldOps_inv_ne hOps hx)
  have hmul : eF ⟨ops.mul x (ops.inv x)⟩ = eF ⟨x⟩ * eF ⟨ops.inv x⟩ := by
    change eF (⟨x⟩ * ⟨ops.inv x⟩) = _; exact map_mul eF _ _
  have h1' : eF ⟨x⟩ * eF ⟨ops.inv x⟩ = 1 :=
    hmul.symm.trans (h1.trans ((congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)))
  exact eq_inv_of_mul_eq_one_right h1'

/-! ## 2. Unitary basis builder completeness -/

private theorem buildUnitaryBasis?_complete_aux {p q d f : ℕ} [Fact p.Prime]
    (hf1 : 1 ≤ f) (hq : p ^ (2 * f) = q) {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p (2 * f))
    (frob : Fin q → Fin q) (hMat : Fin d → Fin d → Fin q)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ_inv : σ.symm = σ) (hσ_ne : σ ≠ RingEquiv.refl _)
    (hσρ : ∀ x, σ (eF ⟨x⟩) = eF ⟨frob x⟩)
    (hBherm : let _ : Field (FFCarrier q ops) := ops.toField hOps
      IsHermitianForm σ (hermFormOfMat σ (fun x => eF ⟨x⟩) hMat)) :
    ∃ E : List (Fin d → Fin q), buildUnitaryBasis? ops frob d hMat = some E := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let ρ : Fin q → K := fun x => eF ⟨x⟩
  let B := hermFormOfMat σ ρ hMat
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    have h := σ.apply_symm_apply x; rwa [hσ_inv] at h
  have hB_add_r : ∀ x y z, B x (y + z) = B x y + B x z := hBherm.1
  have hB_smul_r : ∀ c x y, B x (c • y) = c * B x y := hBherm.2.1
  have hB_symm : ∀ x y, B x y = σ (B y x) := hBherm.2.2.1
  have hB_nd : ∀ x, (∀ y, B x y = 0) → x = 0 := hBherm.2.2.2
  have hB_add_l : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z => by
    rw [hB_symm (x + y) z, hB_add_r, map_add, ← hB_symm x z, ← hB_symm y z]
  have hB_smul_l : ∀ c x y, B (c • x) y = σ c * B x y := fun c x y => by
    rw [hB_symm (c • x) y, hB_smul_r, map_mul, ← hB_symm x y]
  have hB_zero_r : ∀ x, B x 0 = 0 := fun x => by
    have := hB_smul_r 0 x 0; rwa [zero_smul, zero_mul] at this
  have hB_zero_l : ∀ y, B 0 y = 0 := fun y => by
    rw [hB_symm, hB_zero_r, map_zero]
  have hB_neg_r : ∀ x y, B x (-y) = -B x y := fun x y => by
    rw [← neg_one_smul K y, hB_smul_r, neg_one_mul]
  have hB_sub_r : ∀ x y z, B x (y - z) = B x y - B x z := fun x y z => by
    rw [sub_eq_add_neg, hB_add_r, hB_neg_r, ← sub_eq_add_neg]
  have hevalB : ∀ u v : Fin d → Fin q,
      ρ (evalHermBilinMat ops frob hMat u v) = B (fun k => ρ (u k)) (fun k => ρ (v k)) := fun u v =>
    evalHermBilinMat_eq ops hOps frob eF σ hσρ hMat u v
  have hex_x0 : ∃ x0 : K, x0 + σ x0 ≠ 0 := by
    by_cases hp2 : p = 2
    · have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
      have hne : ∃ a : K, σ a ≠ a := by
        by_contra hall; push Not at hall
        apply hσ_ne; ext a; exact hall a
      obtain ⟨a, ha⟩ := hne
      refine ⟨a, fun h0 => ha ?_⟩
      have hsub := eq_neg_of_add_eq_zero_right h0
      rw [CharTwo.neg_eq] at hsub
      exact hsub
    · refine ⟨1, ?_⟩
      rw [map_one]
      have hne2 : (2 : K) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).1 (by simpa using h2)
        have hprime := ‹Fact p.Prime›.out
        rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with hp1 | hp2'
        · exact hprime.ne_one hp1
        · exact hp2 hp2'
      simpa [one_add_one_eq_two] using hne2
  have hloop : ∀ (fuel : ℕ) (rem : List (Fin d → Fin q)),
      rem.length = fuel →
      LinearIndependent K (fun i : Fin rem.length => fun k : Fin d => ρ ((rem[i.1]'i.2) k)) →
      (let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin d => ρ ((rem[i.1]'i.2) k)))
       ∀ u ∈ W, (∀ v ∈ W, B u v = 0) → u = 0) →
      (buildUnitaryBasisLoop ops frob hMat fuel rem).length = fuel ∧
      (∀ i : Fin (buildUnitaryBasisLoop ops frob hMat fuel rem).length,
        (fun k => ρ (((buildUnitaryBasisLoop ops frob hMat fuel rem)[i.1]'i.2) k)) ∈
          Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin d => ρ ((rem[i.1]'i.2) k)))) ∧
      LinearIndependent K (fun i : Fin (buildUnitaryBasisLoop ops frob hMat fuel rem).length =>
        fun k : Fin d => ρ (((buildUnitaryBasisLoop ops frob hMat fuel rem)[i.1]'i.2) k)) ∧
      (∀ i j : Fin (buildUnitaryBasisLoop ops frob hMat fuel rem).length,
        B (fun k => ρ (((buildUnitaryBasisLoop ops frob hMat fuel rem)[i.1]'i.2) k))
          (fun k => ρ (((buildUnitaryBasisLoop ops frob hMat fuel rem)[j.1]'j.2) k)) =
        if i = j then 1 else 0) := by
    intro fuel; induction fuel with
    | zero =>
      intro rem hlen _ _
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      have hE0 : buildUnitaryBasisLoop ops frob hMat 0 [] = [] := rfl
      rw [hE0]
      simp only [List.length_nil]
      refine ⟨trivial, fun i => Fin.elim0 i, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
    | succ fuel ih =>
      intro rem hlen hLI hW_nd
      cases rem with
      | nil => simp at hlen
      | cons v₁ rest =>
        let W := Submodule.span K (Set.range (fun i : Fin (v₁ :: rest).length =>
          fun k : Fin d => ρ (((v₁ :: rest)[i.1]'i.2) k)))
        have hv1_mem : (fun k => ρ (v₁ k)) ∈ W := Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩
        have hv1_nz : (fun k => ρ (v₁ k)) ≠ 0 := fun h0 => by
          let c0 : Fin (v₁ :: rest).length → K := Pi.single ⟨0, by simp⟩ 1
          have hLI' := Fintype.linearIndependent_iff.1 hLI c0 (by
            ext k; rw [Finset.sum_apply]
            have hsum_e : (∑ i : Fin (v₁ :: rest).length,
                (c0 i • fun k => ρ (((v₁ :: rest)[i.1]'i.2) k)) k) = ρ (v₁ k) := by
              rw [Finset.sum_eq_single ⟨0, by simp⟩]
              · simp [c0]
              · intro j _ hj; simp only [c0]; rw [Pi.single_eq_of_ne hj, zero_smul, Pi.zero_apply]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_e, congrFun h0 k]) ⟨0, by simp⟩
          simp [c0] at hLI'
        have hfind_w : ∃ w ∈ W, w ≠ 0 ∧ B w w ≠ 0 ∧
            ∃ wQ : Fin d → Fin q, w = (fun k => ρ (wQ k)) ∧
              findHermNonIso? ops frob hMat (v₁ :: rest) = some wQ := by
          rcases h1 : (v₁ :: rest).find? fun v => evalHermBilinMat ops frob hMat v v != ops.zero with _ | wQ
          · have hdiag0 : ∀ v ∈ v₁ :: rest, B (fun k => ρ (v k)) (fun k => ρ (v k)) = 0 := fun v hv => by
              have hb := List.find?_eq_none.1 h1 v hv
              simp only [bne_iff_ne, ne_eq, Bool.not_eq_true, not_not] at hb
              rw [← hevalB, hb]; exact map_zero eF
            have hex_v2 : ∃ v₂ ∈ rest, B (fun k => ρ (v₁ k)) (fun k => ρ (v₂ k)) ≠ 0 := by
              by_contra hnone; push Not at hnone
              have hW_orth : ∀ u ∈ W, B (fun k => ρ (v₁ k)) u = 0 := fun u hu => by
                refine Submodule.span_induction (p := fun x _ => B (fun k => ρ (v₁ k)) x = 0) ?_
                  (hB_zero_r _)
                  (fun x y _ _ hx hy => by rw [hB_add_r, hx, hy, add_zero])
                  (fun c x _ hx => by rw [hB_smul_r, hx, mul_zero]) hu
                rintro _ ⟨⟨idx, hidx⟩, rfl⟩
                cases idx with
                | zero => exact hdiag0 v₁ List.mem_cons_self
                | succ m => exact hnone _ (List.getElem_mem (by simpa using hidx))
              exact hv1_nz (hW_nd _ hv1_mem hW_orth)
            obtain ⟨v₂, hv2_mem, hv12_ne⟩ := hex_v2
            have hfind_v2 : ∃ v₂' ∈ rest,
                (rest.find? fun v₂ => evalHermBilinMat ops frob hMat v₁ v₂ != ops.zero) = some v₂' := by
              have hok : (evalHermBilinMat ops frob hMat v₁ v₂ != ops.zero) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro h0; apply hv12_ne; rw [← hevalB, h0]; exact map_zero eF
              rcases hres : rest.find? fun v₂ => evalHermBilinMat ops frob hMat v₁ v₂ != ops.zero with _ | v₂'
              · exfalso; exact List.find?_eq_none.1 hres v₂ hv2_mem hok
              · exact ⟨v₂', List.mem_of_find?_eq_some hres, rfl⟩
            obtain ⟨v₂', hv2'_mem, hfind_v2_eq⟩ := hfind_v2
            have hpred2 := List.find?_some
              (p := fun v₂ => evalHermBilinMat ops frob hMat v₁ v₂ != ops.zero) hfind_v2_eq
            have hβ_ne : B (fun k => ρ (v₁ k)) (fun k => ρ (v₂' k)) ≠ 0 := by
              intro h0
              have hb0 : evalHermBilinMat ops frob hMat v₁ v₂' = ops.zero :=
                congrArg FFCarrier.val (eF.injective ((hevalB v₁ v₂').trans (h0.trans (map_zero eF).symm)))
              simp [hb0] at hpred2
            obtain ⟨x0, hx0⟩ := hex_x0
            let β := B (fun k => ρ (v₁ k)) (fun k => ρ (v₂' k))
            let cK : K := x0 * β⁻¹
            let cF : Fin q := (eF.symm cK).val
            let w0 := ffVecAdd ops v₁ (ffVecSmul ops cF v₂')
            have hw0_K : (fun k => ρ (w0 k)) = (fun k => ρ (v₁ k)) + cK • (fun k => ρ (v₂' k)) := by
              ext k; simp only [w0, ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF, eF.apply_symm_apply]
            have hw0_diag : B (fun k => ρ (w0 k)) (fun k => ρ (w0 k)) ≠ 0 := by
              rw [hw0_K, hB_add_l, hB_add_r, hB_add_r, hB_smul_l, hB_smul_r, hB_smul_r, hB_smul_l]
              have h11 : B (fun k => ρ (v₁ k)) (fun k => ρ (v₁ k)) = 0 := hdiag0 v₁ List.mem_cons_self
              have h22 : B (fun k => ρ (v₂' k)) (fun k => ρ (v₂' k)) = 0 := hdiag0 v₂' (List.mem_cons_of_mem _ hv2'_mem)
              have h21 : B (fun k => ρ (v₂' k)) (fun k => ρ (v₁ k)) = σ β := hB_symm _ _
              rw [h11, h22, h21, zero_add, mul_zero, mul_zero, add_zero]
              change cK * β + σ cK * σ β ≠ 0
              rw [← RingEquiv.map_mul, show cK * β = x0 by dsimp [cK]; rw [mul_assoc, inv_mul_cancel₀ hβ_ne, mul_one]]
              exact hx0
            let cands := (List.finRange q).map fun c => ffVecAdd ops v₁ (ffVecSmul ops c v₂')
            have hfind_w0 : ∃ wQ ∈ cands,
                cands.find? (fun w => evalHermBilinMat ops frob hMat w w != ops.zero) = some wQ := by
              have hw0_in : w0 ∈ cands := List.mem_map.2 ⟨cF, List.mem_finRange cF, rfl⟩
              have hok : (evalHermBilinMat ops frob hMat w0 w0 != ops.zero) = true := by
                simp only [bne_iff_ne, ne_eq]
                intro h0; apply hw0_diag; rw [← hevalB, h0]; exact map_zero eF
              rcases hres : cands.find? (fun w => evalHermBilinMat ops frob hMat w w != ops.zero) with _ | wQ
              · exfalso; exact List.find?_eq_none.1 hres w0 hw0_in hok
              · exact ⟨wQ, List.mem_of_find?_eq_some hres, rfl⟩
            obtain ⟨wQ, hwQ_mem, hwQ_find⟩ := hfind_w0
            obtain ⟨cQ, _, rfl⟩ := List.mem_map.1 hwQ_mem
            have hpredQ := List.find?_some
              (p := fun w => evalHermBilinMat ops frob hMat w w != ops.zero) hwQ_find
            have hwQ_diag : B (fun k => ρ ((ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) k))
                (fun k => ρ ((ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) k)) ≠ 0 := by
              intro h0
              have hb0 : evalHermBilinMat ops frob hMat (ffVecAdd ops v₁ (ffVecSmul ops cQ v₂'))
                  (ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) = ops.zero :=
                congrArg FFCarrier.val (eF.injective ((hevalB _ _).trans (h0.trans (map_zero eF).symm)))
              simp [hb0] at hpredQ
            have hv2'_W : (fun k => ρ (v₂' k)) ∈ W := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv2'_mem
              exact Submodule.subset_span ⟨⟨j + 1, by simpa using Nat.succ_lt_succ hj⟩, rfl⟩
            have hwQ_W : (fun k => ρ ((ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) k)) ∈ W := by
              have heq : (fun k => ρ ((ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) k)) =
                  (fun k => ρ (v₁ k)) + ρ cQ • (fun k => ρ (v₂' k)) := by
                ext k; simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF]
              rw [heq]; exact W.add_mem hv1_mem (W.smul_mem _ hv2'_W)
            have hwQ_nz : (fun k => ρ ((ffVecAdd ops v₁ (ffVecSmul ops cQ v₂')) k)) ≠ 0 := fun h0 => by
              rw [h0, hB_zero_l] at hwQ_diag; exact hwQ_diag rfl
            refine ⟨_, hwQ_W, hwQ_nz, hwQ_diag, ffVecAdd ops v₁ (ffVecSmul ops cQ v₂'), rfl, ?_⟩
            unfold findHermNonIso?
            rw [h1]; dsimp only
            rw [hfind_v2_eq]; dsimp only
            exact hwQ_find
          · have hpred := List.find?_some
              (p := fun v => evalHermBilinMat ops frob hMat v v != ops.zero) h1
            have hwQ_mem := List.mem_of_find?_eq_some h1
            have hwQ_diag : B (fun k => ρ (wQ k)) (fun k => ρ (wQ k)) ≠ 0 := by
              intro h0
              have hb0 : evalHermBilinMat ops frob hMat wQ wQ = ops.zero :=
                congrArg FFCarrier.val (eF.injective ((hevalB wQ wQ).trans (h0.trans (map_zero eF).symm)))
              simp [hb0] at hpred
            have hwQ_W : (fun k => ρ (wQ k)) ∈ W := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwQ_mem
              exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
            have hwQ_nz : (fun k => ρ (wQ k)) ≠ 0 := fun h0 => by
              rw [h0, hB_zero_l] at hwQ_diag; exact hwQ_diag rfl
            refine ⟨_, hwQ_W, hwQ_nz, hwQ_diag, wQ, rfl, ?_⟩
            unfold findHermNonIso?; rw [h1]
        obtain ⟨wK, hwK_W, hwK_nz, hwK_diag, wQ, hwK_eq, hfind_w⟩ := hfind_w
        let bww := evalHermBilinMat ops frob hMat wQ wQ
        have hbww_ne : bww ≠ ops.zero := fun h0 => by
          apply hwK_diag; rw [hwK_eq, ← hevalB]; dsimp only [bww] at h0; rw [h0]; exact map_zero eF
        have hinv_fix : σ (ρ (ops.inv bww)) = ρ (ops.inv bww) := by
          have hinv := inv_eF_eq hOps eF hbww_ne
          have hb_fix : σ (ρ bww) = ρ bww := by
            dsimp only [bww]; rw [hevalB, ← hwK_eq, ← hB_symm wK wK]
          change σ (eF ⟨ops.inv bww⟩) = eF ⟨ops.inv bww⟩
          rw [hinv, map_inv₀]; exact congrArg Inv.inv hb_fix
        obtain ⟨α, hα_eq, hα_norm⟩ := ffUnitNormPreimg?_spec hf1 hq hOps eF σ hσ_inv hσ_ne frob hσρ
          (ops.inv bww) hinv_fix
        let e := ffVecSmul ops α wQ
        let eK : Fin d → K := fun k => ρ (e k)
        have heK_eq : eK = ρ α • wK := by
          ext k; simp only [eK, e, hwK_eq, ρ, Pi.smul_apply, smul_eq_mul]
          rw [ffVecSmul_eq hOps eF]
        have heK_mem : eK ∈ W := heK_eq ▸ W.smul_mem _ hwK_W
        have hBee : B eK eK = 1 := by
          rw [heK_eq, hB_smul_l, hB_smul_r, hwK_eq, ← hevalB]
          have h1 : σ (ρ α) * (ρ α * ρ bww) = (ρ α * σ (ρ α)) * ρ bww := by ring
          rw [h1, hα_norm]
          change eF ⟨ops.inv bww⟩ * eF ⟨bww⟩ = 1
          rw [inv_eF_eq hOps eF hbww_ne]
          have hbK : eF ⟨bww⟩ ≠ 0 := fun h0 => hwK_diag (by rw [hwK_eq, ← hevalB]; exact h0)
          exact inv_mul_cancel₀ hbK
        let proj := (v₁ :: rest).map fun u =>
          let c := evalHermBilinMat ops frob hMat e u
          ffVecSub ops u (ffVecSmul ops c e)
        let projV : Fin proj.length → (Fin d → K) := fun i k => ρ ((proj[i.1]'i.2) k)
        have hproj_mem_W : ∀ i : Fin proj.length, projV i ∈ W := fun i => by
          have hj : i.1 < (v₁ :: rest).length := by simpa [proj] using i.2
          have huW : (fun k => ρ (((v₁ :: rest)[i.1]'hj) k)) ∈ W :=
            Submodule.subset_span ⟨⟨i.1, hj⟩, rfl⟩
          have heq_vec : projV i = (fun k => ρ (((v₁ :: rest)[i.1]'hj) k)) -
              B eK (fun k => ρ (((v₁ :: rest)[i.1]'hj) k)) • eK := by
            ext k; simp only [projV, proj, List.getElem_map]
            change eF ⟨ffVecSub _ _ _ k⟩ = _
            rw [ffVecSub_eq hOps eF, ffVecSmul_eq hOps eF]
            change ρ _ - ρ (evalHermBilinMat _ _ _ e _) * ρ (e k) = _
            rw [hevalB]; rfl
          rw [heq_vec]
          exact W.sub_mem huW (W.smul_mem _ heK_mem)
        have hproj_orth : ∀ i : Fin proj.length, B eK (projV i) = 0 := fun i => by
          have hj : i.1 < (v₁ :: rest).length := by simpa [proj] using i.2
          have hu_eq : projV i = (fun k => ρ (((v₁ :: rest)[i.1]'hj) k)) -
              B eK (fun k => ρ (((v₁ :: rest)[i.1]'hj) k)) • eK := by
            ext k; simp only [projV, proj, List.getElem_map]
            change eF ⟨ffVecSub _ _ _ k⟩ = _
            rw [ffVecSub_eq hOps eF, ffVecSmul_eq hOps eF]
            change ρ _ - ρ (evalHermBilinMat _ _ _ e _) * ρ (e k) = _
            rw [hevalB]; rfl
          rw [hu_eq, hB_sub_r, hB_smul_r, hBee, mul_one, sub_self]
        let W' : Submodule K (Fin d → K) :=
          { carrier := {w | w ∈ W ∧ B eK w = 0}
            add_mem' := fun ⟨hx, hx1⟩ ⟨hy, hy1⟩ =>
              ⟨W.add_mem hx hy, by rw [hB_add_r, hx1, hy1, add_zero]⟩
            zero_mem' := ⟨W.zero_mem, hB_zero_r eK⟩
            smul_mem' := fun c _ ⟨hx, hx1⟩ =>
              ⟨W.smul_mem c hx, by rw [hB_smul_r, hx1, mul_zero]⟩ }
        have hspan_proj_eq : Submodule.span K (Set.range projV) = W' := by
          refine le_antisymm ?_ ?_
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨hproj_mem_W i, hproj_orth i⟩
          · intro w ⟨hwW, hwe⟩
            rw [Submodule.mem_span_range_iff_exists_fun] at hwW
            obtain ⟨c, hc⟩ := hwW
            let pSum := ∑ j : Fin (v₁ :: rest).length,
              c j • projV ⟨j.1, by simpa [proj] using j.2⟩
            have hpSum_orth : B eK pSum = 0 := by
              have : ∀ (s : Finset (Fin (v₁ :: rest).length))
                  (g : Fin (v₁ :: rest).length → Fin d → K),
                  (∀ j ∈ s, B eK (g j) = 0) → B eK (∑ j ∈ s, g j) = 0 := by
                intro s g hg; induction s using Finset.induction_on with
                | empty => simp [hB_zero_r]
                | @insert a s ha ihs =>
                  rw [Finset.sum_insert ha, hB_add_r,
                    hg a (Finset.mem_insert_self a s),
                    ihs (fun j hj => hg j (Finset.mem_insert_of_mem hj)), zero_add]
              exact this Finset.univ _ fun j _ => by
                rw [hB_smul_r, hproj_orth _, mul_zero]
            have hw_sub : ∃ c₁ : K, w - pSum = c₁ • eK := by
              have hdiff : ∀ j : Fin (v₁ :: rest).length,
                  (fun k => ρ (((v₁ :: rest)[j.1]'j.2) k)) -
                    projV ⟨j.1, by simpa [proj] using j.2⟩ =
                  B eK (fun k => ρ (((v₁ :: rest)[j.1]'j.2) k)) • eK := fun j => by
                ext k; simp only [projV, proj, List.getElem_map, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
                change ρ ((v₁ :: rest)[j.1] k) - eF ⟨ffVecSub _ _ _ k⟩ = _
                rw [ffVecSub_eq hOps eF, ffVecSmul_eq hOps eF]
                change ρ ((v₁ :: rest)[j.1] k) - (ρ ((v₁ :: rest)[j.1] k) -
                  ρ (evalHermBilinMat _ _ _ e _) * ρ (e k)) = _
                rw [hevalB]; change _ = B eK _ * eK k; ring
              refine ⟨∑ j : Fin (v₁ :: rest).length,
                c j * B eK (fun k => ρ (((v₁ :: rest)[j.1]'j.2) k)), ?_⟩
              calc w - pSum
                  = ∑ j : Fin (v₁ :: rest).length, c j •
                      ((fun k => ρ (((v₁ :: rest)[j.1]'j.2) k)) -
                        projV ⟨j.1, by simpa [proj] using j.2⟩) := by
                    rw [← hc, ← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
                _ = (∑ j : Fin (v₁ :: rest).length,
                      c j * B eK (fun k => ρ (((v₁ :: rest)[j.1]'j.2) k))) • eK := by
                    simp_rw [hdiff, smul_smul, ← Finset.sum_smul]
            obtain ⟨c₁, hdiff_eq⟩ := hw_sub
            have hc1 : c₁ = 0 := by
              have h1 := congrArg (B eK) hdiff_eq
              rw [hB_sub_r, hwe, hpSum_orth, sub_self, hB_smul_r, hBee, mul_one] at h1
              exact h1.symm
            rw [hc1, zero_smul, sub_eq_zero] at hdiff_eq
            rw [hdiff_eq]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        have hW_dim : Module.finrank K W = fuel + 1 := by
          rw [finrank_span_eq_card hLI, Fintype.card_fin, hlen]
        have hW'_nd : ∀ u ∈ W', (∀ v ∈ W', B u v = 0) → u = 0 := by
          intro u ⟨huW, hue⟩ hu_orth
          refine hW_nd u huW fun v hvW => ?_
          let v' := v - B eK v • eK
          have hv'_mem : v' ∈ W' := ⟨W.sub_mem hvW (W.smul_mem _ heK_mem), by
            dsimp only [v']; rw [hB_sub_r, hB_smul_r, hBee, mul_one, sub_self]⟩
          have huv' := hu_orth v' hv'_mem
          have hue' : B u eK = 0 := by rw [hB_symm, hue, map_zero]
          dsimp only [v'] at huv'
          rw [hB_sub_r, hB_smul_r, hue', mul_zero, sub_zero] at huv'
          exact huv'
        have hW'_dim : Module.finrank K W' = fuel := by
          let splitMap : W →ₗ[K] K × W' :=
            { toFun := fun ⟨w, hw⟩ =>
                (B eK w, ⟨w - B eK w • eK,
                  ⟨W.sub_mem hw (W.smul_mem _ heK_mem), by
                    rw [hB_sub_r, hB_smul_r, hBee, mul_one, sub_self]⟩⟩)
              map_add' := fun ⟨u, _⟩ ⟨v, _⟩ => Prod.ext (hB_add_r eK u v) (Subtype.ext (by
                change u + v - B eK (u + v) • eK = (u - B eK u • eK) + (v - B eK v • eK)
                rw [hB_add_r, add_smul]; module))
              map_smul' := fun c ⟨u, _⟩ => Prod.ext ((hB_smul_r c eK u).trans (smul_eq_mul c (B eK u)).symm)
                (Subtype.ext (by
                  change c • u - B eK (c • u) • eK = c • (u - B eK u • eK)
                  rw [hB_smul_r, smul_sub, smul_smul])) }
          have hsplit_bij : Function.Bijective splitMap := by
            constructor
            · intro ⟨u, hu⟩ ⟨v, hv⟩ h
              have h1 : B eK u = B eK v := congrArg Prod.fst h
              have h2 : u - B eK u • eK = v - B eK v • eK := congrArg (fun z => z.2.1) h
              exact Subtype.ext (by rw [h1] at h2; linear_combination h2)
            · rintro ⟨a, w', hw', hw'e⟩
              refine ⟨⟨w' + a • eK, W.add_mem hw' (W.smul_mem a heK_mem)⟩, ?_⟩
              apply Prod.ext
              · change B eK (w' + a • eK) = a
                rw [hB_add_r, hw'e, zero_add, hB_smul_r, hBee, mul_one]
              · apply Subtype.ext
                change w' + a • eK - B eK (w' + a • eK) • eK = w'
                rw [hB_add_r, hw'e, zero_add, hB_smul_r, hBee, mul_one]; module
          have hfin_eq := (LinearEquiv.ofBijective splitMap hsplit_bij).finrank_eq
          rw [Module.finrank_prod, Module.finrank_self, hW_dim] at hfin_eq
          omega
        let nextRem := ffBasisExtract ops proj
        have hnext := ffBasisExtract_spec hOps eF proj
        have hnext_span : Submodule.span K (Set.range (fun i : Fin nextRem.length =>
            fun k : Fin d => ρ ((nextRem[i.1]'i.2) k))) = W' := hnext.2.1.trans hspan_proj_eq
        have hnext_len : nextRem.length = fuel := by
          have h1 := finrank_span_eq_card hnext.1
          rw [Fintype.card_fin, hnext_span, hW'_dim] at h1
          exact h1.symm
        have hnext_nd : ∀ u ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
            fun k : Fin d => ρ ((nextRem[i.1]'i.2) k))),
            (∀ v ∈ Submodule.span K (Set.range (fun i : Fin nextRem.length =>
              fun k : Fin d => ρ ((nextRem[i.1]'i.2) k))), B u v = 0) → u = 0 := by
          rw [hnext_span]; exact hW'_nd
        have hrec := ih nextRem hnext_len hnext.1 hnext_nd
        set E' := buildUnitaryBasisLoop ops frob hMat fuel nextRem
        have hloop_eq : buildUnitaryBasisLoop ops frob hMat (fuel + 1) (v₁ :: rest) = e :: E' := by
          unfold buildUnitaryBasisLoop; dsimp only
          rw [hfind_w]; dsimp only
          change (match ffUnitNormPreimg? q ops frob (ops.inv bww) with
            | none => ([] : List (Fin d → Fin q))
            | some α =>
              let e := ffVecSmul ops α wQ
              let proj := (v₁ :: rest).map fun u =>
                let c := evalHermBilinMat ops frob hMat e u
                ffVecSub ops u (ffVecSmul ops c e)
              let nextRem := ffBasisExtract ops proj
              e :: buildUnitaryBasisLoop ops frob hMat fuel nextRem) = e :: E'
          rw [hα_eq]
        rw [hloop_eq]
        have hE'_W' : ∀ i : Fin E'.length, (fun k => ρ ((E'[i.1]'i.2) k)) ∈ W' := fun i => by
          rw [← hnext_span]; exact hrec.2.1 i
        refine ⟨by simp [hrec.1], fun i => ?_, ?_, fun i j => ?_⟩
        · rcases i with ⟨_ | m, hi⟩
          · exact heK_mem
          · exact (hE'_W' ⟨m, Nat.lt_of_succ_lt_succ hi⟩).1
        · rw [Fintype.linearIndependent_iff]; intro c hc i
          let sE := ∑ m : Fin E'.length,
            c ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩ • (fun k => ρ ((E'[m.1]'m.2) k))
          have hsum_split : (∑ m : Fin (e :: E').length,
              c m • (fun k => ρ (((e :: E')[m.1]'m.2) k))) =
              c ⟨0, by simp⟩ • eK + sE := by
            dsimp only [List.length_cons, sE]
            rw [Fin.sum_univ_succ]
            simp only [List.getElem_cons_succ, Fin.val_zero, Fin.val_succ, eK]
            rfl
          rw [hsum_split] at hc
          have hsE_W' : sE ∈ W' :=
            Submodule.sum_mem _ fun m _ => W'.smul_mem _ (hE'_W' m)
          have hc0 : c ⟨0, by simp⟩ = 0 := by
            have h1 := congrArg (B eK) hc
            rw [hB_zero_r, hB_add_r, hsE_W'.2, add_zero, hB_smul_r, hBee, mul_one] at h1
            exact h1
          have hsE0 : sE = 0 := by
            rw [hc0, zero_smul, zero_add] at hc
            exact hc
          have hLI' := Fintype.linearIndependent_iff.1 hrec.2.2.1
            (fun m : Fin E'.length => c ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) hsE0
          rcases i with ⟨_ | m, hi⟩
          · exact hc0
          · exact hLI' ⟨m, Nat.lt_of_succ_lt_succ hi⟩
        · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          match i, j with
          | 0, 0 => exact hBee
          | 0, mj + 1 =>
            have h1 := (hE'_W' ⟨mj, Nat.lt_of_succ_lt_succ hj⟩).2
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            change B eK _ = _
            rw [h1, ite_eq_right_iff.2 (fun h => by simp [Fin.ext_iff] at h)]
          | mi + 1, 0 =>
            have h1 := (hE'_W' ⟨mi, Nat.lt_of_succ_lt_succ hi⟩).2
            let vmi : Fin d → K := fun k => ρ ((E'[mi]'(Nat.lt_of_succ_lt_succ hi)) k)
            have h1' : B vmi eK = 0 := by rw [hB_symm, show B eK vmi = 0 from h1, map_zero]
            dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
            change B vmi eK = _
            rw [h1', ite_eq_right_iff.2 (fun h => by simp [Fin.ext_iff] at h)]
          | mi + 1, mj + 1 =>
            dsimp only [List.getElem_cons_succ]
            have hij := hrec.2.2.2 ⟨mi, Nat.lt_of_succ_lt_succ hi⟩ ⟨mj, Nat.lt_of_succ_lt_succ hj⟩
            dsimp only at hij ⊢; rw [hij]
            have hiff : (⟨mi, Nat.lt_of_succ_lt_succ hi⟩ : Fin E'.length) =
                ⟨mj, Nat.lt_of_succ_lt_succ hj⟩ ↔
                (⟨mi + 1, hi⟩ : Fin (e :: E').length) = ⟨mj + 1, hj⟩ := by
              simp [Fin.ext_iff]
            simp only [hiff]
  have hinit := stdVec_linearIndependent_and_span_top hOps eF (d := d)
  let init := (List.finRange d).map (ffStdVec ops d)
  have hres := hloop d init hinit.1 hinit.2.1 (fun u _ hu =>
    hB_nd u fun v => hu v (by rw [hinit.2.2]; trivial))
  set E := buildUnitaryBasisLoop ops frob hMat d init
  have hElen : E.length = d := hres.1
  have hrank : matRank ops d (E.map Array.ofFn) = d :=
    full_rank_of_indep_list hOps eF E hElen hres.2.2.1
  have hgram : ((List.finRange d).all fun i => (List.finRange d).all fun j =>
      evalHermBilinMat ops frob hMat (E.getD i.1 (fun _ => ops.zero)) (E.getD j.1 (fun _ => ops.zero)) ==
        (if i == j then ops.one else ops.zero)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j
    have h1 : ρ (evalHermBilinMat ops frob hMat (E.getD i.1 (fun _ => ops.zero))
        (E.getD j.1 (fun _ => ops.zero))) = if i = j then 1 else 0 := by
      rw [hevalB, List.getD_eq_getElem _ _ (by omega : i.1 < E.length),
        List.getD_eq_getElem _ _ (by omega : j.1 < E.length)]
      simpa [Fin.ext_iff] using hres.2.2.2 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
    rw [beq_iff_eq]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte] at ⊢ h1
      exact congrArg FFCarrier.val (eF.injective
        (h1.trans ((congrArg eF (show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl)).trans (map_one eF)).symm))
    · have hne : (i == j) = false := beq_false_of_ne hij
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      rw [if_neg hij] at h1
      exact congrArg FFCarrier.val (eF.injective
        (h1.trans ((congrArg eF (show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl)).trans (map_zero eF)).symm))
  have hv_true : verifyUnitaryBasisB ops frob d hMat
      (buildUnitaryBasisLoop ops frob hMat d ((List.finRange d).map (ffStdVec ops d))) = true := by
    change verifyUnitaryBasisB ops frob d hMat E = true
    rw [verifyUnitaryBasisB, Bool.and_eq_true, Bool.and_eq_true, hgram]
    simp only [beq_iff_eq, and_true]
    exact ⟨hElen, hrank⟩
  exact ⟨E, by dsimp only [buildUnitaryBasis?]; exact ite_eq_left_iff.2 fun h => absurd hv_true h⟩

theorem buildUnitaryBasis?_complete {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) (hkind : D.kind = .su) :
    ∃ E : List (Fin D.d → Fin D.q), buildUnitaryBasis? D.ops D.frob D.d D.formMat = some E := by
  have hspec := G.hKindSpec
  rw [hkind] at hspec
  dsimp only at hspec
  rcases hspec with ⟨f, hf, hf1, _, _, σ, hσ_inv, hσ_ne, hσρ, hBherm, hrest⟩
  clear hrest
  revert G σ hσ_inv hσ_ne hσρ hBherm
  rcases D with ⟨kind, p, e, q, q0, d, N_pg, ops, frob, coordPG, linePG, allPerps, formMat, sympG5?⟩
  dsimp only at hf
  subst hf
  intro G σ hσ_inv hσ_ne hσρ hBherm
  letI : Fact p.Prime := G.hp
  exact buildUnitaryBasis?_complete_aux hf1 G.hq G.hOps G.eF frob formMat σ hσ_inv hσ_ne hσρ hBherm

/-! ## 3. Quadratic form helpers and `findSingularInSpan3?_spec` -/

theorem polar_self_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : V) :
    QuadraticMap.polarBilin Q v v = 2 * Q v := by
  have h1 : Q (v + v) = Q v + Q v + QuadraticMap.polarBilin Q v v := QuadraticMap.map_add Q v v
  have h2 : Q (v + v) = (2 * 2) * Q v := by
    rw [← two_smul K v, QuadraticMap.map_smul, smul_eq_mul]
  linear_combination h2 - h1

theorem quad_sub_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (u v : V) (c : K) :
    Q (u - c • v) = Q u - c * QuadraticMap.polarBilin Q u v + (c * c) * Q v := by
  rw [sub_eq_add_neg, QuadraticMap.map_add Q, ← neg_smul, QuadraticMap.map_smul, smul_eq_mul]
  have hp : QuadraticMap.polar Q u ((-c) • v) = (-c) * QuadraticMap.polarBilin Q u v := by
    change QuadraticMap.polarBilin Q u ((-c) • v) = (-c) * QuadraticMap.polarBilin Q u v
    rw [LinearMap.map_smul, smul_eq_mul]
  rw [hp]; ring

theorem findSingularInSpan3?_spec {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (qMat : Fin d → Fin d → Fin q) (rem : List (Fin d → Fin q))
    (hLI : let _ : Field (FFCarrier q ops) := ops.toField hOps
      let K := GaloisField p fDeg
      LinearIndependent K (fun i : Fin rem.length => fun k : Fin d => eF ⟨(rem[i.1]'i.2) k⟩)) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let K := GaloisField p fDeg
    let ρ : Fin q → K := fun x => eF ⟨x⟩
    let Q := quadFormOfMat ρ qMat
    let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin d => ρ ((rem[i.1]'i.2) k)))
    (∀ e, findSingularInSpan3? ops qMat rem = some e →
      (fun k => ρ (e k)) ∈ W ∧ (fun k => ρ (e k)) ≠ 0 ∧ Q (fun k => ρ (e k)) = 0) ∧
    (3 ≤ rem.length → ∃ e, findSingularInSpan3? ops qMat rem = some e) ∧
    (rem.length = 2 → findSingularInSpan3? ops qMat rem = none →
      ∀ v ∈ W, Q v = 0 → v = 0) := by
  classical
  letI : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  let ρ : Fin q → K := fun x => eF ⟨x⟩
  let Q := quadFormOfMat ρ qMat
  let W := Submodule.span K (Set.range (fun i : Fin rem.length => fun k : Fin d => ρ ((rem[i.1]'i.2) k)))
  have hevalQ : ∀ u : Fin d → Fin q, ρ (evalQuadMat ops d qMat u) = Q (fun k => ρ (u k)) :=
    evalQuadMat_eq hOps eF qMat
  have hq0_iff : ∀ u : Fin d → Fin q, (evalQuadMat ops d qMat u == ops.zero) = true ↔
      Q (fun k => ρ (u k)) = 0 := fun u => by
    rw [beq_iff_eq, ← hevalQ u]
    exact ⟨fun h => by rw [h]; exact map_zero eF,
      fun h => congrArg FFCarrier.val (eF.injective (h.trans (map_zero eF).symm))⟩
  have hmem_nz : ∀ i : Fin rem.length, (fun k => ρ ((rem[i.1]'i.2) k)) ≠ 0 := fun i h0 => by
    let c0 : Fin rem.length → K := Pi.single i 1
    have hLI' := Fintype.linearIndependent_iff.1 hLI c0 (by
      ext k; rw [Finset.sum_apply]
      have hsum : (∑ j : Fin rem.length, (c0 j • fun k => ρ ((rem[j.1]'j.2) k)) k) =
          ρ ((rem[i.1]'i.2) k) := by
        rw [Finset.sum_eq_single i]
        · simp [c0]
        · intro j _ hj; simp only [c0]; rw [Pi.single_eq_of_ne hj, zero_smul, Pi.zero_apply]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum, congrFun h0 k]) i
    simp [c0] at hLI'
  have hcomb2_nz : ∀ i j : Fin rem.length, i ≠ j → ∀ c : K,
      (fun k => ρ ((rem[i.1]'i.2) k)) + c • (fun k => ρ ((rem[j.1]'j.2) k)) ≠ 0 := fun i j hij c h0 => by
    let c0 : Fin rem.length → K := fun l => if l = i then 1 else if l = j then c else 0
    have hLI' := Fintype.linearIndependent_iff.1 hLI c0 (by
      have hsum_ij : (∑ l : Fin rem.length, c0 l • fun k => ρ ((rem[l.1]'l.2) k)) =
          c0 i • (fun k => ρ ((rem[i.1]'i.2) k)) + c0 j • (fun k => ρ ((rem[j.1]'j.2) k)) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin rem.length)))
          (fun l _ hl => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            simp [c0, hl.1, hl.2])]
        exact Finset.sum_pair hij
      rw [hsum_ij]; simp only [c0, ↓reduceIte, one_smul, hij.symm]; exact h0) i
    simp [c0] at hLI'
  have hcomb3_nz : ∀ i j l : Fin rem.length, i ≠ j → i ≠ l → j ≠ l → ∀ c₁ c₂ : K,
      (fun k => ρ ((rem[i.1]'i.2) k)) + c₁ • (fun k => ρ ((rem[j.1]'j.2) k)) +
        c₂ • (fun k => ρ ((rem[l.1]'l.2) k)) ≠ 0 := fun i j l hij hil hjl c₁ c₂ h0 => by
    let c0 : Fin rem.length → K := fun m =>
      if m = i then 1 else if m = j then c₁ else if m = l then c₂ else 0
    have hLI' := Fintype.linearIndependent_iff.1 hLI c0 (by
      have hsum_ij : (∑ m ∈ ({i, j, l} : Finset (Fin rem.length)),
          c0 m • fun k => ρ ((rem[m.1]'m.2) k)) =
          (fun k => ρ ((rem[i.1]'i.2) k)) + c₁ • (fun k => ρ ((rem[j.1]'j.2) k)) +
            c₂ • (fun k => ρ ((rem[l.1]'l.2) k)) := by
        rw [Finset.sum_insert (by simp [hij, hil]), Finset.sum_insert (by simp [hjl]),
          Finset.sum_singleton]
        simp [c0, hij, hil, hjl, hij.symm, hil.symm, hjl.symm, add_assoc]
      have hsum_univ : (∑ m : Fin rem.length, c0 m • fun k => ρ ((rem[m.1]'m.2) k)) =
          ∑ m ∈ ({i, j, l} : Finset (Fin rem.length)),
            c0 m • fun k => ρ ((rem[m.1]'m.2) k) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        simp [c0, hm.1, hm.2.1, hm.2.2]
      rw [hsum_univ, hsum_ij, h0]) i
    simp [c0] at hLI'
  cases rem with
  | nil =>
    refine ⟨fun e he => by simp [findSingularInSpan3?] at he, fun h3 => by simp at h3, fun h2 => by simp at h2⟩
  | cons u₀ t =>
    cases t with
    | nil =>
      refine ⟨fun e he => ?_, fun h3 => by simp at h3, fun h2 => by simp at h2⟩
      dsimp only [findSingularInSpan3?] at he
      split_ifs at he with hq0
      obtain rfl := Option.some.inj he
      exact ⟨Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩, hmem_nz ⟨0, by simp⟩, (hq0_iff u₀).1 hq0⟩
    | cons u₁ t2 =>
      cases t2 with
      | nil =>
        refine ⟨fun e he => ?_, fun h3 => by simp at h3, fun _ hnone v hv hvQ => ?_⟩
        · dsimp only [findSingularInSpan3?] at he
          split_ifs at he with hq1
          · obtain rfl := Option.some.inj he
            exact ⟨Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩, hmem_nz ⟨1, by simp⟩, (hq0_iff u₁).1 hq1⟩
          · have hv_mem := List.mem_of_find?_eq_some he
            have hv_ok := List.find?_some (p := fun v => evalQuadMat ops d qMat v == ops.zero) he
            obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv_mem
            have heq : (fun k => ρ ((ffVecAdd ops u₀ (ffVecSmul ops c u₁)) k)) =
                (fun k => ρ (u₀ k)) + ρ c • (fun k => ρ (u₁ k)) := by
              ext k; simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF]
            refine ⟨?_, ?_, (hq0_iff _).1 hv_ok⟩
            · rw [heq]
              exact W.add_mem (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
                (W.smul_mem _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩))
            · rw [heq]; exact hcomb2_nz ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp [Fin.ext_iff]) (ρ c)
        · dsimp only [findSingularInSpan3?] at hnone
          split_ifs at hnone with hq1
          have hq1_nz : Q (fun k => ρ (u₁ k)) ≠ 0 := fun h0 =>
            hq1 ((hq0_iff u₁).2 h0)
          have hq_c : ∀ c : K, Q ((fun k => ρ (u₀ k)) + c • (fun k => ρ (u₁ k))) ≠ 0 := fun c h0 => by
            let cF : Fin q := (eF.symm c).val
            have heq : (fun k => ρ ((ffVecAdd ops u₀ (ffVecSmul ops cF u₁)) k)) =
                (fun k => ρ (u₀ k)) + c • (fun k => ρ (u₁ k)) := by
              ext k; simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF, eF.apply_symm_apply]
            have hcand := List.find?_eq_none.1 hnone (ffVecAdd ops u₀ (ffVecSmul ops cF u₁))
              (List.mem_map.2 ⟨cF, List.mem_finRange cF, rfl⟩)
            apply hcand
            rw [hq0_iff, heq]; exact h0
          rw [Submodule.mem_span_range_iff_exists_fun] at hv
          obtain ⟨c, hc⟩ := hv
          have hv_eq : v = c ⟨0, by simp⟩ • (fun k => ρ (u₀ k)) + c ⟨1, by simp⟩ • (fun k => ρ (u₁ k)) := by
            rw [← hc]; dsimp only [List.length_cons, List.length_nil]
            rw [Fin.sum_univ_two]; rfl
          by_cases hc0 : c ⟨0, by simp⟩ = 0
          · rw [hc0, zero_smul, zero_add] at hv_eq
            by_cases hc1 : c ⟨1, by simp⟩ = 0
            · rw [hv_eq, hc1, zero_smul]
            · exfalso; rw [hv_eq, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hvQ
              rcases hvQ with h0 | h0
              · exact hc1 (mul_self_eq_zero.1 h0)
              · exact hq1_nz h0
          · exfalso
            let r := c ⟨1, by simp⟩ / c ⟨0, by simp⟩
            have hv_scaled : v = c ⟨0, by simp⟩ • ((fun k => ρ (u₀ k)) + r • (fun k => ρ (u₁ k))) := by
              rw [hv_eq, smul_add, smul_smul, show c ⟨0, by simp⟩ * r = c ⟨1, by simp⟩ by
                dsimp [r]; exact mul_div_cancel₀ _ hc0]
            rw [hv_scaled, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hvQ
            rcases hvQ with h0 | h0
            · exact hc0 (mul_self_eq_zero.1 h0)
            · exact hq_c r h0
      | cons u₂ rest3 =>
        refine ⟨fun e he => ?_, fun _ => ?_, fun h2 => by simp at h2⟩
        · dsimp only [findSingularInSpan3?] at he
          split_ifs at he with hq2
          · obtain rfl := Option.some.inj he
            exact ⟨Submodule.subset_span ⟨⟨2, by simp⟩, rfl⟩, hmem_nz ⟨2, by simp⟩, (hq0_iff u₂).1 hq2⟩
          · cases hf1 : ((List.finRange q).map fun c => ffVecAdd ops u₁ (ffVecSmul ops c u₂)).find?
                (fun v => evalQuadMat ops d qMat v == ops.zero) with
            | some v =>
              rw [hf1] at he; obtain rfl := Option.some.inj he
              have hv_mem := List.mem_of_find?_eq_some hf1
              have hv_ok := List.find?_some (p := fun v => evalQuadMat ops d qMat v == ops.zero) hf1
              obtain ⟨c, _, rfl⟩ := List.mem_map.1 hv_mem
              have heq : (fun k => ρ ((ffVecAdd ops u₁ (ffVecSmul ops c u₂)) k)) =
                  (fun k => ρ (u₁ k)) + ρ c • (fun k => ρ (u₂ k)) := by
                ext k; simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF]
              refine ⟨?_, ?_, (hq0_iff _).1 hv_ok⟩
              · rw [heq]
                exact W.add_mem (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩)
                  (W.smul_mem _ (Submodule.subset_span ⟨⟨2, by simp⟩, rfl⟩))
              · rw [heq]; exact hcomb2_nz ⟨1, by simp⟩ ⟨2, by simp⟩ (by simp [Fin.ext_iff]) (ρ c)
            | none =>
              rw [hf1] at he
              have hv_mem := List.mem_of_find?_eq_some he
              have hv_ok := List.find?_some (p := fun v => evalQuadMat ops d qMat v == ops.zero) he
              obtain ⟨c₁, _, hv_l2⟩ := List.mem_flatMap.1 hv_mem
              obtain ⟨c₂, _, rfl⟩ := List.mem_map.1 hv_l2
              have heq : (fun k => ρ ((ffVecAdd ops u₀ (ffVecAdd ops (ffVecSmul ops c₁ u₁)
                    (ffVecSmul ops c₂ u₂))) k)) =
                  (fun k => ρ (u₀ k)) + ρ c₁ • (fun k => ρ (u₁ k)) +
                    ρ c₂ • (fun k => ρ (u₂ k)) := by
                ext k; simp only [ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                rw [ffVecAdd_eq hOps eF, ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF,
                  ffVecSmul_eq hOps eF]; ring
              refine ⟨?_, ?_, (hq0_iff _).1 hv_ok⟩
              · rw [heq]
                exact W.add_mem (W.add_mem (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
                  (W.smul_mem _ (Submodule.subset_span ⟨⟨1, by simp⟩, rfl⟩)))
                  (W.smul_mem _ (Submodule.subset_span ⟨⟨2, by simp⟩, rfl⟩))
              · rw [heq]; exact hcomb3_nz ⟨0, by simp⟩ ⟨1, by simp⟩ ⟨2, by simp⟩
                  (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (ρ c₁) (ρ c₂)
        · dsimp only [findSingularInSpan3?]
          by_cases hq2 : (evalQuadMat ops d qMat u₂ == ops.zero) = true
          · exact ⟨u₂, by rw [ite_eq_left_iff.2 fun h => absurd hq2 h]⟩
          · rw [ite_eq_right_iff.2 fun h => absurd h hq2]
            cases hf1 : ((List.finRange q).map fun c => ffVecAdd ops u₁ (ffVecSmul ops c u₂)).find?
                (fun v => evalQuadMat ops d qMat v == ops.zero) with
            | some v => exact ⟨v, rfl⟩
            | none =>
              let e3 : Fin 3 → (Fin d → K) := fun i k =>
                match i with
                | 0 => ρ (u₀ k)
                | 1 => ρ (u₁ k)
                | 2 => ρ (u₂ k)
              have hLI3 : LinearIndependent K e3 := by
                rw [Fintype.linearIndependent_iff]; intro c hc i
                let c' : Fin (u₀ :: u₁ :: u₂ :: rest3).length → K := fun j =>
                  match j.1 with
                  | 0 => c 0
                  | 1 => c 1
                  | 2 => c 2
                  | _ => 0
                have hsum : (∑ j : Fin (u₀ :: u₁ :: u₂ :: rest3).length,
                    c' j • fun k => ρ (((u₀ :: u₁ :: u₂ :: rest3)[j.1]'j.2) k)) =
                    ∑ j : Fin 3, c j • e3 j := by
                  dsimp only [List.length_cons]
                  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_three]
                  have h0 : ∑ x : Fin rest3.length, c' x.succ.succ.succ •
                      (fun k => ρ (((u₀ :: u₁ :: u₂ :: rest3)[x.succ.succ.succ.1]'x.succ.succ.succ.2) k)) = 0 :=
                    Finset.sum_eq_zero fun x _ => by
                      have : c' x.succ.succ.succ = 0 := by
                        dsimp only [c']; simp only [Fin.val_succ]
                      rw [this, zero_smul]
                  rw [h0, add_zero]
                  change c 0 • e3 0 + (c 1 • e3 1 + c 2 • e3 2) = c 0 • e3 0 + c 1 • e3 1 + c 2 • e3 2
                  rw [add_assoc]
                have hLI' := Fintype.linearIndependent_iff.1 hLI c' (hsum.trans hc)
                fin_cases i
                · exact hLI' ⟨0, by simp⟩
                · exact hLI' ⟨1, by simp⟩
                · exact hLI' ⟨2, by simp⟩
              let W3 := Submodule.span K (Set.range e3)
              have hdim3 : 3 ≤ Module.finrank K W3 := by
                rw [finrank_span_eq_card hLI3, Fintype.card_fin]
              obtain ⟨w, hw_nz, hwQ⟩ := exists_ne_zero_quadratic_eq_zero (Q.comp W3.subtype) hdim3
              have hw_W3 : (w : Fin d → K) ∈ W3 := w.2
              rw [Submodule.mem_span_range_iff_exists_fun] at hw_W3
              obtain ⟨c, hc⟩ := hw_W3
              have hwQ' : Q (c 0 • e3 0 + c 1 • e3 1 + c 2 • e3 2) = 0 := by
                have hc' : (w : Fin d → K) = c 0 • e3 0 + c 1 • e3 1 + c 2 • e3 2 := by
                  rw [← hc, Fin.sum_univ_three]
                rw [← hc']; exact hwQ
              have hcnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
                by_contra h0; push Not at h0; apply hw_nz; apply Subtype.ext
                rw [← hc, Fin.sum_univ_three, h0.1, h0.2.1, h0.2.2, zero_smul, zero_smul, zero_smul,
                  add_zero, add_zero]; rfl
              have hc0_ne : c 0 ≠ 0 := by
                intro hc0; rw [hc0, zero_smul, zero_add] at hwQ'
                rcases hcnz with h | hc1 | hc2
                · exact h hc0
                · let r := c 2 / c 1
                  have heq : c 1 • e3 1 + c 2 • e3 2 = c 1 • (e3 1 + r • e3 2) := by
                    rw [smul_add, smul_smul, show c 1 * r = c 2 by dsimp [r]; exact mul_div_cancel₀ _ hc1]
                  rw [heq, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hwQ'
                  have hqr : Q (e3 1 + r • e3 2) = 0 := hwQ'.resolve_left (mul_ne_zero hc1 hc1)
                  let rF : Fin q := (eF.symm r).val
                  have hev_r : (fun k => ρ ((ffVecAdd ops u₁ (ffVecSmul ops rF u₂)) k)) =
                      e3 1 + r • e3 2 := by
                    ext k; simp only [e3, ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                    rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF, eF.apply_symm_apply]
                  exact List.find?_eq_none.1 hf1 _ (List.mem_map.2 ⟨rF, List.mem_finRange rF, rfl⟩)
                    ((hq0_iff _).2 (hev_r ▸ hqr))
                · by_cases hc1 : c 1 = 0
                  · rw [hc1, zero_smul, zero_add, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hwQ'
                    exact hq2 ((hq0_iff u₂).2 (hwQ'.resolve_left (mul_ne_zero hc2 hc2)))
                  · let r := c 2 / c 1
                    have heq : c 1 • e3 1 + c 2 • e3 2 = c 1 • (e3 1 + r • e3 2) := by
                      rw [smul_add, smul_smul, show c 1 * r = c 2 by dsimp [r]; exact mul_div_cancel₀ _ hc1]
                    rw [heq, QuadraticMap.map_smul, smul_eq_mul, mul_eq_zero] at hwQ'
                    have hqr : Q (e3 1 + r • e3 2) = 0 := hwQ'.resolve_left (mul_ne_zero hc1 hc1)
                    let rF : Fin q := (eF.symm r).val
                    have hev_r : (fun k => ρ ((ffVecAdd ops u₁ (ffVecSmul ops rF u₂)) k)) =
                        e3 1 + r • e3 2 := by
                      ext k; simp only [e3, ρ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                      rw [ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF, eF.apply_symm_apply]
                    exact List.find?_eq_none.1 hf1 _ (List.mem_map.2 ⟨rF, List.mem_finRange rF, rfl⟩)
                      ((hq0_iff _).2 (hev_r ▸ hqr))
              let r₁ : Fin q := (eF.symm (c 1 / c 0)).val
              let r₂ : Fin q := (eF.symm (c 2 / c 0)).val
              let v₀ := ffVecAdd ops u₀ (ffVecAdd ops (ffVecSmul ops r₁ u₁) (ffVecSmul ops r₂ u₂))
              have hv0_mem : v₀ ∈ (List.finRange q).flatMap fun c₁ =>
                  (List.finRange q).map fun c₂ =>
                    ffVecAdd ops u₀ (ffVecAdd ops (ffVecSmul ops c₁ u₁) (ffVecSmul ops c₂ u₂)) :=
                List.mem_flatMap.2 ⟨r₁, List.mem_finRange r₁, List.mem_map.2 ⟨r₂, List.mem_finRange r₂, rfl⟩⟩
              have hv0_Q : Q (fun k => ρ (v₀ k)) = 0 := by
                have heq : (fun k => ρ (v₀ k)) = (c 0)⁻¹ • (c 0 • e3 0 + c 1 • e3 1 + c 2 • e3 2) := by
                  ext k; simp only [v₀, e3, ρ, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
                  rw [ffVecAdd_eq hOps eF, ffVecAdd_eq hOps eF, ffVecSmul_eq hOps eF,
                    ffVecSmul_eq hOps eF, eF.apply_symm_apply, eF.apply_symm_apply]
                  field_simp [hc0_ne]
                  ring
                rw [heq, QuadraticMap.map_smul, smul_eq_mul, hwQ', mul_zero]
              rcases hres : ((List.finRange q).flatMap fun c₁ => (List.finRange q).map fun c₂ =>
                  ffVecAdd ops u₀ (ffVecAdd ops (ffVecSmul ops c₁ u₁) (ffVecSmul ops c₂ u₂))).find?
                  (fun v => evalQuadMat ops d qMat v == ops.zero) with _ | v
              · exfalso; exact List.find?_eq_none.1 hres v₀ hv0_mem ((hq0_iff v₀).2 hv0_Q)
              · exact ⟨v, rfl⟩

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

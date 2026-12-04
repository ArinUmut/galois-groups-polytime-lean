import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.FrobQuadInv
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexEnum

/-!
# Family `F2.L`: Theorem 23.6 `m`-Simplex Invariance, LTE Coprimality, and SLP Measure (`SimplexInv`)

Proves the algebraic core of Theorem 23.6 for prime-power divisors `m = ℓ^r || gcd(d, q - 1)` (`m ≥ 3`):
1. `card_simplices_containing_pt`: every `P ∈ PG(d - 1, q)` lies in the same number `N₁` of
   unordered `m`-simplices, satisfying `(m - 1)! * N₁ = q^{m(m-1)/2} ∏_{i=1}^{m-1} [d - i]_q`.
2. `lte_val_qBinom_one` & `coprime_N1_m`: elementary LTE showing `v_ℓ([t]_q) = v_ℓ(t)` and
   `Nat.Coprime N₁ m`.
3. `diagGenPerm_spec`: `diagGenPerm S hM prim` realizes `[diag(prim, 1, …, 1)]`.
4. `slpMeasure_simplexP1SLP_le`: explicit polynomial bound on `slpMeasure (simplexP1SLP ...)`.
5. `simplexCyc_pgl_semiinv` & `simplexCyc_frob_perm` & `simplexP1_nm_inv`:
   `PGL` semi-invariance with character `θ(det L)^{N₁}` (via `phiGL_eq_det`), coordinate Frobenius
   invariance (via `G.hcvec_norm`), and full `N_m = K_m ⋊ ⟨φ⟩`-invariance of `simplexP1SLP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section SimplexInvCore

/-! ## 1. Strictly sorted list uniqueness and simplex incidence count `N₁` -/

/-- Two strictly increasing lists with the same membership are equal. -/
lemma list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], a :: _, _, _, hmem => absurd ((hmem a).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).1 List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, hp1, hp2, hmem => by
    rw [List.pairwise_cons] at hp1 hp2
    have ha_in : a ∈ b :: t₂ := (hmem a).1 List.mem_cons_self
    have hb_in : b ∈ a :: t₁ := (hmem b).2 List.mem_cons_self
    have hab : a = b := by
      rcases List.mem_cons.1 ha_in with rfl | ha2
      · rfl
      · rcases List.mem_cons.1 hb_in with rfl | hb1
        · rfl
        · exact absurd (lt_trans (hp2.1 a ha2) (hp1.1 b hb1)) (lt_irrefl b)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt_of_mem_iff hp1.2 hp2.2 fun x => ?_
    have h1 := hmem x
    simp only [List.mem_cons] at h1
    constructor
    · intro hx1
      rcases h1.1 (Or.inr hx1) with rfl | hx2
      · exact absurd (hp1.1 x hx1) (lt_irrefl x)
      · exact hx2
    · intro hx2
      rcases h1.2 (Or.inr hx2) with rfl | hx1
      · exact absurd (hp2.1 x hx2) (lt_irrefl x)
      · exact hx1

/-- Number of unordered `m`-simplices containing a fixed point `P₀ ∈ PG(d - 1, q)` is
`N_1 = q^{m(m-1)/2} (∏_{i=1}^{m-1} [d - i]_q) / (m - 1)!`, independent of `P₀`. -/
theorem card_simplices_containing_pt {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} (G : VerifiedProjGeom n Lb S) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ S.d) :
    ∃ N₁ : ℕ,
      (∀ P : Fin M, ((enumSimplices S m).filter fun C => decide (P ∈ C)).length = N₁) ∧
      (m - 1).factorial * N₁ = (S.q ^ ((m - 1) * m / 2)) * ∏ i ∈ Finset.Ico 1 m, qBinom S.q (S.d - i) 1 := by
  classical
  have := G.hp
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  let OrdSimp (P : Fin M) :=
    { t : Fin (m - 1) → Fin M //
      LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j))) }
  have hord_card : ∀ (r : ℕ) (hr : r ≤ S.d) (P : Fin M),
      Fintype.card { t : Fin (r - 1) → Fin M //
        LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j))) } =
        if r = 0 then 1 else ∏ i ∈ Finset.Ico 1 r, (qBinom S.q S.d 1 - qBinom S.q i 1) := by
    intro r
    induction r with
    | zero => intro _ P; simp [G.hcvec_ne P]
    | succ r ih =>
      intro hr P
      cases r with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.Ico_self, Finset.prod_empty]
        refine Fintype.card_eq_one_iff.2 ⟨⟨Fin.elim0, ?_⟩, fun ⟨t, _⟩ => Subtype.ext (funext fun i => i.elim0)⟩
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.2; omega)
        subst hi0
        have hc' : c ⟨0, by omega⟩ • (fun j => G.eK (S.cvec P j)) = 0 := by
          have : ∑ x : Fin (0 + 1 - 1 + 1), c x •
              Fin.cases (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (Fin.elim0 k) j)) x =
              c ⟨0, by omega⟩ • (fun j => G.eK (S.cvec P j)) := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · rfl
            · intro b _ hb; exact absurd (Fin.ext (by have := b.2; omega)) hb
            · intro h; exact absurd (Finset.mem_univ _) h
          exact this.symm.trans hc
        exact (smul_eq_zero.1 hc').resolve_right (G.hcvec_ne P)
      | succ r =>
        let Pref := { t : Fin r → Fin M //
          LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j))) }
        let Ext (t : Pref) :=
          { x : Fin M // (fun j => G.eK (S.cvec x j)) ∉
            Submodule.span K (Set.range (Fin.cases (fun j => G.eK (S.cvec P j))
              (fun i j => G.eK (S.cvec (t.1 i) j)))) }
        have hfiber_card : ∀ t : Pref, Fintype.card (Ext t) = qBinom S.q S.d 1 - qBinom S.q (r + 1) 1 := by
          intro t
          let W := Submodule.span K (Set.range (Fin.cases (fun j => G.eK (S.cvec P j))
            (fun i j => G.eK (S.cvec (t.1 i) j))))
          have hdimW : Module.finrank K W = r + 1 := by
            rw [finrank_span_eq_card t.2, Fintype.card_fin]
          have hmemW : ∀ x : Fin M, (fun j => G.eK (S.cvec x j)) ∈ W ↔ G.ι x ∈ ptFinset W := fun x => by
            rw [G.hι_mk x, mk_mem_ptFinset W (G.hcvec_ne x)]
          have hcard_in : (Finset.univ.filter fun x : Fin M => (fun j => G.eK (S.cvec x j)) ∈ W).card =
              qBinom S.q (r + 1) 1 := by
            have hbij : (Finset.univ.filter fun x : Fin M => (fun j => G.eK (S.cvec x j)) ∈ W).card =
                (ptFinset W).card := by
              refine Finset.card_bij (fun x _ => G.ι x) (fun x hx => (hmemW x).1 (Finset.mem_filter.1 hx).2)
                (fun _ _ _ _ h => G.ι.injective h)
                (fun p hp => ⟨G.ι.symm p, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  (hmemW _).2 (by simpa using hp)⟩, G.ι.apply_symm_apply p⟩)
            rw [hbij, card_ptFinset_eq_qBinom, hcardK, hdimW]
          have htot : (Finset.univ.filter fun x : Fin M => (fun j => G.eK (S.cvec x j)) ∈ W).card +
              (Finset.univ.filter fun x : Fin M => (fun j => G.eK (S.cvec x j)) ∉ W).card = M := by
            rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
          have hExt : Fintype.card (Ext t) =
              (Finset.univ.filter fun x : Fin M => (fun j => G.eK (S.cvec x j)) ∉ W).card := by
            rw [Fintype.card_subtype]
          rw [hExt, ← G.hM_eq]; omega
        let eSplit : { t : Fin (r + 1) → Fin M //
            LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j))) } ≃
            Σ t : Pref, Ext t :=
          { toFun := fun ⟨t, ht⟩ =>
              let t' : Fin r → Fin M := fun i => t i.castSucc
              have ht' : LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j))
                  (fun i j => G.eK (S.cvec (t' i) j))) := by
                convert ht.comp Fin.castSucc (Fin.castSucc_injective (r + 1)) using 1
                ext i j; cases i using Fin.cases <;> rfl
              ⟨⟨t', ht'⟩, ⟨t (Fin.last r), fun hmem => by
                obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
                let c : Fin (r + 2) → K := fun i =>
                  if hi : i.1 < r + 1 then l ⟨i.1, hi⟩ else -1
                have hsum0 : ∑ i : Fin (r + 2), c i •
                    (Fin.cases (motive := fun _ => Fin S.d → K)
                      (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) i) = 0 := by
                  rw [Fin.sum_univ_castSucc]
                  have h1 : c (Fin.last (r + 1)) • (Fin.cases (motive := fun _ => Fin S.d → K)
                      (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) (Fin.last (r + 1))) =
                      -(fun j => G.eK (S.cvec (t (Fin.last r)) j)) := by
                    simp [c, Fin.last]
                  have hc_cast : ∀ i : Fin (r + 1), c i.castSucc = l i := fun i => by
                    simp only [c, Fin.val_castSucc, dite_eq_left i.2]
                  have h2 : ∑ i : Fin (r + 1), c i.castSucc •
                      (Fin.cases (motive := fun _ => Fin S.d → K)
                        (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) i.castSucc) =
                      fun j => G.eK (S.cvec (t (Fin.last r)) j) := by
                    simpa [hc_cast, t', show ∀ i : Fin (r + 1), (Fin.cases (motive := fun _ => Fin S.d → K)
                        (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) i.castSucc) =
                        Fin.cases (motive := fun _ => Fin S.d → K)
                          (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t' k) j)) i from
                          fun i => by cases i using Fin.cases <;> rfl] using hl
                  rw [h1, h2, add_neg_cancel]
                have := Fintype.linearIndependent_iff.1 ht c hsum0 (Fin.last (r + 1))
                simp [c] at this⟩⟩
            invFun := fun ⟨⟨t', ht'⟩, ⟨x, hx⟩⟩ =>
              let t'' : Fin (r + 1) → Fin M := Fin.snoc t' x
              ⟨t'', by
                rw [Fintype.linearIndependent_iff]; intro c hc
                rw [Fin.sum_univ_castSucc] at hc
                have hclast : c (Fin.last (r + 1)) = 0 := by
                  by_contra hne; apply hx
                  have hsum_in : ∑ i : Fin (r + 1), c i.castSucc •
                      (Fin.cases (motive := fun _ => Fin S.d → K)
                        (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t'' k) j)) i.castSucc) ∈
                      Submodule.span K (Set.range (Fin.cases (motive := fun _ => Fin S.d → K)
                        (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t' k) j)))) :=
                    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by
                      cases i using Fin.cases with
                      | zero => rfl
                      | succ j => simp [t'']⟩)
                  have hx_eq : (fun j => G.eK (S.cvec x j)) = (c (Fin.last (r + 1)))⁻¹ •
                      -(∑ i : Fin (r + 1), c i.castSucc •
                        (Fin.cases (motive := fun _ => Fin S.d → K)
                          (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t'' k) j)) i.castSucc)) := by
                    have hneg := eq_neg_of_add_eq_zero_right hc
                    have hlast_v : Fin.cases (motive := fun _ => Fin S.d → K)
                        (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t'' k) j)) (Fin.last (r + 1)) =
                        fun j => G.eK (S.cvec x j) := by
                      rw [← Fin.succ_last, Fin.cases_succ]; simp [t'']
                    rw [hlast_v] at hneg; rw [← hneg, inv_smul_smul₀ hne]
                  rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hsum_in)
                rw [hclast, zero_smul, add_zero] at hc
                have h0 := Fintype.linearIndependent_iff.1 ht' (fun i => c i.castSucc) (by
                  convert hc using 1
                  refine Finset.sum_congr rfl fun i _ => by
                    cases i using Fin.cases with
                    | zero => rfl
                    | succ j => simp [t''])
                intro i; cases i using Fin.lastCases with
                | last => exact hclast
                | cast j => exact h0 j⟩
            left_inv := fun ⟨t, _⟩ => Subtype.ext (funext fun i => by cases i using Fin.lastCases <;> simp)
            right_inv := fun ⟨⟨t', ht'⟩, ⟨x, hx⟩⟩ => by
              have h1 : (fun i : Fin r => (Fin.snoc (α := fun _ => Fin M) t' x) i.castSucc) = t' :=
                funext fun i => by simp
              have h2 : (Fin.snoc (α := fun _ => Fin M) t' x) (Fin.last r) = x := by simp
              refine Sigma.ext (Subtype.ext h1) ?_
              exact (Subtype.heq_iff_coe_eq (fun _ => by simp only [Fin.snoc_castSucc])).2 h2 }
        have hih := ih (by omega) P
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hih ⊢
        trans (Fintype.card (Σ t : Pref, Ext t))
        · exact Fintype.card_congr eSplit
        · rw [Fintype.card_sigma]
          simp_rw [hfiber_card]
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            show Fintype.card Pref = ∏ i ∈ Finset.Ico 1 (r + 1), (qBinom S.q S.d 1 - qBinom S.q i 1) from hih,
            Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1)]
  have hcount : ∀ P : Fin M,
      (m - 1).factorial * ((enumSimplices S m).filter fun C => decide (P ∈ C)).length =
        Fintype.card (OrdSimp P) := fun P => by
    let S_filt : Finset (List (Fin M)) := ((enumSimplices S m).filter fun C => decide (P ∈ C)).toFinset
    let UnordP := { C : List (Fin M) // C ∈ S_filt }
    have hcardU : Fintype.card UnordP = ((enumSimplices S m).filter fun C => decide (P ∈ C)).length := by
      have hnd := (enumSimplices_spec G m).1.filter (fun C => decide (P ∈ C))
      rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd]
    have htoOrd_mem : ∀ (t : Fin (m - 1) → Fin M)
        (ht : LinearIndependent K (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j)))),
        Function.Injective (Fin.cases P t) := fun t ht a b hab => by
      by_contra hne
      have h0 := Fintype.linearIndependent_iff.1 ht
        (fun i => if i = a then 1 else if i = b then -1 else 0) (by
          have hsplit := Finset.add_sum_erase Finset.univ (fun i =>
            (if i = a then (1 : K) else if i = b then -1 else 0) •
              Fin.cases (motive := fun _ => Fin S.d → K)
                (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) i)
            (Finset.mem_univ a)
          rw [← hsplit]
          have hsplit2 := Finset.add_sum_erase (Finset.univ.erase a) (fun i =>
            (if i = a then (1 : K) else if i = b then -1 else 0) •
              Fin.cases (motive := fun _ => Fin S.d → K)
                (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) i)
            (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ b⟩)
          rw [← hsplit2]
          rw [Finset.sum_eq_zero (fun i hi => by
            have h1 : i ≠ b := (Finset.mem_erase.1 hi).1
            have h2 : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
            simp [h1, h2]), add_zero]
          have hfv : Fin.cases (motive := fun _ => Fin S.d → K)
                (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) a =
              Fin.cases (motive := fun _ => Fin S.d → K)
                (fun j => G.eK (S.cvec P j)) (fun k j => G.eK (S.cvec (t k) j)) b := by
            cases a using Fin.cases <;> cases b using Fin.cases <;> simp_all
          simp [Ne.symm hne, hfv]) a
      simp at h0
    let invFn : OrdSimp P → Perm (Fin (m - 1)) × UnordP := fun ⟨t, ht⟩ =>
      have hinj_t := htoOrd_mem t ht
      let S_set : Finset (Fin M) := Finset.univ.image (Fin.cases P t)
      let C := S_set.sort (· ≤ ·)
      have hC_card : S_set.card = m := by
        rw [Finset.card_image_of_injective _ hinj_t, Finset.card_univ, Fintype.card_fin]; omega
      have hC_len : C.length = m := by rw [Finset.length_sort, hC_card]
      have hC_nd : C.Nodup := S_set.sort_nodup (· ≤ ·)
      have hC_pw : C.Pairwise (· < ·) :=
        ((S_set.pairwise_sort (· ≤ ·)).and hC_nd).imp fun h => lt_of_le_of_ne h.1 h.2
      have hPC : P ∈ C := (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩)
      have hC_li : LinearIndependent K (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)) := by
        have hex : ∀ i : Fin C.length, ∃ k : Fin (m - 1 + 1), Fin.cases P t k = C.get i := fun i => by
          have hmem : C.get i ∈ S_set := (Finset.mem_sort _).1 (List.get_mem C i)
          obtain ⟨k, _, hk⟩ := Finset.mem_image.1 hmem
          exact ⟨k, hk⟩
        let gIdx : Fin C.length → Fin (m - 1 + 1) := fun i => Classical.choose (hex i)
        have hg_inj : Function.Injective gIdx := fun i₁ i₂ h => by
          have h1 := Classical.choose_spec (hex i₁)
          have h2 := Classical.choose_spec (hex i₂)
          have heq : C.get i₁ = C.get i₂ := h1.symm.trans ((congrArg (Fin.cases P t) h).trans h2)
          exact (List.Nodup.get_inj_iff hC_nd).1 heq
        have hfn : (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)) =
            (Fin.cases (fun j => G.eK (S.cvec P j)) (fun i j => G.eK (S.cvec (t i) j))) ∘ gIdx := by
          funext i j
          have h1 := Classical.choose_spec (hex i)
          dsimp only [Function.comp_def, gIdx]
          cases hg : Classical.choose (hex i) using Fin.cases with
          | zero => rw [hg] at h1; dsimp only [Fin.cases_zero] at h1; rw [← h1]; rfl
          | succ r => rw [hg] at h1; dsimp only [Fin.cases_succ] at h1; rw [← h1]; rfl
        rw [hfn]
        exact ht.comp gIdx hg_inj
      have hC_unord : C ∈ S_filt :=
        List.mem_toFinset.2 (List.mem_filter.2 ⟨(enumSimplices_spec G m).2.2 C |>.2 ⟨hC_len, hC_pw, hC_li⟩,
          decide_eq_true hPC⟩)
      let C' := C.erase P
      have hC'_len : C'.length = m - 1 := by rw [List.length_erase_of_mem hPC, hC_len]
      have ht_mem : ∀ i : Fin (m - 1), t i ∈ C' := fun i => by
        have hne : t i ≠ P := fun heq => by
          have := @hinj_t i.succ 0 (by simpa using heq)
          exact Fin.succ_ne_zero i this
        have hmemC : t i ∈ C := (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
        exact (hC_nd.mem_erase_iff).2 ⟨hne, hmemC⟩
      let fIdx : Fin (m - 1) → Fin (m - 1) := fun i =>
        ⟨(Classical.choose (List.mem_iff_get.1 (ht_mem i))).1, by
          rw [← hC'_len]; exact (Classical.choose (List.mem_iff_get.1 (ht_mem i))).2⟩
      have hf_inj : Function.Injective fIdx := fun i₁ i₂ h => by
        have hv : (Classical.choose (List.mem_iff_get.1 (ht_mem i₁))) =
            (Classical.choose (List.mem_iff_get.1 (ht_mem i₂))) :=
          Fin.ext (congrArg (Fin.val : Fin (m - 1) → ℕ) h)
        have h1 := Classical.choose_spec (List.mem_iff_get.1 (ht_mem i₁))
        have h2 := Classical.choose_spec (List.mem_iff_get.1 (ht_mem i₂))
        have ht_eq : t i₁ = t i₂ := h1.symm.trans ((congrArg C'.get hv).trans h2)
        exact Fin.succ_injective _ (@hinj_t i₁.succ i₂.succ ht_eq)
      let σ : Perm (Fin (m - 1)) :=
        Equiv.ofBijective fIdx ((Fintype.bijective_iff_injective_and_card fIdx).2 ⟨hf_inj, rfl⟩)
      (σ, ⟨C, hC_unord⟩)
    let toFn : (Perm (Fin (m - 1)) × UnordP) → OrdSimp P := fun ⟨σ, ⟨C, hC⟩⟩ =>
      have hC' := List.mem_filter.1 (List.mem_toFinset.1 hC)
      have hspec := (enumSimplices_spec G m).2.2 C |>.1 hC'.1
      have hPC : P ∈ C := of_decide_eq_true hC'.2
      let C' := C.erase P
      have hC'_len : C'.length = m - 1 := by rw [List.length_erase_of_mem hPC, hspec.1]
      have hC'_nd : C.Nodup := hspec.2.1.imp ne_of_lt
      ⟨fun i => C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩, by
        have hP_idx : ∃ i0 : Fin C.length, C.get i0 = P := List.mem_iff_get.1 hPC
        have hC'_mem : ∀ i : Fin (m - 1), C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩ ∈ C := fun i =>
          List.mem_of_mem_erase (List.get_mem _ _)
        let f : Fin (m - 1 + 1) → Fin C.length := Fin.cases (motive := fun _ => Fin C.length)
          (Classical.choose hP_idx)
          (fun i => Classical.choose (List.mem_iff_get.1 (hC'_mem i)))
        have hf_inj : Function.Injective f := by
          intro a b hab
          have hval : ∀ k : Fin (m - 1 + 1), C.get (f k) =
              Fin.cases P (fun i => C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩) k := fun k => by
            cases k using Fin.cases with
            | zero => exact Classical.choose_spec hP_idx
            | succ i => exact Classical.choose_spec (List.mem_iff_get.1 (hC'_mem i))
          have heq := (hval a).symm.trans ((congrArg C.get hab).trans (hval b))
          cases a using Fin.cases with
          | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ j =>
              exfalso
              dsimp only [Fin.cases_zero, Fin.cases_succ] at heq
              have hnot : P ∉ C' := List.Nodup.not_mem_erase hC'_nd
              exact hnot (heq ▸ List.get_mem _ _)
          | succ i =>
            cases b using Fin.cases with
            | zero =>
              exfalso
              dsimp only [Fin.cases_zero, Fin.cases_succ] at heq
              have hnot : P ∉ C' := List.Nodup.not_mem_erase hC'_nd
              exact hnot (heq.symm ▸ List.get_mem _ _)
            | succ j =>
              dsimp only [Fin.cases_succ] at heq
              have hC'_nd' : C'.Nodup := hC'_nd.erase P
              have hidx := (List.Nodup.get_inj_iff hC'_nd').1 heq
              exact congrArg Fin.succ (σ.injective (Fin.ext (congrArg (Fin.val : Fin C'.length → ℕ) hidx)))
        have heq_fn : Fin.cases (fun j => G.eK (S.cvec P j))
            (fun i j => G.eK (S.cvec (C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩) j)) =
            (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)) ∘ f := by
          funext k j
          cases k using Fin.cases with
          | zero =>
            change G.eK (S.cvec P j) = G.eK (S.cvec (C.get (Classical.choose hP_idx)) j)
            rw [Classical.choose_spec hP_idx]
          | succ i =>
            change G.eK (S.cvec (C'.get _) j) = G.eK (S.cvec (C.get (Classical.choose (List.mem_iff_get.1 (hC'_mem i)))) j)
            rw [Classical.choose_spec (List.mem_iff_get.1 (hC'_mem i))]
        rw [heq_fn]
        exact hspec.2.2.comp f hf_inj⟩
    have hget_inv : ∀ (τ : OrdSimp P) (i : Fin (m - 1)),
        (((invFn τ).2.1.erase P).get ⟨((invFn τ).1 i).1, by
          have h1 := List.mem_filter.1 (List.mem_toFinset.1 (invFn τ).2.2)
          have h2 := (enumSimplices_spec G m).2.2 _ |>.1 h1.1
          rw [List.length_erase_of_mem (of_decide_eq_true h1.2), h2.1]; exact ((invFn τ).1 i).2⟩) = τ.1 i := by
      intro ⟨τ, hτ⟩ i
      have hinj := htoOrd_mem τ hτ
      have hne : τ i ≠ P := fun heq => Fin.succ_ne_zero i (@hinj i.succ 0 (by simpa using heq))
      have hnd : ((Finset.univ.image (Fin.cases P τ)).sort (· ≤ ·)).Nodup :=
        (Finset.univ.image (Fin.cases P τ)).sort_nodup (· ≤ ·)
      have hmemC : τ i ∈ (Finset.univ.image (Fin.cases P τ)).sort (· ≤ ·) :=
        (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
      have hmem : τ i ∈ ((Finset.univ.image (Fin.cases P τ)).sort (· ≤ ·)).erase P :=
        hnd.mem_erase_iff.2 ⟨hne, hmemC⟩
      exact Classical.choose_spec (List.mem_iff_get.1 hmem)
    let eOrd : (Perm (Fin (m - 1)) × UnordP) ≃ OrdSimp P :=
      { toFun := toFn
        invFun := invFn
        left_inv := fun ⟨σ, ⟨C, hC⟩⟩ => by
          have hC' := List.mem_filter.1 (List.mem_toFinset.1 hC)
          have hspec := (enumSimplices_spec G m).2.2 C |>.1 hC'.1
          have hPC : P ∈ C := of_decide_eq_true hC'.2
          have hC_nd : C.Nodup := hspec.2.1.imp ne_of_lt
          let C' := C.erase P
          have hC'_len : C'.length = m - 1 := by rw [List.length_erase_of_mem hPC, hspec.1]
          let t : Fin (m - 1) → Fin M := fun i => C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩
          have hC_eq : (Finset.univ.image (Fin.cases P t)).sort (· ≤ ·) = C := by
            let S_img := Finset.univ.image (Fin.cases P t)
            have hnd_img : (S_img.sort (· ≤ ·)).Nodup := S_img.sort_nodup (· ≤ ·)
            refine list_eq_of_pairwise_lt_of_mem_iff
              (((S_img.pairwise_sort (· ≤ ·)).and hnd_img).imp fun h => lt_of_le_of_ne h.1 h.2)
              hspec.2.1 fun x => ?_
            rw [Finset.mem_sort, Finset.mem_image]
            constructor
            · rintro ⟨k, _, rfl⟩
              cases k using Fin.cases with
              | zero => exact hPC
              | succ i => exact List.mem_of_mem_erase (List.get_mem _ _)
            · intro hxC
              by_cases hxP : x = P
              · subst hxP; exact ⟨0, Finset.mem_univ _, rfl⟩
              · have hxC' : x ∈ C' := (hC_nd.mem_erase_iff).2 ⟨hxP, hxC⟩
                obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hxC'
                refine ⟨(σ.symm ⟨j.1, by rw [← hC'_len]; exact j.2⟩).succ, Finset.mem_univ _, ?_⟩
                simp [t]
          apply Prod.ext
          · apply Equiv.ext; intro i
            let τ := toFn (σ, ⟨C, hC⟩)
            have heq_pt := hget_inv τ i
            have hC_inv : (invFn τ).2.1 = C := hC_eq
            have hval_eq : C'.get ⟨((invFn τ).1 i).1, by rw [hC'_len]; exact ((invFn τ).1 i).2⟩ =
                C'.get ⟨(σ i).1, by rw [hC'_len]; exact (σ i).2⟩ := by
              have hgen : ∀ (D : List (Fin M)) (hD : D = C) (h1 : ((invFn τ).1 i).1 < (D.erase P).length),
                  (D.erase P).get ⟨((invFn τ).1 i).1, h1⟩ = C'.get ⟨((invFn τ).1 i).1, by rw [hC'_len]; exact ((invFn τ).1 i).2⟩ := by
                rintro _ rfl _; rfl
              exact (hgen (invFn τ).2.1 hC_inv _).symm.trans heq_pt
            have hC'_nd : C'.Nodup := hC_nd.erase P
            have hidx := (List.Nodup.get_inj_iff hC'_nd).1 hval_eq
            exact Fin.ext (congrArg (Fin.val : Fin C'.length → ℕ) hidx)
          · exact Subtype.ext hC_eq
        right_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext; funext i
          exact hget_inv ⟨t, ht⟩ i }
    rw [← Fintype.card_congr eOrd, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, hcardU]
  have hM_pos : 0 < M := by
    rw [G.hM_eq, qBinom_one_eq]
    exact Finset.sum_pos (fun i _ => pow_pos (by omega) i) (Finset.nonempty_range_iff.2 (by have := G.hd9; omega))
  let P₀ : Fin M := ⟨0, hM_pos⟩
  let N₁ := ((enumSimplices S m).filter fun C => decide (P₀ ∈ C)).length
  refine Exists.intro N₁ (And.intro ?_ ?_)
  · intro P
    have h1 := hcount P
    have h2 := hcount P₀
    have hc1 := hord_card m hmd P
    have hc2 := hord_card m hmd P₀
    have hpos : 0 < (m - 1).factorial := Nat.factorial_pos _
    have hEq : (m - 1).factorial * ((enumSimplices S m).filter fun C => decide (P ∈ C)).length =
        (m - 1).factorial * N₁ := by rw [h1, hc1, ← hc2, ← h2]
    exact Nat.eq_of_mul_eq_mul_left hpos hEq
  · rw [hcount, hord_card m hmd, ite_eq_right (by omega)]
    have hsub : ∀ i ∈ Finset.Ico 1 m, qBinom S.q S.d 1 - qBinom S.q i 1 = S.q ^ i * qBinom S.q (S.d - i) 1 := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have h1 : qBinom S.q S.d 1 = qBinom S.q i 1 + S.q ^ i * qBinom S.q (S.d - i) 1 := by
        rw [qBinom_one_eq, qBinom_one_eq, qBinom_one_eq, Finset.mul_sum]
        have hsp : S.d = i + (S.d - i) := by omega
        conv_lhs => rw [hsp, Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun j _ => pow_add S.q i j
      omega
    rw [Finset.prod_congr rfl hsub, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum_ico : ∑ i ∈ Finset.Ico 1 m, i = (m - 1) * m / 2 := by
      have h1 : ∑ i ∈ Finset.range m, i = (m - 1) * m / 2 := by
        cases m with | zero => omega | succ m => simpa [Nat.mul_comm] using Finset.sum_range_id (m + 1)
      rw [← h1]
      have : Finset.range m = insert 0 (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [this, Finset.sum_insert (by simp), zero_add]
    exact hsum_ico

/-! ## 2. Elementary LTE for `[t]_q` and coprimality `Nat.Coprime N₁ m` -/

/-- Lifting the exponent for `q`-integers: if `ℓ` is prime, `ℓ ∣ q - 1`, and `(ℓ = 2 → 4 ∣ q - 1)`,
then `v_ℓ([t]_q) = v_ℓ(t)` for every `t ≥ 1`. -/
theorem lte_val_qBinom_one {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∀ t : ℕ, 1 ≤ t → ∀ q : ℕ, 2 ≤ q → ℓ ∣ q - 1 → (ℓ = 2 → 4 ∣ q - 1) →
      (qBinom q t 1).factorization ℓ = t.factorization ℓ := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht q hq hq1 hq4
    have hq_pos : 0 < qBinom q t 1 := by
      rw [qBinom_one_eq]
      exact Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (pow_ne_zero i (by omega))) (by simp; omega)
    have hmod_q : ∀ j : ℕ, q ^ j % ℓ = 1 % ℓ := fun j => by
      induction j with
      | zero => simp
      | succ j ihj =>
        have hqmod : q % ℓ = 1 % ℓ := by
          obtain ⟨k, hk⟩ := hq1
          have hqe : q = 1 + ℓ * k := by omega
          rw [hqe, Nat.add_mul_mod_self_left]
        rw [pow_succ, Nat.mul_mod, ihj, hqmod, ← Nat.mul_mod, one_mul]
    by_cases hdvd : ℓ ∣ t
    · obtain ⟨s, rfl⟩ := hdvd
      have hs1 : 1 ≤ s := by
        cases s with | zero => simp at ht | succ s => omega
      have hslt : s < ℓ * s := by nlinarith [hℓ.two_le]
      -- Telescoping factorization: `[ℓ * s]_q = [ℓ]_q * [s]_{q^ℓ}`.
      have htele : qBinom q (ℓ * s) 1 = qBinom q ℓ 1 * qBinom (q ^ ℓ) s 1 := by
        rw [qBinom_one_eq, qBinom_one_eq, qBinom_one_eq, Finset.mul_sum]
        have hsum_split : ∀ r : ℕ, ∑ i ∈ Finset.range (ℓ * r), q ^ i =
            ∑ a ∈ Finset.range r, (∑ b ∈ Finset.range ℓ, q ^ b) * (q ^ ℓ) ^ a := by
          intro r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [Nat.mul_succ, Finset.sum_range_add, ihr, Finset.sum_range_succ]
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [← pow_mul, ← pow_add, Nat.mul_comm ℓ r, Nat.add_comm]
        exact hsum_split s
      -- Valuation of `[ℓ]_q` is exactly `1`.
      have hval_ell : (qBinom q ℓ 1).factorization ℓ = 1 := by
        have hpos_ell : 0 < qBinom q ℓ 1 := by
          rw [qBinom_one_eq]
          exact Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (pow_ne_zero i (by omega)))
            (Finset.nonempty_range_iff.2 hℓ.ne_zero)
        have hdvd1 : ℓ ∣ qBinom q ℓ 1 := by
          rw [qBinom_one_eq, Nat.dvd_iff_mod_eq_zero]
          have hsum_mod : (∑ i ∈ Finset.range ℓ, q ^ i) % ℓ = (∑ _i ∈ Finset.range ℓ, 1) % ℓ := by
            have hgen : ∀ n : ℕ, (∑ i ∈ Finset.range n, q ^ i) % ℓ = (∑ _i ∈ Finset.range n, 1) % ℓ := by
              intro n; induction n with
              | zero => simp
              | succ n ihn =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ihn, hmod_q n, ← Nat.add_mod]
            exact hgen ℓ
          rw [hsum_mod, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, Nat.mod_self]
        have hnot2 : ¬ (ℓ ^ 2 ∣ qBinom q ℓ 1) := by
          by_cases h2 : ℓ = 2
          · subst h2
            rw [qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
            obtain ⟨k, hk⟩ := hq4 rfl
            have hqe : q = 1 + 4 * k := by omega
            omega
          · -- Odd prime `ℓ`: `(1 + m)^i ≡ 1 + i * m (mod ℓ^2)` where `m = q - 1`, and `ℓ ∣ ℓ*(ℓ-1)/2`.
            have hodd : Odd ℓ := hℓ.odd_of_ne_two h2
            obtain ⟨k, hk⟩ := hq1
            set m := q - 1
            have hm_eq : q = 1 + m := by omega
            have hpow_mod : ∀ i : ℕ, (q ^ i) % (ℓ ^ 2) = (1 + i * m) % (ℓ ^ 2) := by
              intro i; induction i with
              | zero => simp
              | succ i ihi =>
                rw [pow_succ, Nat.mul_mod, ihi, ← Nat.mul_mod]
                have hexp : (1 + i * m) * q = (1 + (i + 1) * m) + i * m ^ 2 := by rw [hm_eq]; ring
                rw [hexp]
                have hd : ℓ ^ 2 ∣ i * m ^ 2 := by
                  have hml : ℓ ^ 2 ∣ m ^ 2 := by rw [show m = ℓ * k by omega, mul_pow]; exact dvd_mul_right _ _
                  exact dvd_mul_of_dvd_right hml i
                obtain ⟨c, hc⟩ := hd
                rw [hc, Nat.add_mul_mod_self_left]
            have hsum_mod : (∑ i ∈ Finset.range ℓ, q ^ i) % (ℓ ^ 2) =
                (∑ i ∈ Finset.range ℓ, (1 + i * m)) % (ℓ ^ 2) := by
              have hgen : ∀ n : ℕ, (∑ i ∈ Finset.range n, q ^ i) % (ℓ ^ 2) =
                  (∑ i ∈ Finset.range n, (1 + i * m)) % (ℓ ^ 2) := by
                intro n; induction n with
                | zero => simp
                | succ n ihn =>
                  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ihn, hpow_mod n, ← Nat.add_mod]
              exact hgen ℓ
            have hsum_val : ∑ i ∈ Finset.range ℓ, (1 + i * m) = ℓ + (∑ i ∈ Finset.range ℓ, i) * m := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
                ← Finset.sum_mul]
            have htri : ℓ ∣ ∑ i ∈ Finset.range ℓ, i := by
              obtain ⟨r, rfl⟩ := hodd
              have h1 := Finset.sum_range_id (2 * r + 1)
              have h2' : (2 * r + 1) * (2 * r + 1 - 1) / 2 = (2 * r + 1) * r := by
                rw [Nat.add_sub_cancel, show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) by ring,
                  Nat.mul_div_cancel_left _ (by norm_num)]
              rw [h1, h2']
              exact dvd_mul_right _ _
            have hmul_dvd : ℓ ^ 2 ∣ (∑ i ∈ Finset.range ℓ, i) * m := by
              obtain ⟨a, ha⟩ := htri
              rw [ha, show m = ℓ * k by omega, show ℓ * a * (ℓ * k) = ℓ ^ 2 * (a * k) by ring]
              exact dvd_mul_right _ _
            intro hd2
            rw [qBinom_one_eq, Nat.dvd_iff_mod_eq_zero, hsum_mod, hsum_val] at hd2
            obtain ⟨c, hc⟩ := hmul_dvd
            rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by nlinarith [hℓ.two_le] : ℓ < ℓ ^ 2)] at hd2
            exact hℓ.ne_zero hd2
        have hge1 : 1 ≤ (qBinom q ℓ 1).factorization ℓ := (hℓ.dvd_iff_one_le_factorization hpos_ell.ne').1 hdvd1
        have hlt2 : (qBinom q ℓ 1).factorization ℓ < 2 := by
          by_contra hge2
          push Not at hge2
          exact hnot2 ((hℓ.pow_dvd_iff_le_factorization hpos_ell.ne').2 hge2)
        omega
      have hql2 : 2 ≤ q ^ ℓ := hq.trans (Nat.le_self_pow hℓ.ne_zero q)
      have hql1 : ℓ ∣ q ^ ℓ - 1 := by
        have := Nat.sub_dvd_pow_sub_pow q 1 ℓ
        simpa [one_pow] using dvd_trans hq1 this
      have hql4 : ℓ = 2 → 4 ∣ q ^ ℓ - 1 := fun h2 => by
        have := Nat.sub_dvd_pow_sub_pow q 1 ℓ
        simpa [one_pow] using dvd_trans (hq4 h2) this
      have hpos_ell : qBinom q ℓ 1 ≠ 0 := by
        rw [qBinom_one_eq]
        exact (Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (pow_ne_zero i (by omega)))
          (Finset.nonempty_range_iff.2 hℓ.ne_zero)).ne'
      have hpos_s : qBinom (q ^ ℓ) s 1 ≠ 0 := by
        rw [qBinom_one_eq]
        exact (Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (pow_ne_zero i (by omega))) (by simp; omega)).ne'
      rw [htele, Nat.factorization_mul hpos_ell hpos_s, Finsupp.add_apply, hval_ell,
        ih s hslt hs1 (q ^ ℓ) hql2 hql1 hql4,
        Nat.factorization_mul hℓ.ne_zero (by omega), Finsupp.add_apply, hℓ.factorization_self]
    · have hnot_q : ¬ (ℓ ∣ qBinom q t 1) := by
        intro h
        rw [qBinom_one_eq, Nat.dvd_iff_mod_eq_zero] at h
        have hsum_mod : (∑ i ∈ Finset.range t, q ^ i) % ℓ = (∑ _i ∈ Finset.range t, 1) % ℓ := by
          have hgen : ∀ n : ℕ, (∑ i ∈ Finset.range n, q ^ i) % ℓ = (∑ _i ∈ Finset.range n, 1) % ℓ := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod, ihn, hmod_q n, ← Nat.add_mod]
          exact hgen t
        rw [hsum_mod, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h
        exact hdvd (Nat.dvd_of_mod_eq_zero h)
      rw [Nat.factorization_eq_zero_of_not_dvd hnot_q, Nat.factorization_eq_zero_of_not_dvd hdvd]

/-- For a prime power `m = ℓ ^ r ≥ 3` dividing `gcd(d, q - 1)`, `N₁` is coprime to `m`. -/
theorem coprime_N1_m {q d ℓ r N₁ : ℕ} (hℓ : ℓ.Prime) (hq : 2 ≤ q) (hd : 0 < d) (hm3 : 3 ≤ ℓ ^ r)
    (hmd : ℓ ^ r ∣ d) (hmq : ℓ ^ r ∣ q - 1)
    (heq : (ℓ ^ r - 1).factorial * N₁ =
      (q ^ ((ℓ ^ r - 1) * (ℓ ^ r) / 2)) * ∏ i ∈ Finset.Ico 1 (ℓ ^ r), qBinom q (d - i) 1) :
    Nat.Coprime N₁ (ℓ ^ r) := by
  set m := ℓ ^ r
  have hr1 : 1 ≤ r := by
    cases r with | zero => simp [m] at hm3 | succ r => omega
  have hℓq : ℓ ∣ q - 1 := dvd_trans (dvd_pow_self ℓ (by omega)) hmq
  have h4q : ℓ = 2 → 4 ∣ q - 1 := fun h2 => by
    subst h2
    have hr2 : 2 ≤ r := by
      by_contra hlt; have : r = 1 := by omega
      subst this; simp [m] at hm3
    exact dvd_trans (pow_dvd_pow 2 hr2) hmq
  have hd_ge : m ≤ d := Nat.le_of_dvd hd hmd
  have hN1_pos : 0 < N₁ := by
    have hprod_pos : 0 < ∏ i ∈ Finset.Ico 1 m, qBinom q (d - i) 1 := by
      refine Finset.prod_pos fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [qBinom_one_eq]
      exact Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; omega)
    have hrhs_pos : 0 < q ^ ((m - 1) * m / 2) * ∏ i ∈ Finset.Ico 1 m, qBinom q (d - i) 1 :=
      Nat.mul_pos (pow_pos (by omega) _) hprod_pos
    rw [← heq] at hrhs_pos
    exact Nat.pos_of_mul_pos_left hrhs_pos
  have hnot_dvd_q : ¬ (ℓ ∣ q) := fun hd => by
    have h1 := Nat.dvd_sub hd hℓq
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hℓ.not_dvd_one h1
  have hfac_eq := congrArg (fun x : ℕ => x.factorization ℓ) heq
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hN1_pos.ne', Finsupp.add_apply,
    Nat.factorization_mul (pow_ne_zero _ (by omega)) (Finset.prod_ne_zero_iff.2 fun i hi => by
      rw [Finset.mem_Ico] at hi; rw [qBinom_one_eq]
      exact (Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; omega)).ne'),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hnot_dvd_q, mul_zero, zero_add] at hfac_eq
  have hfinsupp_sum : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (p : ℕ),
      (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := fun s f p => by
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  have hfac_prod : (∏ i ∈ Finset.Ico 1 m, qBinom q (d - i) 1).factorization ℓ =
      ∑ i ∈ Finset.Ico 1 m, (qBinom q (d - i) 1).factorization ℓ := by
    rw [Nat.factorization_prod (fun i hi => by
      rw [Finset.mem_Ico] at hi; rw [qBinom_one_eq]
      exact (Finset.sum_pos (fun j _ => Nat.pos_of_ne_zero (pow_ne_zero j (by omega))) (by simp; omega)).ne'),
      hfinsupp_sum]
  have hfac_fact : ((m - 1).factorial).factorization ℓ = ∑ i ∈ Finset.Ico 1 m, i.factorization ℓ := by
    have hfact_eq : (m - 1).factorial = ∏ i ∈ Finset.Ico 1 m, i := by
      have : ∀ k : ℕ, k.factorial = ∏ i ∈ Finset.Ico 1 (k + 1), i := by
        intro k; induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.factorial_succ, ihk, Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), Nat.mul_comm]
      simpa [show m - 1 + 1 = m by omega] using this (m - 1)
    rw [hfact_eq, Nat.factorization_prod (fun i hi => by rw [Finset.mem_Ico] at hi; omega),
      hfinsupp_sum]
  have hterm_eq : ∀ i ∈ Finset.Ico 1 m, (qBinom q (d - i) 1).factorization ℓ = i.factorization ℓ := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [lte_val_qBinom_one hℓ (d - i) (by omega) q hq hℓq h4q]
    have hi_lt_r : i.factorization ℓ < r := by
      by_contra hge; push Not at hge
      have hdvd_i : m ∣ i := (hℓ.pow_dvd_iff_le_factorization (by omega)).2 hge
      have := Nat.le_of_dvd (by omega) hdvd_i
      omega
    have hdi_lt_r : (d - i).factorization ℓ < r := by
      by_contra hge; push Not at hge
      have hdvd_di : m ∣ d - i := (hℓ.pow_dvd_iff_le_factorization (by omega)).2 hge
      have hdvd_i : m ∣ i := by
        have := Nat.dvd_sub hmd hdvd_di
        rwa [Nat.sub_sub_self (by omega)] at this
      have := Nat.le_of_dvd (by omega) hdvd_i
      omega
    apply le_antisymm
    · have hdvd_di : ℓ ^ (d - i).factorization ℓ ∣ d - i := Nat.ordProj_dvd _ _
      have hdvd_d : ℓ ^ (d - i).factorization ℓ ∣ d := dvd_trans (pow_dvd_pow ℓ hdi_lt_r.le) hmd
      have hdvd_i : ℓ ^ (d - i).factorization ℓ ∣ i := by
        have := Nat.dvd_sub hdvd_d hdvd_di
        rwa [Nat.sub_sub_self (by omega)] at this
      exact (hℓ.pow_dvd_iff_le_factorization (by omega)).1 hdvd_i
    · have hdvd_i : ℓ ^ i.factorization ℓ ∣ i := Nat.ordProj_dvd _ _
      have hdvd_d : ℓ ^ i.factorization ℓ ∣ d := dvd_trans (pow_dvd_pow ℓ hi_lt_r.le) hmd
      exact (hℓ.pow_dvd_iff_le_factorization (by omega)).1 (Nat.dvd_sub hdvd_d hdvd_i)
  rw [hfac_fact, hfac_prod, Finset.sum_congr rfl hterm_eq] at hfac_eq
  have hval0 : N₁.factorization ℓ = 0 := by omega
  have hnot_N1 : ¬ (ℓ ∣ N₁) := fun h => by
    have := (hℓ.dvd_iff_one_le_factorization hN1_pos.ne').1 h
    omega
  exact (hℓ.coprime_iff_not_dvd.2 hnot_N1).symm.pow_right r

/-! ## 3. Diagonal generator specification and `simplexP1SLP` measure bound -/

theorem diagGenPerm_spec {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) :
    letI := G.hp
    letI : Nontrivial (Fin S.d → GaloisField S.p S.e) :=
      ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : (GaloisField S.p S.e)ˣ := Units.mk0 (G.eK prim) hprim.1
    diagGenPerm S hM prim =
      permCongr G.ι.symm (projHom (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
        ⟨dgPerm ⟨0, by have := G.hd9; omega⟩ primU,
          GLV_le_GammaL _ _ ⟨dgLin ⟨0, by have := G.hd9; omega⟩ primU, rfl⟩⟩) := by
  have := G.hp
  let K := GaloisField S.p S.e
  let _ : Nontrivial (Fin S.d → K) :=
    ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by have := G.hd9; omega⟩)⟩⟩
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  let δ : Perm (ℙ K (Fin S.d → K)) :=
    projHom K (Fin S.d → K) ⟨dgPerm ⟨0, by have := G.hd9; omega⟩ primU,
      GLV_le_GammaL _ _ ⟨dgLin ⟨0, by have := G.hd9; omega⟩ primU, rfl⟩⟩
  let f : Fin M → Fin M := fun x =>
    findPointOfVecFin S (fun j => if j.1 = 0 then S.mulT prim (S.cvec x j) else S.cvec x j) hM
  have hf_eq : ∀ x : Fin M, f x = permCongr G.ι.symm δ x := fun x => by
    apply G.ι.injective
    have hvec : (fun j : Fin S.d => G.eK (if j.1 = 0 then S.mulT prim (S.cvec x j) else S.cvec x j)) =
        dgLin ⟨0, by have := G.hd9; omega⟩ primU (fun j => G.eK (S.cvec x j)) := funext fun j => by
      rw [dgLin_apply]
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, by have := G.hd9; omega⟩ := Fin.ext hj
        simp [hj0, G.eK_mul, primU]
      · have hj0 : j ≠ ⟨0, by have := G.hd9; omega⟩ := fun h => hj (congrArg Fin.val h)
        simp [hj, hj0]
    have hne : (fun j : Fin S.d => G.eK (if j.1 = 0 then S.mulT prim (S.cvec x j) else S.cvec x j)) ≠ 0 := by
      rw [hvec]; intro h0
      exact G.hcvec_ne x ((dgLin ⟨0, by have := G.hd9; omega⟩ primU).injective (by simpa using h0))
    rw [findPointOfVecFin_spec G _ hne hM]
    simp only [permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [G.hι_mk x]
    change Projectivization.mk K _ hne = GaloisGroups.E2E.projPerm _ (Projectivization.mk K _ (G.hcvec_ne x))
    rw [GaloisGroups.E2E.projPerm_mk _ _ (G.hcvec_ne x)
      (by change dgLin ⟨0, by have := G.hd9; omega⟩ primU _ ≠ 0; rw [← hvec]; exact hne)]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by
      change (1 : Kˣ) • dgLin ⟨0, by have := G.hd9; omega⟩ primU _ = _
      simpa using hvec.symm⟩
  have hf_inj : Function.Injective f := fun a b h =>
    (permCongr G.ι.symm δ).injective ((hf_eq a).symm.trans (h.trans (hf_eq b)))
  unfold diagGenPerm
  dsimp only
  have hall : ((List.finRange M).all fun u => (List.finRange M).all fun w => u == w || (f u != f w)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq]
    intro u w
    by_cases h : u = w
    · exact Or.inl h
    · exact Or.inr fun heq => h (hf_inj heq)
  rw [ite_eq_left hall]
  ext x
  rw [permOfFun_apply hf_inj x, hf_eq x]

/-- Length bound on every residue bucket of `simplexTerms`. -/
lemma simplexTerms_bucket_length_le {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M)
    (prim : Fin S.q) (m : ℕ) (C : List (Fin M)) (hC : C.length = m) :
    ∀ B ∈ simplexTerms S hM prim m C, B.length ≤ (S.q - 1) ^ (m - 1) := by
  have hcomb_len : ∀ (primPows : List (Fin S.q)) (l : List (Fin M))
      (acc : List (ℕ × (Fin S.d → Fin S.q))),
      (simplexCombAux S primPows m l acc).length = acc.length * primPows.length ^ l.length := by
    intro primPows l
    induction l with
    | nil => intro acc; simp [simplexCombAux]
    | cons p rest ih =>
      intro acc
      simp only [simplexCombAux, ih, List.length_cons, pow_succ']
      have hflat : (acc.flatMap fun x => (List.range primPows.length).map fun e =>
          ((x.1 + e) % m, fun j => S.addT (x.2 j) (S.mulT (primPows.getD e S.oneQ) (S.cvec p j)))).length =
          acc.length * primPows.length := by
        induction acc with
        | nil => simp
        | cons a t iha =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
            List.length_cons, iha]
          ring
      rw [hflat, Nat.mul_assoc]
  intro B hB
  unfold simplexTerms at hB
  split_ifs at hB with hm0
  · simp at hB
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hB
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    cases C with
    | nil => simp
    | cons p0 rest =>
      simp only [hcomb_len, List.length_singleton, one_mul, List.length_map, List.length_range]
      simp at hC
      rw [show rest.length = m - 1 by omega]

/-- Polynomial `slpMeasure` bound for `simplexP1SLP`. -/
theorem slpMeasure_simplexP1SLP_le {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M)
    (prim : Fin S.q) (m : ℕ) (hm : 1 ≤ m) (simplices : List (List (Fin M)))
    (hsimp_len : ∀ C ∈ simplices, C.length = m) (t₀ u w t : ℤ) :
    let Qm := (S.q - 1) ^ (m - 1)
    let B := bitLen u + bitLen w + bitLen t + bitLen t₀ + 2
    let Sx := M * (M + 3) + M * (8 + M * B + B) + 6
    let Sf := Qm * Sx + Qm * (9 + 3 * Qm) + 6
    let Df := 2 * M + Qm + 8
    let Sc := simplices.length * (m * (Sf + 4) + m * (2 * m + 3)) + 12
    let Dc := simplices.length * (Df + m + 3) + 3
    slpMeasure (simplexP1SLP S hM prim m simplices t₀ u w t) ≤
      bitLen t₀ + m * Sc + 2 * m + m ^ 2 * (2 + m * (5 + m * (m + (m + 1) * (m + 2)))) +
        8 * (m + 1) ^ 4 + 2 * m + 16 + (2 * m ^ 2 + 4) * (Dc + m + m + 5) := by
  have : NeZero M := ⟨by omega⟩
  intro Qm B Sx Sf Df Sc Dc
  have hxPt_sd : ∀ P : Fin M,
      (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).size ≤ Sx ∧
      (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).deg ≤ 2 * M + 4 := fun P => by
    have hpb := ComplexA4Bridge.size_deg_powBase_le (n := M) P
    have hv := ComplexA4Bridge.vdmCurveAt_size_deg_le (ComplexA4Bridge.powBase M P) u w t
    have hlen : (ComplexA4Bridge.powBase M P).length = M := by simp [ComplexA4Bridge.powBase]
    rw [hlen] at hv
    refine ⟨hv.1.trans ?_, hv.2.trans (by omega)⟩
    have hB1 : bitLen u + bitLen w ≤ B := by omega
    have hB2 : bitLen t ≤ B := by omega
    have hmul : M * (8 + M * (bitLen u + bitLen w) + bitLen t) ≤ M * (8 + M * B + B) :=
      Nat.mul_le_mul_left M (by nlinarith)
    omega
  have hfac_sd : ∀ F ∈ simplices.map (simplexFactorVdmSLP S hM prim m u w t),
      ∀ P ∈ F, P.size ≤ Sf ∧ P.deg ≤ Df := by
    intro F hF P hP
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hF
    unfold simplexFactorVdmSLP at hP
    obtain ⟨bucket, hbucket, rfl⟩ := List.mem_map.1 hP
    have hblen : bucket.length ≤ Qm := simplexTerms_bucket_length_le S hM prim m C (hsimp_len C hC) bucket hbucket
    set xPts := (List.finRange M).map fun Q => ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M Q) u w t
    have hget_sd : ∀ Q : Fin M, (xPts.getD Q.1 ⟨[.const 0]⟩).size ≤ Sx ∧ (xPts.getD Q.1 ⟨[.const 0]⟩).deg ≤ 2 * M + 4 := fun Q => by
      rw [List.getD_eq_getElem _ _ (by simp [xPts])]
      simpa [xPts] using hxPt_sd Q
    have hv := ComplexA4Bridge.vdmCurveAt_size_deg_le (bucket.map fun Q => xPts.getD Q.1 ⟨[.const 0]⟩) 1 0 0
    have hsum_sz : ((bucket.map fun Q => xPts.getD Q.1 ⟨[.const 0]⟩).map SLP.size).sum ≤ Qm * Sx := by
      have h1 := List.sum_le_length_nsmul ((bucket.map fun Q => xPts.getD Q.1 ⟨[.const 0]⟩).map SLP.size) Sx
        (fun s hs => by obtain ⟨_, hq, rfl⟩ := List.mem_map.1 hs; obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hq; exact (hget_sd Q).1)
      simp only [List.length_map, smul_eq_mul] at h1
      exact h1.trans (Nat.mul_le_mul_right Sx hblen)
    have hmax_deg : ((bucket.map fun Q => xPts.getD Q.1 ⟨[.const 0]⟩).map SLP.deg).foldr max 0 ≤ 2 * M + 4 := by
      have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2 * M + 4) → l.foldr max 0 ≤ 2 * M + 4 := by
        intro l; induction l with | nil => intro _; simp | cons a t ih => intro h; exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact hfold _ fun d hd => by
        obtain ⟨_, hq, rfl⟩ := List.mem_map.1 hd; obtain ⟨Q, _, rfl⟩ := List.mem_map.1 hq; exact (hget_sd Q).2
    have hb1 : bitLen 1 = 2 := by simp [bitLen]
    have hb0 : bitLen 0 = 1 := by simp [bitLen]
    rw [List.length_map, hb1, hb0] at hv
    refine ⟨hv.1.trans ?_, hv.2.trans (by omega)⟩
    have hq2 : bucket.length * (8 + bucket.length * (2 + 1) + 1) ≤ Qm * (9 + 3 * Qm) := by
      calc bucket.length * (8 + bucket.length * (2 + 1) + 1)
          = bucket.length * (9 + 3 * bucket.length) := by ring
        _ ≤ Qm * (9 + 3 * Qm) := Nat.mul_le_mul hblen (by omega)
    omega
  set cyc := simplexCycSLP S hM prim m simplices u w t
  have hcyc_len : cyc.length = m := ComplexA4Bridge.cyclicPolyProdSLP_length (by omega) _
  have hcyc_sd : ∀ P ∈ cyc, P.size ≤ Sc ∧ P.deg ≤ Dc := fun P hP => by
    have h := ComplexA4Bridge.cyclicPolyProdSLP_size_deg_le (hm := (by omega : 0 < m))
      (simplices.map (simplexFactorVdmSLP S hM prim m u w t))
      (fun F hF Q hQ => (hfac_sd F hF Q hQ).1)
      (fun F hF Q hQ => (hfac_sd F hF Q hQ).2) P hP
    rw [List.length_map] at h
    exact h
  have hp1 := ComplexA4Bridge.p1ResSLP_size_deg_le m t₀ cyc
  have hsum_cyc : (cyc.map SLP.size).sum ≤ m * Sc := by
    have h1 := List.sum_le_length_nsmul (cyc.map SLP.size) Sc (fun s hs => by
      obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hs; exact (hcyc_sd P hP).1)
    simpa [List.length_map, hcyc_len, smul_eq_mul] using h1
  have hmax_cyc : (cyc.map SLP.deg).foldr max 0 ≤ Dc := by
    have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ Dc) → l.foldr max 0 ≤ Dc := by
      intro l; induction l with | nil => intro _; simp | cons a t ih => intro h; exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact hfold _ fun d hd => by obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd; exact (hcyc_sd P hP).2
  unfold slpMeasure simplexP1SLP
  change (ComplexA4Bridge.p1ResSLP m t₀ cyc).size + (ComplexA4Bridge.p1ResSLP m t₀ cyc).deg ≤ _
  rw [hcyc_len] at hp1
  have hdeg_le : (2 * m ^ 2 + 4) * ((cyc.map SLP.deg).foldr max 0 + m + m + 5) ≤
      (2 * m ^ 2 + 4) * (Dc + m + m + 5) := Nat.mul_le_mul_left _ (by omega)
  omega

end SimplexInvCore

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompCoords

/-!
# Completeness of Stage 1 Translations, Affine Basis, and `AGL_e(p)` Checks

Proves:
1. `c2_singleFactor_pres_diag_is_trans`: any fixed-point-free single-factor bijection preserving a
   pure-tensor diagonal orbital graph `Γ_diag` (`wBas t + wBas s ∈ pgDiag.WB`) is a pure factor translation.
2. `c2RecoverTransPerms_complete`: exact completeness of `c2RecoverTransPerms`.
3. `c2BuildBasisFromPerms_complete`: exact completeness of `c2BuildBasisFromPerms`, yielding a `ZMod p`-linear
   identification `vecIdx` with `A ⊗_{K_q} B`.
4. `c2_okΓInv_okIrredG0_checkAGL_complete`: completeness of `okΓInv`, `okIrredG0`, and `c2CheckAGL`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Single-factor rigidity on diagonal pure-tensor graphs -/

/-- Any fixed-point-free single-factor bijection `π` on factor `t` preserving a pure-tensor orbital graph
`Γ_diag` with `wBas t + wBas s ∈ pgDiag.WB` (`s ≠ t`) is the exact translation by `f 0 ⊗ wBas t`. -/
lemma c2_singleFactor_pres_diag_is_trans {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {Γ : GraphData}
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {SA : C2GoodSetA alg X G''_A} (pgDiag : C2PureGraph alg Γ τ SA)
    (src0 : Fin Γ.N) {wBas : Fin b → Fin b → GaloisField p f₀}
    (hind : LinearIndependent (GaloisField p f₀) wBas)
    {t s : Fin b} (hts : s ≠ t) (hdiag : wBas t + wBas s ∈ pgDiag.WB)
    {π : Perm (Fin Γ.N)} {f : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ)}
    (hπ_act : letI := alg; ∀ u : Fin b → (Fin a₀ → GaloisField p dQ),
      τ (π (τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[GaloisField p f₀] wBas k))) =
        τ src0 + ∑ k : Fin b, (if k = t then f (u t) else u k) ⊗ₜ[GaloisField p f₀] wBas k)
    (hpres : ∀ x y : Fin Γ.N, c2Adj Γ x y = c2Adj Γ (π x) (π y))
    (hfpf : ∀ x : Fin Γ.N, π x ≠ x) :
    ∀ u : Fin a₀ → GaloisField p dQ, f u = u + f 0 := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  haveI : Fintype K_q := Fintype.ofFinite K_q; haveI : Fintype K_Q := Fintype.ofFinite K_Q
  have hqcard : Fintype.card K_q = p ^ f₀ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p f₀ (by omega)
  have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
  have hq_le_Q : p ^ f₀ ≤ p ^ dQ := Nat.pow_le_pow_right hp.out.pos hfdQ
  let hbas : Module.Basis (Fin b) K_q B :=
    Module.Basis.mk hind
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun])).ge
  -- Step 1: `f` has no fixed points (`∀ u : A, f u ≠ u`).
  have hf_fpf : ∀ u : A, f u ≠ u := fun u hu => by
    let uF : Fin b → A := fun k => if k = t then u else 0
    let x := τ.symm (τ src0 + ∑ k : Fin b, uF k ⊗ₜ[K_q] wBas k)
    have h1 := hπ_act uF
    have h2 : (∑ k : Fin b, (if k = t then f (uF t) else uF k) ⊗ₜ[K_q] wBas k) =
        ∑ k : Fin b, uF k ⊗ₜ[K_q] wBas k :=
      Finset.sum_congr rfl fun k _ => by
        by_cases hkt : k = t
        · subst hkt; simp [uF, hu]
        · simp [hkt]
    rw [h2] at h1
    exact hfpf x (τ.injective (h1.trans (Equiv.apply_symm_apply τ _).symm))
  -- Step 2: For every `u : A` and `v ∈ SA.SA`, there exists `c : K_q` with `f (u + v) - f u = c • v`!
  have hstep_dir : ∀ u : A, ∀ v ∈ SA.SA, ∃ c : K_q, f (u + v) - f u = c • v := fun u v hv => by
    let uX : Fin b → A := fun k => if k = t then u else 0
    let uY : Fin b → A := fun k => if k = t then u + v else if k = s then v else 0
    let x := τ.symm (τ src0 + ∑ k : Fin b, uX k ⊗ₜ[K_q] wBas k)
    let y := τ.symm (τ src0 + ∑ k : Fin b, uY k ⊗ₜ[K_q] wBas k)
    have hxy : τ y - τ x = v ⊗ₜ[K_q] (wBas t + wBas s) := by
      simp only [x, y, Equiv.apply_symm_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin b, uY k ⊗ₜ[K_q] wBas k - uX k ⊗ₜ[K_q] wBas k =
          (if k = t then v ⊗ₜ[K_q] wBas t else if k = s then v ⊗ₜ[K_q] wBas s else 0) := fun k => by
        by_cases hkt : k = t
        · subst hkt; simp [uX, uY, TensorProduct.add_tmul]
        · by_cases hks : k = s
          · subst hks; simp [uX, uY, hkt]
          · simp [uX, uY, hkt, hks]
      simp_rw [hterm]
      rw [Finset.sum_eq_add t s hts.symm (fun k _ hkt => by simp [hkt.1, hkt.2])
        (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
      simp [hts, TensorProduct.tmul_add]
    have hadj : c2Adj Γ x y = true := (pgDiag.adj_iff x y).2 ⟨v, hv, wBas t + wBas s, hdiag, hxy⟩
    have hadj' : c2Adj Γ (π x) (π y) = true := (hpres x y).symm.trans hadj
    obtain ⟨v', hv', w', hw', hπxy⟩ := (pgDiag.adj_iff (π x) (π y)).1 hadj'
    have hπxy_lhs : τ (π y) - τ (π x) =
        ∑ k : Fin b, (if k = t then f (u + v) - f u else if k = s then v else 0) ⊗ₜ[K_q] wBas k := by
      rw [hπ_act uY, hπ_act uX, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkt : k = t
      · subst hkt; simp only [↓reduceIte, uX, uY, TensorProduct.sub_tmul]; rfl
      · by_cases hks : k = s
        · subst hks; simp only [hkt, ↓reduceIte, uX, uY, TensorProduct.zero_tmul, sub_zero]; rfl
        · simp [uX, uY, hkt, hks]
    have hw'_exp : w' = ∑ k : Fin b, hbas.repr w' k • wBas k := by
      simpa [hbas, Module.Basis.coe_mk] using (hbas.sum_repr w').symm
    have hπxy_rhs : v' ⊗ₜ[K_q] w' = ∑ k : Fin b, (hbas.repr w' k • v') ⊗ₜ[K_q] wBas k := by
      conv_lhs => rw [hw'_exp, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl fun k _ => (TensorProduct.smul_tmul _ v' (wBas k)).symm
    have hcoeff := c2_tensor_sum_unique hind (hπxy_lhs.symm.trans (hπxy.trans hπxy_rhs))
    have hs_eq : v = hbas.repr w' s • v' := by simpa [hts] using congrFun hcoeff s
    have ht_eq : f (u + v) - f u = hbas.repr w' t • v' := by simpa using congrFun hcoeff t
    have hv_nz : v ≠ 0 := fun h0 => SA.zero_nmem (h0 ▸ hv)
    have hcs_nz : hbas.repr w' s ≠ 0 := fun h0 => hv_nz (by rw [hs_eq, h0, zero_smul])
    have hv'_eq : v' = (hbas.repr w' s)⁻¹ • v := by rw [hs_eq, inv_smul_smul₀ hcs_nz]
    exact ⟨hbas.repr w' t * (hbas.repr w' s)⁻¹, by rw [ht_eq, hv'_eq, smul_smul]⟩
  -- Choose `cFun u v : K_q` for `u : A`, `v : A` using `Classical.choose` when `v ∈ SA.SA`:
  let cFun (u v : A) : K_q := if hv : v ∈ SA.SA then Classical.choose (hstep_dir u v hv) else 0
  have hcFun : ∀ u : A, ∀ v ∈ SA.SA, f (u + v) - f u = cFun u v • v := fun u v hv => by
    simp only [cFun, dif_pos hv]; exact Classical.choose_spec (hstep_dir u v hv)
  -- Helper: two `K_q`-independent vectors `v₁, v₂`: if `a • v₁ + b • v₂ = 0`, then `a = 0 ∧ b = 0`.
  have hind2 : ∀ {v₁ v₂ : A}, v₁ ≠ 0 → (∀ c : K_q, v₂ ≠ c • v₁) →
      ∀ a b : K_q, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := fun {v₁ v₂} hv1 hne a b hsum => by
    have hb0 : b = 0 := by
      by_contra hbnz
      apply hne (-b⁻¹ * a)
      have h1 : b • v₂ = -(a • v₁) := eq_neg_of_add_eq_zero_right hsum
      have h2 := congrArg (b⁻¹ • ·) h1
      rw [inv_smul_smul₀ hbnz, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
      exact h2
    rw [hb0, zero_smul, add_zero] at hsum
    exact ⟨(smul_eq_zero.1 hsum).resolve_right hv1, hb0⟩
  -- Step 3 (Parallelogram): For `v₁, v₂ ∈ SA.SA` `K_q`-independent, `cFun (u + v₂) v₁ = cFun u v₁`!
  have hpara : ∀ (u v₁ v₂ : A), v₁ ∈ SA.SA → v₂ ∈ SA.SA → (∀ c : K_q, v₂ ≠ c • v₁) →
      cFun (u + v₂) v₁ = cFun u v₁ ∧ cFun (u + v₁) v₂ = cFun u v₂ := fun u v₁ v₂ hv₁ hv₂ hne => by
    have h1 := hcFun u v₁ hv₁
    have h2 := hcFun (u + v₁) v₂ hv₂
    have h3 := hcFun u v₂ hv₂
    have h4 := hcFun (u + v₂) v₁ hv₁
    have hcomm : f (u + v₁ + v₂) = f (u + v₂ + v₁) := by rw [add_assoc, add_comm v₁ v₂, ← add_assoc]
    have hsum : (cFun u v₁ - cFun (u + v₂) v₁) • v₁ + (cFun (u + v₁) v₂ - cFun u v₂) • v₂ = 0 := by
      rw [sub_smul, sub_smul, ← h1, ← h4, ← h2, ← h3, hcomm]; abel
    have hv₁_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁)
    have ⟨ha, hb⟩ := hind2 hv₁_nz hne _ _ hsum
    exact ⟨(sub_eq_zero.1 ha).symm, sub_eq_zero.1 hb⟩
  -- Step 4 (Triangle): If `v₁, w, v₁ + w ∈ SA.SA` and `w ∉ K_q • v₁`, then `cFun u v₁ = cFun u (v₁ + w)`!
  have htri : ∀ (u v₁ w : A), v₁ ∈ SA.SA → w ∈ SA.SA → v₁ + w ∈ SA.SA → (∀ c : K_q, w ≠ c • v₁) →
      cFun u v₁ = cFun u (v₁ + w) := fun u v₁ w hv₁ hw hvw hne => by
    have h1 := hcFun u v₁ hv₁
    have h2 := hcFun (u + v₁) w hw
    have h3 := hcFun u (v₁ + w) hvw
    have hsum : (cFun u v₁ - cFun u (v₁ + w)) • v₁ + (cFun (u + v₁) w - cFun u (v₁ + w)) • w = 0 := by
      have htele : f (u + v₁) - f u + (f (u + v₁ + w) - f (u + v₁)) = f (u + (v₁ + w)) - f u := by
        rw [add_assoc]; abel
      rw [h1, h2, h3, smul_add] at htele
      have h0 : cFun u v₁ • v₁ + cFun (u + v₁) w • w - (cFun u (v₁ + w) • v₁ + cFun u (v₁ + w) • w) = 0 :=
        sub_eq_zero.2 htele
      rw [sub_smul, sub_smul, ← h0]; abel
    have hv₁_nz : v₁ ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₁)
    exact sub_eq_zero.1 (hind2 hv₁_nz hne _ _ hsum).1
  -- Step 5: For EVERY `u : A` and EVERY `v₁, v₂ ∈ SA.SA`, `cFun u v₁ = cFun u v₂`!
  have hsame_v : ∀ (u v₁ v₂ : A), v₁ ∈ SA.SA → v₂ ∈ SA.SA → cFun u v₁ = cFun u v₂ := fun u v₁ v₂ hv₁ hv₂ => by
    by_cases hv12 : v₁ = v₂
    · rw [hv12]
    -- Pick `v₃ ∈ SA ∩ (SA + v₁) ∩ (SA + v₂)` outside `(K_q • v₁) ∪ (K_q • v₂)`!
    let S3 : Set A := {v | v ∈ SA.SA ∧ v - v₁ ∈ SA.SA ∧ v - v₂ ∈ SA.SA}
    have hcard_S3 : (p ^ dQ) ^ (a₀ - 4) ≤ Nat.card S3 := SA.common_ge v₁ hv₁ v₂ hv₂ hv12
    let Bad : Finset A := (Finset.univ.image fun c : K_q => c • v₁) ∪ (Finset.univ.image fun c : K_q => c • v₂)
    have hBad_lt : Bad.card < (p ^ dQ) ^ (a₀ - 4) := by
      have h1 : Bad.card ≤ 2 * p ^ f₀ := by
        calc Bad.card ≤ (Finset.univ.image fun c : K_q => c • v₁).card + (Finset.univ.image fun c : K_q => c • v₂).card := Finset.card_union_le _ _
          _ ≤ Fintype.card K_q + Fintype.card K_q := Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))
          _ = 2 * p ^ f₀ := by rw [hqcard, two_mul]
      have h2 : 2 * p ^ dQ < (p ^ dQ) ^ (a₀ - 4) := by
        have hpow : (p ^ dQ) ^ 3 ≤ (p ^ dQ) ^ (a₀ - 4) := Nat.pow_le_pow_right (by omega) (by omega)
        have hlt3 : 2 * p ^ dQ < (p ^ dQ) ^ 3 := by
          have : 2 < (p ^ dQ) ^ 2 := by nlinarith
          calc 2 * p ^ dQ < (p ^ dQ) ^ 2 * p ^ dQ := Nat.mul_lt_mul_of_pos_right this (by omega)
            _ = (p ^ dQ) ^ 3 := by ring
        omega
      omega
    have hex : ∃ v₃, v₃ ∈ S3 ∧ v₃ ∉ Bad := by
      by_contra hall; push Not at hall
      have hsub : S3.toFinset ⊆ Bad := fun v hv => hall v (Set.mem_toFinset.1 hv)
      have hle := Finset.card_le_card hsub
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hle
      omega
    obtain ⟨v₃, ⟨hv₃, hv₃1, hv₃2⟩, hv₃_nbad⟩ := hex
    have hne1 : ∀ c : K_q, v₃ - v₁ ≠ c • v₁ := fun c hc => hv₃_nbad
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨c + 1, Finset.mem_univ _, by rw [add_smul, one_smul, ← hc, sub_add_cancel]⟩))
    have hne2 : ∀ c : K_q, v₃ - v₂ ≠ c • v₂ := fun c hc => hv₃_nbad
      (Finset.mem_union_right _ (Finset.mem_image.2 ⟨c + 1, Finset.mem_univ _, by rw [add_smul, one_smul, ← hc, sub_add_cancel]⟩))
    have ht1 := htri u v₁ (v₃ - v₁) hv₁ hv₃1 (by rwa [add_sub_cancel]) hne1
    have ht2 := htri u v₂ (v₃ - v₂) hv₂ hv₃2 (by rwa [add_sub_cancel]) hne2
    rw [add_sub_cancel] at ht1 ht2
    exact ht1.trans ht2.symm
  -- Step 6: `cFun u v` is a GLOBAL constant `c₀ : K_q` independent of BOTH `u` and `v ∈ SA.SA`!
  obtain ⟨vStar, hvStar⟩ := SA.nonempty
  set c₀ : K_q := cFun 0 vStar
  have hshift_c : ∀ (u w : A), w ∈ SA.SA → cFun (u + w) vStar = cFun u vStar := fun u w hw => by
    -- Pick `v₁ ∈ SA.SA \ (K_q • w)`:
    let Bad : Finset A := Finset.univ.image fun c : K_q => c • w
    have hBad_lt : Bad.card < (p ^ dQ) ^ (a₀ - 2) := by
      have h1 : Bad.card ≤ p ^ f₀ :=
        calc Bad.card ≤ (Finset.univ : Finset K_q).card := Finset.card_image_le
          _ = Fintype.card K_q := Finset.card_univ
          _ = p ^ f₀ := hqcard
      have h2 : p ^ dQ < (p ^ dQ) ^ (a₀ - 2) := by
        calc p ^ dQ = (p ^ dQ) ^ 1 := (pow_one _).symm
          _ < (p ^ dQ) ^ (a₀ - 2) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hex : ∃ v₁ ∈ SA.SA, v₁ ∉ Bad := by
      by_contra hall; push Not at hall
      have hsub : SA.SA.toFinset ⊆ Bad := fun v hv => hall v (Set.mem_toFinset.1 hv)
      have hle := Finset.card_le_card hsub
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at hle
      have := SA.card_ge; omega
    obtain ⟨v₁, hv₁, hv₁_nbad⟩ := hex
    have hne : ∀ c : K_q, w ≠ c • v₁ := fun c hc => by
      by_cases hc0 : c = 0
      · exact SA.zero_nmem (by rw [hc0, zero_smul] at hc; exact hc ▸ hw)
      · exact hv₁_nbad (Finset.mem_image.2 ⟨c⁻¹, Finset.mem_univ _, by rw [hc, inv_smul_smul₀ hc0]⟩)
    calc cFun (u + w) vStar = cFun (u + w) v₁ := hsame_v (u + w) vStar v₁ hvStar hv₁
      _ = cFun u v₁ := (hpara u v₁ w hv₁ hw hne).1
      _ = cFun u vStar := hsame_v u v₁ vStar hv₁ hvStar
  have hconst_u : ∀ u : A, cFun u vStar = c₀ := fun u => by
    by_cases hu0 : u = 0
    · rw [hu0]
    · rcases SA.sum_two u hu0 with huSA | ⟨v₁, hv₁, v₂, hv₂, hsum⟩
      · simpa using hshift_c 0 u huSA
      · rw [← hsum, show v₁ + v₂ = 0 + v₁ + v₂ by abel, hshift_c _ v₂ hv₂, hshift_c 0 v₁ hv₁]
  have hf_step : ∀ (u v : A), v ∈ SA.SA → f (u + v) = f u + c₀ • v := fun u v hv => by
    have h1 := hcFun u v hv
    rw [hsame_v u v vStar hv hvStar, hconst_u u] at h1
    exact eq_add_of_sub_eq' h1
  have hf_aff : ∀ u : A, f u = f 0 + c₀ • u := fun u => by
    by_cases hu0 : u = 0
    · rw [hu0, smul_zero, add_zero]
    · rcases SA.sum_two u hu0 with huSA | ⟨v₁, hv₁, v₂, hv₂, hsum⟩
      · simpa using hf_step 0 u huSA
      · rw [← hsum]
        calc f (v₁ + v₂) = f (0 + v₁ + v₂) := by congr 1; abel
          _ = f (0 + v₁) + c₀ • v₂ := hf_step _ v₂ hv₂
          _ = f 0 + c₀ • v₁ + c₀ • v₂ := by rw [hf_step 0 v₁ hv₁]
          _ = f 0 + c₀ • (v₁ + v₂) := by rw [smul_add, add_assoc]
  -- Step 7: Fixed-point-freeness forces `c₀ = 1`!
  have hc₀_eq1 : c₀ = 1 := by
    by_contra hne1
    have h1c : (1 - c₀ : K_q) ≠ 0 := sub_ne_zero.2 (Ne.symm hne1)
    let u₀ : A := (1 - c₀)⁻¹ • f 0
    apply hf_fpf u₀
    rw [hf_aff u₀]
    have hcalc : f 0 + c₀ • ((1 - c₀)⁻¹ • f 0) = (1 + c₀ * (1 - c₀)⁻¹) • f 0 := by
      rw [add_smul, one_smul, smul_smul]
    rw [hcalc]
    have hsc : (1 : K_q) + c₀ * (1 - c₀)⁻¹ = (1 - c₀)⁻¹ := by field_simp [h1c]; ring
    rw [hsc]
  intro u; rw [hf_aff u, hc₀_eq1, one_smul, add_comm]

/-! ### Section 2: Completeness of `c2RecoverTransPerms` -/

set_option maxHeartbeats 1000000 in
/-- Exact completeness of `c2RecoverTransPerms`: given a pure-tensor graph `Γ` and Cartesian coordinates
`(basisSpaces, coordArr, wBas)`, `c2RecoverTransPerms` returns a list consisting EXCLUSIVELY of true
translations `addV d` (`d ≠ 0`), and containing EVERY nonzero factor translation `addV (v ⊗ wBas t)`
for all `t : Fin b` and `v : A \ {0}`. -/
lemma c2RecoverTransPerms_complete {p f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hf0 : 1 ≤ f₀) (hfdQ : f₀ ≤ dQ) (ha0 : 14 ≤ a₀) (hb : 2 ≤ b) (h6b : 6 * b ≤ a₀)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {O : GOracle} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hO : Level0Spec O)
    {Γ : GraphData} (hΓN : Γ.N = f.natDegree)
    {τ : Fin Γ.N ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {X : Subgroup (Perm (Fin a₀ → GaloisField p dQ))}
    {G''_A : Set (Perm (Fin a₀ → GaloisField p dQ))}
    {SA : C2GoodSetA alg X G''_A}
    {src0 : Fin Γ.N}
    {basisSpaces : List (List (Fin Γ.N))} {coordArr : Array (List (Fin Γ.N))}
    {wBas : Fin b → Fin b → GaloisField p f₀}
    (hG_trans : letI := alg; ∀ d : TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀),
      (finCongr hΓN).permCongr (τ.trans ((Equiv.addRight d).trans τ.symm)) ∈ GalLab f ℓ)
    (hG_has_diag : letI := alg; ∀ (t s : Fin b), s ≠ t →
      ∃ Γ' ∈ (symOrbitalGraphsP f a).run O, ∃ hN' : Γ'.N = Γ.N,
        ∃ pg' : C2PureGraph alg Γ' ((finCongr hN').trans τ) SA, wBas t + wBas s ∈ pg'.WB)
    (hind : LinearIndependent (GaloisField p f₀) wBas)
    (hbs_len : basisSpaces.length = b)
    (hca_sz : coordArr.size = Γ.N)
    (hbs_spec : letI := alg; ∀ t : Fin b, (basisSpaces.getD t.1 []).Nodup ∧
      (basisSpaces.getD t.1 []).length = (p ^ dQ) ^ a₀ ∧
      ∀ y, y ∈ basisSpaces.getD t.1 [] ↔ ∃ v : Fin a₀ → GaloisField p dQ, τ y - τ src0 = v ⊗ₜ[GaloisField p f₀] wBas t)
    (hca_spec : letI := alg; ∀ x : Fin Γ.N, (coordArr.getD x.1 []).length = b ∧
      (∀ t : Fin b, (coordArr.getD x.1 []).getD t.1 src0 ∈ basisSpaces.getD t.1 []) ∧
      τ x - τ src0 = ∑ t : Fin b, (τ ((coordArr.getD x.1 []).getD t.1 src0) - τ src0)) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let graphs := (symOrbitalGraphsP f a).run O
    let perms := c2RecoverTransPerms Γ graphs src0 basisSpaces coordArr
    let addV (d : TensorProduct K_q (Fin a₀ → K_Q) (Fin b → K_q)) : Perm (Fin Γ.N) :=
      τ.trans ((Equiv.addRight d).trans τ.symm)
    (∀ π ∈ perms, ∃ d : TensorProduct K_q (Fin a₀ → K_Q) (Fin b → K_q), d ≠ 0 ∧ π = addV d) ∧
    (∀ (t : Fin b) (v : Fin a₀ → K_Q), v ≠ 0 → addV (v ⊗ₜ[K_q] wBas t) ∈ perms) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let graphs := (symOrbitalGraphsP f a).run O
  let addV (d : TensorProduct K_q A B) : Perm (Fin Γ.N) := τ.trans ((Equiv.addRight d).trans τ.symm)
  let m := (p ^ dQ) ^ a₀
  let hbas : Module.Basis (Fin b) K_q B :=
    Module.Basis.mk hind
      (Submodule.eq_top_of_finrank_eq
        (by rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun])).ge
  -- Helper: every `Γ'' ∈ graphs` has `Γ''.N = Γ.N` and is invariant under EVERY `addV d`!
  have hgraphs_spec := symOrbitalGraphsP_spec hO hg
  have hgraph_N : ∀ Γ'' ∈ graphs, Γ''.N = Γ.N := fun Γ'' hΓ'' => (hgraphs_spec.1 Γ'' hΓ'').1.trans hΓN.symm
  have hok_addV : ∀ d : TensorProduct K_q A B,
      (graphs.all fun Γ'' =>
        if hN'' : Γ''.N = Γ.N then
          (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
              Γ''.adj (Fin.cast hN''.symm (addV d x)) (Fin.cast hN''.symm (addV d y))
        else false) = true := fun d => by
    refine List.all_eq_true.2 fun Γ'' hΓ'' => ?_
    obtain ⟨hN_f, hsymm, hirr, hinv_all, _⟩ := hgraphs_spec.1 Γ'' hΓ''
    have hN'' : Γ''.N = Γ.N := hN_f.trans hΓN.symm
    rw [dite_cond_eq_true (eq_true hN'')]
    refine List.all_eq_true.2 fun x _ => List.all_eq_true.2 fun y _ => beq_iff_eq.2 ?_
    have hadj_iff : ∀ u v : Fin Γ''.N, Γ''.adj u v = true ↔ Γ''.toGraph.Adj u v := fun u v => by
      simp only [GraphData.toGraph, hsymm v u, or_self]
      exact ⟨fun h => ⟨fun heq => by subst heq; simp [hirr] at h, h⟩, fun h => h.2⟩
    have hinv := hinv_all ((finCongr hΓN).permCongr (addV d)) (hG_trans d) (Fin.cast hΓN x) (Fin.cast hΓN y)
    have hcast : ∀ z : Fin Γ.N, Fin.cast hN''.symm z = finCongr hN_f.symm (Fin.cast hΓN z) := fun z => Fin.ext rfl
    have hact : ∀ z : Fin Γ.N, ((finCongr hΓN).permCongr (addV d)) (Fin.cast hΓN z) = Fin.cast hΓN (addV d z) := fun z => by
      simp [Equiv.permCongr_apply]
    rw [hact x, hact y] at hinv
    rw [Bool.eq_iff_iff, hadj_iff, hadj_iff, hcast x, hcast y, hcast (addV d x), hcast (addV d y)]
    exact hinv.symm
  -- Helper: unique coordinate extraction: for `x = τ.symm (τ src0 + ∑ k, u k ⊗ wBas k)`, `(coordArr[x])[k] = τ.symm (τ src0 + u k ⊗ wBas k)`.
  have hcoord_of_sum : ∀ (u : Fin b → A) (t : Fin b),
      (coordArr.getD (τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k)).1 []).getD t.1 src0 =
        τ.symm (τ src0 + u t ⊗ₜ[K_q] wBas t) := fun u t => by
    set x := τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k)
    have hmem : ∀ k : Fin b, ∃ v : A, τ ((coordArr.getD x.1 []).getD k.1 src0) - τ src0 = v ⊗ₜ[K_q] wBas k :=
      fun k => ((hbs_spec k).2.2 _).1 ((hca_spec x).2.1 k)
    let u' : Fin b → A := fun k => Classical.choose (hmem k)
    have hu' : ∀ k : Fin b, τ ((coordArr.getD x.1 []).getD k.1 src0) - τ src0 = u' k ⊗ₜ[K_q] wBas k :=
      fun k => Classical.choose_spec (hmem k)
    have hsum : ∑ k : Fin b, u' k ⊗ₜ[K_q] wBas k = ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k := by
      have h1 := (hca_spec x).2.2
      rw [show τ x - τ src0 = ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k by simp [x]] at h1
      rw [h1]; exact Finset.sum_congr rfl fun k _ => (hu' k).symm
    have heq := congrFun (c2_tensor_sum_unique hind hsum) t
    have ht := hu' t; rw [heq] at ht
    exact τ.injective (by rw [Equiv.apply_symm_apply]; exact eq_add_of_sub_eq' ht)
  have hm_head : (basisSpaces.headD []).length = m := by
    cases hbs : basisSpaces with
    | nil => rw [hbs] at hbs_len; simp at hbs_len; omega
    | cons a tl => have := (hbs_spec ⟨0, by omega⟩).2.1; simpa [hbs] using this
  -- Analyze `factorPerms t` for any `t : Fin b`!
  have hfactor : ∀ t : Fin b,
      let fp := (graphs.findSome? fun (Γ' : GraphData) =>
        let ps := (if hN : Γ'.N = Γ.N then
          let cast21 : Fin Γ'.N → Fin Γ.N := Fin.cast hN
          let cast12 : Fin Γ.N → Fin Γ'.N := Fin.cast hN.symm
          let spaces0 := (c2RowSpacesAt Γ' (cast12 src0)).map (·.map cast21)
          let diags := spaces0.filter fun D0 =>
            D0.length == m &&
              ((D0.map fun z => (coordArr.getD z.1 []).getD t.1 src0).eraseDups).length == m &&
              (List.range b).any fun s => s != t.1 &&
                ((D0.map fun z => (coordArr.getD z.1 []).getD s src0).eraseDups).length == m
          (diags.findSome? fun D0 =>
            let ps := ((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
              let spacesP := (c2RowSpacesAt Γ' (cast12 p)).map (·.map cast21)
              let cands := spacesP.filter fun Dp =>
                Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                  Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
              match cands with
              | [Dp] =>
                let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                  (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                    (Dp.find? fun z' => (List.range b).all fun k =>
                      k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                        (u, (coordArr.getD z'.1 []).getD t.1 src0)
                if pairs.length == m then
                  let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                  let tbl := (List.finRange Γ.N).map fun x =>
                    (List.finRange Γ.N).find? fun y =>
                      coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                  if tbl.all Option.isSome then
                    (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                      if (graphs.all fun Γ'' =>
                          if hN'' : Γ''.N = Γ.N then
                            (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                              Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                                Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                          else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                        some π
                      else none
                  else none
                else none
              | _ => none
            if ps.length == m - 1 then some ps else none).getD []
        else [])
        if ps.isEmpty then none else some ps).getD []
      (∀ π ∈ fp, ∃ v : A, v ≠ 0 ∧ π = addV (v ⊗ₜ[K_q] wBas t)) ∧
      (∀ v : A, v ≠ 0 → addV (v ⊗ₜ[K_q] wBas t) ∈ fp) := by
    intro t
    -- Pick `s ≠ t` (possible since `2 ≤ b`) and `Γ_diag ∈ graphs` with `wBas t + wBas s ∈ pgDiag.WB`!
    let s : Fin b := if t.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hts : s ≠ t := by
      dsimp only [s]; split_ifs with ht0
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; exact ht0 (congrArg Fin.val h).symm
    obtain ⟨Γ_diag, hΓd_mem, hNd, pgDiag, hdiag_WB⟩ := hG_has_diag t s hts
    -- First: ANY `π` produced by `permsFrom Γ'` for ANY `Γ' ∈ graphs` MUST equal `addV (τ p - τ src0)`!
    have hsound_any : ∀ (Γ' : GraphData) (D0 : List (Fin Γ.N)) (p : Fin Γ.N) (π : Perm (Fin Γ.N)),
        p ∈ (basisSpaces.getD t.1 []).filter (· != src0) →
        (∃ pairs : List (Fin Γ.N × Fin Γ.N),
          let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
          let tbl := (List.finRange Γ.N).map fun x =>
            (List.finRange Γ.N).find? fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
          tbl.all Option.isSome = true ∧
          c2PermOfFun Γ.N (fun x => (tbl.getD x.1 none).getD x) = some π ∧
          (graphs.all fun Γ'' =>
            if hN'' : Γ''.N = Γ.N then
              (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                  Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
            else false) = true ∧
          π src0 = p ∧
          (List.finRange Γ.N).all (fun x => π x != x) = true) →
        π = addV (τ p - τ src0) := by
      intro Γ' D0 p π hp_mem ⟨pairs, htbl_all, hperm_eq, hok_inv, hπ0, hfpf_b⟩
      set fi : Fin Γ.N → Fin Γ.N := fun u => ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
      -- From `c2PermOfFun = some π`, `π x = y` where `coordArr[y] = (coordArr[x]).mapIdx (k==t ? fi v : v)`!
      have hπ_coord : ∀ x : Fin Γ.N,
          coordArr.getD (π x).1 [] = (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v := fun x => by
        have hsome : ((List.finRange Γ.N).find? fun y =>
            coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v).isSome = true :=
          List.all_eq_true.1 htbl_all _ (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩)
        obtain ⟨y, hfd⟩ : ∃ y, (List.finRange Γ.N).find? (fun y =>
            coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v) = some y := by
          cases h : (List.finRange Γ.N).find? (fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v) with
          | none => rw [h] at hsome; simp at hsome
          | some y => exact ⟨y, rfl⟩
        have hπx : π x = y := by
          have hs := c2PermOfFun_sound hperm_eq x
          rw [hs]
          show (((List.finRange Γ.N).map fun z => (List.finRange Γ.N).find? fun y =>
              coordArr.getD y.1 [] == (coordArr.getD z.1 []).mapIdx fun k v => if k == t.1 then fi v else v).getD x.1 none).getD x = y
          have h1 : ((List.finRange Γ.N).map fun z => (List.finRange Γ.N).find? fun y =>
              coordArr.getD y.1 [] == (coordArr.getD z.1 []).mapIdx fun k v => if k == t.1 then fi v else v).getD x.1 none = some y := by
            rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
            exact hfd
          rw [h1, Option.getD_some]
        rw [hπx]
        exact beq_iff_eq.1 (List.find?_some (a := y) hfd)
      -- Since `π` maps `x` to `y` with `coordArr[y][t] = fi (coordArr[x][t])`, `fi` maps `basisSpaces[t]` into `basisSpaces[t]`!
      have hfi_mem : ∀ v : A, fi (τ.symm (τ src0 + v ⊗ₜ[K_q] wBas t)) ∈ basisSpaces.getD t.1 [] := fun v => by
        set u := τ.symm (τ src0 + v ⊗ₜ[K_q] wBas t)
        have huc : (coordArr.getD u.1 []).getD t.1 src0 = u := by
          have hsum : (∑ k : Fin b, (if k = t then v else 0) ⊗ₜ[K_q] wBas k) = v ⊗ₜ[K_q] wBas t := by
            have hterm : ∀ k : Fin b, (if k = t then v else 0) ⊗ₜ[K_q] wBas k
                = if k = t then v ⊗ₜ[K_q] wBas k else 0 := by
              intro k; by_cases h : k = t <;> simp [h]
            simp only [hterm]
            rw [Finset.sum_ite_eq']
            simp
          have h := hcoord_of_sum (fun k => if k = t then v else 0) t
          rw [hsum] at h
          simpa [u] using h
        have h1 := congrArg (fun l => l.getD t.1 src0) (hπ_coord u)
        have hlt : t.1 < (coordArr.getD u.1 []).length := by rw [(hca_spec u).1]; exact t.2
        have h2 : ((coordArr.getD u.1 []).mapIdx fun k val => if k == t.1 then fi val else val).getD t.1 src0 = fi u := by
          rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [← List.getD_eq_getElem _ src0 hlt]
          exact congrArg fi huc
        rw [h2] at h1; rw [← h1]; exact (hca_spec (π u)).2.1 t
      -- Define `fA : A → A` so `τ (fi (τ.symm (τ src0 + v ⊗ wBas t))) - τ src0 = fA v ⊗ wBas t`!
      let fA (v : A) : A := Classical.choose (((hbs_spec t).2.2 _).1 (hfi_mem v))
      have hfA : ∀ v : A, τ (fi (τ.symm (τ src0 + v ⊗ₜ[K_q] wBas t))) - τ src0 = fA v ⊗ₜ[K_q] wBas t :=
        fun v => Classical.choose_spec (((hbs_spec t).2.2 _).1 (hfi_mem v))
      -- Verify `π` acts as single-factor map `fA` on factor `t`!
      have hπ_act : ∀ u : Fin b → A,
          τ (π (τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k))) =
            τ src0 + ∑ k : Fin b, (if k = t then fA (u t) else u k) ⊗ₜ[K_q] wBas k := fun u => by
        set x := τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k)
        have hsum := (hca_spec (π x)).2.2
        have hterm : ∀ k : Fin b, τ ((coordArr.getD (π x).1 []).getD k.1 src0) - τ src0 =
            (if k = t then fA (u t) else u k) ⊗ₜ[K_q] wBas k := fun k => by
          rw [hπ_coord x]
          have hlt : k.1 < (coordArr.getD x.1 []).length := by rw [(hca_spec x).1]; exact k.2
          rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; exact hlt), List.getElem_mapIdx]
          have hxk : (coordArr.getD x.1 [])[k.1]'hlt = τ.symm (τ src0 + u k ⊗ₜ[K_q] wBas k) := by
            rw [← List.getD_eq_getElem _ src0 hlt]; exact hcoord_of_sum u k
          rw [hxk]
          by_cases hkt : k = t
          · subst hkt; simp [hfA]
          · have hne : (k.1 == t.1) = false := beq_false_of_ne (fun h => hkt (Fin.ext h))
            simp [hne, hkt]
        rw [Finset.sum_congr rfl fun k _ => hterm k] at hsum
        exact eq_add_of_sub_eq' hsum
      -- Verify `π` preserves `Γ_diag` (transported to `Fin Γ.N`) and is fixed-point-free!
      let castD : Fin Γ.N → Fin Γ_diag.N := Fin.cast hNd.symm
      let πD : Perm (Fin Γ_diag.N) := (finCongr hNd.symm).permCongr π
      have hpresD : ∀ x y : Fin Γ_diag.N, c2Adj Γ_diag x y = c2Adj Γ_diag (πD x) (πD y) := fun x y => by
        have hokD := List.all_eq_true.1 hok_inv Γ_diag hΓd_mem
        rw [dite_cond_eq_true (eq_true hNd)] at hokD
        have hxy := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hokD (Fin.cast hNd x) (List.mem_finRange _))
          (Fin.cast hNd y) (List.mem_finRange _))
        have hyx := beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hokD (Fin.cast hNd y) (List.mem_finRange _))
          (Fin.cast hNd x) (List.mem_finRange _))
        have hπx : πD x = Fin.cast hNd.symm (π (Fin.cast hNd x)) := by simp [πD, Equiv.permCongr_apply]
        have hπy : πD y = Fin.cast hNd.symm (π (Fin.cast hNd y)) := by simp [πD, Equiv.permCongr_apply]
        have hx0 : Fin.cast hNd.symm (Fin.cast hNd x) = x := Fin.ext rfl
        have hy0 : Fin.cast hNd.symm (Fin.cast hNd y) = y := Fin.ext rfl
        rw [hx0, hy0] at hxy hyx
        have hne : (x != y) = (πD x != πD y) := by
          by_cases h : x = y
          · subst h; simp
          · have h' : πD x ≠ πD y := fun hh => h (πD.injective hh)
            have h1 : (x != y) = true := bne_iff_ne.2 h
            have h2 : (πD x != πD y) = true := bne_iff_ne.2 h'
            rw [h1, h2]
        simp only [c2Adj, hne, hπx, hπy, hxy, hyx]
      have hfpfD : ∀ x : Fin Γ_diag.N, πD x ≠ x := fun x h => by
        have h1 : π (Fin.cast hNd x) = Fin.cast hNd x := by
          have := congrArg (Fin.cast hNd) h; simpa [πD, Equiv.permCongr_apply] using this
        have h2 := bne_iff_ne.1 (List.all_eq_true.1 hfpf_b (Fin.cast hNd x) (List.mem_finRange _))
        exact h2 h1
      have hπD_act : ∀ u : Fin b → A,
          ((finCongr hNd).trans τ) (πD (((finCongr hNd).trans τ).symm
            (((finCongr hNd).trans τ) (Fin.cast hNd.symm src0) + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k))) =
            ((finCongr hNd).trans τ) (Fin.cast hNd.symm src0) +
              ∑ k : Fin b, (if k = t then fA (u t) else u k) ⊗ₜ[K_q] wBas k := fun u => by
        simpa [πD, Equiv.permCongr_apply] using hπ_act u
      have hfA_trans := c2_singleFactor_pres_diag_is_trans hf0 hfdQ ha0 alg pgDiag (Fin.cast hNd.symm src0)
        hind hts hdiag_WB hπD_act hpresD hfpfD
      -- Deduce `fA 0 ⊗ wBas t = τ p - τ src0` from `π src0 = p`, hence `π = addV (τ p - τ src0)`!
      have h0_eq : fA 0 ⊗ₜ[K_q] wBas t = τ p - τ src0 := by
        have h1 := hπ_act (fun _ => 0)
        simp only [TensorProduct.zero_tmul, Finset.sum_const_zero, add_zero, Equiv.symm_apply_apply, hπ0] at h1
        have h2 : ∑ k : Fin b, (if k = t then fA 0 else 0) ⊗ₜ[K_q] wBas k = fA 0 ⊗ₜ[K_q] wBas t := by
          have hterm : ∀ k : Fin b, (if k = t then fA 0 else 0) ⊗ₜ[K_q] wBas k
              = if k = t then fA 0 ⊗ₜ[K_q] wBas k else 0 := by
            intro k; by_cases h : k = t <;> simp [h]
          simp only [hterm]
          rw [Finset.sum_ite_eq']
          simp
        rw [h2] at h1; exact eq_sub_iff_add_eq'.2 h1.symm
      refine Equiv.ext fun x => ?_
      have hx_exp : ∃ u : Fin b → A, x = τ.symm (τ src0 + ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k) := by
        have hex : ∀ z : TensorProduct K_q A B, ∃ u : Fin b → A, z = ∑ k : Fin b, u k ⊗ₜ[K_q] wBas k := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul v w0 =>
            exact ⟨fun k => hbas.repr w0 k • v, by
              have hw0 : w0 = ∑ k : Fin b, hbas.repr w0 k • wBas k := by simpa [hbas, Module.Basis.coe_mk] using (hbas.sum_repr w0).symm
              conv_lhs => rw [hw0, TensorProduct.tmul_sum]
              exact Finset.sum_congr rfl fun k _ => (TensorProduct.smul_tmul _ v (wBas k)).symm⟩
          | add z1 z2 ih1 ih2 =>
            obtain ⟨u1, hu1⟩ := ih1
            obtain ⟨u2, hu2⟩ := ih2
            exact ⟨fun k => u1 k + u2 k, by
              rw [hu1, hu2, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun k _ => (TensorProduct.add_tmul _ _ _).symm⟩
        obtain ⟨u, hu⟩ := hex (τ x - τ src0)
        exact ⟨u, τ.injective (by rw [Equiv.apply_symm_apply, ← hu, add_sub_cancel])⟩
      obtain ⟨u, rfl⟩ := hx_exp
      apply τ.injective
      rw [hπ_act u]
      have hadd_sum : ∑ k : Fin b, (if k = t then fA (u t) else u k) ⊗ₜ[K_q] wBas k =
          (∑ k : Fin b, u k ⊗ₜ[K_q] wBas k) + fA 0 ⊗ₜ[K_q] wBas t := by
        have hsingle : fA 0 ⊗ₜ[K_q] wBas t = ∑ k : Fin b, (if k = t then fA 0 ⊗ₜ[K_q] wBas t else 0) := by
          simp [Finset.sum_ite_eq']
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkt : k = t
        · subst hkt; rw [if_pos rfl, if_pos rfl, hfA_trans (u k), TensorProduct.add_tmul]
        · rw [if_neg hkt, if_neg hkt, add_zero]
      rw [hadd_sum, h0_eq]
      simp [addV, add_assoc]
    -- Second: Prove `permsFrom Γ_diag` is NONEMPTY (at `D0 = src0 + A ⊗ (wBas t + wBas s)`, every `p ∈ atSpace \ {src0}` produces `addV (τ p - τ src0)`)!
    have key6 : ∀ (X : List (Perm (Fin Γ.N))) (n : ℕ) (y : List (Perm (Fin Γ.N))),
        (let ps := X; if ps.length == n then some ps else none) = some y → y = X ∧ y.length = n := by
      intro X n y h
      dsimp only at h
      by_cases hc : (X.length == n) = true
      · rw [if_pos hc] at h
        have hxy : y = X := (Option.some.inj h).symm
        exact ⟨hxy, by rw [hxy]; exact beq_iff_eq.1 hc⟩
      · rw [if_neg hc] at h
        exact absurd h (by simp)

    have hdiag_nonempty :
        ((if hN : Γ_diag.N = Γ.N then
          let cast21 : Fin Γ_diag.N → Fin Γ.N := Fin.cast hN
          let cast12 : Fin Γ.N → Fin Γ_diag.N := Fin.cast hN.symm
          let spaces0 := (c2RowSpacesAt Γ_diag (cast12 src0)).map (·.map cast21)
          let diags := spaces0.filter fun D0 =>
            D0.length == m &&
              ((D0.map fun z => (coordArr.getD z.1 []).getD t.1 src0).eraseDups).length == m &&
              (List.range b).any fun s' => s' != t.1 &&
                ((D0.map fun z => (coordArr.getD z.1 []).getD s' src0).eraseDups).length == m
          (diags.findSome? fun D0 =>
            let ps := ((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
              let spacesP := (c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)
              let cands := spacesP.filter fun Dp =>
                Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                  Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
              match cands with
              | [Dp] =>
                let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                  (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                    (Dp.find? fun z' => (List.range b).all fun k =>
                      k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                        (u, (coordArr.getD z'.1 []).getD t.1 src0)
                if pairs.length == m then
                  let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                  let tbl := (List.finRange Γ.N).map fun x =>
                    (List.finRange Γ.N).find? fun y =>
                      coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                  if tbl.all Option.isSome then
                    (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                      if (graphs.all fun Γ'' =>
                          if hN'' : Γ''.N = Γ.N then
                            (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                              Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                                Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                          else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                        some π
                      else none
                  else none
                else none
              | _ => none
            if ps.length == m - 1 then some ps else none).getD []
        else [])).isEmpty = false := by
      rw [dite_cond_eq_true (eq_true hNd)]
      dsimp only
      let cast21 : Fin Γ_diag.N → Fin Γ.N := Fin.cast hNd
      let cast12 : Fin Γ.N → Fin Γ_diag.N := Fin.cast hNd.symm
      have hrowD0 := c2RowSpacesAt_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 src0)
      obtain ⟨D0G, ⟨hD0G_mem, hD0G_iff⟩, _⟩ := hrowD0.2 (wBas t + wBas s) hdiag_WB
      have hD0G_nd := (hrowD0.1 D0G hD0G_mem).1
      have hD0G_len := (hrowD0.1 D0G hD0G_mem).2.1
      let D0 := D0G.map cast21
      have hD0_iff : ∀ y : Fin Γ.N, y ∈ D0 ↔ ∃ v : A, τ y - τ src0 = v ⊗ₜ[K_q] (wBas t + wBas s) := fun y => by
        simp only [D0, List.mem_map]; constructor
        · rintro ⟨z, hz, rfl⟩; simpa [cast21, cast12] using (hD0G_iff z).1 hz
        · rintro ⟨v, hv⟩; exact ⟨cast12 y, (hD0G_iff (cast12 y)).2 ⟨v, by simpa [cast12] using hv⟩, Fin.ext rfl⟩
      have hD0_len : D0.length = m := by simp only [D0, List.length_map, hD0G_len, m]
      have hD0_proj : ∀ k : Fin b, k = t ∨ k = s →
          ((D0.map fun z => (coordArr.getD z.1 []).getD k.1 src0).eraseDups).length = m := fun k hk => by
        have hsub : ∀ y : Fin Γ.N, y ∈ (D0.map fun z => (coordArr.getD z.1 []).getD k.1 src0).eraseDups ↔ y ∈ basisSpaces.getD k.1 [] := fun y => by
          rw [List.mem_eraseDups, List.mem_map]; constructor
          · rintro ⟨z, _, rfl⟩; exact (hca_spec z).2.1 k
          · intro hy
            obtain ⟨v, hv⟩ := ((hbs_spec k).2.2 y).1 hy
            let uF : Fin b → A := fun j => if j = t then v else if j = s then v else 0
            let z := τ.symm (τ src0 + ∑ j : Fin b, uF j ⊗ₜ[K_q] wBas j)
            have hz_sum : ∑ j : Fin b, uF j ⊗ₜ[K_q] wBas j = v ⊗ₜ[K_q] (wBas t + wBas s) := by
              rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [uF, hjt.1, hjt.2])
                (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
              simp [uF, hts, TensorProduct.tmul_add]
            refine ⟨z, (hD0_iff z).2 ⟨v, by simp [z, hz_sum]⟩, ?_⟩
            rw [hcoord_of_sum uF k]
            have huk : uF k = v := by rcases hk with rfl | rfl <;> simp [uF, hts]
            rw [huk]; exact τ.injective (by rw [Equiv.apply_symm_apply, eq_add_of_sub_eq' hv])
        have hnd_ed : ∀ l : List (Fin Γ.N), l.eraseDups.Nodup := by
          intro l
          have H : ∀ n, ∀ l : List (Fin Γ.N), l.length = n → l.eraseDups.Nodup := by
            intro n
            induction n using Nat.strong_induction_on with
            | ind n ih =>
              intro l hl
              cases l with
              | nil => simp
              | cons a as =>
                rw [List.eraseDups_cons, List.nodup_cons]
                refine ⟨?_, ?_⟩
                · intro hm
                  rw [List.mem_eraseDups, List.mem_filter] at hm
                  simpa using hm.2
                · exact ih (as.filter fun b => !b == a).length (by
                    have hle := List.length_filter_le (fun b => !b == a) as
                    simp only [List.length_cons] at hl
                    omega) (as.filter fun b => !b == a) rfl
          exact H l.length l rfl
        have hnd1 := hnd_ed (D0.map fun z => (coordArr.getD z.1 []).getD k.1 src0)
        rw [← List.toFinset_card_of_nodup hnd1]
        change #(D0.map fun z => (coordArr.getD z.1 []).getD k.1 src0).eraseDups.toFinset = (p ^ dQ) ^ a₀
        rw [← (hbs_spec k).2.1, ← List.toFinset_card_of_nodup (hbs_spec k).1]
        congr 1; ext y
        rw [List.mem_toFinset, List.mem_toFinset]
        exact hsub y
      have hD0_in_diags : D0 ∈ ((c2RowSpacesAt Γ_diag (cast12 src0)).map (·.map cast21)).filter fun D0 =>
          D0.length == m &&
            ((D0.map fun z => (coordArr.getD z.1 []).getD t.1 src0).eraseDups).length == m &&
            (List.range b).any fun s' => s' != t.1 &&
              ((D0.map fun z => (coordArr.getD z.1 []).getD s' src0).eraseDups).length == m := by
        rw [List.mem_filter]; refine ⟨List.mem_map.2 ⟨D0G, hD0G_mem, rfl⟩, ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range, bne_iff_ne]
        exact ⟨⟨hD0_len, hD0_proj t (Or.inl rfl)⟩, s.1, s.2, fun h => hts (Fin.ext h), hD0_proj s (Or.inr rfl)⟩
      -- Show `ps` at `D0` succeeds for EVERY `p ∈ atSpace.filter (· != src0)` (length `m - 1`)!
      have hD0_ok : ∀ p ∈ (basisSpaces.getD t.1 []).filter (· != src0),
          ∃ π, (let spacesP := (c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)
            let cands := spacesP.filter fun Dp =>
              Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
            match cands with
            | [Dp] =>
              let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                  (Dp.find? fun z' => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                      (u, (coordArr.getD z'.1 []).getD t.1 src0)
              if pairs.length == m then
                let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                let tbl := (List.finRange Γ.N).map fun x =>
                  (List.finRange Γ.N).find? fun y =>
                    coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                if tbl.all Option.isSome then
                  (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                    if (graphs.all fun Γ'' =>
                        if hN'' : Γ''.N = Γ.N then
                          (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                              Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                        else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                      some π
                    else none
                else none
              else none
            | _ => none) = some π := by
        intro p hp
        rcases List.mem_filter.1 hp with ⟨hp_sp, hp_ne⟩
        have hp_ne' : p ≠ src0 := bne_iff_ne.1 hp_ne
        obtain ⟨vp, hvp⟩ := ((hbs_spec t).2.2 p).1 hp_sp
        have hvp_nz : vp ≠ 0 := fun h0 => hp_ne' (τ.injective (sub_eq_zero.1 (by rw [hvp, h0, TensorProduct.zero_tmul])))
        have hrowDp := c2RowSpacesAt_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p)
        obtain ⟨DpG, ⟨hDpG_mem, hDpG_iff⟩, hDpG_uniq⟩ := hrowDp.2 (wBas t + wBas s) hdiag_WB
        have hDpG_len := (hrowDp.1 DpG hDpG_mem).2.1
        let Dp := DpG.map cast21
        have hDp_iff : ∀ y : Fin Γ.N, y ∈ Dp ↔ ∃ v : A, τ y - τ p = v ⊗ₜ[K_q] (wBas t + wBas s) := fun y => by
          simp only [Dp, List.mem_map]; constructor
          · rintro ⟨z, hz, rfl⟩; simpa [cast21, cast12] using (hDpG_iff z).1 hz
          · rintro ⟨v, hv⟩; exact ⟨cast12 y, (hDpG_iff (cast12 y)).2 ⟨v, by simpa [cast12] using hv⟩, Fin.ext rfl⟩
        -- Prove `cands = [Dp]`!
        have hcands_eq : (((c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)).filter fun S =>
            S.length == m && !(S.any fun z' => D0.any (· == z')) &&
              S.all fun z' => D0.any fun z => (List.range b).all fun k =>
                k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0) = [Dp] := by
          have hpred : ∀ SG ∈ c2RowSpacesAt Γ_diag (cast12 p),
              let S := SG.map cast21
              (S.length == m && !(S.any fun z' => D0.any (· == z')) &&
                S.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0) = true ↔ SG = DpG := by
            intro SG hSG
            obtain ⟨_, hSG_len, w', hw', hSG_iff⟩ := hrowDp.1 SG hSG
            have hS_iff : ∀ y : Fin Γ.N, y ∈ SG.map cast21 ↔ ∃ v : A, τ y - τ p = v ⊗ₜ[K_q] w' := fun y => by
              simp only [List.mem_map]; constructor
              · rintro ⟨z, hz, rfl⟩; simpa [cast21, cast12] using (hSG_iff z).1 hz
              · rintro ⟨v, hv⟩; exact ⟨cast12 y, (hSG_iff (cast12 y)).2 ⟨v, by simpa [cast12] using hv⟩, Fin.ext rfl⟩
            constructor
            · intro hok
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.any_eq_true] at hok
              have hdisj : ∀ z', z' ∈ SG.map cast21 → z' ∉ D0 := fun z' hz' hz0 =>
                Bool.false_ne_true (hok.1.2.symm.trans (List.any_eq_true.2 ⟨z', hz', List.any_eq_true.2 ⟨z', hz0, beq_self_eq_true _⟩⟩))
              -- Expand `w' = ∑ k, c k • wBas k`:
              let c : Fin b → K_q := fun k => hbas.repr w' k
              have hw'_exp : w' = ∑ k : Fin b, c k • wBas k := by simpa [c, hbas, Module.Basis.coe_mk] using (hbas.sum_repr w').symm
              -- Check coordinates of `z' = p + vp ⊗ w'` match some `z = u ⊗ (wBas t + wBas s) ∈ D0` for all `k ≠ t`:
              let z' := τ.symm (τ p + vp ⊗ₜ[K_q] w')
              obtain ⟨z, hz0, hmatch⟩ := hok.2 z' ((hS_iff z').2 ⟨vp, by simp [z']⟩)
              obtain ⟨vz, hvz⟩ := (hD0_iff z).1 hz0
              have hz'_sum : τ z' - τ src0 = ∑ k : Fin b, ((if k = t then vp else 0) + c k • vp) ⊗ₜ[K_q] wBas k := by
                have h1 : τ z' - τ src0 = vp ⊗ₜ[K_q] wBas t + vp ⊗ₜ[K_q] w' := by
                  simp only [z', Equiv.apply_symm_apply]; rw [← hvp]; abel
                rw [h1, hw'_exp, TensorProduct.tmul_sum]
                have hsingle : vp ⊗ₜ[K_q] wBas t = ∑ k : Fin b, (if k = t then vp else 0) ⊗ₜ[K_q] wBas k := by
                  have hterm : ∀ k : Fin b, (if k = t then vp else 0) ⊗ₜ[K_q] wBas k
                      = if k = t then vp ⊗ₜ[K_q] wBas k else 0 := by
                    intro k; by_cases h : k = t <;> simp [h]
                  simp only [hterm]
                  rw [Finset.sum_ite_eq']
                  simp
                rw [hsingle, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by
                  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.add_tmul]
              have hz_sum : τ z - τ src0 = ∑ k : Fin b, (if k = t then vz else if k = s then vz else 0) ⊗ₜ[K_q] wBas k := by
                rw [hvz, TensorProduct.tmul_add]
                rw [Finset.sum_eq_add t s hts.symm (fun k _ hkt => by simp [hkt.1, hkt.2])
                  (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
                simp [hts]
              have hc_other : ∀ k : Fin b, k ≠ t → k ≠ s → c k = 0 := fun k hkt hks => by
                have hmk := hmatch k.1 (List.mem_range.2 k.2)
                simp only [Bool.or_eq_true, beq_iff_eq] at hmk
                have hkeq : (coordArr.getD z'.1 []).getD k.1 src0 = (coordArr.getD z.1 []).getD k.1 src0 :=
                  hmk.resolve_left (fun h => hkt (Fin.ext h))
                have hL : (coordArr.getD z'.1 []).getD k.1 src0 = τ.symm (τ src0 + (c k • vp) ⊗ₜ[K_q] wBas k) := by
                  have h := hcoord_of_sum (fun j => (if j = t then vp else 0) + c j • vp) k
                  have hzeq : τ.symm (τ src0 + ∑ j : Fin b, ((if j = t then vp else 0) + c j • vp) ⊗ₜ[K_q] wBas j) = z' := by
                    rw [← hz'_sum, add_sub_cancel, Equiv.symm_apply_apply]
                  rw [hzeq] at h; simpa [hkt] using h
                have hR : (coordArr.getD z.1 []).getD k.1 src0 = τ.symm (τ src0 + (0 : A) ⊗ₜ[K_q] wBas k) := by
                  have h := hcoord_of_sum (fun j => if j = t then vz else if j = s then vz else 0) k
                  have hzeq : τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vz else if j = s then vz else 0) ⊗ₜ[K_q] wBas j) = z := by
                    rw [← hz_sum, add_sub_cancel, Equiv.symm_apply_apply]
                  rw [hzeq] at h; simpa [hkt, hks] using h
                rw [hL, hR] at hkeq
                have htm := congrArg (fun q => τ q - τ src0) hkeq
                simp only [Equiv.apply_symm_apply, add_sub_cancel_left, TensorProduct.zero_tmul] at htm
                have hckv : c k • vp = 0 := by
                  by_contra hnz
                  have hw_nz : wBas k ≠ 0 := hind.ne_zero k
                  exact c2_tmul_ne_zero hnz hw_nz htm
                exact (smul_eq_zero.1 hckv).resolve_right hvp_nz
              have hw'_ts : w' = c t • wBas t + c s • wBas s := by
                rw [hw'_exp, Finset.sum_eq_add t s hts.symm (fun k _ hkt => by rw [hc_other k hkt.1 hkt.2, zero_smul])
                  (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
              -- Disjointness `S ∩ D0 = ∅` forces `c t = c s` (and `c s ≠ 0`)!
              have hct_eq_cs : c t = c s := by
                by_contra hne
                have hdiff_nz : c s - c t ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
                let v0 : A := (c s - c t)⁻¹ • vp
                let y := τ.symm (τ p + v0 ⊗ₜ[K_q] w')
                have hyS : y ∈ SG.map cast21 := (hS_iff y).2 ⟨v0, by simp [y]⟩
                have hy0 : y ∈ D0 := (hD0_iff y).2 ⟨c s • v0, by
                  have hcoeff : vp + c t • v0 = c s • v0 := by
                    have hv : vp = (c s - c t) • v0 := by
                      simp only [v0, smul_smul, mul_inv_cancel₀ hdiff_nz, one_smul]
                    rw [hv, ← add_smul]
                    congr 1
                    ring
                  have h1 : τ y - τ src0 = vp ⊗ₜ[K_q] wBas t + v0 ⊗ₜ[K_q] (c t • wBas t + c s • wBas s) := by
                    simp only [y, Equiv.apply_symm_apply, ← hw'_ts]; rw [← hvp]; abel
                  rw [h1]
                  calc vp ⊗ₜ[K_q] wBas t + v0 ⊗ₜ[K_q] (c t • wBas t + c s • wBas s)
                      = vp ⊗ₜ[K_q] wBas t + (c t • (v0 ⊗ₜ[K_q] wBas t) + c s • (v0 ⊗ₜ[K_q] wBas s)) := by
                        rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
                    _ = (vp + c t • v0) ⊗ₜ[K_q] wBas t + (c s • v0) ⊗ₜ[K_q] wBas s := by
                        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.add_tmul]
                        abel
                    _ = (c s • v0) ⊗ₜ[K_q] wBas t + (c s • v0) ⊗ₜ[K_q] wBas s := by rw [hcoeff]
                    _ = (c s • v0) ⊗ₜ[K_q] (wBas t + wBas s) := by rw [TensorProduct.tmul_add]⟩
                exact hdisj y hyS hy0
              have hcs_nz : c s ≠ 0 := fun h0 => pgDiag.wb_zero_nmem (by
                have h : w' = 0 := by rw [hw'_ts, hct_eq_cs, h0]; simp
                rwa [h] at hw')
              have hw'_eq : w' = c s • (wBas t + wBas s) := by rw [hw'_ts, hct_eq_cs, smul_add]
              exact hDpG_uniq SG ⟨hSG, fun y => by
                rw [hSG_iff y]; constructor
                · rintro ⟨v, hv⟩; exact ⟨c s • v, by rw [hv, hw'_eq]; exact (TensorProduct.smul_tmul (c s) v _).symm⟩
                · rintro ⟨v, hv⟩; exact ⟨(c s)⁻¹ • v, by
                    rw [hv, hw'_eq, ← TensorProduct.smul_tmul, smul_smul, mul_inv_cancel₀ hcs_nz, one_smul]⟩⟩
            · rintro rfl
              simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true, List.any_eq_true,
                List.length_map, hDpG_len, m, true_and]
              refine ⟨Bool.eq_false_iff.2 fun h => ?_, fun z' hz' => ?_⟩
              · obtain ⟨z', hz'p, hz'0⟩ := List.any_eq_true.1 h
                obtain ⟨z0, hz0, hbe⟩ := List.any_eq_true.1 hz'0
                rw [beq_iff_eq.1 hbe] at hz0
                obtain ⟨v1, hv1⟩ := (hDp_iff z').1 hz'p
                obtain ⟨v2, hv2⟩ := (hD0_iff z').1 hz0
                have hdiff : vp ⊗ₜ[K_q] wBas t + (v1 - v2) ⊗ₜ[K_q] (wBas t + wBas s) = 0 := by
                  rw [TensorProduct.sub_tmul, ← hv1, ← hv2, ← hvp]; abel
                have hsum0 : ∑ k : Fin b, (if k = t then vp + (v1 - v2) else if k = s then v1 - v2 else 0) ⊗ₜ[K_q] wBas k =
                    ∑ k : Fin b, (0 : A) ⊗ₜ[K_q] wBas k := by
                  simp only [TensorProduct.zero_tmul, Finset.sum_const_zero]
                  rw [Finset.sum_eq_add t s hts.symm (fun k _ hkt => by simp [hkt.1, hkt.2])
                    (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
                  simp only [hts, ↓reduceIte, TensorProduct.add_tmul]
                  rw [TensorProduct.tmul_add] at hdiff; rw [← hdiff]; abel
                have hc0 := c2_tensor_sum_unique hind hsum0
                have hs0 : v1 - v2 = 0 := by simpa [hts] using congrFun hc0 s
                have ht0 : vp + (v1 - v2) = 0 := by simpa using congrFun hc0 t
                rw [hs0, add_zero] at ht0; exact hvp_nz ht0
              · obtain ⟨v1, hv1⟩ := (hDp_iff z').1 hz'
                let z := τ.symm (τ src0 + v1 ⊗ₜ[K_q] (wBas t + wBas s))
                refine ⟨z, (hD0_iff z).2 ⟨v1, by simp [z]⟩, fun k hk => ?_⟩
                simp only [Bool.or_eq_true, beq_iff_eq]
                by_cases hkt : k = t.1
                · exact Or.inl hkt
                · refine Or.inr ?_
                  let kf : Fin b := ⟨k, List.mem_range.1 hk⟩
                  have hkft : kf ≠ t := fun h => hkt (congrArg Fin.val h)
                  have hz'_eq : z' = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vp + v1 else if j = s then v1 else 0) ⊗ₜ[K_q] wBas j) := by
                    apply τ.injective; rw [Equiv.apply_symm_apply]
                    rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                      (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
                    simp only [hts, ↓reduceIte, TensorProduct.add_tmul]
                    have h1 : τ z' - τ src0 = vp ⊗ₜ[K_q] wBas t + v1 ⊗ₜ[K_q] (wBas t + wBas s) := by
                      rw [← hv1, ← hvp]; abel
                    rw [TensorProduct.tmul_add] at h1
                    have h2 := eq_add_of_sub_eq' h1
                    rw [h2]; abel
                  have hz_eq : z = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then v1 else if j = s then v1 else 0) ⊗ₜ[K_q] wBas j) := by
                    apply τ.injective; simp only [z, Equiv.apply_symm_apply]
                    rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                      (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
                    simp [hts, TensorProduct.tmul_add]
                  have h1 := hcoord_of_sum (fun j => if j = t then vp + v1 else if j = s then v1 else 0) kf
                  have h2 := hcoord_of_sum (fun j => if j = t then v1 else if j = s then v1 else 0) kf
                  rw [← hz'_eq] at h1; rw [← hz_eq] at h2
                  simp only [kf] at h1 h2; rw [h1, h2, if_neg hkft, if_neg hkft]
          have hnd_sp : ((c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)).Nodup := by
            have hndG : (c2RowSpacesAt Γ_diag (cast12 p)).Nodup := by
              have hnd_s : (c2RootSlicesAt Γ_diag (cast12 p)).Nodup := by
                have hnd_c : (graphComponents (c2SliceGraphAt Γ_diag (cast12 p) (Nat.sqrt (c2Nbrs Γ_diag (cast12 p)).length))).Nodup := by
                  rw [graphComponents_eq]
                  exact ((List.nodup_finRange _).filter _).map_on fun i hi j hj hbij => by
                    have hi' : i ∈ compBlock _ i := (mem_compBlock_iff _ i i).2 (SimpleGraph.Reachable.refl i)
                    rw [hbij] at hi'
                    have hij := (mem_compBlock_iff _ j i).1 hi'
                    exact Fin.ext (le_antisymm ((mem_compReps_iff _ i).1 hi j hij.symm) ((mem_compReps_iff _ j).1 hj i hij))
                exact hnd_c.filter _
              exact hnd_s.map_on fun rs1 h1 rs2 h2 hcl => by
                obtain ⟨hrnd1, w1, hw1, hiff1⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p)).1 rs1 h1
                obtain ⟨hrnd2, w2, hw2, hiff2⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p)).1 rs2 h2
                obtain ⟨_, _, hcl1⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p) hw1 hrnd1 hiff1
                obtain ⟨_, _, hcl2⟩ := c2CloseSliceBFS_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p) hw2 hrnd2 hiff2
                obtain ⟨_, _, huniq⟩ := (c2RootSlicesAt_complete hf0 hfdQ ha0 hb h6b alg pgDiag (cast12 p)).2.1 w1 hw1
                obtain ⟨v₀', hv₀'⟩ := SA.nonempty
                have hv₀'_nz : v₀' ≠ 0 := fun h => SA.zero_nmem (h ▸ hv₀')
                have hw1_nz : w1 ≠ 0 := fun h => pgDiag.wb_zero_nmem (h ▸ hw1)
                have hmem2 := (hcl2 (((finCongr hNd).trans τ).symm (((finCongr hNd).trans τ) (cast12 p) + v₀' ⊗ₜ[K_q] w1))).1
                  (hcl ▸ (hcl1 _).2 ⟨v₀', by simp; rfl⟩)
                obtain ⟨v', heq'⟩ := hmem2; simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at heq'
                obtain ⟨c, hc, _, hweq⟩ := (c2_tmul_eq_tmul_iff hv₀'_nz hw1_nz).1 heq'
                have hsmul_q : ∀ (r : K_q) (v : A), (algebraMap K_q K_Q r) • v = r • v :=
                  fun r v => funext fun i => (Algebra.smul_def r (v i)).symm
                exact (huniq rs1 ⟨h1, hiff1⟩).trans (huniq rs2 ⟨h2, fun y => by
                  rw [hiff2 y]; constructor
                  · rintro ⟨v, hv, hy⟩; exact ⟨c⁻¹ • v, by rw [← hsmul_q]; exact SA.smul_closed _ ((map_ne_zero _).2 (inv_ne_zero hc)) v hv,
                      by rw [hy, hweq]; exact (TensorProduct.smul_tmul c⁻¹ v w1).symm⟩
                  · rintro ⟨v, hv, hy⟩; exact ⟨c • v, by rw [← hsmul_q]; exact SA.smul_closed _ ((map_ne_zero _).2 hc) v hv,
                      by rw [hy, hweq, ← TensorProduct.smul_tmul, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩⟩).symm
            exact hndG.map (List.map_injective_iff.2 fun _ _ h => Fin.ext (by simpa [cast21] using congrArg Fin.val h))
          have hflt_nd := hnd_sp.filter (fun S => S.length == m && !(S.any fun z' => D0.any (· == z')) &&
            S.all fun z' => D0.any fun z => (List.range b).all fun k =>
              k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0)
          have hflt_mem : ∀ S, S ∈ ((c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)).filter (fun S =>
              S.length == m && !(S.any fun z' => D0.any (· == z')) &&
                S.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0) ↔ S = Dp := fun S => by
            rw [List.mem_filter, List.mem_map]; constructor
            · rintro ⟨⟨SG, hSG, rfl⟩, hok⟩; rw [(hpred SG hSG).1 hok]
            · rintro rfl; exact ⟨⟨DpG, hDpG_mem, rfl⟩, (hpred DpG hDpG_mem).2 rfl⟩
          cases hfl : ((c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)).filter (fun S =>
              S.length == m && !(S.any fun z' => D0.any (· == z')) &&
                S.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0) with
          | nil => exact absurd ((hflt_mem Dp).2 rfl) (by rw [hfl]; simp)
          | cons a tl =>
            have ha := (hflt_mem a).1 (by rw [hfl]; simp)
            cases tl with
            | nil => rw [ha]
            | cons b' tl' =>
              have hb' := (hflt_mem b').1 (by rw [hfl]; simp)
              rw [hfl] at hflt_nd; exact absurd (by rw [ha, hb']; simp) (List.nodup_cons.1 hflt_nd).1
        -- With `cands = [Dp]`, `pairs` maps every `u = src0 + v ⊗ wBas t ∈ basisSpaces[t]` to `src0 + (v + vp) ⊗ wBas t`!
        have hpairs_each : ∀ u ∈ basisSpaces.getD t.1 [],
            ((D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
              (Dp.find? fun z' => (List.range b).all fun k =>
                k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                  (u, (coordArr.getD z'.1 []).getD t.1 src0)) = some (u, addV (vp ⊗ₜ[K_q] wBas t) u) := by
          intro u hu
          obtain ⟨vu, hvu⟩ := ((hbs_spec t).2.2 u).1 hu
          let z0 := τ.symm (τ src0 + vu ⊗ₜ[K_q] (wBas t + wBas s))
          let z'0 := τ.symm (τ p + vu ⊗ₜ[K_q] (wBas t + wBas s))
          have hz0_D0 : z0 ∈ D0 := (hD0_iff z0).2 ⟨vu, by simp [z0]⟩
          have hz'0_Dp : z'0 ∈ Dp := (hDp_iff z'0).2 ⟨vu, by simp [z'0]⟩
          have hz0_coord : ∀ k : Fin b, (coordArr.getD z0.1 []).getD k.1 src0 =
              τ.symm (τ src0 + (if k = t then vu else if k = s then vu else 0) ⊗ₜ[K_q] wBas k) := fun k => by
            have hz0_sum : z0 = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vu else if j = s then vu else 0) ⊗ₜ[K_q] wBas j) := by
              apply τ.injective; simp only [z0, Equiv.apply_symm_apply]
              rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
              simp [hts, TensorProduct.tmul_add]
            have h := hcoord_of_sum (fun j => if j = t then vu else if j = s then vu else 0) k
            rw [← hz0_sum] at h; exact h
          have hz'0_coord : ∀ k : Fin b, (coordArr.getD z'0.1 []).getD k.1 src0 =
              τ.symm (τ src0 + (if k = t then vp + vu else if k = s then vu else 0) ⊗ₜ[K_q] wBas k) := fun k => by
            have hz'0_sum : z'0 = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vp + vu else if j = s then vu else 0) ⊗ₜ[K_q] wBas j) := by
              apply τ.injective; simp only [z'0, Equiv.apply_symm_apply]
              rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
              simp only [hts, ↓reduceIte, TensorProduct.add_tmul]
              have h1 : τ p + vu ⊗ₜ[K_q] (wBas t + wBas s) - τ src0 = vp ⊗ₜ[K_q] wBas t + vu ⊗ₜ[K_q] (wBas t + wBas s) := by
                rw [← hvp]; abel
              rw [TensorProduct.tmul_add] at h1
              have h2 := eq_add_of_sub_eq' h1
              rw [TensorProduct.tmul_add, h2]; abel
            have h := hcoord_of_sum (fun j => if j = t then vp + vu else if j = s then vu else 0) k
            rw [← hz'0_sum] at h; exact h
          have hz0_t : (coordArr.getD z0.1 []).getD t.1 src0 = u := by
            rw [hz0_coord t, if_pos rfl]; exact τ.injective (by rw [Equiv.apply_symm_apply, eq_add_of_sub_eq' hvu])
          have hz0_find : ∃ z, (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u) = some z ∧ z = z0 := by
            cases hfd : D0.find? (fun z => (coordArr.getD z.1 []).getD t.1 src0 == u) with
            | none =>
              have hfalse := List.find?_eq_none.1 hfd z0 hz0_D0
              have htrue : ((coordArr.getD z0.1 []).getD t.1 src0 == u) = true := by rw [hz0_t]; simp
              rw [htrue] at hfalse
              exact absurd hfalse (by simp)
            | some z =>
              have hz_D0 := List.mem_of_find?_eq_some hfd
              have hz_t := beq_iff_eq.1 (List.find?_some (p := fun z => (coordArr.getD z.1 []).getD t.1 src0 == u) (a := z) hfd)
              obtain ⟨vz, hvz⟩ := (hD0_iff z).1 hz_D0
              have hz_ct : (coordArr.getD z.1 []).getD t.1 src0 = τ.symm (τ src0 + vz ⊗ₜ[K_q] wBas t) := by
                have hz_sum : z = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vz else if j = s then vz else 0) ⊗ₜ[K_q] wBas j) := by
                  apply τ.injective; rw [Equiv.apply_symm_apply]
                  rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                    (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
                  simp only [hts, ↓reduceIte]; rw [← TensorProduct.tmul_add, ← hvz]; abel
                have h := hcoord_of_sum (fun j => if j = t then vz else if j = s then vz else 0) t
                rw [← hz_sum] at h; simpa using h
              rw [hz_ct] at hz_t
              have hvv : vz = vu := by
                have h1 := congrArg (fun q => τ q - τ src0) hz_t
                simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at h1
                rw [hvu] at h1
                have hsum : ∑ j : Fin b, (if j = t then vz else 0) ⊗ₜ[K_q] wBas j = ∑ j : Fin b, (if j = t then vu else 0) ⊗ₜ[K_q] wBas j := by
                  have ht1 : ∀ j : Fin b, (if j = t then vz else 0) ⊗ₜ[K_q] wBas j
                      = if j = t then vz ⊗ₜ[K_q] wBas j else 0 := by
                    intro j; by_cases h : j = t <;> simp [h]
                  have ht2 : ∀ j : Fin b, (if j = t then vu else 0) ⊗ₜ[K_q] wBas j
                      = if j = t then vu ⊗ₜ[K_q] wBas j else 0 := by
                    intro j; by_cases h : j = t <;> simp [h]
                  simp only [ht1, ht2]
                  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
                  simpa using h1
                simpa using congrFun (c2_tensor_sum_unique hind hsum) t
              exact ⟨z, rfl, τ.injective (by simp only [z0, Equiv.apply_symm_apply]; rw [← hvv]; exact eq_add_of_sub_eq' hvz)⟩
          obtain ⟨z, hfd1, rfl⟩ := hz0_find
          rw [hfd1]; simp only [Option.bind_some]
          have hz'0_ok : ((List.range b).all fun k =>
              k == t.1 || (coordArr.getD z'0.1 []).getD k src0 == (coordArr.getD z0.1 []).getD k src0) = true :=
            List.all_eq_true.2 fun k hk => by
              simp only [Bool.or_eq_true, beq_iff_eq]
              by_cases hkt : k = t.1
              · exact Or.inl hkt
              · refine Or.inr ?_
                let kf : Fin b := ⟨k, List.mem_range.1 hk⟩
                have hkft : kf ≠ t := fun h => hkt (congrArg Fin.val h)
                have h1 := hz'0_coord kf; have h2 := hz0_coord kf
                simp only [kf, if_neg hkft] at h1 h2; rw [h1, h2]
          cases hfd2 : Dp.find? (fun z' => (List.range b).all fun k =>
              k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z0.1 []).getD k src0) with
          | none =>
            have hfalse := List.find?_eq_none.1 hfd2 z'0 hz'0_Dp
            rw [hz'0_ok] at hfalse
            exact absurd hfalse (by simp)
          | some z' =>
            have hz'_Dp := List.mem_of_find?_eq_some hfd2
            have hz'_ok := List.all_eq_true.1 (List.find?_some (p := fun z' => (List.range b).all fun k => k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z0.1 []).getD k src0) (a := z') hfd2) s.1 (List.mem_range.2 s.2)
            simp only [Bool.or_eq_true, beq_iff_eq] at hz'_ok
            have hz'_s : (coordArr.getD z'.1 []).getD s.1 src0 = (coordArr.getD z0.1 []).getD s.1 src0 :=
              hz'_ok.resolve_left (fun h => hts (Fin.ext h))
            obtain ⟨vz', hvz'⟩ := (hDp_iff z').1 hz'_Dp
            have hz'_sum : z' = τ.symm (τ src0 + ∑ j : Fin b, (if j = t then vp + vz' else if j = s then vz' else 0) ⊗ₜ[K_q] wBas j) := by
              apply τ.injective; rw [Equiv.apply_symm_apply]
              rw [Finset.sum_eq_add t s hts.symm (fun j _ hjt => by simp [hjt.1, hjt.2])
                (fun h => absurd (Finset.mem_univ t) h) (fun h => absurd (Finset.mem_univ s) h)]
              simp only [hts, ↓reduceIte, TensorProduct.add_tmul]
              have h1 : τ z' - τ src0 = vp ⊗ₜ[K_q] wBas t + vz' ⊗ₜ[K_q] (wBas t + wBas s) := by rw [← hvz', ← hvp]; abel
              rw [TensorProduct.tmul_add] at h1
              have h2 := eq_add_of_sub_eq' h1
              rw [h2]; abel
            have h1 := hcoord_of_sum (fun j => if j = t then vp + vz' else if j = s then vz' else 0) s
            rw [← hz'_sum] at h1; simp only [hts, ↓reduceIte] at h1
            have h2 := hz0_coord s; simp only [hts, ↓reduceIte] at h2
            rw [h1, h2] at hz'_s
            have hvv : vz' = vu := by
              have h3 := congrArg (fun q => τ q - τ src0) hz'_s
              simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at h3
              have hsum : ∑ j : Fin b, (if j = s then vz' else 0) ⊗ₜ[K_q] wBas j = ∑ j : Fin b, (if j = s then vu else 0) ⊗ₜ[K_q] wBas j := by
                have ht1 : ∀ j : Fin b, (if j = s then vz' else 0) ⊗ₜ[K_q] wBas j
                    = if j = s then vz' ⊗ₜ[K_q] wBas j else 0 := by
                  intro j; by_cases h : j = s <;> simp [h]
                have ht2 : ∀ j : Fin b, (if j = s then vu else 0) ⊗ₜ[K_q] wBas j
                    = if j = s then vu ⊗ₜ[K_q] wBas j else 0 := by
                  intro j; by_cases h : j = s <;> simp [h]
                simp only [ht1, ht2]
                rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
                simpa using h3
              simpa using congrFun (c2_tensor_sum_unique hind hsum) s
            have hz'_t := hcoord_of_sum (fun j => if j = t then vp + vz' else if j = s then vz' else 0) t
            rw [← hz'_sum] at hz'_t; simp only [↓reduceIte, hvv] at hz'_t
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
            rw [hz'_t]; apply τ.injective
            simp only [addV, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply, TensorProduct.add_tmul]
            rw [eq_add_of_sub_eq' hvu]; abel
        -- Hence `pairs = (basisSpaces.getD t.1 []).map (fun u => (u, addV (vp ⊗ wBas t) u))`, `tbl` finds `addV (vp ⊗ wBas t) x`,
        -- and `c2PermOfFun` returns `some (addV (vp ⊗ wBas t))`!
        let πp := addV (vp ⊗ₜ[K_q] wBas t)
        refine ⟨πp, ?_⟩
        dsimp only
        rw [hcands_eq]
        dsimp only
        have hpairs_eq : ((basisSpaces.getD t.1 []).filterMap fun u =>
            (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
              (Dp.find? fun z' => (List.range b).all fun k =>
                k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                  (u, (coordArr.getD z'.1 []).getD t.1 src0)) =
            (basisSpaces.getD t.1 []).map fun u => (u, πp u) := by
          have haux : ∀ l : List (Fin Γ.N), (∀ u ∈ l, u ∈ basisSpaces.getD t.1 []) →
              (l.filterMap fun u => (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                (Dp.find? fun z' => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                    (u, (coordArr.getD z'.1 []).getD t.1 src0)) = l.map fun u => (u, πp u) := fun l => by
            induction l with
            | nil => intro _; rfl
            | cons u us ih =>
              intro hl; simp only [List.filterMap_cons, List.map_cons, hpairs_each u (hl u List.mem_cons_self)]
              exact congrArg _ (ih fun w hw => hl w (List.mem_cons_of_mem _ hw))
          exact haux _ fun _ h => h
        rw [hpairs_eq, List.length_map, (hbs_spec t).2.1, beq_self_eq_true, if_pos rfl]
        have hfi_eq : ∀ u ∈ basisSpaces.getD t.1 [],
            ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == u).map Prod.snd).getD u = πp u := fun u hu => by
          cases hfd : ((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? (fun pr => pr.1 == u) with
          | none => exact absurd (List.find?_eq_none.1 hfd (u, πp u) (List.mem_map.2 ⟨u, hu, rfl⟩)) (by simp)
          | some pr =>
            obtain ⟨w, _, hw⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hfd)
            have hwu : w = u := by
              have := beq_iff_eq.1 (List.find?_some (p := fun pr => pr.1 == u) (a := pr) hfd)
              rw [← hw] at this; exact this
            rw [← hw, hwu]; rfl
        have hcoord_πp : ∀ x : Fin Γ.N,
            coordArr.getD (πp x).1 [] = (coordArr.getD x.1 []).mapIdx fun k v =>
              if k == t.1 then ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == v).map Prod.snd).getD v else v := fun x => by
          apply List.ext_getElem (by rw [List.length_mapIdx, (hca_spec (πp x)).1, (hca_spec x).1])
          intro k hk1 hk2
          rw [List.getElem_mapIdx]
          have hkb : k < b := by rw [(hca_spec (πp x)).1] at hk1; exact hk1
          let kf : Fin b := ⟨k, hkb⟩
          have hx_exp : ∃ u : Fin b → A, x = τ.symm (τ src0 + ∑ j : Fin b, u j ⊗ₜ[K_q] wBas j) := by
            refine ⟨fun j => Classical.choose (((hbs_spec j).2.2 _).1 ((hca_spec x).2.1 j)), τ.injective ?_⟩
            rw [Equiv.apply_symm_apply, ← (Finset.sum_congr rfl fun j _ => Classical.choose_spec (((hbs_spec j).2.2 _).1 ((hca_spec x).2.1 j))),
              ← (hca_spec x).2.2, add_sub_cancel]
          obtain ⟨u, hx_eq⟩ := hx_exp
          have hπx : πp x =
              τ.symm (τ src0 + ∑ j : Fin b, (if j = t then u t + vp else u j) ⊗ₜ[K_q] wBas j) := by
            rw [hx_eq]; apply τ.injective; simp only [πp, addV, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply]
            have hsingle : vp ⊗ₜ[K_q] wBas t = ∑ j : Fin b, (if j = t then vp ⊗ₜ[K_q] wBas t else 0) := by simp [Finset.sum_ite_eq']
            rw [add_assoc, hsingle, ← Finset.sum_add_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hjt : j = t
            · subst hjt; simp [TensorProduct.add_tmul]
            · simp [hjt]
          have hL : (coordArr.getD (πp x).1 [])[k]'hk1 = τ.symm (τ src0 + (if kf = t then u t + vp else u kf) ⊗ₜ[K_q] wBas kf) := by
            rw [← List.getD_eq_getElem _ src0 hk1, hπx]; exact hcoord_of_sum _ kf
          have hR : (coordArr.getD x.1 [])[k]'(by rw [List.length_mapIdx] at hk2; exact hk2) =
              τ.symm (τ src0 + u kf ⊗ₜ[K_q] wBas kf) := by
            rw [← List.getD_eq_getElem _ src0 (by rw [List.length_mapIdx] at hk2; exact hk2), hx_eq]; exact hcoord_of_sum u kf
          rw [hL, hR]
          by_cases hkt : kf = t
          · subst hkt
            have hbeq : (kf.1 == kf.1) = true := beq_self_eq_true _
            rw [if_pos rfl, if_pos hbeq, hfi_eq _ (((hbs_spec kf).2.2 _).2 ⟨u kf, by simp; rfl⟩)]
            apply τ.injective; simp [πp, addV, TensorProduct.add_tmul, add_assoc]
          · have hbeq : (k == t.1) = false := beq_false_of_ne (fun h => hkt (Fin.ext h))
            rw [if_neg hkt, if_neg (by simp [hbeq])]
        have hfind_πp : ∀ x : Fin Γ.N,
            ((List.finRange Γ.N).find? fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v =>
                if k == t.1 then ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == v).map Prod.snd).getD v else v) =
            some (πp x) := fun x => by
          cases hfd : (List.finRange Γ.N).find? (fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v =>
                if k == t.1 then ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == v).map Prod.snd).getD v else v) with
          | none =>
            have hfalse := List.find?_eq_none.1 hfd (πp x) (List.mem_finRange _)
            rw [hcoord_πp x] at hfalse
            exact absurd hfalse (by simp)
          | some y =>
            have hy := beq_iff_eq.1 (List.find?_some (p := fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v =>
                if k == t.1 then ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == v).map Prod.snd).getD v else v) (a := y) hfd)
            rw [← hcoord_πp x] at hy
            congr 1; apply τ.injective
            have h1 := (hca_spec y).2.2; have h2 := (hca_spec (πp x)).2.2
            rw [hy] at h1; exact sub_left_inj.1 (h1.trans h2.symm)
        have htbl_eq : ((List.finRange Γ.N).map fun x =>
            (List.finRange Γ.N).find? fun y =>
              coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v =>
                if k == t.1 then ((((basisSpaces.getD t.1 []).map fun w => (w, πp w)).find? fun pr => pr.1 == v).map Prod.snd).getD v else v) =
            (List.finRange Γ.N).map fun x => some (πp x) :=
          List.map_congr_left fun x _ => hfind_πp x
        rw [htbl_eq]
        have hall_some : (((List.finRange Γ.N).map fun x => some (πp x)).all Option.isSome) = true := by simp
        rw [if_pos hall_some]
        have hfun_eq : (fun x : Fin Γ.N => (((List.finRange Γ.N).map fun z => some (πp z)).getD x.1 none).getD x) = πp := by
          funext x; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]; rfl
        have hperm_complete : c2PermOfFun Γ.N (fun x => πp x) = some πp := by
          obtain ⟨σ, hσ, hσeq⟩ := c2PermOfFun_complete (n := Γ.N) (f := fun x => πp x) πp.bijective
          rw [hσ, show σ = πp from Equiv.ext hσeq]
        rw [hfun_eq, hperm_complete, Option.bind_some]
        have hπp0 : πp src0 = p := τ.injective (by simp [πp, addV, eq_add_of_sub_eq' hvp]; rfl)
        have hπp_fpf : ((List.finRange Γ.N).all fun x => πp x != x) = true :=
          List.all_eq_true.2 fun x _ => bne_iff_ne.2 fun h => by
            have h0 := congrArg τ h; simp only [πp, addV, Equiv.trans_apply, Equiv.coe_addRight, Equiv.apply_symm_apply] at h0
            exact c2_tmul_ne_zero hvp_nz (hind.ne_zero t) (add_left_cancel (by rw [add_zero]; exact h0))
        rw [hok_addV (vp ⊗ₜ[K_q] wBas t)]
        simp [hπp0, hπp_fpf]
      -- Hence at `D0`, `ps.length == m - 1` so `diags.findSome?` returns `some ps1` with `ps1.length = m - 1 ≥ 1`!
      have hlen_filt : ((basisSpaces.getD t.1 []).filter (· != src0)).length = m - 1 := by
        have hsrc_in : src0 ∈ basisSpaces.getD t.1 [] := ((hbs_spec t).2.2 src0).2 ⟨0, by simp⟩
        have hnd := (hbs_spec t).1
        have h1 : (((basisSpaces.getD t.1 []).filter (· != src0)).length + 1) = (basisSpaces.getD t.1 []).length := by
          have haux : ∀ l : List (Fin Γ.N), l.Nodup → src0 ∈ l → (l.filter (· != src0)).length + 1 = l.length := by
            intro l
            induction l with
            | nil => intro _ h; simp at h
            | cons a tl ih =>
              intro hnd' ha
              rw [List.filter_cons]
              rcases List.nodup_cons.1 hnd' with ⟨hnt, hnd_tl⟩
              by_cases has : a = src0
              · subst has
                rw [if_neg (by simp)]
                have hfl : tl.filter (· != a) = tl :=
                  List.filter_eq_self.2 fun x hx => bne_iff_ne.2 fun h => hnt (h ▸ hx)
                rw [hfl]
                rfl
              · rw [if_pos (bne_iff_ne.2 has)]
                have hih := ih hnd_tl ((List.mem_cons.1 ha).resolve_left (Ne.symm has))
                simp only [List.length_cons]
                omega
          exact haux _ hnd hsrc_in
        rw [(hbs_spec t).2.1] at h1; omega
      have key2 : ∀ (X : List (Perm (Fin Γ.N))) (n : ℕ), X.length = n →
          (let ps := X; if ps.length == n then some ps else none) ≠ none := by
        intro X n hlen h
        dsimp only at h
        have hc : (X.length == n) = true := by rw [hlen]; simp
        rw [if_pos hc] at h
        exact absurd h (by simp)
      have hps_D0_some : (let ps := ((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
            let spacesP := (c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)
            let cands := spacesP.filter fun Dp =>
              Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
            match cands with
            | [Dp] =>
              let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                  (Dp.find? fun z' => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                      (u, (coordArr.getD z'.1 []).getD t.1 src0)
              if pairs.length == m then
                let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                let tbl := (List.finRange Γ.N).map fun x =>
                  (List.finRange Γ.N).find? fun y =>
                    coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                if tbl.all Option.isSome then
                  (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                    if (graphs.all fun Γ'' =>
                        if hN'' : Γ''.N = Γ.N then
                          (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                              Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                        else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                      some π
                    else none
                else none
              else none
            | _ => none
          if ps.length == m - 1 then some ps else none) ≠ none := by
        have hlen_fm : (((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
            let spacesP := (c2RowSpacesAt Γ_diag (cast12 p)).map (·.map cast21)
            let cands := spacesP.filter fun Dp =>
              Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
            match cands with
            | [Dp] =>
              let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                  (Dp.find? fun z' => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                      (u, (coordArr.getD z'.1 []).getD t.1 src0)
              if pairs.length == m then
                let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                let tbl := (List.finRange Γ.N).map fun x =>
                  (List.finRange Γ.N).find? fun y =>
                    coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                if tbl.all Option.isSome then
                  (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                    if (graphs.all fun Γ'' =>
                        if hN'' : Γ''.N = Γ.N then
                          (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                              Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                        else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                      some π
                    else none
                else none
              else none
            | _ => none).length = m - 1 := by
          have haux : ∀ {α β : Type} (fn : α → Option β) (l : List α), (∀ p ∈ l, ∃ π, fn p = some π) → (l.filterMap fn).length = l.length := by
            intro α β fn l; induction l with
            | nil => intro _; rfl
            | cons p ps ih =>
              intro hl; obtain ⟨π, hπ⟩ := hl p List.mem_cons_self
              simp only [List.filterMap_cons, hπ, List.length_cons]
              exact congrArg (· + 1) (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))
          exact (haux _ _ hD0_ok).trans hlen_filt
        exact key2 _ (m - 1) hlen_fm
      have hm_ge2 : 2 ≤ m := by
        have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
        exact le_trans hQ2 (Nat.le_self_pow (by omega) _)
      have key6 : ∀ (X : List (Perm (Fin Γ.N))) (n : ℕ) (y : List (Perm (Fin Γ.N))),
          (let ps := X; if ps.length == n then some ps else none) = some y → y.length = n := by
        intro X n y h
        dsimp only at h
        by_cases hc : (X.length == n) = true
        · rw [if_pos hc] at h
          have hxy : y = X := (Option.some.inj h).symm
          rw [hxy]; exact beq_iff_eq.1 hc
        · rw [if_neg hc] at h
          exact absurd h (by simp)
      have key : ∀ (o : Option (List (Perm (Fin Γ.N)))), o ≠ none →
          (∀ ps, o = some ps → ps.length = m - 1) → (o.getD []).isEmpty = false := by
        intro o hne hlen
        cases o with
        | none => exact absurd rfl hne
        | some ps =>
          have h1 : ps.length = m - 1 := hlen ps rfl
          have h2 : ps ≠ [] := by
            intro hnil; rw [hnil] at h1; simp at h1; omega
          simpa using h2
      refine key _ ?_ ?_
      · intro h
        exact hps_D0_some (List.findSome?_eq_none_iff.1 h D0 hD0_in_diags)
      · intro ps hps
        obtain ⟨D1, _, hD1⟩ := List.exists_of_findSome?_eq_some hps
        exact key6 _ (m - 1) ps hD1
    -- Combine: `graphs.findSome?` returns `some ps` (nonempty, length `m - 1`), and EVERY `π ∈ ps` is `addV (τ p - τ src0)`
    -- for a distinct `p ∈ basisSpaces[t] \ {src0}`, hence `ps` = exact set `{addV (v ⊗ wBas t) | v ≠ 0}`!
    dsimp only
    have hne : (graphs.findSome? fun (Γ' : GraphData) =>
        let ps := (if hN : Γ'.N = Γ.N then
          let cast21 : Fin Γ'.N → Fin Γ.N := Fin.cast hN
          let cast12 : Fin Γ.N → Fin Γ'.N := Fin.cast hN.symm
          let spaces0 := (c2RowSpacesAt Γ' (cast12 src0)).map (·.map cast21)
          let diags := spaces0.filter fun D0 =>
            D0.length == m &&
              ((D0.map fun z => (coordArr.getD z.1 []).getD t.1 src0).eraseDups).length == m &&
              (List.range b).any fun s => s != t.1 &&
                ((D0.map fun z => (coordArr.getD z.1 []).getD s src0).eraseDups).length == m
          (diags.findSome? fun D0 =>
            let ps := ((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
              let spacesP := (c2RowSpacesAt Γ' (cast12 p)).map (·.map cast21)
              let cands := spacesP.filter fun Dp =>
                Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                  Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
              match cands with
              | [Dp] =>
                let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                  (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                    (Dp.find? fun z' => (List.range b).all fun k =>
                      k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                        (u, (coordArr.getD z'.1 []).getD t.1 src0)
                if pairs.length == m then
                  let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                  let tbl := (List.finRange Γ.N).map fun x =>
                    (List.finRange Γ.N).find? fun y =>
                      coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                  if tbl.all Option.isSome then
                    (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                      if (graphs.all fun Γ'' =>
                          if hN'' : Γ''.N = Γ.N then
                            (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                              Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                                Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                          else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                        some π
                      else none
                  else none
                else none
              | _ => none
            if ps.length == m - 1 then some ps else none).getD []
        else [])
        if ps.isEmpty then none else some ps) ≠ none := by
      intro h
      have h1 := List.findSome?_eq_none_iff.1 h Γ_diag hΓd_mem
      dsimp only at h1
      rw [hdiag_nonempty] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      exact absurd h1 (by simp)
    obtain ⟨ps, hps⟩ := Option.ne_none_iff_exists.1 hne
    rw [← hps, Option.getD_some]
    obtain ⟨Γ', hΓ'_mem, hΓ'⟩ := List.exists_of_findSome?_eq_some hps.symm
    have key7 : ∀ (X y : List (Perm (Fin Γ.N))),
        (let ps := X; if ps.isEmpty then none else some ps) = some y → y = X ∧ X.isEmpty = false := by
      intro X y h
      dsimp only at h
      by_cases hc : X.isEmpty = true
      · rw [if_pos hc] at h; exact absurd h (by simp)
      · rw [if_neg hc] at h
        exact ⟨(Option.some.inj h).symm, by simpa using hc⟩
    obtain ⟨hpsX, hXne⟩ := key7 _ ps hΓ'
    rw [hpsX] at *
    by_cases hN' : Γ'.N = Γ.N
    · rw [dite_cond_eq_true (eq_true hN')] at hXne ⊢
      dsimp only at hXne ⊢
      cases hds : (((c2RowSpacesAt Γ' (Fin.cast hN'.symm src0)).map (·.map (Fin.cast hN'))).filter fun D0 =>
          D0.length == m &&
            ((D0.map fun z => (coordArr.getD z.1 []).getD t.1 src0).eraseDups).length == m &&
            (List.range b).any fun s => s != t.1 &&
              ((D0.map fun z => (coordArr.getD z.1 []).getD s src0).eraseDups).length == m).findSome? (fun D0 =>
          let ps := ((basisSpaces.getD t.1 []).filter (· != src0)).filterMap fun p =>
            let spacesP := (c2RowSpacesAt Γ' (Fin.cast hN'.symm p)).map (·.map (Fin.cast hN'))
            let cands := spacesP.filter fun Dp =>
              Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                  k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
            match cands with
            | [Dp] =>
              let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                  (Dp.find? fun z' => (List.range b).all fun k =>
                    k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                      (u, (coordArr.getD z'.1 []).getD t.1 src0)
              if pairs.length == m then
                let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                let tbl := (List.finRange Γ.N).map fun x =>
                  (List.finRange Γ.N).find? fun y =>
                    coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                if tbl.all Option.isSome then
                  (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                    if (graphs.all fun Γ'' =>
                        if hN'' : Γ''.N = Γ.N then
                          (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                            Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                              Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                        else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                      some π
                    else none
                else none
              else none
            | _ => none
          if ps.length == m - 1 then some ps else none) with
      | none => rw [hds] at hXne; simp at hXne
      | some ps1 =>
        simp only [Option.getD_some]
        obtain ⟨D0, _, hD0⟩ := List.exists_of_findSome?_eq_some hds
        obtain ⟨hps1X, hlen1'⟩ := key6 _ (m - 1) ps1 hD0
        subst hps1X
        have hunpack : ∀ (p : Fin Γ.N) (π : Perm (Fin Γ.N)),
            p ∈ (basisSpaces.getD t.1 []).filter (· != src0) →
            (let spacesP := (c2RowSpacesAt Γ' (Fin.cast hN'.symm p)).map (·.map (Fin.cast hN'))
             let cands := spacesP.filter fun Dp =>
               Dp.length == m && !(Dp.any fun z' => D0.any (· == z')) &&
                 Dp.all fun z' => D0.any fun z => (List.range b).all fun k =>
                   k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0
             match cands with
             | [Dp] =>
               let pairs := (basisSpaces.getD t.1 []).filterMap fun u =>
                 (D0.find? fun z => (coordArr.getD z.1 []).getD t.1 src0 == u).bind fun z =>
                   (Dp.find? fun z' => (List.range b).all fun k =>
                     k == t.1 || (coordArr.getD z'.1 []).getD k src0 == (coordArr.getD z.1 []).getD k src0).map fun z' =>
                       (u, (coordArr.getD z'.1 []).getD t.1 src0)
               if pairs.length == m then
                 let fi (u : Fin Γ.N) : Fin Γ.N := ((pairs.find? fun pr => pr.1 == u).map Prod.snd).getD u
                 let tbl := (List.finRange Γ.N).map fun x =>
                   (List.finRange Γ.N).find? fun y =>
                     coordArr.getD y.1 [] == (coordArr.getD x.1 []).mapIdx fun k v => if k == t.1 then fi v else v
                 if tbl.all Option.isSome then
                   (c2PermOfFun Γ.N fun x => (tbl.getD x.1 none).getD x).bind fun π =>
                     if (graphs.all fun Γ'' =>
                         if hN'' : Γ''.N = Γ.N then
                           (List.finRange Γ.N).all fun x => (List.finRange Γ.N).all fun y =>
                             Γ''.adj (Fin.cast hN''.symm x) (Fin.cast hN''.symm y) ==
                               Γ''.adj (Fin.cast hN''.symm (π x)) (Fin.cast hN''.symm (π y))
                         else false) && π src0 == p && (List.finRange Γ.N).all fun x => π x != x then
                       some π
                     else none
                 else none
               else none
             | _ => none) = some π →
            π = addV (τ p - τ src0) := by
          intro p π hp hfm
          dsimp only at hfm
          split at hfm
          · rename_i Dp _
            split_ifs at hfm with hplen htbl
            · cases hpo : c2PermOfFun Γ.N _ with
              | none => rw [hpo] at hfm; cases hfm
              | some π' =>
                rw [hpo, Option.bind_some] at hfm
                split_ifs at hfm with hcond
                · cases hfm
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  exact hsound_any Γ' D0 p π hp ⟨_, htbl, hpo, hcond.1.1, hcond.1.2, hcond.2⟩
          · cases hfm
        refine ⟨fun π hπ => ?_, fun v hv => ?_⟩
        · obtain ⟨p, hp, hfm⟩ := List.mem_filterMap.1 hπ
          have hπeq : π = addV (τ p - τ src0) := hunpack p π hp hfm
          rcases List.mem_filter.1 hp with ⟨hp_sp, hp_ne⟩
          obtain ⟨vp, hvp⟩ := ((hbs_spec t).2.2 p).1 hp_sp
          have hvp_nz : vp ≠ 0 := fun h0 => (bne_iff_ne.1 hp_ne) (τ.injective (sub_eq_zero.1 (by rw [hvp, h0, TensorProduct.zero_tmul])))
          exact ⟨vp, hvp_nz, by rw [hπeq, hvp]⟩
        · let p := τ.symm (τ src0 + v ⊗ₜ[K_q] wBas t)
          have hp_mem : p ∈ (basisSpaces.getD t.1 []).filter (· != src0) :=
            List.mem_filter.2 ⟨((hbs_spec t).2.2 p).2 ⟨v, by simp [p]; rfl⟩,
              bne_iff_ne.2 fun h => c2_tmul_ne_zero hv (hind.ne_zero t) (by
                have := congrArg (fun q => τ q - τ src0) h; simpa [p] using this)⟩
          have hlen_filt : ((basisSpaces.getD t.1 []).filter (· != src0)).length = m - 1 := by
            have hsrc_in : src0 ∈ basisSpaces.getD t.1 [] := ((hbs_spec t).2.2 src0).2 ⟨0, by simp⟩
            have h1 : (((basisSpaces.getD t.1 []).filter (· != src0)).length + 1) = (basisSpaces.getD t.1 []).length := by
              have haux : ∀ l : List (Fin Γ.N), l.Nodup → src0 ∈ l → (l.filter (· != src0)).length + 1 = l.length := by
                intro l
                induction l with
                | nil => intro _ h; simp at h
                | cons a tl ih =>
                  intro hnd' ha
                  rw [List.filter_cons]
                  rcases List.nodup_cons.1 hnd' with ⟨hnt, hnd_tl⟩
                  by_cases has : a = src0
                  · subst has
                    rw [if_neg (by simp)]
                    have hfl : tl.filter (· != a) = tl :=
                      List.filter_eq_self.2 fun x hx => bne_iff_ne.2 fun h => hnt (h ▸ hx)
                    rw [hfl]
                    rfl
                  · rw [if_pos (bne_iff_ne.2 has)]
                    have hih := ih hnd_tl ((List.mem_cons.1 ha).resolve_left (Ne.symm has))
                    simp only [List.length_cons]
                    omega
              exact haux _ (hbs_spec t).1 hsrc_in
            rw [(hbs_spec t).2.1] at h1; omega
          have hfm_all : ∀ {α β : Type} (f : α → Option β) (l : List α), (l.filterMap f).length = l.length →
              ∀ a ∈ l, ∃ b, f a = some b := by
            intro α β f l; induction l with
            | nil => intro _ _ h; cases h
            | cons x xs ih =>
              intro hlen a ha
              cases hfx : f x with
              | none =>
                simp only [List.filterMap_cons, hfx, List.length_cons] at hlen
                have := List.length_filterMap_le f xs; omega
              | some y =>
                simp only [List.filterMap_cons, hfx, List.length_cons] at hlen
                rcases List.mem_cons.1 ha with rfl | hxs
                · exact ⟨y, hfx⟩
                · exact ih (by omega) a hxs
          obtain ⟨π, hπ_eq⟩ := hfm_all _ _ (hlen1'.trans hlen_filt.symm) p hp_mem
          have hπ_is : π = addV (τ p - τ src0) := hunpack p π hp_mem hπ_eq
          have hpt : τ p - τ src0 = v ⊗ₜ[K_q] wBas t := by simp [p]
          rw [hpt] at hπ_is
          rw [← hπ_is]
          exact List.mem_filterMap.2 ⟨p, hp_mem, hπ_eq⟩

    · rw [dite_cond_eq_false (eq_false hN')] at hXne; simp at hXne
  -- Assemble across `(List.range b).flatMap factorPerms`!
  unfold c2RecoverTransPerms
  dsimp only
  rw [hbs_len, hm_head]
  constructor
  · intro π hπ
    rcases List.mem_flatMap.1 hπ with ⟨t, ht, hπt⟩
    obtain ⟨v, hv, rfl⟩ := (hfactor ⟨t, List.mem_range.1 ht⟩).1 π hπt
    exact ⟨v ⊗ₜ[K_q] wBas ⟨t, List.mem_range.1 ht⟩, c2_tmul_ne_zero hv (hind.ne_zero _), rfl⟩
  · intro t v hv
    exact List.mem_flatMap.2 ⟨t.1, List.mem_range.2 t.2, (hfactor t).2 v hv⟩


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

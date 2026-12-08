import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreB
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreC
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreD
import GaloisGroups.E2E.Three.Basic

/-!
# `F3.cl b = 1` affine outer solver core (umbrella + orthogonal parity lemmas)

Split into `F3ClB1OuterCoreA` (helpers, S0 generators), `…B` (cosets, bases), `…C` (`orthOddCosets?_spec`),
`…D` (`orthEvenCosets?_spec`), and this file (umbrella + `orthOdd_parity_{even,odd}`).
-/
set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP

open scoped Pointwise commutatorElement Matrix Classical

noncomputable section

section OrthOddParity

lemma omegaV_act_sign_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {α : Type*} [Fintype α] [DecidableEq α]
    (act : SOV K V Q →* Perm α) {g : Perm V} (hg : g ∈ OmegaV K V Q) :
    (act ⟨g, OmegaV_le_SOV Q hg⟩).sign = 1 := by
  have hcl : g ∈ Subgroup.closure {x : Perm V | ∃ a ∈ SOV K V Q, ∃ b ∈ SOV K V Q, ⁅a, b⁆ = x} := by
    simpa [OmegaV, Subgroup.commutator_def] using hg
  induction hcl using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have hcomm : (⟨⁅a, b⁆, OmegaV_le_SOV Q (Subgroup.commutator_mem_commutator ha hb)⟩ : SOV K V Q) =
        ⁅(⟨a, ha⟩ : SOV K V Q), (⟨b, hb⟩ : SOV K V Q)⁆ := rfl
    rw [hcomm, map_commutatorElement]
    rcases Int.units_eq_one_or (act ⟨a, ha⟩).sign with ha' | ha' <;>
      rcases Int.units_eq_one_or (act ⟨b, hb⟩).sign with hb' | hb' <;>
      simp [commutatorElement_def, ha', hb']
  | one => change (act (1 : SOV K V Q)).sign = 1; simp
  | mul x y hx hy ihx ihy =>
    have h1 : x ∈ OmegaV K V Q := by simpa [OmegaV, Subgroup.commutator_def] using hx
    have h2 : y ∈ OmegaV K V Q := by simpa [OmegaV, Subgroup.commutator_def] using hy
    have hm : (⟨x * y, OmegaV_le_SOV Q ((OmegaV K V Q).mul_mem h1 h2)⟩ : SOV K V Q) =
        ⟨x, OmegaV_le_SOV Q h1⟩ * ⟨y, OmegaV_le_SOV Q h2⟩ := rfl
    rw [hm, map_mul, map_mul, ihx h1, ihy h2, mul_one]
  | inv x hx ih =>
    have h1 : x ∈ OmegaV K V Q := by simpa [OmegaV, Subgroup.commutator_def] using hx
    have hi : (⟨x⁻¹, OmegaV_le_SOV Q ((OmegaV K V Q).inv_mem h1)⟩ : SOV K V Q) =
        ⟨x, OmegaV_le_SOV Q h1⟩⁻¹ := rfl
    rw [hi, map_inv, map_inv, ih h1, inv_one]

private lemma perm_mul_sign_neg_one_of_fix {α : Type*} [Fintype α] [DecidableEq α]
    {σ₁ σ₂ : Perm α} (h1 : σ₁ ^ 2 = 1) (h2 : σ₂ ^ 2 = 1)
    (hdiff : ((#{x : α | σ₁ x = x} : ℤ) - #{x : α | σ₂ x = x}) % 4 = 2) :
    (σ₁ * σ₂).sign = -1 := by
  have heven : ∀ σ : Perm α, σ ^ 2 = 1 → ∃ k, σ.support.card = 2 * k ∧
      σ.support.card + #{x : α | σ x = x} = Fintype.card α := by
    intro σ hσ
    have hinv : ∀ x, σ (σ x) = x := fun x => by simpa [sq] using congrArg (fun f : Perm α => f x) hσ
    let f : α → Finset α := fun x => {x, σ x}
    have hfib := Finset.card_eq_sum_card_fiberwise (s := σ.support) (f := f)
      (t := σ.support.image f) (fun x hx => Finset.mem_image_of_mem f hx)
    have h2 : ∀ b ∈ σ.support.image f, #{y ∈ σ.support | f y = b} = 2 := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
      have hxne : σ x ≠ x := by simpa [support_eq_filter] using hx
      have hsx : σ x ∈ σ.support := by
        rw [support_eq_filter, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun h => hxne ?_⟩
        rw [hinv] at h; exact h.symm
      have heq : ({y ∈ σ.support | f y = f x} : Finset α) = {x, σ x} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, f]
        constructor
        · rintro ⟨_, hy⟩
          have hm : y ∈ ({x, σ x} : Finset α) := by rw [← hy]; exact Finset.mem_insert_self y {σ y}
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
        · rintro (rfl | rfl)
          · exact ⟨hx, rfl⟩
          · refine ⟨hsx, ?_⟩; rw [hinv, Finset.pair_comm]
      rw [heq, Finset.card_pair hxne.symm]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm] at hfib
    refine ⟨(σ.support.image f).card, hfib, ?_⟩
    rw [support_eq_filter]
    simpa [not_ne_iff] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => σ x ≠ x)
  obtain ⟨k₁, hk₁, hsum₁⟩ := heven σ₁ h1
  obtain ⟨k₂, hk₂, hsum₂⟩ := heven σ₂ h2
  have hodd : (k₁ + k₂) % 2 = 1 := by omega
  rw [map_mul, sign_of_sq_eq_one h1, sign_of_sq_eq_one h2, hk₁, hk₂,
    Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide), ← pow_add]
  obtain ⟨m, hm⟩ : ∃ m, k₁ + k₂ = 2 * m + 1 := ⟨(k₁ + k₂) / 2, by omega⟩
  rw [hm, pow_add, pow_mul]; norm_num

private lemma orth_leg_props {q : ℕ} {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K = q) (hp2 : (2 : K) ≠ 0) :
    2 ∣ (q - 1) ∧
    (∀ x : K, x ≠ 0 → (x ^ ((q - 1) / 2)) ^ 2 = 1) ∧
    (∀ x : K, x ≠ 0 → (x ^ ((q - 1) / 2) = 1 ↔ IsSquare x)) := by
  have hodd : q % 2 = 1 := by
    by_contra h
    obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card 2 (show 2 ∣ Fintype.card K by rw [hq]; omega)
    have hu0 : u ≠ 0 := fun h0 => by rw [h0, addOrderOf_zero] at hu; omega
    have hu2 : (2 : K) * u = 0 := by
      have hns : (2 : ℕ) • u = 0 := by rw [← hu, addOrderOf_nsmul_eq_zero]
      simpa [nsmul_eq_mul] using hns
    exact hp2 ((mul_eq_zero.1 hu2).resolve_right hu0)
  have h2dvd : 2 ∣ q - 1 := by omega
  have hq3 : 3 ≤ q := by
    have hgt : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
    rw [hq] at hgt; omega
  refine ⟨h2dvd, fun x hx => by rw [← pow_mul, show (q - 1) / 2 * 2 = q - 1 by omega, ← hq]; exact FiniteField.pow_card_sub_one_eq_one x hx,
    fun x hx => ⟨?_, fun ⟨y, hy⟩ => by
      have hy0 : y ≠ 0 := fun h => hx (by rw [hy, h, mul_zero])
      rw [hy, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega, ← hq]
      exact FiniteField.pow_card_sub_one_eq_one y hy0⟩⟩
  intro hleg; let m := (q - 1) / 2
  have hm_pos : 0 < m := by dsimp [m]; omega
  let sqF : Kˣ → Kˣ := fun u => u ^ 2
  let Sq := (Finset.univ : Finset Kˣ).image sqF
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Kˣ)) (f := sqF) (t := Sq)
    fun u _ => Finset.mem_image_of_mem sqF (Finset.mem_univ u)
  have hf2 : ∀ u ∈ Sq, #{v : Kˣ | sqF v = u} = 2 := fun u hu => by
    obtain ⟨v₀, _, rfl⟩ := Finset.mem_image.1 hu
    have hne : v₀ ≠ -v₀ := fun h => hp2 (by
      have := congrArg Units.val h; rw [Units.val_neg] at this
      have h0 : (2 : K) * v₀ = 0 := by rw [two_mul]; linear_combination this
      exact (mul_eq_zero.1 h0).resolve_right v₀.ne_zero)
    rw [show (Finset.univ.filter fun v : Kˣ => sqF v = sqF v₀) = {v₀, -v₀} from by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Units.ext_iff, Units.val_neg, sqF, Units.val_pow_eq_pow_val]
      exact sq_eq_sq_iff_eq_or_eq_neg]
    exact Finset.card_pair hne
  rw [Finset.sum_congr rfl hf2, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_units, hq] at hfib
  let S := Sq.image Units.val
  have hSsub : S ⊆ ((Polynomial.X ^ m - 1 : K[X]).roots.toFinset) := by
    intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hu
    have hv1 : ((sqF v : Kˣ) : K) ^ m = 1 := by
      simp only [sqF, Units.val_pow_eq_pow_val, ← pow_mul, show 2 * m = q - 1 by omega, ← hq]
      exact FiniteField.pow_card_sub_one_eq_one v.1 v.ne_zero
    have hne0 : (Polynomial.X ^ m - 1 : K[X]) ≠ 0 := by
      rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero hm_pos (1 : K)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne0]; simp [hv1]
  have hSq_card : Sq.card = m := by dsimp [m]; omega
  have heq := Finset.eq_of_subset_of_card_le hSsub (by
    rw [Finset.card_image_of_injective _ Units.val_injective, hSq_card]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by compute_degree!)))
  have hxmem : x ∈ S := by
    have hne0 : (Polynomial.X ^ m - 1 : K[X]) ≠ 0 := by
      rw [← Polynomial.C_1]; exact Polynomial.X_pow_sub_C_ne_zero hm_pos (1 : K)
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots hne0]; simp [m, hleg]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hxmem; obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hu
  exact ⟨v.1, by simp [sqF, sq]⟩

private lemma orth_perp_basis {a0 : ℕ} {K : Type*} [Field K]
    (htwoNe : (2 : K) ≠ 0) (Q : QuadraticForm K (Fin a0 → K))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) (ha1 : 1 ≤ a0)
    (u : Fin a0 → K) (hQu : Q u ≠ 0) :
    let B := QuadraticMap.polarBilin Q
    ∃ (c : Fin (a0 - 1) → K) (φ : (Fin (a0 - 1) → K) ≃ {v : Fin a0 → K // B u v = 0})
      (b : Fin (a0 - 1) → Fin a0 → K),
      (∀ i, c i = Q (b i)) ∧ (∀ i, Q (b i) ≠ 0) ∧ (∀ i, B u (b i) = 0) ∧
      (∀ i j, i ≠ j → B (b i) (b j) = 0) ∧
      (∀ x, Q (φ x).1 = ∑ i, c i * x i ^ 2) ∧
      (∀ (r : K) (x : Fin (a0 - 1) → K), (φ (r • x)).1 = r • (φ x).1) := by
  intro B
  letI : Invertible (2 : K) := invertibleOfNonzero htwoNe
  have hBsymm : B.IsSymm := ⟨fun x y => QuadraticMap.polar_comm Q x y⟩
  have hBuu : B u u ≠ 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul]
    exact mul_ne_zero htwoNe hQu
  let W := (K ∙ u).orthogonalBilin B
  have hcompl : IsCompl (K ∙ u) W := B.isCompl_span_singleton_orthogonal hBuu
  have hdim : Module.finrank K W = a0 - 1 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
    rw [finrank_span_singleton (fun h => hQu (by rw [h, map_zero])), Module.finrank_fin_fun] at hadd
    omega
  obtain ⟨b', hb'⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B.domRestrict₁₂ W W) (hBsymm.domRestrict _)
  let b := b'.reindex (finCongr hdim)
  have hbi_ortho : ∀ i j : Fin (a0 - 1), i ≠ j → B (b i).1 (b j).1 = 0 := fun i j hij => by
    dsimp [b]
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hb' ((finCongr hdim).symm.injective.ne hij)
  have hQne : ∀ i : Fin (a0 - 1), Q (b i).1 ≠ 0 := fun i h0 => by
    have hBi : ∀ j : Fin (a0 - 1), B (b i).1 (b j).1 = 0 := fun j => by
      by_cases hij : i = j
      · subst hij; rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, h0, smul_zero]
      · exact hbi_ortho i j hij
    have hBW : ∀ w ∈ W, B (b i).1 w = 0 := fun w hw => by
      change B (b i).1 (⟨w, hw⟩ : W).1 = 0
      rw [← b.sum_repr ⟨w, hw⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [hBi j, mul_zero]
    have hBV : ∀ v : Fin a0 → K, B (b i).1 v = 0 := fun v => by
      have hv : v ∈ (K ∙ u) ⊔ W := hcompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hbu : B (b i).1 u = 0 := hBsymm.eq u (b i).1 |>.symm ▸ (by simpa using (b i).2 u (Submodule.mem_span_singleton_self u))
      rw [map_add, map_smul, smul_eq_mul, hbu, mul_zero, zero_add, hBW y hy]
    exact b.ne_zero i (Subtype.ext (hQnd.1 (b i).1 hBV))
  refine ⟨fun i => Q (b i).1, b.equivFun.symm.toEquiv.trans (Equiv.subtypeEquivRight fun v =>
    ⟨fun hv => hv u (Submodule.mem_span_singleton_self u), fun h x hx => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, h, mul_zero]⟩),
    fun i => (b i).1, fun _ => rfl, hQne, fun i => (b i).2 u (Submodule.mem_span_singleton_self u),
    hbi_ortho, fun x => ?_, fun r x => by
      change (b.equivFun.symm (r • x)).1 = r • (b.equivFun.symm x).1
      rw [map_smul, Submodule.coe_smul]⟩
  change Q (b.equivFun.symm x).1 = ∑ i, Q (b i).1 * x i ^ 2
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  simp_rw [Submodule.coe_smul]
  rw [orth_Q_sum Q (fun i => (b i).1) hbi_ortho x]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma orth_gram_prod_leg {a0 q : ℕ} {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K = q) (htwoNe : (2 : K) ≠ 0)
    (Q : QuadraticForm K (Fin a0 → K)) (ha1 : 1 ≤ a0)
    (hdiv : 2 ∣ q - 1)
    (u : Fin a0 → K) (b : Fin (a0 - 1) → Fin a0 → K)
    (hQu : Q u ≠ 0) (hQb : ∀ i, Q (b i) ≠ 0)
    (hBu : ∀ i, QuadraticMap.polarBilin Q u (b i) = 0)
    (hBo : ∀ i j, i ≠ j → QuadraticMap.polarBilin Q (b i) (b j) = 0) :
    let B := QuadraticMap.polarBilin Q
    let D0 : Matrix (Fin a0) (Fin a0) K := Matrix.of fun i j => B (Pi.single i 1) (Pi.single j 1)
    (∏ i : Fin a0, (2 * Q (Fin.cases u b (finCongr (by omega : a0 = (a0 - 1) + 1) i))) ^ ((q - 1) / 2)) =
      D0.det ^ ((q - 1) / 2) := by
  intro B D0
  let m := (q - 1) / 2
  have hBsymm : ∀ x y, B x y = B y x := fun x y => QuadraticMap.polar_comm Q x y
  let v : Fin a0 → Fin a0 → K := fun i => Fin.cases u b (finCongr (by omega : a0 = (a0 - 1) + 1) i)
  have hv_orth : ∀ i j, i ≠ j → B (v i) (v j) = 0 := fun i j hij => by
    have hne : finCongr (by omega : a0 = (a0 - 1) + 1) i ≠ finCongr (by omega : a0 = (a0 - 1) + 1) j :=
      (finCongr _).injective.ne hij
    exact Fin.cases (motive := fun k => ∀ k', k ≠ k' → B (Fin.cases u b k) (Fin.cases u b k') = 0)
      (fun k' hk' => Fin.cases (fun h => absurd rfl h) (fun j' _ => hBu j') k' hk')
      (fun i' k' hk' => Fin.cases (fun _ => (hBsymm _ _).trans (hBu i')) (fun j' h => hBo i' j' (fun h' => h (congrArg Fin.succ h'))) k' hk')
      (finCongr (by omega : a0 = (a0 - 1) + 1) i) (finCongr (by omega : a0 = (a0 - 1) + 1) j) hne
  have hv_ne : ∀ i, B (v i) (v i) ≠ 0 := fun i =>
    Fin.cases (motive := fun k => B (Fin.cases u b k) (Fin.cases u b k) ≠ 0)
      (by rw [Fin.cases_zero, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul]; exact mul_ne_zero htwoNe hQu)
      (fun i' => by rw [Fin.cases_succ, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, ← two_mul]; exact mul_ne_zero htwoNe (hQb i'))
      (finCongr (by omega : a0 = (a0 - 1) + 1) i)
  have hv_ind : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s f hf i hi
    have h0 : B (v i) (∑ j ∈ s, f j • v j) = 0 := by rw [hf, map_zero]
    rw [map_sum, Finset.sum_eq_single i (fun j _ hj => by rw [map_smul, smul_eq_mul, hv_orth i j hj.symm, mul_zero])
      (fun h => absurd hi h), map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hv_ne i)
  letI : Nonempty (Fin a0) := ⟨⟨0, ha1⟩⟩
  let bv := Module.Basis.mk hv_ind (hv_ind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])).ge
  let e0 := Pi.basisFun K (Fin a0)
  let L := e0.equiv bv (Equiv.refl _)
  let M : Matrix (Fin a0) (Fin a0) K := Matrix.of fun i j => v i j
  have hM_mul : Mᵀ = LinearMap.toMatrix e0 e0 L.toLinearMap := by
    ext j i
    rw [Matrix.transpose_apply]
    dsimp only [M]
    rw [Matrix.of_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_coe]
    dsimp only [e0]; rw [Pi.basisFun_repr]
    change v i j = ((e0.equiv bv (Equiv.refl _)) (e0 i)) j
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    dsimp only [bv]
    rw [Module.Basis.coe_mk]
  have hMdet : M.det ≠ 0 := by
    have hcomp : L.toLinearMap * L.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x => L.apply_symm_apply x
    have hmul : Mᵀ * LinearMap.toMatrix e0 e0 L.symm.toLinearMap = 1 := by
      rw [hM_mul, ← LinearMap.toMatrix_mul, hcomp, LinearMap.toMatrix_id]
    have hdet1 : (Mᵀ).det * (LinearMap.toMatrix e0 e0 L.symm.toLinearMap).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    rw [← Matrix.det_transpose]
    exact left_ne_zero_of_mul_eq_one hdet1
  let G : Matrix (Fin a0) (Fin a0) K := Matrix.of fun i j => B (v i) (v j)
  have hG_eq : G = M * D0 * Mᵀ := by
    ext i j
    have hrep : ∀ w : Fin a0 → K, w = ∑ r : Fin a0, w r • Pi.single r (1 : K) := fun w => by
      simpa [e0] using (e0.sum_repr w).symm
    have hexp : ∀ x y : Fin a0 → K, B x y = ∑ r : Fin a0, ∑ s : Fin a0, x r * D0 r s * y s := fun x y => by
      conv_lhs => rw [hrep x, hrep y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, D0, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    change B (v i) (v j) = ∑ s : Fin a0, (∑ r : Fin a0, M i r * D0 r s) * M j s
    rw [hexp (v i) (v j), Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by simp [M]
  have hG_diag : G = Matrix.diagonal fun i => 2 * Q (v i) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq]; dsimp [G]
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul, two_mul]
    · simp [G, hv_orth i j hij, Matrix.diagonal_apply_ne _ hij]
  have hdet_eq : (∏ i : Fin a0, 2 * Q (v i)) = M.det ^ 2 * D0.det := by
    rw [← Matrix.det_diagonal, ← hG_diag, hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  change (∏ i : Fin a0, (2 * Q (v i)) ^ m) = D0.det ^ m
  rw [Finset.prod_pow, hdet_eq, mul_pow, ← pow_mul, mul_comm 2 m,
    show m * 2 = q - 1 by dsimp [m]; omega, ← hq,
    FiniteField.pow_card_sub_one_eq_one M.det hMdet, one_mul]

private lemma orth_perp_leg_opp {p fDeg a0 q : ℕ} [Fact p.Prime]
    (hfDeg : 1 ≤ fDeg) (hq : q = p ^ fDeg) (hp2 : p ≠ 2)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) (ha1 : 1 ≤ a0)
    {e w : Fin a0 → GaloisField p fDeg} (hQe : Q e = 1) (hQw0 : Q w ≠ 0) (hQw : ¬ IsSquare (Q w)) :
    let K := GaloisField p fDeg
    ∃ (ce cw : Fin (a0 - 1) → K)
      (φe : (Fin (a0 - 1) → K) ≃ {v : Fin a0 → K // QuadraticMap.polarBilin Q e v = 0})
      (φw : (Fin (a0 - 1) → K) ≃ {v : Fin a0 → K // QuadraticMap.polarBilin Q w v = 0}),
      (∀ i, ce i ≠ 0) ∧ (∀ i, cw i ≠ 0) ∧
      (∀ x, Q (φe x).1 = ∑ i, ce i * x i ^ 2) ∧
      (∀ x, Q (φw x).1 = ∑ i, cw i * x i ^ 2) ∧
      (∀ (r : K) (x : Fin (a0 - 1) → K), (φe (r • x)).1 = r • (φe x).1) ∧
      (∀ (r : K) (x : Fin (a0 - 1) → K), (φw (r • x)).1 = r • (φw x).1) ∧
      (∏ i, (ce i) ^ ((q - 1) / 2)) = - ∏ i, (cw i) ^ ((q - 1) / 2) := by
  intro K
  letI : Fintype K := Fintype.ofFinite K
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide) (Fact.out : p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  have hcard : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have hleg := orth_leg_props hcard htwoNe
  obtain ⟨ce, φe, be, hce_eq, hce0, hbe_u, hbe_o, hQe_sum, hφe_sm⟩ :=
    orth_perp_basis htwoNe Q hQnd ha1 e (hQe ▸ one_ne_zero)
  obtain ⟨cw, φw, bw, hcw_eq, hcw0, hbw_u, hbw_o, hQw_sum, hφw_sm⟩ :=
    orth_perp_basis htwoNe Q hQnd ha1 w hQw0
  let m := (q - 1) / 2
  have hm : (∏ i : Fin a0, (2 * Q (Fin.cases e be (finCongr (by omega : a0 = (a0 - 1) + 1) i))) ^ m) =
      (∏ i : Fin a0, (2 * Q (Fin.cases w bw (finCongr (by omega : a0 = (a0 - 1) + 1) i))) ^ m) :=
    (orth_gram_prod_leg hcard htwoNe Q ha1 hleg.1 e be (hQe ▸ one_ne_zero) (fun i => hce_eq i ▸ hce0 i) hbe_u hbe_o).trans
      (orth_gram_prod_leg hcard htwoNe Q ha1 hleg.1 w bw hQw0 (fun i => hcw_eq i ▸ hcw0 i) hbw_u hbw_o).symm
  have hsplit : ∀ (u : Fin a0 → K) (b : Fin (a0 - 1) → Fin a0 → K) (c : Fin (a0 - 1) → K),
      (∀ i, c i = Q (b i)) →
      (∏ i : Fin a0, (2 * Q (Fin.cases u b (finCongr (by omega : a0 = (a0 - 1) + 1) i))) ^ m) =
        (2 ^ m) ^ a0 * (Q u) ^ m * ∏ i : Fin (a0 - 1), (c i) ^ m := fun u b c hc_eq => by
    have heqv := Fintype.prod_equiv (finCongr (by omega : a0 = (a0 - 1) + 1))
      (fun i => (2 * Q (Fin.cases u b (finCongr (by omega : a0 = (a0 - 1) + 1) i))) ^ m)
      (fun k => (2 * Q (Fin.cases u b k)) ^ m) (fun _ => rfl)
    rw [heqv, Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, ← hc_eq, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have hp : ((2 : K) ^ m) ^ a0 = (2 : K) ^ m * ((2 : K) ^ m) ^ (a0 - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hp]; ring
  rw [hsplit e be ce hce_eq, hsplit w bw cw hcw_eq, hQe, one_pow, mul_one] at hm
  have h2m0 : ((2 : K) ^ m) ^ a0 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ htwoNe)
  have hQw_m : (Q w) ^ m = -1 := by
    rcases sq_eq_one_iff.1 (hleg.2.1 (Q w) hQw0) with h1 | h1
    · exfalso; exact hQw ((hleg.2.2 (Q w) hQw0).1 h1)
    · exact h1
  rw [hQw_m, mul_neg_one, neg_mul, ← mul_neg] at hm
  dsimp [m] at hm
  exact ⟨ce, cw, φe, φw, fun i => hce_eq i ▸ hce0 i, fun i => hcw_eq i ▸ hcw0 i,
    hQe_sum, hQw_sum, hφe_sm, hφw_sm, mul_left_cancel₀ h2m0 hm⟩

lemma orth_sols_card_mod4 {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] [Fintype K]
    (hp2 : (2 : K) ≠ 0) (c : ι → K) (hc : ∀ i, c i ≠ 0) :
    (((#{x : ι → K | ∑ i, c i * x i ^ 2 = 1} : ℕ) : ℤ) -
      2 * #{i : ι | IsSquare (c i)}) % 4 = 0 := by
  let sols := (Finset.univ : Finset (ι → K)).filter fun x => ∑ i, c i * x i ^ 2 = 1
  let sqVec : (ι → K) → (ι → K) := fun x i => x i ^ 2
  have hfib := Finset.card_eq_sum_card_fiberwise (s := sols) (f := sqVec) (t := sols.image sqVec)
    fun x hx => Finset.mem_image_of_mem sqVec hx
  have hfc : ∀ y ∈ sols.image sqVec,
      #{x ∈ sols | sqVec x = y} = 2 ^ #{i : ι | y i ≠ 0} := fun y hy => by
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
    have hsub : {x ∈ sols | sqVec x = sqVec x₀} = Finset.univ.filter fun x => ∀ i, x i ^ 2 = x₀ i ^ 2 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sols, sqVec]
      constructor
      · intro h i; exact congrFun h.2 i
      · intro h; refine ⟨?_, funext h⟩
        rw [← (Finset.mem_filter.1 hx₀).2]; refine Finset.sum_congr rfl fun i _ => by rw [h i]
    rw [hsub]
    have hpi : Fintype.card {x : ι → K // ∀ i, x i ^ 2 = x₀ i ^ 2} =
        ∏ i : ι, Fintype.card {a : K // a ^ 2 = x₀ i ^ 2} := by
      let e : {x : ι → K // ∀ i, x i ^ 2 = x₀ i ^ 2} ≃ ((i : ι) → {a : K // a ^ 2 = x₀ i ^ 2}) :=
        { toFun := fun x i => ⟨x.1 i, x.2 i⟩, invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_pi]
    rw [← Fintype.card_coe]; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *
    change Fintype.card {x : ι → K // ∀ i, x i ^ 2 = x₀ i ^ 2} = _
    rw [hpi]
    have hpt : ∀ i : ι, Fintype.card {a : K // a ^ 2 = x₀ i ^ 2} = if (x₀ i ^ 2 ≠ 0) then 2 else 1 := fun i => by
      split_ifs with h0
      · have hne : x₀ i ≠ -x₀ i := fun h => h0 (by
          have : (2 : K) * x₀ i = 0 := by rw [two_mul]; linear_combination h
          have hx0 : x₀ i = 0 := (mul_eq_zero.1 this).resolve_left hp2
          simp [hx0])
        rw [show Fintype.card {a : K // a ^ 2 = x₀ i ^ 2} = ({x₀ i, -x₀ i} : Finset K).card from
          Fintype.card_of_subtype {x₀ i, -x₀ i} fun a => by
            simp only [Finset.mem_insert, Finset.mem_singleton, sq_eq_sq_iff_eq_or_eq_neg]]
        exact Finset.card_pair hne
      · push Not at h0; rw [h0]
        rw [show Fintype.card {a : K // a ^ 2 = 0} = ({0} : Finset K).card from
          Fintype.card_of_subtype {0} fun a => by simp [sq_eq_zero_iff]]
        exact Finset.card_singleton 0
    simp only [hpt, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]; rfl
  rw [Finset.sum_congr rfl hfc] at hfib
  let S1 := (sols.image sqVec).filter fun y => #{i : ι | y i ≠ 0} = 1
  let S2 := (sols.image sqVec).filter fun y => 1 < #{i : ι | y i ≠ 0}
  have hS_eq : S1 ∪ S2 = sols.image sqVec := by
    ext y
    have hm : (y ∈ S1 ∨ y ∈ S2) ↔ y ∈ sols.image sqVec := by
      constructor
      · rintro (h | h) <;> exact (Finset.mem_filter.1 h).1
      · intro hy; by_cases h1 : #{i : ι | y i ≠ 0} = 1
        · exact Or.inl (Finset.mem_filter.2 ⟨hy, h1⟩)
        · refine Or.inr (Finset.mem_filter.2 ⟨hy, ?_⟩)
          by_contra hle; have h0 : #{i : ι | y i ≠ 0} = 0 := by omega
          have hy0 : ∀ i, y i = 0 := fun i => by
            by_contra hne
            have hne_c : (Finset.univ.filter fun j : ι => y j ≠ 0).Nonempty :=
              ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, show y i ≠ 0 from hne⟩⟩
            have hpos := Finset.card_pos.2 hne_c
            omega
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
          have hs := (Finset.mem_filter.1 hx₀).2
          have : ∑ i, c i * x₀ i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by rw [show x₀ i ^ 2 = 0 from hy0 i, mul_zero]
          rw [hs] at this; exact one_ne_zero this
    simpa [Finset.mem_union] using hm
  have hpart : ∑ y ∈ sols.image sqVec, 2 ^ #{i : ι | y i ≠ 0} =
      (∑ y ∈ S1, 2 ^ #{i : ι | y i ≠ 0}) + (∑ y ∈ S2, 2 ^ #{i : ι | y i ≠ 0}) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun y _ h1 h2 => by omega), hS_eq]
  have hdvd4 : 4 ∣ ∑ y ∈ S2, 2 ^ #{i : ι | y i ≠ 0} := Finset.dvd_sum fun y hy => by
    have hgt := (Finset.mem_filter.1 hy).2
    simpa using Nat.pow_dvd_pow 2 (show 2 ≤ #{i : ι | y i ≠ 0} by omega)
  have hS1_sum : ∑ y ∈ S1, 2 ^ #{i : ι | y i ≠ 0} = 2 * S1.card := by
    rw [Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.1 hy).2, pow_one], Finset.sum_const, smul_eq_mul, mul_comm]
  have hS1_card : S1.card = #{i : ι | IsSquare (c i)} := by
    refine (Finset.card_bij (fun i _ => Pi.single i (c i)⁻¹) (fun i hi => ?_) (fun i₁ _ i₂ _ h => ?_) (fun y hy => ?_)).symm
    · obtain ⟨r, hr⟩ := (Finset.mem_filter.1 hi).2
      have hsq_mem : Pi.single i (c i)⁻¹ ∈ sols.image sqVec := Finset.mem_image.2 ⟨Pi.single i r⁻¹,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ i) h)]
          simp only [Pi.single_eq_same, inv_pow]; rw [hr, ← sq]; field_simp [show r ≠ 0 from fun h => hc i (by rw [hr, h, mul_zero])]⟩,
        funext fun j => by
          by_cases hji : j = i
          · subst hji; simp [sqVec, hr, inv_pow, ← sq]
          · simp [sqVec, hji]⟩
      refine Finset.mem_filter.2 ⟨hsq_mem, ?_⟩
      rw [show (Finset.univ.filter fun j : ι => (Pi.single i (c i)⁻¹ : ι → K) j ≠ 0) = {i} from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hji : j = i <;> simp [hji, inv_ne_zero (hc i)]]
      exact Finset.card_singleton i
    · have h1 := congrFun h i₁
      by_contra hne
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h1
      exact inv_ne_zero (hc i₁) h1
    · obtain ⟨hym, hy1⟩ := Finset.mem_filter.1 hy
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hym
      obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 hy1
      have hne0 : (fun j => x₀ j ^ 2) i₀ ≠ 0 := by
        have := hi₀ ▸ Finset.mem_singleton_self i₀; exact (Finset.mem_filter.1 this).2
      have hy_eq : (fun j => x₀ j ^ 2) = Pi.single i₀ (c i₀)⁻¹ := by
        have h0 : ∀ j ≠ i₀, x₀ j ^ 2 = 0 := fun j hj => by
          by_contra hne
          have hm : j ∈ ({i₀} : Finset ι) := hi₀ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
          exact hj (Finset.mem_singleton.1 hm)
        have hsum := (Finset.mem_filter.1 hx₀).2
        rw [Finset.sum_eq_single i₀ (fun j _ hj => by rw [h0 j hj, mul_zero]) (fun h => absurd (Finset.mem_univ i₀) h)] at hsum
        have hinv : x₀ i₀ ^ 2 = (c i₀)⁻¹ := eq_inv_of_mul_eq_one_right hsum
        ext j; by_cases hji : j = i₀
        · subst hji; simp [hinv]
        · simp [hji, h0 j hji]
      refine ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hy_eq.symm⟩
      obtain ⟨r, hr⟩ : IsSquare (c i₀)⁻¹ := ⟨x₀ i₀, by rw [← sq, congrFun hy_eq i₀]; simp⟩
      exact ⟨r⁻¹, by rw [show c i₀ = (r * r)⁻¹ by rw [← hr, inv_inv], mul_inv]⟩
  rw [hS1_sum, hS1_card] at hpart
  rw [hfib, hpart]; omega

private lemma orth_normSols_fiber_eq_sols {k : ℕ} {K : Type*} [Field K] [Fintype K]
    (c : Fin k → K) (hc : ∀ i, c i ≠ 0) (i₀ : Fin k) :
    #{x : Fin k → K | x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0} =
      #{y : {j : Fin k // i₀ < j} → K | ∑ j : {j : Fin k // i₀ < j}, (-c j.1 / c i₀) * y j ^ 2 = 1} := by
  have hsplit_sum : ∀ x : Fin k → K, x i₀ = 1 → (∀ j < i₀, x j = 0) →
      ∑ i : Fin k, c i * x i ^ 2 = c i₀ + ∑ j : {j : Fin k // i₀ < j}, c j.1 * x j.1 ^ 2 := by
    intro x hx1 hx0
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k)) (fun j => i₀ < j)]
    have hle : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ i₀ < j), c j * x j ^ 2 = c i₀ := by
      rw [Finset.sum_eq_single i₀ (fun j hj hne => by
        have hlt : j < i₀ := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hne
        simp [hx0 j hlt]) (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, lt_irrefl i₀⟩) h)]
      simp [hx1]
    rw [hle, add_comm]; congr 1
    exact Finset.sum_subtype (Finset.univ.filter fun j : Fin k => i₀ < j)
      (fun j => by simp) (fun j => c j * x j ^ 2)
  refine Finset.card_bij (fun x _ j => x j.1)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    (fun x₁ hx₁ x₂ hx₂ h => funext fun j => by
      obtain ⟨hx1_1, hx1_0, _⟩ := (Finset.mem_filter.1 hx₁).2
      obtain ⟨hx2_1, hx2_0, _⟩ := (Finset.mem_filter.1 hx₂).2
      rcases lt_trichotomy j i₀ with hj | rfl | hj
      · exact (hx1_0 j hj).trans (hx2_0 j hj).symm
      · exact hx1_1.trans hx2_1.symm
      · exact congrFun h ⟨j, hj⟩)
    (fun y hy => by
      let x : Fin k → K := fun j => if h : i₀ < j then y ⟨j, h⟩ else if j = i₀ then 1 else 0
      have hx1 : x i₀ = 1 := by dsimp [x]; rw [dif_neg (lt_irrefl i₀), if_pos rfl]
      have hx0 : ∀ j < i₀, x j = 0 := fun j hj => by
        dsimp [x]; rw [dif_neg (not_lt_of_gt hj), if_neg (ne_of_lt hj)]
      refine ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx1, hx0, ?_⟩, funext fun j => by
        dsimp [x]; rw [dif_pos j.2]⟩
      rw [hsplit_sum x hx1 hx0]
      have hsum_y := (Finset.mem_filter.1 hy).2
      have hmul : ∑ j : {j : Fin k // i₀ < j}, c j.1 * x j.1 ^ 2 =
          (-c i₀) * ∑ j : {j : Fin k // i₀ < j}, (-c j.1 / c i₀) * y j ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [x]; rw [dif_pos j.2]; field_simp [hc i₀]
      rw [hmul, hsum_y, mul_one, add_neg_cancel])
  · obtain ⟨hx1, hx0, hsum⟩ := (Finset.mem_filter.1 hx).2
    rw [hsplit_sum x hx1 hx0] at hsum
    have hmul : ∑ j : {j : Fin k // i₀ < j}, (-c j.1 / c i₀) * x j.1 ^ 2 =
        (-c i₀)⁻¹ * ∑ j : {j : Fin k // i₀ < j}, c j.1 * x j.1 ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hc i₀]
    rw [hmul, show ∑ j : {j : Fin k // i₀ < j}, c j.1 * x j.1 ^ 2 = -c i₀ from eq_neg_of_add_eq_zero_right hsum,
      inv_mul_cancel₀ (neg_ne_zero.2 (hc i₀))]

private lemma orth_normSols_fiber_mod4 {k : ℕ} {K : Type*} [Field K] [Fintype K]
    (hp2 : (2 : K) ≠ 0) (c : Fin k → K) (hc : ∀ i, c i ≠ 0) (i₀ : Fin k) :
    (((#{x : Fin k → K | x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0} : ℕ) : ℤ) -
      2 * #{j : {j : Fin k // i₀ < j} | IsSquare (-c i₀ / c j.1)}) % 4 = 0 := by
  have heqv_card := orth_normSols_fiber_eq_sols c hc i₀
  have hsq_sym : #{j : {j : Fin k // i₀ < j} | IsSquare (-c i₀ / c j.1)} =
      #{j : {j : Fin k // i₀ < j} | IsSquare (-c j.1 / c i₀)} := by
    have hinv_sq : ∀ {a b : K}, a * b = 1 → (IsSquare a ↔ IsSquare b) := fun {a b} hab => by
      have ha : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
      have hb : a = b⁻¹ := eq_inv_of_mul_eq_one_left hab
      exact ⟨fun ⟨r, hr⟩ => ⟨r⁻¹, by rw [ha, hr, mul_inv_rev]⟩,
        fun ⟨r, hr⟩ => ⟨r⁻¹, by rw [hb, hr, mul_inv_rev]⟩⟩
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hinv_sq (by field_simp [hc i₀, hc j.1])
  rw [heqv_card, hsq_sym]
  convert orth_sols_card_mod4 hp2 (fun j : {j : Fin k // i₀ < j} => -c j.1 / c i₀)
    (fun j => div_ne_zero (neg_ne_zero.2 (hc j.1)) (hc i₀)) using 2

private lemma orth_normSols_card_mod4 {k : ℕ} {K : Type*} [Field K] [Fintype K]
    (hp2 : (2 : K) ≠ 0) (c : Fin k → K) (hc : ∀ i, c i ≠ 0) :
    (((#{x : Fin k → K | ∃ i₀ : Fin k, x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧
        ∑ i, c i * x i ^ 2 = 0} : ℕ) : ℤ) -
      2 * #{p : Fin k × Fin k | p.1 < p.2 ∧ IsSquare (-c p.1 / c p.2)}) % 4 = 0 := by
  let S_i : Fin k → Finset (Fin k → K) := fun i₀ =>
    Finset.univ.filter fun x => x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0
  have hpart : (Finset.univ.filter fun x : Fin k → K =>
      ∃ i₀ : Fin k, x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0) =
      Finset.univ.biUnion S_i := by
    ext x; simp [S_i]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) S_i := fun i₁ _ i₂ _ hne =>
    Finset.disjoint_filter.2 fun x _ hx1 hx2 => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact one_ne_zero (hx1.1.symm.trans (hx2.2.1 i₁ h))
      · exact one_ne_zero (hx2.1.symm.trans (hx1.2.1 i₂ h))
  have hcard_norm : #{x : Fin k → K | ∃ i₀ : Fin k, x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧
      ∑ i, c i * x i ^ 2 = 0} = ∑ i₀ : Fin k, (S_i i₀).card := by
    rw [hpart, Finset.card_biUnion (fun i₁ hi₁ i₂ hi₂ hne => hdisj hi₁ hi₂ hne)]
  have hP_card : #{p : Fin k × Fin k | p.1 < p.2 ∧ IsSquare (-c p.1 / c p.2)} =
      ∑ i₀ : Fin k, #{j : {j : Fin k // i₀ < j} | IsSquare (-c i₀ / c j.1)} := by
    rw [show (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ IsSquare (-c p.1 / c p.2)) =
        Finset.univ.biUnion (fun i₀ : Fin k => (Finset.univ.filter fun j : {j : Fin k // i₀ < j} =>
          IsSquare (-c i₀ / c j.1)).map ⟨fun j => (i₀, j.1), fun j₁ j₂ h =>
            Subtype.ext (congrArg Prod.snd h)⟩) from by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hij, hsq⟩ => ⟨i, ⟨j, hij⟩, hsq, rfl⟩,
        fun ⟨i₀, j₀, hsq, h⟩ => by cases h; exact ⟨j₀.2, hsq⟩⟩]
    rw [Finset.card_biUnion (fun i₁ _ i₂ _ hne => Finset.disjoint_left.2 fun p hp1 hp2 => by
      obtain ⟨_, _, h1⟩ := Finset.mem_map.1 hp1; obtain ⟨_, _, h2⟩ := Finset.mem_map.1 hp2
      exact hne (congrArg Prod.fst (h1.trans h2.symm)))]
    exact Finset.sum_congr rfl fun i₀ _ => Finset.card_map _
  have hsum_dvd : (4 : ℤ) ∣ ∑ i₀ : Fin k,
      (((S_i i₀).card : ℤ) - 2 * #{j : {j : Fin k // i₀ < j} | IsSquare (-c i₀ / c j.1)}) :=
    Finset.dvd_sum fun i₀ _ => Int.dvd_of_emod_eq_zero (orth_normSols_fiber_mod4 hp2 c hc i₀)
  have hsum_eq : ∑ i₀ : Fin k, (((S_i i₀).card : ℤ) - 2 * #{j : {j : Fin k // i₀ < j} | IsSquare (-c i₀ / c j.1)}) =
      (#{x : Fin k → K | ∃ i₀ : Fin k, x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0} : ℤ) -
        2 * #{p : Fin k × Fin k | p.1 < p.2 ∧ IsSquare (-c p.1 / c p.2)} := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, hcard_norm, hP_card]
  rw [hsum_eq] at hsum_dvd
  exact Int.emod_eq_zero_of_dvd hsum_dvd

private lemma orthOdd_even_hfix {a0 : ℕ} {K : Type*} [Field K] [Fintype K]
    (Q : QuadraticForm K (Fin a0 → K))
    {S₁ : Finset (Fin a0 → K)} (hS₁ : ∀ v, v ∈ S₁ ↔ Q v = 1)
    (u : Fin a0 → K) (hu : Q u ≠ 0) (c : Fin (a0 - 1) → K)
    (φ : (Fin (a0 - 1) → K) ≃ {v : Fin a0 → K // QuadraticMap.polarBilin Q u v = 0})
    (hQsum : ∀ x, Q (φ x).1 = ∑ i, c i * x i ^ 2) (σ : Perm S₁)
    (hσ : ∀ v : S₁, (σ v).1 = reflV Q u hu v.1) :
    #{v : S₁ | σ v = v} = #{x : Fin (a0 - 1) → K | ∑ i, c i * x i ^ 2 = 1} := by
  have hu0 : u ≠ 0 := fun h => hu (by rw [h, map_zero])
  symm
  refine Finset.card_bij (fun x hx => ⟨(φ x).1, (hS₁ _).2 ((hQsum x).trans (Finset.mem_filter.1 hx).2)⟩)
    (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Subtype.ext (by
      have hrv : (reflV Q u hu) (φ x).1 = (φ x).1 := by
        change (φ x).1 - (QuadraticMap.polarBilin Q u (φ x).1 / Q u) • u = (φ x).1
        rw [(φ x).2, zero_div, zero_smul, sub_zero]
      exact (hσ ⟨(φ x).1, _⟩).trans hrv)⟩)
    (fun x₁ _ x₂ _ h => φ.injective (Subtype.ext (congrArg (Subtype.val : S₁ → Fin a0 → K) h)))
    (fun v hv => by
      have hfixv : reflV Q u hu v.1 = v.1 := (hσ v).symm.trans (congrArg Subtype.val (Finset.mem_filter.1 hv).2)
      have hsm : (QuadraticMap.polarBilin Q u v.1 / Q u) • u = 0 := sub_eq_self.1 hfixv
      have hBu : QuadraticMap.polarBilin Q u v.1 = 0 := by
        have := (smul_eq_zero.1 hsm).resolve_right hu0; exact (div_eq_zero_iff.1 this).resolve_right hu
      refine ⟨φ.symm ⟨v.1, hBu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, Subtype.ext (by
        change (φ (φ.symm ⟨v.1, hBu⟩)).1 = v.1; rw [Equiv.apply_symm_apply])⟩
      rw [← hQsum, show (φ (φ.symm ⟨v.1, hBu⟩)).1 = v.1 from congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
      exact (hS₁ v.1).1 v.2)

private lemma orthOdd_even_par_opp {a0 q : ℕ} {K : Type*} [Field K] [Fintype K]
    (htwoNe : (2 : K) ≠ 0) (ha2 : 2 ≤ a0) (ha_even : a0 % 2 = 0)
    (hleg : 2 ∣ (q - 1) ∧ (∀ x : K, x ≠ 0 → (x ^ ((q - 1) / 2)) ^ 2 = 1) ∧
      (∀ x : K, x ≠ 0 → (x ^ ((q - 1) / 2) = 1 ↔ IsSquare x)))
    (ce cw : Fin (a0 - 1) → K) (hce0 : ∀ i, ce i ≠ 0) (hcw0 : ∀ i, cw i ≠ 0)
    (hleg_opp : (∏ i, (ce i) ^ ((q - 1) / 2)) = - ∏ i, (cw i) ^ ((q - 1) / 2)) :
    (#{i : Fin (a0 - 1) | IsSquare (ce i)} % 2) ≠ (#{i : Fin (a0 - 1) | IsSquare (cw i)} % 2) := by
  let m := (q - 1) / 2
  have hprod_leg : ∀ c : Fin (a0 - 1) → K, (∀ i, c i ≠ 0) →
      (∏ i, (c i) ^ m) = (-1 : K) ^ ((a0 - 1) - #{i : Fin (a0 - 1) | IsSquare (c i)}) := fun c hc => by
    have hi : ∀ i : Fin (a0 - 1), (c i) ^ m = if IsSquare (c i) then 1 else -1 := fun i => by
      rcases sq_eq_one_iff.1 (hleg.2.1 (c i) (hc i)) with h | h
      · rw [ite_eq_left ((hleg.2.2 (c i) (hc i)).1 h), h]
      · rw [ite_eq_right (fun hs => htwoNe (by
          linear_combination (hleg.2.2 (c i) (hc i)).2 hs |>.symm.trans h)), h]
    simp only [hi, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a0 - 1))))
      (p := fun i => IsSquare (c i))
    rw [Finset.card_univ, Fintype.card_fin] at hsum; omega
  rw [hprod_leg ce hce0, hprod_leg cw hcw0] at hleg_opp
  intro heq
  have hodd_k : (a0 - 1) % 2 = 1 := by omega
  have hle1 : #{i : Fin (a0 - 1) | IsSquare (ce i)} ≤ a0 - 1 := (Finset.card_filter_le _ _).trans (by simp)
  have hle2 : #{i : Fin (a0 - 1) | IsSquare (cw i)} ≤ a0 - 1 := (Finset.card_filter_le _ _).trans (by simp)
  have hmod : ((a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (ce i)}) % 2) =
      ((a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)}) % 2) := by omega
  have hpow_eq : (-1 : K) ^ (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (ce i)}) =
      (-1 : K) ^ (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)}) := by
    rcases Nat.mod_two_eq_zero_or_one (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (ce i)}) with h | h
    · have h' : (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)}) % 2 = 0 := hmod ▸ h
      rw [show a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (ce i)} = 2 * ((a0 - 1 - #{i | IsSquare (ce i)}) / 2) by omega,
        show a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)} = 2 * ((a0 - 1 - #{i | IsSquare (cw i)}) / 2) by omega,
        pow_mul, pow_mul]; norm_num
    · have h' : (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)}) % 2 = 1 := hmod ▸ h
      rw [show a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (ce i)} = 2 * ((a0 - 1 - #{i | IsSquare (ce i)}) / 2) + 1 by omega,
        show a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)} = 2 * ((a0 - 1 - #{i | IsSquare (cw i)}) / 2) + 1 by omega,
        pow_add, pow_add, pow_mul, pow_mul]; norm_num
  rw [hpow_eq] at hleg_opp
  have h2z : (2 : K) * (-1 : K) ^ (a0 - 1 - #{i : Fin (a0 - 1) | IsSquare (cw i)}) = 0 := by
    linear_combination hleg_opp
  exact htwoNe ((mul_eq_zero.1 h2z).resolve_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))

lemma orthOdd_parity_even {p fDeg a0 q : ℕ} [Fact p.Prime] (hfDeg : 1 ≤ fDeg)
    (hq : q = p ^ fDeg) (hp2 : p ≠ 2) (ha2 : 2 ≤ a0) (ha_even : a0 % 2 = 0)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {e w : Fin a0 → GaloisField p fDeg} (hQe : Q e = 1) (hQw0 : Q w ≠ 0) (hQw : ¬ IsSquare (Q w))
    {S₁ : Finset (Fin a0 → GaloisField p fDeg)} (hS₁ : ∀ v, v ∈ S₁ ↔ Q v = 1)
    {σe σw : Perm S₁}
    (hσe : ∀ v : S₁, (σe v).1 = reflV Q e (hQe ▸ one_ne_zero) v.1)
    (hσw : ∀ v : S₁, (σw v).1 = reflV Q w hQw0 v.1) :
    (σe * σw).sign = -1 := by
  let K := GaloisField p fDeg; letI : Fintype K := Fintype.ofFinite K
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide) (Fact.out : p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  have hcard : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have hleg := orth_leg_props hcard htwoNe
  obtain ⟨ce, cw, φe, φw, hce0, hcw0, hQe_sum, hQw_sum, _, _, hleg_opp⟩ :=
    orth_perp_leg_opp hfDeg hq hp2 Q hQnd (by omega) hQe hQw0 hQw
  have hsq : ∀ (u : Fin a0 → K) (hu : Q u ≠ 0) (σ : Perm S₁) (hσ : ∀ v : S₁, (σ v).1 = reflV Q u hu v.1),
      σ ^ 2 = 1 := fun u hu σ hσ => Equiv.ext fun v => Subtype.ext (by
    change (σ (σ v)).1 = v.1; rw [hσ, hσ]
    exact (reflV Q u hu).left_inv v.1)
  have h1 := orth_sols_card_mod4 htwoNe ce hce0
  have h2 := orth_sols_card_mod4 htwoNe cw hcw0
  have hpar_opp := orthOdd_even_par_opp htwoNe ha2 ha_even hleg ce cw hce0 hcw0 hleg_opp
  refine perm_mul_sign_neg_one_of_fix (hsq e (hQe ▸ one_ne_zero) σe hσe) (hsq w hQw0 σw hσw) ?_
  rw [orthOdd_even_hfix Q hS₁ e (hQe ▸ one_ne_zero) ce φe hQe_sum σe hσe,
    orthOdd_even_hfix Q hS₁ w hQw0 cw φw hQw_sum σw hσw]
  obtain ⟨k₁, hk₁⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨k₂, hk₂⟩ := Int.dvd_of_emod_eq_zero h2
  have hdiff_eq : ((#{x : Fin (a0 - 1) → K | ∑ i, ce i * x i ^ 2 = 1} : ℕ) : ℤ) -
      #{x : Fin (a0 - 1) → K | ∑ i, cw i * x i ^ 2 = 1} =
      4 * (k₁ - k₂) + 2 * ((#{i : Fin (a0 - 1) | IsSquare (ce i)} : ℕ) -
        #{i : Fin (a0 - 1) | IsSquare (cw i)}) := by
    linear_combination hk₁ - hk₂
  rw [hdiff_eq]
  rcases Nat.mod_two_eq_zero_or_one #{i : Fin (a0 - 1) | IsSquare (ce i)} with hce_p | hce_p <;>
    rcases Nat.mod_two_eq_zero_or_one #{i : Fin (a0 - 1) | IsSquare (cw i)} with hcw_p | hcw_p
  · exact absurd (hce_p.trans hcw_p.symm) hpar_opp
  · rw [show (#{i : Fin (a0 - 1) | IsSquare (ce i)} : ℤ) - #{i : Fin (a0 - 1) | IsSquare (cw i)} =
        2 * ((#{i : Fin (a0 - 1) | IsSquare (ce i)} / 2 : ℤ) - #{i : Fin (a0 - 1) | IsSquare (cw i)} / 2) - 1 by omega]
    omega
  · rw [show (#{i : Fin (a0 - 1) | IsSquare (ce i)} : ℤ) - #{i : Fin (a0 - 1) | IsSquare (cw i)} =
        2 * ((#{i : Fin (a0 - 1) | IsSquare (ce i)} / 2 : ℤ) - #{i : Fin (a0 - 1) | IsSquare (cw i)} / 2) + 1 by omega]
    omega
  · exact absurd (hce_p.trans hcw_p.symm) hpar_opp

lemma orthOdd_parity_odd {p fDeg a0 q : ℕ} [Fact p.Prime] (hfDeg : 1 ≤ fDeg)
    (hq : q = p ^ fDeg) (hp2 : p ≠ 2) (ha3 : 3 ≤ a0) (ha_odd : a0 % 2 = 1)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {e w : Fin a0 → GaloisField p fDeg} (hQe : Q e = 1) (hQw0 : Q w ≠ 0) (hQw : ¬ IsSquare (Q w))
    {sLines : List (Fin a0 → GaloisField p fDeg)}
    (hs_ne : ∀ v ∈ sLines, v ≠ 0 ∧ Q v = 0)
    (hs_uniq : ∀ v : Fin a0 → GaloisField p fDeg, v ≠ 0 → Q v = 0 →
      ∃! i : Fin sLines.length, ∃ c : GaloisField p fDeg, c ≠ 0 ∧ v = c • sLines[i.1]'i.2)
    {σe σw : Perm (Fin sLines.length)}
    (hσe : ∀ i, ∃ c : GaloisField p fDeg, reflV Q e (hQe ▸ one_ne_zero) (sLines[i.1]'i.2) = c • sLines[(σe i).1]'(σe i).2)
    (hσw : ∀ i, ∃ c : GaloisField p fDeg, reflV Q w hQw0 (sLines[i.1]'i.2) = c • sLines[(σw i).1]'(σw i).2) :
    (σe * σw).sign = -1 := by
  let K := GaloisField p fDeg; letI : Fintype K := Fintype.ofFinite K
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide) (Fact.out : p.Prime).ne_one).1
    ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  have hcard : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have hleg := orth_leg_props hcard htwoNe
  obtain ⟨ce, cw, φe, φw, hce0, hcw0, hQe_sum, hQw_sum, hφe_sm, hφw_sm, hleg_opp⟩ :=
    orth_perp_leg_opp hfDeg hq hp2 Q hQnd (by omega) hQe hQw0 hQw
  have hsq : ∀ (u : Fin a0 → K) (hu : Q u ≠ 0) (σ : Perm (Fin sLines.length))
      (hσ : ∀ i, ∃ c : K, reflV Q u hu (sLines[i.1]'i.2) = c • sLines[(σ i).1]'(σ i).2),
      σ ^ 2 = 1 := fun u hu σ hσ => Equiv.ext fun i => by
    obtain ⟨c1, hc1⟩ := hσ i; obtain ⟨c2, hc2⟩ := hσ (σ i)
    have hc10 : c1 ≠ 0 := fun h => (hs_ne _ (List.getElem_mem i.2)).1
      ((reflV Q u hu).injective (by rw [hc1, h, zero_smul, map_zero]))
    have hc20 : c2 ≠ 0 := fun h => (hs_ne _ (List.getElem_mem (σ i).2)).1
      ((reflV Q u hu).injective (by rw [hc2, h, zero_smul, map_zero]))
    have hinv : sLines[i.1]'i.2 = (c2 * c1) • sLines[(σ (σ i)).1]'(σ (σ i)).2 := by
      have hrr : reflV Q u hu (reflV Q u hu (sLines[i.1]'i.2)) = sLines[i.1]'i.2 :=
        (reflV Q u hu).left_inv (sLines[i.1]'i.2)
      have := congrArg (reflV Q u hu) hc1
      rw [hrr, map_smul, hc2, smul_smul, mul_comm] at this; exact this
    have huq := @ExistsUnique.unique _ _ (hs_uniq (sLines[i.1]'i.2) (hs_ne _ (List.getElem_mem i.2)).1 (hs_ne _ (List.getElem_mem i.2)).2)
      i (σ (σ i))
      ⟨(1 : K), one_ne_zero, by simp⟩
      ⟨c2 * c1, mul_ne_zero hc20 hc10, hinv⟩
    change σ (σ i) = i; exact huq.symm
  have hfix : ∀ (u : Fin a0 → K) (hu : Q u ≠ 0) (c : Fin (a0 - 1) → K)
      (φ : (Fin (a0 - 1) → K) ≃ {v : Fin a0 → K // QuadraticMap.polarBilin Q u v = 0})
      (hQsum : ∀ x, Q (φ x).1 = ∑ i, c i * x i ^ 2)
      (hφsm : ∀ (r : K) (x : Fin (a0 - 1) → K), (φ (r • x)).1 = r • (φ x).1)
      (σ : Perm (Fin sLines.length))
      (hσ : ∀ i, ∃ d : K, reflV Q u hu (sLines[i.1]'i.2) = d • sLines[(σ i).1]'(σ i).2),
      #{i : Fin sLines.length | σ i = i} =
        #{x : Fin (a0 - 1) → K | ∃ i₀ : Fin (a0 - 1), x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0} := by
    intro u hu c φ hQsum hφsm σ hσ
    have hφ_inj_val : ∀ {x y}, (φ x).1 = (φ y).1 → x = y := fun h => φ.injective (Subtype.ext h)
    have hφ0 : (φ 0).1 = 0 := by have := hφsm 0 0; simpa using this
    have hfix_iff : ∀ i : Fin sLines.length, σ i = i ↔ QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) = 0 := fun i => by
      constructor
      · intro hi
        obtain ⟨d, hd⟩ := hσ i; rw [hi] at hd
        have hsub : ((1 - d) : K) • (sLines[i.1]'i.2) = (QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) / Q u) • u := by
          rw [sub_smul, one_smul, ← hd]; simp [reflV]
        by_contra hB0
        have hu_sm : u ∈ Submodule.span K ({sLines[i.1]'i.2} : Set (Fin a0 → K)) := by
          let k : K := (1 - d) / (QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) / Q u)
          have hden : QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) / Q u ≠ 0 := div_ne_zero hB0 hu
          have hueq : u = k • (sLines[i.1]'i.2) := by
            have h1 : k • (sLines[i.1]'i.2) = (QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) / Q u)⁻¹ •
                (((1 - d) : K) • (sLines[i.1]'i.2)) := by
              rw [smul_smul]; congr 1; dsimp [k]; ring
            rw [h1, hsub, smul_smul, inv_mul_cancel₀ hden, one_smul]
          rw [hueq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hu_sm
        have hQ0 := congrArg Q hr; rw [QuadraticMap.map_smul, smul_eq_mul, (hs_ne _ (List.getElem_mem i.2)).2, mul_zero] at hQ0
        exact hu hQ0.symm
      · intro hB0
        have hfix_v : reflV Q u hu (sLines[i.1]'i.2) = sLines[i.1]'i.2 := by
          change sLines[i.1]'i.2 - (QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) / Q u) • u = _
          rw [hB0, zero_div, zero_smul, sub_zero]
        obtain ⟨d, hd⟩ := hσ i
        have hd0 : d ≠ 0 := fun h => (hs_ne _ (List.getElem_mem i.2)).1 (by rw [← hfix_v, hd, h, zero_smul])
        exact @ExistsUnique.unique _ _ (hs_uniq _ (hs_ne _ (List.getElem_mem i.2)).1 (hs_ne _ (List.getElem_mem i.2)).2)
          (σ i) i ⟨d, hd0, hfix_v.symm.trans hd⟩ ⟨(1 : K), one_ne_zero, by simp⟩
    have hmem_ne : ∀ x ∈ Finset.univ.filter (fun x : Fin (a0 - 1) → K =>
        ∃ i₀ : Fin (a0 - 1), x i₀ = 1 ∧ (∀ j < i₀, x j = 0) ∧ ∑ i, c i * x i ^ 2 = 0),
        (φ x).1 ≠ 0 ∧ Q (φ x).1 = 0 := fun x hx => by
      obtain ⟨i₀, hi1, _, hsum⟩ := (Finset.mem_filter.1 hx).2
      refine ⟨fun h0 => ?_, (hQsum x).trans hsum⟩
      have hx0 : x = 0 := hφ_inj_val (h0.trans hφ0.symm)
      have := congrFun hx0 i₀; simp [hi1] at this
    refine (Finset.card_bij (fun x hx => Classical.choose (hs_uniq (φ x).1 (hmem_ne x hx).1 (hmem_ne x hx).2).exists)
      (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (hfix_iff _).2 (by
        obtain ⟨a, ha0, haeq⟩ := Classical.choose_spec (hs_uniq (φ x).1 (hmem_ne x hx).1 (hmem_ne x hx).2).exists
        have hB := (φ x).2
        rw [haeq, map_smul, smul_eq_mul] at hB
        exact (mul_eq_zero.1 hB).resolve_left ha0)⟩)
      (fun x₁ hx₁ x₂ hx₂ h => by
        let j₁ := Classical.choose (hs_uniq (φ x₁).1 (hmem_ne x₁ hx₁).1 (hmem_ne x₁ hx₁).2).exists
        let j₂ := Classical.choose (hs_uniq (φ x₂).1 (hmem_ne x₂ hx₂).1 (hmem_ne x₂ hx₂).2).exists
        obtain ⟨a₁, ha₁, h1eq⟩ := Classical.choose_spec (hs_uniq (φ x₁).1 (hmem_ne x₁ hx₁).1 (hmem_ne x₁ hx₁).2).exists
        obtain ⟨a₂, ha₂, h2eq⟩ := Classical.choose_spec (hs_uniq (φ x₂).1 (hmem_ne x₂ hx₂).1 (hmem_ne x₂ hx₂).2).exists
        have hj_eq : j₁ = j₂ := h
        have hsc : (φ x₁).1 = (φ ((a₁ * a₂⁻¹) • x₂)).1 := by
          have hs_eq : sLines[j₁.1]'j₁.2 = sLines[j₂.1]'j₂.2 := by
            have hget : ∀ {i₁ i₂ : Fin sLines.length}, i₁ = i₂ → sLines[i₁.1]'i₁.2 = sLines[i₂.1]'i₂.2 := by
              rintro i₁ _ rfl; rfl
            exact hget hj_eq
          rw [hφsm]
          calc (φ x₁).1 = a₁ • sLines[j₁.1]'j₁.2 := h1eq
            _ = a₁ • sLines[j₂.1]'j₂.2 := by rw [hs_eq]
            _ = (a₁ * a₂⁻¹) • (a₂ • sLines[j₂.1]'j₂.2) := by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ ha₂, mul_one]
            _ = (a₁ * a₂⁻¹) • (φ x₂).1 := by rw [← h2eq]
        have hxs := hφ_inj_val hsc
        obtain ⟨i₁, hi₁1, hi₁0, _⟩ := (Finset.mem_filter.1 hx₁).2
        obtain ⟨i₂, hi₂1, hi₂0, _⟩ := (Finset.mem_filter.1 hx₂).2
        have hne_s : a₁ * a₂⁻¹ ≠ 0 := mul_ne_zero ha₁ (inv_ne_zero ha₂)
        have hi_eq : i₁ = i₂ := by
          rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
          · exfalso; have := congrFun hxs i₁; simp [hi₁1, hi₂0 i₁ hlt] at this
          · rfl
          · exfalso
            have hz := congrFun hxs i₂
            simp only [Pi.smul_apply, smul_eq_mul, hi₁0 i₂ hlt, hi₂1, mul_one] at hz
            exact hne_s hz.symm
        subst hi_eq
        have hs1 : a₁ * a₂⁻¹ = 1 := by
          have hz := congrFun hxs i₁
          simp only [Pi.smul_apply, smul_eq_mul, hi₁1, hi₂1, mul_one] at hz
          exact hz.symm
        rw [hxs, hs1, one_smul])
      (fun i hi => by
        have hB0 : QuadraticMap.polarBilin Q u (sLines[i.1]'i.2) = 0 := (hfix_iff i).1 (Finset.mem_filter.1 hi).2
        let x := φ.symm ⟨sLines[i.1]'i.2, hB0⟩
        have hx_ne : x ≠ 0 := fun h => (hs_ne _ (List.getElem_mem i.2)).1 (by
          have : (φ x).1 = sLines[i.1]'i.2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
          rw [← this, h, hφ0])
        let nz := (Finset.univ : Finset (Fin (a0 - 1))).filter fun j => x j ≠ 0
        have hnz : nz.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          apply hx_ne; funext j; by_contra hj
          have hm : j ∈ (∅ : Finset (Fin (a0 - 1))) := hem ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
          exact Finset.notMem_empty j hm
        let i₀ := nz.min' hnz
        have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.1 (nz.min'_mem hnz)).2
        let y : Fin (a0 - 1) → K := (x i₀)⁻¹ • x
        have hy_mem : y ∈ Finset.univ.filter (fun z : Fin (a0 - 1) → K =>
            ∃ i₁ : Fin (a0 - 1), z i₁ = 1 ∧ (∀ j < i₁, z j = 0) ∧ ∑ k, c k * z k ^ 2 = 0) := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, i₀, ?_, fun j hj => ?_, ?_⟩
          · simp [y, inv_mul_cancel₀ hi₀_ne]
          · have hj0 : x j = 0 := by
              by_contra hne
              exact not_lt_of_ge (nz.min'_le j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)) hj
            simp [y, hj0]
          · rw [← hQsum y, hφsm]
            have hφx : (φ x).1 = sLines[i.1]'i.2 := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
            rw [hφx, QuadraticMap.map_smul, smul_eq_mul, (hs_ne _ (List.getElem_mem i.2)).2, mul_zero]
        refine ⟨y, hy_mem, ?_⟩
        have hφy : (φ y).1 = (x i₀)⁻¹ • (sLines[i.1]'i.2) := by
          rw [hφsm]; congr 1; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        let j_y := Classical.choose (hs_uniq (φ y).1 (hmem_ne y hy_mem).1 (hmem_ne y hy_mem).2).exists
        obtain ⟨a, ha0, haeq⟩ := Classical.choose_spec (hs_uniq (φ y).1 (hmem_ne y hy_mem).1 (hmem_ne y hy_mem).2).exists
        exact @ExistsUnique.unique _ _ (hs_uniq (φ y).1 (hmem_ne y hy_mem).1 (hmem_ne y hy_mem).2)
          j_y i ⟨a, ha0, haeq⟩ ⟨(x i₀)⁻¹, inv_ne_zero hi₀_ne, hφy⟩)).symm
  have h1 := orth_normSols_card_mod4 htwoNe ce hce0
  have h2 := orth_normSols_card_mod4 htwoNe cw hcw0
  have hpar_opp : (#{p : Fin (a0 - 1) × Fin (a0 - 1) | p.1 < p.2 ∧ IsSquare (-ce p.1 / ce p.2)} % 2) ≠
      (#{p : Fin (a0 - 1) × Fin (a0 - 1) | p.1 < p.2 ∧ IsSquare (-cw p.1 / cw p.2)} % 2) := by
    let m := (q - 1) / 2
    let S_lt : Finset (Fin (a0 - 1) × Fin (a0 - 1)) := Finset.univ.filter fun p => p.1 < p.2
    have hprod_pair : ∀ c : Fin (a0 - 1) → K, (∀ i, c i ≠ 0) →
        (∏ p ∈ S_lt, (-c p.1 / c p.2) ^ m) =
          ((-1 : K) ^ m) ^ S_lt.card * ∏ i : Fin (a0 - 1), (c i) ^ m := fun c hc => by
      let f : Fin (a0 - 1) → K := fun i => (c i) ^ m
      have hf2 : ∀ i, f i ^ 2 = 1 := fun i => hleg.2.1 (c i) (hc i)
      have hfinv : ∀ i, (f i)⁻¹ = f i := fun i => by
        rw [inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hf2 i)]
      have hterm : ∀ p ∈ S_lt, (-c p.1 / c p.2) ^ m = (-1 : K) ^ m * (f p.1 * f p.2) := fun p _ => by
        rw [div_eq_mul_inv, neg_eq_neg_one_mul, mul_assoc, mul_pow, mul_pow, inv_pow, hfinv p.2]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_mul_distrib]
      congr 1
      have hp1 : ∏ p ∈ S_lt, f p.1 = ∏ i : Fin (a0 - 1), (f i) ^ (a0 - 1 - 1 - i.1) := by
        have hbu : S_lt = Finset.univ.biUnion fun i : Fin (a0 - 1) => S_lt.filter fun p => p.1 = i := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun hp => ⟨p.1, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
        conv_lhs => rw [hbu]
        rw [Finset.prod_biUnion (fun i₁ _ i₂ _ hne => Finset.disjoint_filter.2 fun p _ h1 h2 => hne (h1.symm.trans h2))]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.prod_const]
        congr 1
        rw [← Finset.card_range (a0 - 1 - 1 - i.1)]
        refine Finset.card_bij (fun (p : Fin (a0 - 1) × Fin (a0 - 1)) _ => p.2.1 - i.1 - 1)
          (fun p hp => by
            have hlt := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
            have heq := (Finset.mem_filter.1 hp).2
            rw [heq] at hlt; exact Finset.mem_range.2 (by omega))
          (fun p₁ hp₁ p₂ hp₂ h => by
            have hlt1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₁).1).2
            have hlt2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₂).1).2
            have heq1 := (Finset.mem_filter.1 hp₁).2; have heq2 := (Finset.mem_filter.1 hp₂).2
            rw [heq1] at hlt1; rw [heq2] at hlt2
            exact Prod.ext (heq1.trans heq2.symm) (Fin.ext (by omega)))
          (fun (r : ℕ) hr => ⟨(i, ⟨i.1 + 1 + r, by have := Finset.mem_range.1 hr; omega⟩),
            Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.mk_lt_mk.2 (by omega)⟩, rfl⟩,
            by dsimp; omega⟩)
      have hp2' : ∏ p ∈ S_lt, f p.2 = ∏ j : Fin (a0 - 1), (f j) ^ j.1 := by
        have hbu : S_lt = Finset.univ.biUnion fun j : Fin (a0 - 1) => S_lt.filter fun p => p.2 = j := by
          ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun hp => ⟨p.2, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
        conv_lhs => rw [hbu]
        rw [Finset.prod_biUnion (fun j₁ _ j₂ _ hne => Finset.disjoint_filter.2 fun p _ h1 h2 => hne (h1.symm.trans h2))]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.prod_const]
        congr 1
        rw [← Finset.card_range j.1]
        refine Finset.card_bij (fun (p : Fin (a0 - 1) × Fin (a0 - 1)) _ => p.1.1)
          (fun p hp => by
            have hlt := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
            have heq := (Finset.mem_filter.1 hp).2
            rw [heq] at hlt; exact Finset.mem_range.2 hlt)
          (fun p₁ hp₁ p₂ hp₂ h => Prod.ext (Fin.ext h)
            (Eq.trans (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2.symm))
          (fun (r : ℕ) hr => ⟨(⟨r, by have := Finset.mem_range.1 hr; omega⟩, j),
            Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hr⟩, rfl⟩, rfl⟩)
      rw [hp1, hp2', ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, show a0 - 1 - 1 - i.1 + i.1 = 2 * ((a0 - 3) / 2) + 1 by omega, pow_add, pow_mul, hf2 i, one_pow, one_mul, pow_one]
    have hprod_leg : ∀ c : Fin (a0 - 1) → K, (∀ i, c i ≠ 0) →
        (∏ p ∈ S_lt, (-c p.1 / c p.2) ^ m) =
          (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-c p.1 / c p.2)}) := fun c hc => by
      have hp : ∀ p ∈ S_lt, (-c p.1 / c p.2) ^ m = if IsSquare (-c p.1 / c p.2) then 1 else -1 := fun p _ => by
        have hne : -c p.1 / c p.2 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hc p.1)) (hc p.2)
        rcases sq_eq_one_iff.1 (hleg.2.1 _ hne) with h | h
        · rw [if_pos ((hleg.2.2 _ hne).1 h), h]
        · rw [if_neg (fun hs => htwoNe (by linear_combination (hleg.2.2 _ hne).2 hs |>.symm.trans h)), h]
      rw [Finset.prod_congr rfl hp, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hsum := Finset.card_filter_add_card_filter_not (s := S_lt) (p := fun p => IsSquare (-c p.1 / c p.2))
      omega
    have hpow_opp : (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) =
        - (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) := by
      rw [← hprod_leg ce hce0, ← hprod_leg cw hcw0, hprod_pair ce hce0, hprod_pair cw hcw0, hleg_opp, mul_neg]
    intro heq
    have hfilt_eq : ∀ c : Fin (a0 - 1) → K,
        #{p ∈ S_lt | IsSquare (-c p.1 / c p.2)} = #{p : Fin (a0 - 1) × Fin (a0 - 1) | p.1 < p.2 ∧ IsSquare (-c p.1 / c p.2)} := by
      intro c; congr 1; ext p; simp [S_lt]
    have hle1 : #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)} ≤ S_lt.card := Finset.card_filter_le _ _
    have hle2 : #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)} ≤ S_lt.card := Finset.card_filter_le _ _
    rw [← hfilt_eq ce, ← hfilt_eq cw] at heq
    have hmod : (S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) % 2 =
        (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) % 2 := by omega
    have hpow_eq : (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) =
        (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) := by
      rcases Nat.mod_two_eq_zero_or_one (S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) with h | h
      · have h' : (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) % 2 = 0 := hmod ▸ h
        rw [show S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)} = 2 * ((S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) / 2) by omega,
          show S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)} = 2 * ((S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) / 2) by omega,
          pow_mul, pow_mul]; norm_num
      · have h' : (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) % 2 = 1 := hmod ▸ h
        rw [show S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)} = 2 * ((S_lt.card - #{p ∈ S_lt | IsSquare (-ce p.1 / ce p.2)}) / 2) + 1 by omega,
          show S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)} = 2 * ((S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) / 2) + 1 by omega,
          pow_add, pow_add, pow_mul, pow_mul]; norm_num
    rw [hpow_eq] at hpow_opp
    have h2z : (2 : K) * (-1 : K) ^ (S_lt.card - #{p ∈ S_lt | IsSquare (-cw p.1 / cw p.2)}) = 0 := by
      linear_combination hpow_opp
    exact htwoNe ((mul_eq_zero.1 h2z).resolve_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
  refine perm_mul_sign_neg_one_of_fix (hsq e (hQe ▸ one_ne_zero) σe hσe) (hsq w hQw0 σw hσw) ?_
  rw [hfix e (hQe ▸ one_ne_zero) ce φe hQe_sum hφe_sm σe hσe, hfix w hQw0 cw φw hQw_sum hφw_sm σw hσw]
  omega

end OrthOddParity

/-! ## Vandermonde/Projective Parity Separators (`vandermondeListSLP`, `deltaProjSLP`) -/

section ParityAndProj

def pairDiffProd {R : Type*} [CommRing R] : List R → R
  | [] => 1
  | a :: r => (r.map (a - ·)).prod * pairDiffProd r

private lemma eval_foldl_mul_sub {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (a : Fin n) (r : List (Fin n)) (acc : SExpr n) :
    (r.foldl (fun e b => SExpr.mul e (SExpr.sub (.var a) (.var b))) acc).eval x =
      acc.eval x * (r.map fun b => x a - x b).prod := by
  induction r generalizing acc with
  | nil => simp
  | cons b r ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, SExpr.eval, mul_assoc]

private lemma eval_vandermondeListSLP_go {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (l : List (Fin n)) (acc : SExpr n) :
    (vandermondeListSLP.go l acc).eval x = acc.eval x * pairDiffProd (l.map x) := by
  induction l generalizing acc with
  | nil => simp [vandermondeListSLP.go, pairDiffProd]
  | cons a r ih =>
    simp only [vandermondeListSLP.go, List.map_cons, pairDiffProd, ih, eval_foldl_mul_sub,
      List.map_map, Function.comp_def, mul_assoc]

lemma eval_vandermondeListSLP {n : ℕ} {R : Type*} [CommRing R]
    (pts : List (Fin n)) (x : Fin n → R) :
    (vandermondeListSLP pts).eval x = pairDiffProd (pts.map x) := by
  rw [vandermondeListSLP, SExpr.eval_toSLP, eval_vandermondeListSLP_go]
  simp [SExpr.eval]

lemma eval_lineProdExpr {n : ℕ} {R : Type*} [CommRing R] (u₀ : ℕ)
    (P : List (Fin n)) (x : Fin n → R) :
    (lineProdExpr u₀ P).eval x = (P.map fun v => (u₀ : R) + x v).prod := by
  have h : ∀ (l : List (Fin n)) (acc : SExpr n),
      (l.foldl (fun e v => SExpr.mul e (SExpr.add (.const (u₀ : ℤ)) (.var v))) acc).eval x =
        acc.eval x * (l.map fun v => (u₀ : R) + x v).prod := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons v l ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, SExpr.eval,
        Int.cast_natCast, mul_assoc]
  simpa [lineProdExpr, SExpr.eval] using h P (.const 1)

private lemma eval_deltaProjSLP_go {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R)
    (l : List (SExpr n)) (acc : SExpr n) :
    (deltaProjSLP.go l acc).eval x = acc.eval x * pairDiffProd (l.map (SExpr.eval x)) := by
  have hsub : ∀ (a : SExpr n) (r : List (SExpr n)) (e0 : SExpr n),
      (r.foldl (fun e b => SExpr.mul e (SExpr.sub a b)) e0).eval x =
        e0.eval x * (r.map fun b => a.eval x - b.eval x).prod := by
    intro a r; induction r with
    | nil => intro e0; simp
    | cons b r ih =>
      intro e0; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, SExpr.eval, mul_assoc]
  induction l generalizing acc with
  | nil => simp [deltaProjSLP.go, pairDiffProd]
  | cons a r ih =>
    simp only [deltaProjSLP.go, List.map_cons, pairDiffProd, ih, hsub, List.map_map,
      Function.comp_def, mul_assoc]

lemma eval_deltaProjSLP {n : ℕ} {R : Type*} [CommRing R] (u₀ : ℕ)
    (lines : List (List (Fin n))) (x : Fin n → R) :
    (deltaProjSLP u₀ lines).eval x =
      pairDiffProd (lines.map fun P => (P.map fun v => (u₀ : R) + x v).prod) := by
  rw [deltaProjSLP, SExpr.eval_toSLP, eval_deltaProjSLP_go]
  simp [SExpr.eval, List.map_map, Function.comp_def, eval_lineProdExpr]

lemma pairDiffProd_eq_det {R : Type*} [CommRing R] (l : List R) :
    pairDiffProd l = (Matrix.vandermonde fun i : Fin l.length => -l[i.1]'i.2).det := by
  rw [Matrix.det_vandermonde]
  induction l with
  | nil => simp [pairDiffProd]
  | cons a r ih =>
    change pairDiffProd (a :: r) =
      ∏ i : Fin (r.length + 1), ∏ j ∈ Finset.Ioi i, (-(a :: r)[j.1]'j.2 - -(a :: r)[i.1]'i.2)
    rw [Fin.prod_univ_succ]
    simp only [pairDiffProd, ih, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, sub_neg_eq_add]
    congr 1
    · have h0 : ∏ j ∈ Finset.Ioi (0 : Fin (r.length + 1)),
            (-(a :: r)[j.1]'j.2 + a) =
          ∏ j : Fin r.length, (a - r[j.1]'j.2) := by
        refine (Finset.prod_bij (fun j _ => Fin.succ j)
          (fun j _ => Finset.mem_Ioi.2 (Fin.succ_pos j))
          (fun _ _ _ _ h => Fin.succ_inj.1 h)
          (fun j hj => ⟨j.pred (Finset.mem_Ioi.1 hj).ne', Finset.mem_univ _, Fin.succ_pred j _⟩)
          (fun j _ => by dsimp only [Fin.val_succ, List.getElem_cons_succ]; ring)).symm
      rw [h0, ← List.prod_ofFn]; congr 1
      refine List.ext_getElem (by simp) fun j _ hj => by simp
    · refine (Finset.prod_bij (fun i _ => i) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => h) (fun i _ => ⟨i, Finset.mem_univ _, rfl⟩) fun i _ => ?_).symm
      refine (Finset.prod_bij (fun j _ => Fin.succ j)
        (fun j hj => Finset.mem_Ioi.2 (Fin.succ_lt_succ_iff.2 (Finset.mem_Ioi.1 hj)))
        (fun _ _ _ _ h => Fin.succ_inj.1 h)
        (fun j hj => by
          have hj0 : j ≠ 0 := ((Fin.succ_pos i).trans (Finset.mem_Ioi.1 hj)).ne'
          exact ⟨j.pred hj0, Finset.mem_Ioi.2 (Fin.succ_lt_succ_iff.1 (by simpa [Fin.succ_pred] using Finset.mem_Ioi.1 hj)),
            Fin.succ_pred j hj0⟩)
        (fun j _ => by simp)).symm

lemma pairDiffProd_perm {n : ℕ} {R : Type*} [CommRing R] {f g : Fin n → R}
    (σ : Perm (Fin n)) (hσ : ∀ i, f i = g (σ i)) :
    (Matrix.vandermonde fun i => -f i).det =
      (Perm.sign σ : R) * (Matrix.vandermonde fun i => -g i).det := by
  have hmat : (Matrix.vandermonde fun i => -f i) =
      (Matrix.vandermonde fun i => -g i).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde_apply, hσ i]
  rw [hmat, Matrix.det_permute]

private lemma pairDiffProd_map_eq_det {α R : Type*} [CommRing R] (f : α → R) (l : List α) :
    pairDiffProd (l.map f) = (Matrix.vandermonde fun i : Fin l.length => -f (l[i.1]'i.2)).det := by
  rw [pairDiffProd_eq_det]
  let e : Fin (l.map f).length ≃ Fin l.length := finCongr (by simp)
  rw [← Matrix.det_reindex_self e]
  congr 1; ext i j
  simp [Matrix.vandermonde_apply, e]

lemma vandermondeListSLP_perm {n : ℕ} {R : Type*} [CommRing R]
    {pts : List (Fin n)} (x : Fin n → R) (π : Perm (Fin n)) (σ : Perm (Fin pts.length))
    (hσ : ∀ i : Fin pts.length, π (pts[i.1]'i.2) = pts[(σ i).1]'(σ i).2) :
    (vandermondeListSLP pts).eval (x ∘ ⇑π) =
      (Perm.sign σ : R) * (vandermondeListSLP pts).eval x := by
  simp only [eval_vandermondeListSLP, pairDiffProd_map_eq_det]
  exact pairDiffProd_perm (R := R)
    (f := fun i : Fin pts.length => x (π (pts[i.1]'i.2)))
    (g := fun i : Fin pts.length => x (pts[i.1]'i.2)) σ fun i => congrArg x (hσ i)

lemma vandermondeListSLP_ne_zero {n : ℕ} {pts : List (Fin n)} {x : Fin n → ℂ}
    (hnod : pts.Nodup) (hinj : Function.Injective x) :
    (vandermondeListSLP pts).eval x ≠ 0 := by
  rw [eval_vandermondeListSLP, pairDiffProd_map_eq_det, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun h => ?_
  have hij : j.1 = i.1 := hnod.getElem_inj_iff.1 (hinj (neg_inj.1 h))
  exact (Finset.mem_Ioi.1 hj).ne (Fin.ext hij.symm)

lemma deltaProjSLP_perm {n : ℕ} {R : Type*} [CommRing R] (u₀ : ℕ)
    {lines : List (List (Fin n))} (x : Fin n → R) (g : Perm (Fin n))
    (π : Perm (Fin lines.length))
    (hπ : ∀ a : Fin lines.length, (lines[a.1]'a.2 |>.map ⇑g).Perm (lines[(π a).1]'(π a).2)) :
    (deltaProjSLP u₀ lines).eval (x ∘ ⇑g) =
      (Perm.sign π : R) * (deltaProjSLP u₀ lines).eval x := by
  simp only [eval_deltaProjSLP, pairDiffProd_map_eq_det]
  refine pairDiffProd_perm (R := R)
    (f := fun a : Fin lines.length => ((lines[a.1]'a.2).map fun v => (u₀ : R) + x (g v)).prod)
    (g := fun a : Fin lines.length => ((lines[a.1]'a.2).map fun v => (u₀ : R) + x v).prod) π fun a => ?_
  have hp := (hπ a).map fun v => (u₀ : R) + x v
  simpa [List.map_map, Function.comp_def] using hp.prod_eq

lemma deltaProjSLP_exists_u0 {n B_len : ℕ} (lines : List (List (Fin n)))
    (hlen : ∀ P ∈ lines, P.length ≤ B_len)
    (hdisj : ∀ a b : Fin lines.length, a ≠ b → ∃ v ∈ lines[a.1]'a.2, v ∉ lines[b.1]'b.2)
    {ℓ : Fin n → ℂ} (hinj : Function.Injective ℓ) :
    ∃ u₀ ∈ List.range (lines.length * lines.length * B_len + 1),
      (deltaProjSLP u₀ lines).eval ℓ ≠ 0 := by
  let lp : List (Fin n) → ℂ[X] := fun P => (P.map fun v => Polynomial.X + Polynomial.C (ℓ v)).prod
  have hlp_ev : ∀ P (u : ℕ), (lp P).eval (u : ℂ) = (P.map fun v => (u : ℂ) + ℓ v).prod := fun P u => by
    induction P with
    | nil => simp [lp]
    | cons v P ih => simp [lp, ih, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hlp_deg : ∀ P, (lp P).natDegree ≤ P.length := fun P => by
    induction P with
    | nil => simp [lp]
    | cons v P ih =>
      have h1 : (Polynomial.X + Polynomial.C (ℓ v)).natDegree ≤ 1 := by compute_degree!
      dsimp only [lp] at ih ⊢
      rw [List.map_cons, List.prod_cons, List.length_cons]
      exact Polynomial.natDegree_mul_le.trans (by omega)
  let pairs := (Finset.univ.product Finset.univ).filter fun p : Fin lines.length × Fin lines.length => p.1 < p.2
  let P_all : ℂ[X] := ∏ p ∈ pairs, (lp (lines[p.1.1]'p.1.2) - lp (lines[p.2.1]'p.2.2))
  have hne : P_all ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun heq => ?_
    have hlt := (Finset.mem_filter.1 hp).2
    obtain ⟨v₀, hv₀a, hv₀b⟩ := hdisj p.1 p.2 hlt.ne
    have h1 : (lp (lines[p.1.1]'p.1.2)).eval (-ℓ v₀) = 0 := by
      dsimp only [lp]; rw [Polynomial.eval_list_prod]
      exact List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_map.2 ⟨v₀, hv₀a, rfl⟩, by simp⟩)
    have h2 : (lp (lines[p.2.1]'p.2.2)).eval (-ℓ v₀) ≠ 0 := by
      dsimp only [lp]; rw [Polynomial.eval_list_prod]
      refine List.prod_ne_zero fun hz => ?_
      obtain ⟨q, hq, hzq⟩ := List.mem_map.1 hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hq
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hzq
      have hweq : w = v₀ := hinj (by linear_combination hzq)
      exact hv₀b (hweq ▸ hw)
    exact h2 (by rw [← heq, h1])
  have hdeg : P_all.natDegree ≤ lines.length * lines.length * B_len := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ p ∈ pairs, (lp (lines[p.1.1]'p.1.2) - lp (lines[p.2.1]'p.2.2)).natDegree
        ≤ ∑ _p ∈ pairs, B_len := Finset.sum_le_sum fun p _ =>
          (Polynomial.natDegree_sub_le _ _).trans (max_le
            ((hlp_deg _).trans (hlen _ (List.getElem_mem p.1.2)))
            ((hlp_deg _).trans (hlen _ (List.getElem_mem p.2.2))))
      _ = pairs.card * B_len := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (lines.length * lines.length) * B_len := Nat.mul_le_mul_right _ (by
          dsimp only [pairs]
          have := Finset.card_filter_le (Finset.univ.product (Finset.univ : Finset (Fin lines.length)))
            fun p => p.1 < p.2
          simpa [Finset.card_product, Fintype.card_fin] using this)
  let N := lines.length * lines.length * B_len + 1
  have hex : ∃ u₀ ∈ List.range N, P_all.eval (u₀ : ℂ) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.range N).image (fun u : ℕ => (u : ℂ)) ⊆ P_all.roots.toFinset := by
      intro z hz; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
      exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hall u (List.mem_range.2 (Finset.mem_range.1 hu))))
    have hcard := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _ |>.trans (Polynomial.card_roots' P_all))
    have hinj_nat : (Finset.range N).card = ((Finset.range N).image fun u : ℕ => (u : ℂ)).card :=
      (Finset.card_image_of_injective _ Nat.cast_injective).symm
    rw [← hinj_nat, Finset.card_range] at hcard; omega
  obtain ⟨u₀, hu₀, hu₀ne⟩ := hex
  refine ⟨u₀, hu₀, ?_⟩
  rw [eval_deltaProjSLP, pairDiffProd_map_eq_det, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.2 fun a _ => Finset.prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun heq => ?_
  have hab : a < b := Finset.mem_Ioi.1 hb
  have hp : (a, b) ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab⟩
  apply hu₀ne
  dsimp only [P_all]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero hp ?_
  simp only [Polynomial.eval_sub, hlp_ev] at heq ⊢
  exact sub_eq_zero.2 (neg_inj.1 heq).symm

lemma slpMeasure_vandermondeListSLP_le {n : ℕ} (pts : List (Fin n)) :
    slpMeasure (vandermondeListSLP pts) ≤ 3 * pts.length ^ 2 + 4 := by
  have hgo : ∀ (l : List (Fin n)) (acc : SExpr n),
      (vandermondeListSLP.go l acc).nodes ≤ acc.nodes + 2 * l.length ^ 2 ∧
      (vandermondeListSLP.go l acc).cbits = acc.cbits ∧
      (vandermondeListSLP.go l acc).tdeg ≤ acc.tdeg + l.length ^ 2 := by
    intro l; induction l with
    | nil => intro acc; simp [vandermondeListSLP.go]
    | cons a r ih =>
      intro acc
      have hfold : ∀ (s : List (Fin n)) (e0 : SExpr n),
          let res := s.foldl (fun e b => SExpr.mul e (SExpr.sub (.var a) (.var b))) e0
          res.nodes = e0.nodes + 4 * s.length ∧ res.cbits = e0.cbits ∧ res.tdeg = e0.tdeg + 2 * s.length := by
        intro s; induction s with
        | nil => intro e0; simp
        | cons b s ihs =>
          intro e0; simp only [List.foldl_cons, List.length_cons]
          have := ihs (SExpr.mul e0 (SExpr.sub (.var a) (.var b)))
          simp only [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at this ⊢
          omega
      obtain ⟨hn, hc, ht⟩ := hfold r acc
      obtain ⟨h1, h2, h3⟩ := ih (r.foldl (fun e b => SExpr.mul e (SExpr.sub (.var a) (.var b))) acc)
      have hsq : 4 * r.length + 2 * r.length ^ 2 ≤ 2 * (r.length + 1) ^ 2 := by ring_nf; omega
      have hsq2 : 2 * r.length + r.length ^ 2 ≤ (r.length + 1) ^ 2 := by ring_nf; omega
      refine ⟨by rw [vandermondeListSLP.go]; simp only [List.length_cons]; omega,
        by rw [vandermondeListSLP.go, h2, hc],
        by rw [vandermondeListSLP.go]; simp only [List.length_cons]; omega⟩
  obtain ⟨hn, hc, ht⟩ := hgo pts (.const 1)
  have hcb1 : (SExpr.const (n := n) 1).cbits = 2 := by simp [SExpr.cbits, bitLen]
  have hdeg := SExpr.deg_toSLP_le (vandermondeListSLP.go pts (.const 1))
  unfold slpMeasure vandermondeListSLP
  rw [SExpr.size_toSLP]
  simp only [SExpr.nodes, SExpr.tdeg] at hn ht
  rw [hc, hcb1]
  omega

lemma slpMeasure_deltaProjSLP_le {n B_len : ℕ} (u₀ : ℕ) (lines : List (List (Fin n)))
    (hlen : ∀ P ∈ lines, P.length ≤ B_len) :
    slpMeasure (deltaProjSLP u₀ lines) ≤
      (lines.length + 1) ^ 2 * (12 * B_len + 2 * B_len * bitLen (u₀ : ℤ) + 12) + 4 := by
  have hlp : ∀ P ∈ lines,
      (lineProdExpr u₀ P).nodes ≤ 4 * B_len + 1 ∧
      (lineProdExpr u₀ P).cbits ≤ B_len * bitLen (u₀ : ℤ) + 2 ∧
      (lineProdExpr u₀ P).tdeg ≤ 2 * B_len + 1 := fun P hP => by
    have hfold : ∀ (l : List (Fin n)) (acc : SExpr n),
        let res := l.foldl (fun e v => SExpr.mul e (SExpr.add (.const (u₀ : ℤ)) (.var v))) acc
        res.nodes = acc.nodes + 4 * l.length ∧
        res.cbits = acc.cbits + l.length * bitLen (u₀ : ℤ) ∧
        res.tdeg = acc.tdeg + 2 * l.length := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons v l ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons]
        have := ih (SExpr.mul acc (SExpr.add (.const (u₀ : ℤ)) (.var v)))
        simp only [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at this ⊢
        refine ⟨by omega, by ring_nf at this ⊢; omega, by omega⟩
    obtain ⟨hn, hc, ht⟩ := hfold P (.const 1)
    have hle := hlen P hP
    have hcb1 : (SExpr.const (n := n) 1).cbits = 2 := by simp [SExpr.cbits, bitLen]
    simp only [SExpr.nodes, SExpr.tdeg] at hn ht
    have hm := Nat.mul_le_mul_right (bitLen (u₀ : ℤ)) hle
    dsimp only [lineProdExpr]
    exact ⟨by omega, by rw [hc, hcb1]; omega, by omega⟩
  have hgo : ∀ (l : List (SExpr n)) (acc : SExpr n),
      (∀ e ∈ l, e.nodes ≤ 4 * B_len + 1 ∧ e.cbits ≤ B_len * bitLen (u₀ : ℤ) + 2 ∧ e.tdeg ≤ 2 * B_len + 1) →
      (deltaProjSLP.go l acc).nodes ≤ acc.nodes + l.length ^ 2 * (8 * B_len + 4) ∧
      (deltaProjSLP.go l acc).cbits ≤ acc.cbits + l.length ^ 2 * (2 * B_len * bitLen (u₀ : ℤ) + 4) ∧
      (deltaProjSLP.go l acc).tdeg ≤ acc.tdeg + l.length ^ 2 * (2 * B_len + 2) := by
    intro l; induction l with
    | nil => intro acc _; simp [deltaProjSLP.go]
    | cons a r ih =>
      intro acc hl
      have ha := hl a List.mem_cons_self
      have hr : ∀ e ∈ r, e.nodes ≤ 4 * B_len + 1 ∧ e.cbits ≤ B_len * bitLen (u₀ : ℤ) + 2 ∧
          e.tdeg ≤ 2 * B_len + 1 := fun e he => hl e (List.mem_cons_of_mem _ he)
      have hfold : ∀ (s : List (SExpr n)) (e0 : SExpr n),
          (∀ e ∈ s, e.nodes ≤ 4 * B_len + 1 ∧ e.cbits ≤ B_len * bitLen (u₀ : ℤ) + 2 ∧
            e.tdeg ≤ 2 * B_len + 1) →
          let res := s.foldl (fun e b => SExpr.mul e (SExpr.sub a b)) e0
          res.nodes ≤ e0.nodes + s.length * (8 * B_len + 4) ∧
          res.cbits ≤ e0.cbits + s.length * (2 * B_len * bitLen (u₀ : ℤ) + 4) ∧
          res.tdeg ≤ e0.tdeg + s.length * (2 * B_len + 2) := by
        intro s; induction s with
        | nil => intro e0 _; simp
        | cons b s ihs =>
          intro e0 hs
          have hb := hs b List.mem_cons_self
          have := ihs (SExpr.mul e0 (SExpr.sub a b)) fun e he => hs e (List.mem_cons_of_mem _ he)
          simp only [List.foldl_cons, List.length_cons, SExpr.nodes, SExpr.cbits, SExpr.tdeg] at this ⊢
          refine ⟨by rw [Nat.succ_mul]; omega, ?_, ?_⟩
          · have h1 : a.cbits + b.cbits ≤ 2 * B_len * bitLen (u₀ : ℤ) + 4 := by
              rw [show 2 * B_len * bitLen (u₀ : ℤ) = 2 * (B_len * bitLen (u₀ : ℤ)) by ring]; omega
            rw [Nat.succ_mul]; omega
          · have h2 : max a.tdeg b.tdeg + 1 ≤ 2 * B_len + 2 := by omega
            rw [Nat.succ_mul]; omega
      obtain ⟨hn, hc, ht⟩ := hfold r acc hr
      obtain ⟨h1, h2, h3⟩ := ih (r.foldl (fun e b => SExpr.mul e (SExpr.sub a b)) acc) hr
      have hsq : ∀ C : ℕ, r.length * C + r.length ^ 2 * C ≤ (r.length + 1) ^ 2 * C := fun C => by
        nlinarith
      refine ⟨by rw [deltaProjSLP.go]; simp only [List.length_cons]; have := hsq (8 * B_len + 4); omega,
        by rw [deltaProjSLP.go]; simp only [List.length_cons]; have := hsq (2 * B_len * bitLen (u₀ : ℤ) + 4); omega,
        by rw [deltaProjSLP.go]; simp only [List.length_cons]; have := hsq (2 * B_len + 2); omega⟩
  obtain ⟨hn, hc, ht⟩ := hgo (lines.map (lineProdExpr u₀)) (.const 1) fun e he => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 he; exact hlp P hP
  have hdeg := SExpr.deg_toSLP_le (deltaProjSLP.go (lines.map (lineProdExpr u₀)) (.const 1))
  have hcb1 : (SExpr.const (n := n) 1).cbits = 2 := by simp [SExpr.cbits, bitLen]
  unfold slpMeasure deltaProjSLP
  rw [SExpr.size_toSLP]
  simp only [List.length_map, SExpr.nodes, SExpr.tdeg] at hn hc ht
  rw [hcb1] at hc
  have hl_sq : lines.length ^ 2 ≤ (lines.length + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
  have hm1 := Nat.mul_le_mul_right (8 * B_len + 4) hl_sq
  have hm2 := Nat.mul_le_mul_right (2 * B_len * bitLen (u₀ : ℤ) + 4) hl_sq
  have hm3 := Nat.mul_le_mul_right (2 * B_len + 2) hl_sq
  have hsum : (lines.length + 1) ^ 2 * (8 * B_len + 4) +
      (lines.length + 1) ^ 2 * (2 * B_len * bitLen (u₀ : ℤ) + 4) +
      (lines.length + 1) ^ 2 * (2 * B_len + 2) ≤
      (lines.length + 1) ^ 2 * (12 * B_len + 2 * B_len * bitLen (u₀ : ℤ) + 12) := by
    rw [← mul_add, ← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  omega

end ParityAndProj

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

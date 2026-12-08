import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.FieldGauss

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Bose–Mesner and Spectral Decompositions
(`OuterShared.Orth2fKSN.BoseMesner`)

This module proves the spectral, idempotent, and dimension results of the shared
even-characteristic orthogonal bridge:

1. `involution_det_eq_neg_one_of_trace` and `involution_det_eq_neg_one_of_trace_wtheta`: the
   determinant of an involution on `ℂ^{d₀}` with spherical trace `trW` is `-1` whenever
   `2 ∣ (d₀ - trW)` and `((d₀ - trW)/2) % 2 = 1`;
2. `selectIndepRows_*` (abstract noncomputable spec) and `selectIndepRowDataInt_symm_spec` /
   `selectIndepRowDataCyc_symm_spec` (computable RREF specs over `ℤ` and `ℚ[T]/(ψ)` via
   `RREF.lean`);
3. `orth2fKSNPrecBound_ge`: sufficiency of the closed-form Tschirnhaus precision bound;
4. `srg_eigenspace_decomp`, `orth_srg_params`, `eTheta_proj_spec`, and `eTheta_tr_involution`:
   the `1 ⊕ V_S ⊕ V_2` orthogonal SRG splitting of `Adj_S`, the exact orthogonal SRG parameter
   identities, the `(E_θ^int)^2 = q^{m₀-1}(q + 1) E_θ^int` idempotent rank `d₀`, and the `W_θ`
   involution trace identity.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. Involution Determinants from Spherical Traces -/

/-- **Involution determinant from trace via idempotent splitting**:
if `Q : Matrix (Fin d₀) (Fin d₀) ℂ` satisfies `Q * Q = 1` and `Q.trace = (trW : ℂ)` where
`2 ∣ (d₀ - trW)` and `((d₀ - trW) / 2) % 2 = 1`, then `Q.det = -1`. -/
theorem involution_det_eq_neg_one_of_trace {d₀ : ℕ} (Q : Matrix (Fin d₀) (Fin d₀) ℂ)
    (hinv : Q * Q = 1) {trW : ℤ} (htr : Q.trace = (trW : ℂ))
    (hdvd : (2 : ℤ) ∣ ((d₀ : ℤ) - trW)) (hodd : (((d₀ : ℤ) - trW) / 2) % 2 = 1) :
    Q.det = -1 := by
  classical
  let T : (Fin d₀ → ℂ) →ₗ[ℂ] (Fin d₀ → ℂ) := Matrix.toLin' Q
  let Pplus : Matrix (Fin d₀) (Fin d₀) ℂ := ((1 / 2 : ℂ) • (1 + Q))
  let Pminus : Matrix (Fin d₀) (Fin d₀) ℂ := ((1 / 2 : ℂ) • (1 - Q))
  have hsum : Pplus + Pminus = 1 := by
    simp only [Pplus, Pminus, ← smul_add, add_add_sub_cancel,
      ← two_smul ℂ (1 : Matrix (Fin d₀) (Fin d₀) ℂ), smul_smul]; norm_num
  have hpp : Pplus * Pplus = Pplus := by
    dsimp only [Pplus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add, one_mul, one_mul,
      mul_one, hinv]
    rw [show (1 : Matrix (Fin d₀) (Fin d₀) ℂ) + Q + (Q + 1) = (2 : ℂ) • (1 + Q) by
      ext i j; simp; ring, smul_smul]
    norm_num
  have hpm : Pplus * Pminus = 0 := by
    dsimp only [Pplus, Pminus]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub, one_mul, one_mul,
      mul_one, hinv]
    rw [show (1 : Matrix (Fin d₀) (Fin d₀) ℂ) - Q + (Q - 1) = 0 by ext i j; simp, smul_zero]
  have hQp : Q * Pplus = Pplus := by
    simp only [Pplus, Matrix.mul_smul, mul_add, mul_one, hinv, add_comm]
  have hQm : Q * Pminus = -Pminus := by
    simp only [Pminus, Matrix.mul_smul, mul_sub, mul_one, hinv, ← smul_neg, neg_sub]
  let Vp : Submodule ℂ (Fin d₀ → ℂ) := LinearMap.range (Matrix.toLin' Pplus)
  let Vm : Submodule ℂ (Fin d₀ → ℂ) := LinearMap.range (Matrix.toLin' Pminus)
  have hcompl : IsCompl Vp Vm := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun v ⟨⟨u, hu⟩, ⟨w, hw⟩⟩ => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · rw [Submodule.mem_bot ℂ]
      have h1 : Matrix.toLin' Pplus v = v := by
        rw [← hu]; change (Pplus *ᵥ (Pplus *ᵥ u)) = Pplus *ᵥ u
        rw [Matrix.mulVec_mulVec, hpp]
      have h2 : Matrix.toLin' Pplus v = 0 := by
        rw [← hw]; change (Pplus *ᵥ (Pminus *ᵥ w)) = 0
        rw [Matrix.mulVec_mulVec, hpm, Matrix.zero_mulVec]
      exact h1.symm.trans h2
    · exact Submodule.mem_sup.2 ⟨Matrix.toLin' Pplus v, ⟨v, rfl⟩, Matrix.toLin' Pminus v,
        ⟨v, rfl⟩, by
        change Pplus *ᵥ v + Pminus *ᵥ v = v; rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]⟩
  let eCompl : (Vp × Vm) ≃ₗ[ℂ] (Fin d₀ → ℂ) := Submodule.prodEquivOfIsCompl Vp Vm hcompl
  let b := ((Module.finBasis ℂ Vp).prod (Module.finBasis ℂ Vm)).map eCompl
  have hT_inl : ∀ i : Fin (Module.finrank ℂ Vp), T (b (Sum.inl i)) = b (Sum.inl i) := fun i => by
    have hmem : b (Sum.inl i) ∈ Vp := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply]
      change ((Module.finBasis ℂ Vp i : Fin d₀ → ℂ) + 0) ∈ Vp; rw [add_zero]
      exact (Module.finBasis ℂ Vp i).2
    obtain ⟨u, hu⟩ := hmem
    change Q *ᵥ (b (Sum.inl i)) = b (Sum.inl i)
    rw [← hu]; change Q *ᵥ (Pplus *ᵥ u) = Pplus *ᵥ u; rw [Matrix.mulVec_mulVec, hQp]
  have hT_inr : ∀ j : Fin (Module.finrank ℂ Vm), T (b (Sum.inr j)) = -b (Sum.inr j) := fun j => by
    have hmem : b (Sum.inr j) ∈ Vm := by
      simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
        Function.comp_apply, LinearMap.inr_apply]
      change ((0 : Fin d₀ → ℂ) + (Module.finBasis ℂ Vm j : Fin d₀ → ℂ)) ∈ Vm; rw [zero_add]
      exact (Module.finBasis ℂ Vm j).2
    obtain ⟨w, hw⟩ := hmem
    change Q *ᵥ (b (Sum.inr j)) = -(b (Sum.inr j))
    rw [← hw]; change Q *ᵥ (Pminus *ᵥ w) = -(Pminus *ᵥ w)
    rw [Matrix.mulVec_mulVec, hQm, Matrix.neg_mulVec]
  let diagVals : Fin (Module.finrank ℂ Vp) ⊕ Fin (Module.finrank ℂ Vm) → ℂ :=
    Sum.elim (fun _ => 1) (fun _ => -1)
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal diagVals := by
    ext r s
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    cases s with
    | inl i =>
      rw [hT_inl i, b.repr_self]
      by_cases hrs : r = Sum.inl i
      · subst hrs; simp [diagVals]
      · simp [hrs]
    | inr j =>
      rw [hT_inr j, map_neg, b.repr_self, Finsupp.neg_apply]
      by_cases hrs : r = Sum.inr j
      · subst hrs; simp [diagVals]
      · simp [hrs]
  have hdim_sum : Module.finrank ℂ Vp + Module.finrank ℂ Vm = d₀ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h
    exact h.symm
  have htr_eq : Q.trace = (Module.finrank ℂ Vp : ℂ) - (Module.finrank ℂ Vm : ℂ) := by
    have h1 : Q.trace = LinearMap.trace ℂ (Fin d₀ → ℂ) T := (Matrix.trace_toLin'_eq Q).symm
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ b T, hmat, Matrix.trace_diagonal,
      Fintype.sum_sum_type]
    simp [diagVals, sub_eq_add_neg]
  have hdet_eq : Q.det = (-1 : ℂ) ^ Module.finrank ℂ Vm := by
    have h1 : Q.det = LinearMap.det T := (LinearMap.det_toLin' Q).symm
    rw [h1, ← LinearMap.det_toMatrix b T, hmat, Matrix.det_diagonal, Fintype.prod_sum_type]
    simp [diagVals]
  have hvm_z : (2 : ℤ) * (Module.finrank ℂ Vm : ℤ) = (d₀ : ℤ) - trW := by
    have hC : ((2 * Module.finrank ℂ Vm : ℤ) : ℂ) = (((d₀ : ℤ) - trW : ℤ) : ℂ) := by
      push_cast
      have hdC : (Module.finrank ℂ Vp : ℂ) + (Module.finrank ℂ Vm : ℂ) = (d₀ : ℂ) := by
        exact_mod_cast hdim_sum
      rw [← htr, htr_eq, ← hdC]; ring
    exact Int.cast_injective hC
  have hvm_eq : Module.finrank ℂ Vm = (((d₀ : ℤ) - trW) / 2).toNat := by omega
  rw [hdet_eq, hvm_eq]
  exact neg_one_pow_toNat_of_mod_two_eq_one (by omega) hodd

/-- The trace of the involution `t_{w₀}` on `W_θ` is `(q^{2m₀-2} - 1)/(q + 1)`, which has odd
`(-1)`-multiplicity; consequently every involution of `ℂ^{d₀}` with this trace has determinant `-1`. -/
theorem involution_det_eq_neg_one_of_trace_wtheta {m₀ q : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hq_dvd : 2 ∣ q) (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q))
    (hd₀_nn : 0 ≤ orthD0 m₀ q ε)
    (Q : Matrix (Fin (orthD0 m₀ q ε).toNat) (Fin (orthD0 m₀ q ε).toNat) ℂ)
    (hinv : Q * Q = 1)
    (htr : Q.trace = ((((q : ℤ) ^ (2 * m₀ - 2) - 1) / ((q : ℤ) + 1) : ℤ) : ℂ)) :
    Q.det = -1 := by
  obtain ⟨-, hdvd, -, hodd⟩ := wtheta_trace_and_odd_mult m₀ q ε hε hq_dvd hm
  have hcast : ((orthD0 m₀ q ε).toNat : ℤ) = orthD0 m₀ q ε := Int.toNat_of_nonneg hd₀_nn
  exact involution_det_eq_neg_one_of_trace Q hinv htr (by rwa [hcast]) (by rwa [hcast])

/-! ## 2. Abstract Row Selector `selectIndepRows` -/

section SelectIndepRows

noncomputable def selectIndepRowsGo (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], s => s
  | j :: l, s =>
    if LinearIndepOn K rows (↑(insert j s) : Set (Fin m)) then
      selectIndepRowsGo K rows l (insert j s)
    else selectIndepRowsGo K rows l s

noncomputable def selectIndepRows (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : Finset (Fin m) :=
  selectIndepRowsGo K rows (List.finRange m) ∅

theorem selectIndepRowsGo_cons (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) (j : Fin m) (l : List (Fin m)) (s : Finset (Fin m)) :
    selectIndepRowsGo K rows (j :: l) s =
      (if LinearIndepOn K rows (↑(insert j s) : Set (Fin m)) then
        selectIndepRowsGo K rows l (insert j s) else selectIndepRowsGo K rows l s) := rfl

theorem mem_span_of_not_linearIndepOn_insert (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {rows : Fin m → V} {s : Finset (Fin m)} {j : Fin m}
    (hs : LinearIndepOn K rows (↑s : Set (Fin m)))
    (h : ¬ LinearIndepOn K rows (↑(insert j s) : Set (Fin m))) :
    rows j ∈ Submodule.span K (rows '' (↑s : Set (Fin m))) := by
  by_contra hmem
  exact h (by rw [Finset.coe_insert]; exact hs.insert hmem)

theorem selectIndepRowsGo_mono (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) (l : List (Fin m)) {s t : Finset (Fin m)} (hst : s ⊆ t) :
    s ⊆ selectIndepRowsGo K rows l t := by
  induction l generalizing t with
  | nil => exact hst
  | cons j l ih =>
    rw [selectIndepRowsGo_cons]
    split_ifs with h
    · exact ih (t := insert j t) (hst.trans (Finset.subset_insert j t))
    · exact ih hst

theorem selectIndepRowsGo_linearIndependent (K : Type*) [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {m : ℕ} (rows : Fin m → V) (l : List (Fin m))
    (s : Finset (Fin m)) (hs : LinearIndepOn K rows (↑s : Set (Fin m))) :
    LinearIndepOn K rows (↑(selectIndepRowsGo K rows l s) : Set (Fin m)) := by
  induction l generalizing s with
  | nil => exact hs
  | cons j l ih =>
    rw [selectIndepRowsGo_cons]
    split_ifs with h
    · exact ih (insert j s) h
    · exact ih s hs

theorem selectIndepRowsGo_span (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) (l : List (Fin m)) (s : Finset (Fin m))
    (hs : LinearIndepOn K rows (↑s : Set (Fin m))) :
    (∀ j ∈ l, rows j ∈
      Submodule.span K (rows '' (↑(selectIndepRowsGo K rows l s) : Set (Fin m)))) ∧
    (∀ j ∈ s, rows j ∈
      Submodule.span K (rows '' (↑(selectIndepRowsGo K rows l s) : Set (Fin m)))) := by
  induction l generalizing s with
  | nil =>
    refine ⟨by simp, fun j hj => ?_⟩
    exact Submodule.subset_span ⟨j, hj, rfl⟩
  | cons i l ih =>
    rw [selectIndepRowsGo_cons]
    by_cases h : LinearIndepOn K rows (↑(insert i s) : Set (Fin m))
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (insert i s) h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h2 j (Finset.mem_insert_self j s)
        · exact h1 j hj
      · exact h2 j (Finset.mem_insert_of_mem hj)
    · simp only [h, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih s hs
      have hsub : (↑s : Set (Fin m)) ⊆ ↑(selectIndepRowsGo K rows l s) :=
        fun x hx => Finset.mem_coe.2
          (selectIndepRowsGo_mono K rows l (Finset.Subset.refl s) (Finset.mem_coe.1 hx))
      have hspan : Submodule.span K (rows '' (↑s : Set (Fin m))) ≤
          Submodule.span K (rows '' (↑(selectIndepRowsGo K rows l s) : Set (Fin m))) :=
        Submodule.span_mono (Set.image_mono hsub)
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact hspan (mem_span_of_not_linearIndepOn_insert K hs h)
        · exact h1 j hj
      · exact h2 j hj

theorem selectIndepRows_linearIndependent (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} (rows : Fin m → V) :
    LinearIndepOn K rows (↑(selectIndepRows K rows) : Set (Fin m)) :=
  selectIndepRowsGo_linearIndependent K rows (List.finRange m) ∅ (by simp)

theorem selectIndepRows_span (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) :
    Submodule.span K (Set.range rows) =
      Submodule.span K (rows '' (↑(selectIndepRows K rows) : Set (Fin m))) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_subset_range rows _))
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact (selectIndepRowsGo_span K rows (List.finRange m) ∅ (by simp)).1 j
    (List.mem_finRange j)

theorem selectIndepRows_card_le (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : (selectIndepRows K rows).card ≤ m := by
  simpa using Finset.card_le_univ (selectIndepRows K rows)

end SelectIndepRows

/-! ## 3. Sufficiency of the Working-Precision Bound -/

section PrecBound

theorem mProjTschirnhausPrecBound_mono {D S M_bits s₁ s₂ d₁ d₂ h₁ h₂ : ℕ}
    (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) (hh : h₁ ≤ h₂) :
    mProjTschirnhausPrecBound D S M_bits s₁ d₁ h₁ ≤
      mProjTschirnhausPrecBound D S M_bits s₂ d₂ h₂ := by
  unfold mProjTschirnhausPrecBound
  have h1 : d₁ * (s₁ + 1 + M_bits + D) ≤ d₂ * (s₂ + 1 + M_bits + D) :=
    Nat.mul_le_mul hd (by omega)
  have h2 : h₁ * (2 + d₁ * (s₁ + 1 + M_bits + D)) ≤ h₂ * (2 + d₂ * (s₂ + 1 + M_bits + D)) :=
    Nat.mul_le_mul hh (by omega)
  omega

theorem orth2fKSNPrecBound_ge (d : Orth2fKSNData) (M_bits : ℕ) (hψ : 1 ≤ d.ψ.length)
    (hB₁ : d.B₁.length = d.d₀ + d.dS) (hWθ : d.Wθ.length = d.d₀) (hVS : d.VS.length = d.dS) :
    ∀ G ∈ ringSLPBerkowitzDet d.ψ (d.d₀ + d.dS)
        (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS),
      let P := buildVandermondeEvalSLP d.S G
      mProjTschirnhausPrecBound (d.d₀ + d.dS) d.S M_bits P.size P.deg P.depth ≤
        orth2fKSNPrecBound d M_bits := by
  intro G hG P
  obtain ⟨hrows, hcols, hel, hterms⟩ :=
    mProjKSNRingEntries_dims d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS
  obtain ⟨hGg, _, hGd, hGs⟩ := ringSLPBerkowitzDet_measure_le (maxTerms := d.S) d.ψ hψ
    (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS)
    (by rw [hrows, hB₁]) (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel
    (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl)) G hG
  obtain ⟨hPg, hPs, hPd⟩ := buildVandermondeEvalSLP_measure_le d.S G
  have hPdepth : P.depth ≤ 1 + d.S * (d.S * (2 * d.S + 3) + 1) +
      ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
        (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) + 1 :=
    (depth_le_length P).trans (hPg.trans (by omega))
  have hGs' : G.size ≤ ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
      (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) +
      ringEntryConstBits (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS) +
      ((d.ψ.map bitLen).foldr max 2) *
        ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
          (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) := hGs
  have hPsize : P.size ≤ 3 + d.S * (d.S * (2 * d.S + 3) + 1) + d.S * (2 * d.S + 1) +
      (((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
        (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4) +
        ringEntryConstBits (mProjKSNRingEntries d.ψ.length d.S d.N₁ d.transvAct d.B₁ d.Wθ d.VS) +
        ((d.ψ.map bitLen).foldr max 2) *
          ((d.d₀ + d.dS) ^ 2 * d.ψ.length + 4 * (d.d₀ + d.dS) ^ 2 * d.ψ.length * d.S +
            (d.d₀ + d.dS + 1) ^ 4 * (22 * d.ψ.length ^ 2 + 12) + d.ψ.length + 4)) + 2 :=
    hPs.trans (by omega)
  have hPdeg : P.deg ≤ max (2 * d.S + 3)
      ((((d.d₀ + d.dS) + 1) ^ 2 * (2 + d.S + 3 * d.ψ.length + (d.d₀ + d.dS) + 6) + 2) *
        (2 * d.S + 4)) :=
    hPd.trans (max_le_max_left (2 * d.S + 3) (Nat.mul_le_mul_right (2 * d.S + 4) hGd))
  simp only [orth2fKSNPrecBound]
  exact mProjTschirnhausPrecBound_mono hPsize hPdeg hPdepth

end PrecBound

/-! ## 4. SRG Spectral Decomposition, `E_θ` Idempotent, and RREF Bridge -/

section SRGAndETheta

/-- The `S × S` all-ones matrix `J`. -/
def allOnesMat (S : ℕ) (K : Type*) [One K] : Matrix (Fin S) (Fin S) K :=
  Matrix.of fun _ _ => 1

theorem allOnesMat_transpose (S : ℕ) (K : Type*) [One K] :
    (allOnesMat S K)ᵀ = allOnesMat S K := by
  ext i j; rfl

theorem allOnesMat_mul_allOnesMat (S : ℕ) :
    allOnesMat S ℂ * allOnesMat S ℂ = (S : ℂ) • allOnesMat S ℂ := by
  ext i j
  simp [Matrix.mul_apply, allOnesMat]

theorem allOnesMat_trace (S : ℕ) : (allOnesMat S ℂ).trace = (S : ℂ) := by
  simp [Matrix.trace, allOnesMat]

/-- For any idempotent matrix `P : Matrix (Fin n) (Fin n) ℂ`, `finrank ℂ (range P.toLin') = P.trace`. -/
theorem idem_finrank_eq_trace {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (hp : P * P = P) :
    (Module.finrank ℂ (LinearMap.range P.toLin') : ℂ) = P.trace := by
  classical
  let T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) := P.toLin'
  let V1 := LinearMap.range T
  let V0 := LinearMap.ker T
  have hcompl : IsCompl V1 V0 := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun v ⟨⟨u, hu⟩, hv⟩ => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · rw [Submodule.mem_bot ℂ]
      have h1 : T v = v := by rw [← hu]; change P *ᵥ (P *ᵥ u) = P *ᵥ u; rw [Matrix.mulVec_mulVec, hp]
      exact h1.symm.trans hv
    · refine Submodule.mem_sup.2 ⟨T v, ⟨v, rfl⟩, v - T v, ?_, add_sub_cancel _ _⟩
      change T (v - T v) = 0
      rw [map_sub]
      have h2 : T (T v) = T v := by change P *ᵥ (P *ᵥ v) = P *ᵥ v; rw [Matrix.mulVec_mulVec, hp]
      rw [h2, sub_self]
  let eCompl : (V1 × V0) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.prodEquivOfIsCompl V1 V0 hcompl
  let b := ((Module.finBasis ℂ V1).prod (Module.finBasis ℂ V0)).map eCompl
  have hmat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank ℂ V1)) _ ℂ) 0 0 0 := by
    ext r s
    rw [LinearMap.toMatrix_apply]
    rcases s with i | j
    · have hmem : b (Sum.inl i) ∈ V1 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
          Function.comp_apply, LinearMap.inl_apply]
        change ((Module.finBasis ℂ V1 i : Fin n → ℂ) + 0) ∈ V1; rw [add_zero]
        exact (Module.finBasis ℂ V1 i).2
      obtain ⟨u, hu⟩ := hmem
      have hTi : T (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [← hu]; change P *ᵥ (P *ᵥ u) = P *ᵥ u; rw [Matrix.mulVec_mulVec, hp]
      rw [hTi, b.repr_self]
      cases r with
      | inl r1 => simp [Matrix.one_apply, eq_comm (a := r1), Finsupp.single_apply, Sum.inl.injEq]
      | inr r0 => simp
    · have hmem : b (Sum.inr j) ∈ V0 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.inr_apply]
        change ((0 : Fin n → ℂ) + (Module.finBasis ℂ V0 j : Fin n → ℂ)) ∈ V0; rw [zero_add]
        exact (Module.finBasis ℂ V0 j).2
      have hTj : T (b (Sum.inr j)) = 0 := hmem
      rw [hTj, map_zero, Finsupp.zero_apply]
      rcases r with r1 | r0 <;> simp
  have htr1 : P.trace = LinearMap.trace ℂ (Fin n → ℂ) T := (Matrix.trace_toLin'_eq P).symm
  rw [htr1, LinearMap.trace_eq_matrix_trace ℂ b T, hmat]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.zero_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  rfl

/-- **SRG spectral decomposition**: a symmetric strongly regular adjacency matrix `A` with
eigenvalues `k, r, s` (`r ≠ s, k ≠ r, k ≠ s`) splits `ℂ^S = ℂ1 ⊕ V_S ⊕ V_2` via orthogonal
idempotents `P₀, P_S, P_2`, with `im(A - r I) = ker(P_S)` and `im((A - s I)(S I - J)) = im(P_S)`. -/
theorem srg_eigenspace_decomp {S : ℕ} (hS : 0 < S) (A : Matrix (Fin S) (Fin S) ℂ)
    (hSymm : Aᵀ = A) (htr : A.trace = 0) {k r s μ : ℂ}
    (hrs : r ≠ s) (hkr : k ≠ r) (_hks : k ≠ s)
    (hreg : A * allOnesMat S ℂ = k • allOnesMat S ℂ)
    (hsrg : (A - r • 1) * (A - s • 1) = μ • allOnesMat S ℂ) :
    let J := allOnesMat S ℂ
    let P₀ : Matrix (Fin S) (Fin S) ℂ := ((S : ℂ)⁻¹) • J
    let PS : Matrix (Fin S) (Fin S) ℂ := (((r - s) * (S : ℂ))⁻¹) • ((A - s • 1) * ((S : ℂ) • 1 - J))
    let P2 : Matrix (Fin S) (Fin S) ℂ := (((s - r) * (S : ℂ))⁻¹) • ((A - r • 1) * ((S : ℂ) • 1 - J))
    P₀ + PS + P2 = 1 ∧
    P₀ * P₀ = P₀ ∧ PS * PS = PS ∧ P2 * P2 = P2 ∧
    P₀ * PS = 0 ∧ PS * P₀ = 0 ∧ P₀ * P2 = 0 ∧ P2 * P₀ = 0 ∧ PS * P2 = 0 ∧ P2 * PS = 0 ∧
    P₀ᵀ = P₀ ∧ PSᵀ = PS ∧ P2ᵀ = P2 ∧
    PS.trace = (-s * (S : ℂ) - k + s) / (r - s) ∧
    P2.trace = (-r * (S : ℂ) - k + r) / (s - r) ∧
    P₀.trace = 1 ∧
    LinearMap.range (A - r • 1).toLin' = LinearMap.ker PS.toLin' ∧
    LinearMap.range ((A - s • 1) * ((S : ℂ) • 1 - J)).toLin' = LinearMap.range PS.toLin' := by
  intro J P₀ PS P2
  have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hS)
  have hrs0 : r - s ≠ 0 := sub_ne_zero.2 hrs
  have hsr0 : s - r ≠ 0 := sub_ne_zero.2 hrs.symm
  have hkr0 : k - r ≠ 0 := sub_ne_zero.2 hkr
  have hJ_symm : Jᵀ = J := allOnesMat_transpose S ℂ
  have hJ_sq : J * J = (S : ℂ) • J := allOnesMat_mul_allOnesMat S
  have hJreg : J * A = k • J := by
    calc J * A = Jᵀ * Aᵀ := by rw [hJ_symm, hSymm]
      _ = (A * J)ᵀ := (Matrix.transpose_mul A J).symm
      _ = (k • J)ᵀ := by rw [hreg]
      _ = k • J := by rw [Matrix.transpose_smul, hJ_symm]
  have hSJ_zero_l : J * ((S : ℂ) • 1 - J) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hJ_sq, sub_self]
  have hSJ_zero_r : ((S : ℂ) • 1 - J) * J = 0 := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hJ_sq, sub_self]
  have hAJ : A * J = k • J := hreg
  have h_comm_SJ : ∀ c : ℂ, (A - c • 1) * ((S : ℂ) • 1 - J) = ((S : ℂ) • 1 - J) * (A - c • 1) := by
    intro c
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hAJ, hJreg, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h_quad : (A - r • 1) * (A - s • 1) * ((S : ℂ) • 1 - J) = 0 := by
    rw [hsrg, Matrix.smul_mul, hSJ_zero_l, smul_zero]
  have h_quad_comm : (A - s • 1) * (A - r • 1) = (A - r • 1) * (A - s • 1) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h_sum_idem : P₀ + PS + P2 = 1 := by
    have hPS2 : PS + P2 = (S : ℂ)⁻¹ • ((S : ℂ) • 1 - J) := by
      dsimp only [PS, P2]
      have hneg : ((s - r) * (S : ℂ))⁻¹ = -(((r - s) * (S : ℂ))⁻¹) := by
        field_simp [hrs0, hsr0, hS0]; ring
      rw [hneg, neg_smul, ← sub_eq_add_neg, ← smul_sub, ← Matrix.sub_mul]
      have hdiff : (A - s • 1) - (A - r • 1) = (r - s) • (1 : Matrix (Fin S) (Fin S) ℂ) := by
        rw [sub_smul]; abel
      rw [hdiff, Matrix.smul_mul, Matrix.one_mul, smul_smul]
      congr 1; field_simp [hrs0, hS0]
    rw [add_assoc, hPS2]
    dsimp only [P₀]
    rw [_root_.smul_sub, smul_smul, inv_mul_cancel₀ hS0, one_smul]
    abel
  have hP00 : P₀ * P₀ = P₀ := by
    dsimp only [P₀]
    rw [Matrix.smul_mul, Matrix.mul_smul, hJ_sq, smul_smul, smul_smul]
    congr 1; field_simp [hS0]
  have hP0S : P₀ * PS = 0 := by
    dsimp only [P₀, PS]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_comm_SJ s, ← Matrix.mul_assoc,
      hSJ_zero_l, Matrix.zero_mul, smul_zero]
  have hPS0 : PS * P₀ = 0 := by
    dsimp only [P₀, PS]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hSJ_zero_r,
      Matrix.mul_zero, smul_zero]
  have hP02 : P₀ * P2 = 0 := by
    dsimp only [P₀, P2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_comm_SJ r, ← Matrix.mul_assoc,
      hSJ_zero_l, Matrix.zero_mul, smul_zero]
  have hP20 : P2 * P₀ = 0 := by
    dsimp only [P₀, P2]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hSJ_zero_r,
      Matrix.mul_zero, smul_zero]
  have hPS2 : PS * P2 = 0 := by
    dsimp only [PS, P2]
    have hmul : ((A - s • 1) * ((S : ℂ) • 1 - J)) * ((A - r • 1) * ((S : ℂ) • 1 - J)) = 0 := by
      rw [h_comm_SJ s, Matrix.mul_assoc, ← Matrix.mul_assoc (A - s • 1), h_quad_comm, h_quad,
        Matrix.mul_zero]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_zero]
  have hP2S : P2 * PS = 0 := by
    dsimp only [PS, P2]
    have hmul : ((A - r • 1) * ((S : ℂ) • 1 - J)) * ((A - s • 1) * ((S : ℂ) • 1 - J)) = 0 := by
      rw [h_comm_SJ r, Matrix.mul_assoc, ← Matrix.mul_assoc (A - r • 1), h_quad, Matrix.mul_zero]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmul, smul_zero]
  have hPSS : PS * PS = PS := by
    have h1 : (P₀ + PS + P2) * PS = PS := by rw [h_sum_idem, Matrix.one_mul]
    simpa only [Matrix.add_mul, hP0S, hP2S, zero_add, add_zero] using h1
  have hP22 : P2 * P2 = P2 := by
    have h1 : (P₀ + PS + P2) * P2 = P2 := by rw [h_sum_idem, Matrix.one_mul]
    simpa only [Matrix.add_mul, hP02, hPS2, zero_add, add_zero] using h1
  have hP0_t : P₀ᵀ = P₀ := by dsimp only [P₀]; rw [Matrix.transpose_smul, hJ_symm]
  have hPS_t : PSᵀ = PS := by
    dsimp only [PS]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hJ_symm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hSymm, ← h_comm_SJ s]
  have hP2_t : P2ᵀ = P2 := by
    dsimp only [P2]
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hJ_symm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hSymm, ← h_comm_SJ r]
  have htr_prod : ∀ c : ℂ, ((A - c • 1) * ((S : ℂ) • 1 - J)).trace =
      (S : ℂ) * (-c * (S : ℂ) - k + c) := fun c => by
    have hexp : (A - c • 1) * ((S : ℂ) • 1 - J) =
        (S : ℂ) • A - (c * (S : ℂ)) • 1 - k • J + c • J := by
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, hAJ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr, Matrix.trace_one,
      Fintype.card_fin, allOnesMat_trace]
    simp only [smul_eq_mul]
    ring
  have hPS_tr : PS.trace = (-s * (S : ℂ) - k + s) / (r - s) := by
    dsimp only [PS]
    rw [Matrix.trace_smul, htr_prod s, smul_eq_mul]
    field_simp [hrs0, hS0]
  have hP2_tr : P2.trace = (-r * (S : ℂ) - k + r) / (s - r) := by
    dsimp only [P2]
    rw [Matrix.trace_smul, htr_prod r, smul_eq_mul]
    field_simp [hsr0, hS0]
  have hP0_tr : P₀.trace = 1 := by
    dsimp only [P₀]
    rw [Matrix.trace_smul, allOnesMat_trace, smul_eq_mul, inv_mul_cancel₀ hS0]
  have hAr_PS : PS * (A - r • 1) = 0 := by
    dsimp only [PS]
    rw [Matrix.smul_mul, Matrix.mul_assoc, ← h_comm_SJ r, ← Matrix.mul_assoc, h_quad_comm, h_quad,
      smul_zero]
  have hAr_P0 : (A - r • 1) * P₀ = (k - r) • P₀ := by
    dsimp only [P₀]
    rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hreg, ← sub_smul, smul_smul,
      smul_smul, mul_comm (S : ℂ)⁻¹ _]
  have hAr_P2 : (A - r • 1) * P2 = (s - r) • P2 := by
    have hP2_As : P2 * (A - s • 1) = 0 := by
      dsimp only [P2]
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← h_comm_SJ s, ← Matrix.mul_assoc, h_quad, smul_zero]
    have hP2_A : P2 * A = s • P2 := by
      have h1 := eq_add_of_sub_eq (by simpa [Matrix.mul_sub, Matrix.mul_smul] using hP2_As)
      simpa [zero_add] using h1
    have hA_P2 : A * P2 = s • P2 := by
      calc A * P2 = Aᵀ * P2ᵀ := by rw [hSymm, hP2_t]
        _ = (P2 * A)ᵀ := (Matrix.transpose_mul P2 A).symm
        _ = (s • P2)ᵀ := by rw [hP2_A]
        _ = s • P2 := by rw [Matrix.transpose_smul, hP2_t]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hA_P2, ← sub_smul]
  have hrange_Ar : LinearMap.range (A - r • 1).toLin' = LinearMap.ker PS.toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change PS *ᵥ ((A - r • 1) *ᵥ v) = 0
      rw [Matrix.mulVec_mulVec, hAr_PS, Matrix.zero_mulVec]
    · intro v hv
      have hv0 : PS *ᵥ v = 0 := hv
      refine ⟨(k - r)⁻¹ • (P₀ *ᵥ v) + (s - r)⁻¹ • (P2 *ᵥ v), ?_⟩
      change (A - r • 1) *ᵥ ((k - r)⁻¹ • (P₀ *ᵥ v) + (s - r)⁻¹ • (P2 *ᵥ v)) = v
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hAr_P0, hAr_P2]
      simp_rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hkr0, inv_mul_cancel₀ hsr0, one_smul]
      calc P₀ *ᵥ v + P2 *ᵥ v = P₀ *ᵥ v + PS *ᵥ v + P2 *ᵥ v := by rw [hv0, add_zero]
        _ = (P₀ + PS + P2) *ᵥ v := by simp [Matrix.add_mulVec]
        _ = 1 *ᵥ v := by rw [h_sum_idem]
        _ = v := Matrix.one_mulVec v
  have hrange_PS : LinearMap.range ((A - s • 1) * ((S : ℂ) • 1 - J)).toLin' =
      LinearMap.range PS.toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨((r - s) * (S : ℂ)) • v, ?_⟩
      change PS *ᵥ (((r - s) * (S : ℂ)) • v) = ((A - s • 1) * ((S : ℂ) • 1 - J)) *ᵥ v
      dsimp only [PS]
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (mul_ne_zero hrs0 hS0),
        one_smul]
    · rintro _ ⟨v, rfl⟩
      refine ⟨(((r - s) * (S : ℂ))⁻¹) • v, ?_⟩
      change ((A - s • 1) * ((S : ℂ) • 1 - J)) *ᵥ ((((r - s) * (S : ℂ))⁻¹) • v) = PS *ᵥ v
      dsimp only [PS]
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
  exact ⟨h_sum_idem, hP00, hPSS, hP22, hP0S, hPS0, hP02, hP20, hPS2, hP2S,
    hP0_t, hPS_t, hP2_t, hPS_tr, hP2_tr, hP0_tr, hrange_Ar, hrange_PS⟩

/-- Exact integer identities for the orthogonal SRG parameters `(S, k, r_S, s_2)` of `Adj_S`
(when `3 ≤ m₀` or `(m₀, ε) = (2, 1)`, so all three eigenvalues are distinct). -/
theorem orth_srg_params (m₀ q : ℕ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hm : 3 ≤ m₀ ∨ (m₀ = 2 ∧ ε = 1)) (hq : 2 ≤ q) :
    let S := orthSCard m₀ q ε
    let k := (q : ℤ) * orthSCard (m₀ - 1) q ε
    let rS := ε * (q : ℤ) ^ (m₀ - 1) - 1
    let s2 := -ε * (q : ℤ) ^ (m₀ - 2) - 1
    rS ≠ s2 ∧ k ≠ rS ∧ k ≠ s2 ∧
    (-s2 * S - k + s2) = orthDS m₀ q ε * (rS - s2) ∧
    S - orthDS m₀ q ε = orthD0 m₀ q ε + orthDS m₀ q ε := by
  intro S k rS s2
  have hm2 : 2 ≤ m₀ := by omega
  have he2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hq1_pos : (q : ℤ) - 1 ≠ 0 := by omega
  have hqm2_pos : 0 < (q : ℤ) ^ (m₀ - 2) := by positivity
  have hqm1_eq : (q : ℤ) ^ (m₀ - 1) = (q : ℤ) * (q : ℤ) ^ (m₀ - 2) := by
    rw [show m₀ - 1 = 1 + (m₀ - 2) by omega, pow_add, pow_one]
  have hqm0_eq : (q : ℤ) ^ m₀ = (q : ℤ) ^ 2 * (q : ℤ) ^ (m₀ - 2) := by
    conv_lhs => rw [show m₀ = 2 + (m₀ - 2) by omega, pow_add]
  have h_sum_dim : S - orthDS m₀ q ε = orthD0 m₀ q ε + orthDS m₀ q ε := by
    have h := (orth_dim_identities m₀ q ε hε hm2 hq).2
    dsimp only [S]
    linarith
  have hrs_eq : rS - s2 = ε * ((q : ℤ) + 1) * (q : ℤ) ^ (m₀ - 2) := by
    dsimp only [rS, s2]; rw [hqm1_eq]; ring
  have hrs_ne : rS ≠ s2 := fun h => by
    have h0 : rS - s2 = 0 := sub_eq_zero.2 h
    rw [hrs_eq] at h0
    rcases mul_eq_zero.1 h0 with h1 | h2
    · rcases mul_eq_zero.1 h1 with hε0 | hq0
      · rcases hε with rfl | rfl <;> omega
      · omega
    · omega
  have h_num : (-s2 * S - k + s2) * ((q : ℤ) - 1) = orthDS m₀ q ε * (rS - s2) * ((q : ℤ) - 1) := by
    have hS := orthSCard_mul_sub_one m₀ q ε hε (by omega) hq
    have hk1 := orthSCard_mul_sub_one (m₀ - 1) q ε hε (by omega) hq
    have hDS := orthDS_mul_sq_sub_one m₀ q ε hε hm2
    have h_m1_exp : (m₀ - 1) - 1 = m₀ - 2 := by omega
    have h_m2_eq : ((q : ℤ) ^ (m₀ - 1) - ε) * ((q : ℤ) ^ (m₀ - 2) + ε) = orthSCard (m₀ - 1) q ε * ((q : ℤ) - 1) := by
      rw [h_m1_exp] at hk1
      exact hk1.symm
    have hL : (-s2 * S - k + s2) * ((q : ℤ) - 1) =
        -s2 * (S * ((q : ℤ) - 1)) - (q : ℤ) * (orthSCard (m₀ - 1) q ε * ((q : ℤ) - 1)) + s2 * ((q : ℤ) - 1) := by ring
    rw [hL, hS, ← h_m2_eq]
    have hR : orthDS m₀ q ε * (rS - s2) * ((q : ℤ) - 1) =
        (orthDS m₀ q ε * ((q : ℤ) ^ 2 - 1)) * (ε * (q : ℤ) ^ (m₀ - 2)) := by
      rw [hrs_eq]
      have hq2f : ((q : ℤ) + 1) * ((q : ℤ) - 1) = (q : ℤ) ^ 2 - 1 := by ring
      calc orthDS m₀ q ε * (ε * ((q : ℤ) + 1) * (q : ℤ) ^ (m₀ - 2)) * ((q : ℤ) - 1)
          = orthDS m₀ q ε * (((q : ℤ) + 1) * ((q : ℤ) - 1)) * (ε * (q : ℤ) ^ (m₀ - 2)) := by ring
        _ = (orthDS m₀ q ε * ((q : ℤ) ^ 2 - 1)) * (ε * (q : ℤ) ^ (m₀ - 2)) := by rw [hq2f]
    rw [hR, hDS]
    dsimp only [s2]
    rw [hqm1_eq, hqm0_eq]
    rcases hε with rfl | rfl <;> ring
  have hds_eq : (-s2 * S - k + s2) = orthDS m₀ q ε * (rS - s2) :=
    mul_right_cancel₀ hq1_pos h_num
  have hk_ne_r : k ≠ rS := by
    intro h
    have hmul : k * ((q : ℤ) - 1) = rS * ((q : ℤ) - 1) := by rw [h]
    have hk1 := orthSCard_mul_sub_one (m₀ - 1) q ε hε (by omega) hq
    have h_m1_exp : (m₀ - 1) - 1 = m₀ - 2 := by omega
    rw [h_m1_exp] at hk1
    have hL : k * ((q : ℤ) - 1) = (q : ℤ) * (((q : ℤ) ^ (m₀ - 1) - ε) * ((q : ℤ) ^ (m₀ - 2) + ε)) := by
      dsimp only [k]; rw [mul_assoc, hk1]
    rw [hL] at hmul
    dsimp only [rS] at hmul
    rw [hqm1_eq] at hmul
    set t := (q : ℤ) ^ (m₀ - 2)
    have ht : 1 ≤ t := one_le_pow₀ (by omega)
    rcases hε with rfl | rfl
    · have hqt : 2 ≤ (q : ℤ) * t := by nlinarith
      have hpos : 0 < ((q : ℤ) * t - 1) * ((q : ℤ) * t + 1) :=
        mul_pos (by omega) (by omega)
      have hdiff : (q : ℤ) * (((q : ℤ) * t - 1) * (t + 1)) - (1 * ((q : ℤ) * t) - 1) * ((q : ℤ) - 1) =
          ((q : ℤ) * t - 1) * ((q : ℤ) * t + 1) := by ring
      linarith
    · have hqt : 2 ≤ (q : ℤ) * t := by nlinarith
      have h1 : 0 ≤ (q : ℤ) * ((q : ℤ) * t + 1) * (t - 1) :=
        mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
      have h2 : (-1 * ((q : ℤ) * t) - 1) * ((q : ℤ) - 1) < 0 :=
        mul_neg_of_neg_of_pos (by omega) (by omega)
      linarith
  have hk_ne_s : k ≠ s2 := by
    intro h
    have hmul : k * ((q : ℤ) - 1) = s2 * ((q : ℤ) - 1) := by rw [h]
    have hk1 := orthSCard_mul_sub_one (m₀ - 1) q ε hε (by omega) hq
    have h_m1_exp : (m₀ - 1) - 1 = m₀ - 2 := by omega
    rw [h_m1_exp] at hk1
    have hL : k * ((q : ℤ) - 1) = (q : ℤ) * (((q : ℤ) ^ (m₀ - 1) - ε) * ((q : ℤ) ^ (m₀ - 2) + ε)) := by
      dsimp only [k]; rw [mul_assoc, hk1]
    rw [hL] at hmul
    dsimp only [s2] at hmul
    rw [hqm1_eq] at hmul
    set t := (q : ℤ) ^ (m₀ - 2)
    have ht : 1 ≤ t := one_le_pow₀ (by omega)
    rcases hε with rfl | rfl
    · have hqt : 2 ≤ (q : ℤ) * t := by nlinarith
      have h1 : 0 < (q : ℤ) * ((q : ℤ) * t - 1) * (t + 1) :=
        mul_pos (mul_pos (by omega) (by omega)) (by omega)
      have h2 : (-1 * t - 1) * ((q : ℤ) - 1) < 0 :=
        mul_neg_of_neg_of_pos (by omega) (by omega)
      linarith
    · rcases hm with hm3 | ⟨_, hε1⟩
      · have htm2 : (q : ℤ) ≤ t := by
          have := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) (by omega : 1 ≤ m₀ - 2)
          simpa using this
        have hqt : 4 ≤ (q : ℤ) * t := by nlinarith
        have hpos : 0 < (t - 1) * ((q : ℤ) * ((q : ℤ) * t + 1) - ((q : ℤ) - 1)) :=
          mul_pos (by omega) (by nlinarith)
        have hdiff : (q : ℤ) * (((q : ℤ) * t - -1) * (t + -1)) - (- -1 * t - 1) * ((q : ℤ) - 1) =
            (t - 1) * ((q : ℤ) * ((q : ℤ) * t + 1) - ((q : ℤ) - 1)) := by ring
        linarith
      · omega
  exact ⟨hrs_ne, hk_ne_r, hk_ne_s, hds_eq, h_sum_dim⟩

/-- For any symmetric matrix `M : Matrix (Fin n) (Fin n) ℂ`, `range M.toLin'` equals the row-span
of `M`. -/
theorem symm_range_eq_rowSpan {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hSymm : Mᵀ = M) :
    LinearMap.range M.toLin' = Submodule.span ℂ (Set.range fun i : Fin n => M i) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    have hcol : M *ᵥ v = ∑ i : Fin n, v i • M i := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hij : M j i = M i j := by simpa using congrArg (fun N => N j i) hSymm.symm
      rw [hij, mul_comm]
    change M *ᵥ v ∈ _
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change M *ᵥ Pi.single i 1 = M i
    ext j
    have hij : M j i = M i j := (congrFun (congrFun hSymm j) i).symm
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hij]

private theorem list_map_getD_list {α β : Type*} (f : α → β) (l : List (List α)) (i : ℕ) :
    (List.map (List.map f) l).getD i [] = List.map f (l.getD i []) := by
  induction l generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i => exact ih i

private theorem list_map_getD_rat (l : List ℤ) (j : ℕ) :
    ((List.map (fun z : ℤ => (z : ℚ)) l).getD j 0 : ℂ) = ((l.getD j 0 : ℤ) : ℂ) := by
  induction l generalizing j with
  | nil => simp
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j => exact ih j

private theorem list_map_getD_poly (l : List (List ℤ)) (j : ℕ) (ζ : ℂ) :
    polyEvalC ((List.map (List.map fun z : ℤ => (z : ℚ)) l).getD j []) ζ =
      polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (l.getD j [])) ζ := by
  induction l generalizing j with
  | nil => simp [polyEvalC]
  | cons a t ih =>
    cases j with
    | zero => simp
    | succ j => exact ih j

/-- Selecting linearly independent rows of a symmetric integer matrix `M_rows` via
`selectIndepRowDataInt` produces a basis of `range M.toLin'` of length `finrank (range M.toLin')`. -/
theorem selectIndepRowDataInt_symm_spec (n : ℕ) (M_rows : List (List ℤ))
    (hlen : M_rows.length = n) (_hcols : ∀ r ∈ M_rows, r.length = n)
    (M : Matrix (Fin n) (Fin n) ℂ) (hSymm : Mᵀ = M)
    (hM : ∀ i j : Fin n, M i j = ((M_rows.getD i.1 []).getD j.1 0 : ℂ)) :
    let selRows := selectIndepRowDataInt n M_rows
    let d := Module.finrank ℂ (LinearMap.range M.toLin')
    selRows.length = d ∧
      LinearIndependent ℂ (fun i : Fin selRows.length => fun j : Fin n =>
        ((selRows[i].getD j.1 0 : ℤ) : ℂ)) ∧
      Submodule.span ℂ (Set.range fun i : Fin selRows.length => fun j : Fin n =>
        ((selRows[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.range M.toLin' := by
  intro selRows d
  let qRows := M_rows.map (List.map (fun z : ℤ => (z : ℚ)))
  obtain ⟨_, hlt, _, hlin, hspan⟩ := selectIndepRowsQ_sound (F := ℂ) n qRows
  let sel := selectIndepRowsQ n qRows
  have hlen_sel : selRows.length = sel.length := by
    dsimp only [selRows, selectIndepRowDataInt, selectIndepRowsInt, sel, qRows]
    rw [List.length_map]
  have hvec_eq : ∀ i : Fin sel.length,
      (fun j : Fin n => ((selRows[i.1]'(hlen_sel.symm ▸ i.2)).getD j.1 0 : ℂ)) =
        rowVec ratEffOps (Rat.cast : ℚ → ℂ) n (qRows.getD sel[i] []) := fun i => by
    ext j
    have hrow : selRows[i.1]'(hlen_sel.symm ▸ i.2) = M_rows.getD sel[i] [] := by
      simp only [selRows, selectIndepRowDataInt, selectIndepRowsInt, sel, qRows, List.getElem_map]
      rfl
    rw [hrow]
    simp only [rowVec, qRows, ratEffOps, list_map_getD_list, list_map_getD_rat]
  have hlin' : LinearIndependent ℂ (fun i : Fin selRows.length => fun j : Fin n =>
      ((selRows[i].getD j.1 0 : ℤ) : ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k : Fin sel.length, g ⟨k.1, hlen_sel.symm ▸ k.2⟩ •
        rowVec ratEffOps (Rat.cast : ℚ → ℂ) n (qRows.getD sel[k] []) = 0 := by
      rw [← hg]
      refine Finset.sum_bij (s := (Finset.univ : Finset (Fin sel.length)))
        (t := (Finset.univ : Finset (Fin selRows.length)))
        (fun k _ => (⟨k.1, hlen_sel.symm ▸ k.2⟩ : Fin selRows.length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun m _ => ⟨⟨m.1, hlen_sel ▸ m.2⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ => by have h := hvec_eq k; simp only [Fin.getElem_fin] at h ⊢; rw [h])
    exact Fintype.linearIndependent_iff.1 hlin _ hg' ⟨i.1, hlen_sel ▸ i.2⟩
  have hrow_M : ∀ i : Fin n, M i = rowVec ratEffOps (Rat.cast : ℚ → ℂ) n (qRows.getD i.1 []) := fun i => by
    ext j
    rw [hM i j]
    simp only [rowVec, qRows, ratEffOps, list_map_getD_list, list_map_getD_rat]
  have hspan' : Submodule.span ℂ (Set.range fun i : Fin selRows.length => fun j : Fin n =>
      ((selRows[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.range M.toLin' := by
    rw [symm_range_eq_rowSpan M hSymm]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi_sel : i.1 < sel.length := hlen_sel ▸ i.2
      have hi_lt : sel[i.1]'hi_sel < n := by
        simpa [qRows, hlen] using hlt _ (List.getElem_mem hi_sel)
      have h_eq : (fun j : Fin n => ((selRows[i].getD j.1 0 : ℤ) : ℂ)) =
          rowVec ratEffOps (Rat.cast : ℚ → ℂ) n (qRows.getD (sel[i.1]'hi_sel) []) := by
        simpa [Fin.getElem_fin] using hvec_eq ⟨i.1, hi_sel⟩
      dsimp only
      rw [h_eq, ← hrow_M ⟨sel[i.1]'hi_sel, hi_lt⟩]
      exact Submodule.subset_span ⟨⟨sel[i.1]'hi_sel, hi_lt⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change M i ∈ _
      rw [hrow_M i]
      have hmem : qRows.getD i.1 [] ∈ qRows := by
        rw [List.getD_eq_getElem _ _ (by dsimp only [qRows]; rw [List.length_map, hlen]; exact i.2)]
        exact List.getElem_mem _
      have hsp := hspan _ hmem
      have hset_eq : (Set.range fun k : Fin sel.length => rowVec ratEffOps (Rat.cast : ℚ → ℂ) n (qRows.getD sel[k] [])) =
          (Set.range fun k : Fin selRows.length => fun j : Fin n => ((selRows[k].getD j.1 0 : ℤ) : ℂ)) := by
        ext x; constructor
        · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, hlen_sel.symm ▸ k.2⟩, hvec_eq k⟩
        · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, hlen_sel ▸ k.2⟩, (hvec_eq ⟨k.1, hlen_sel ▸ k.2⟩).symm⟩
      rwa [← hset_eq]
  have hdim : selRows.length = d := by
    have hcard := finrank_span_eq_card (R := ℂ) hlin'
    rw [hspan'] at hcard
    simpa using hcard.symm
  exact ⟨hdim, hlin', hspan'⟩

/-- Rank and projection properties of `E_θ^int` (`E * E = C • E` and `tr(E) = D₀ • C`). -/
theorem eTheta_proj_spec {N₁ : ℕ} (E : Matrix (Fin N₁) (Fin N₁) ℂ) (hSymm : Eᵀ = E)
    {C : ℂ} (hC : C ≠ 0) (hSq : E * E = C • E) {D₀ : ℕ} (hTr : E.trace = (D₀ : ℂ) * C) :
    let P := C⁻¹ • E
    P * P = P ∧ Pᵀ = P ∧
      Module.finrank ℂ (LinearMap.range E.toLin') = D₀ ∧
      LinearMap.range P.toLin' = LinearMap.range E.toLin' := by
  intro P
  have hPP : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, hSq, smul_smul, smul_smul]
    congr 1; field_simp [hC]
  have hPt : Pᵀ = P := by dsimp only [P]; rw [Matrix.transpose_smul, hSymm]
  have hrange : LinearMap.range P.toLin' = LinearMap.range E.toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; refine ⟨C⁻¹ • v, ?_⟩
      change E *ᵥ (C⁻¹ • v) = P *ᵥ v; dsimp only [P]; rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
    · rintro _ ⟨v, rfl⟩; refine ⟨C • v, ?_⟩
      change P *ᵥ (C • v) = E *ᵥ v; dsimp only [P]
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hC, one_smul]
  have hdimC : (Module.finrank ℂ (LinearMap.range E.toLin') : ℂ) = (D₀ : ℂ) := by
    rw [← hrange, idem_finrank_eq_trace P hPP]
    dsimp only [P]
    rw [Matrix.trace_smul, hTr, smul_eq_mul]
    field_simp [hC]
  exact ⟨hPP, hPt, Nat.cast_injective hdimC, hrange⟩

/-- Selecting `ℚ[T]/(ψ)`-linearly independent rows of `E_θ^int` via `selectIndepRowDataCyc`
produces a basis of `range E.toLin'` of length `D₀`. -/
theorem selectIndepRowDataCyc_symm_spec {ψ : List ℤ}
    (hirr : Irreducible (toPolyQ (List.map (fun z : ℤ => (z : ℚ)) ψ)))
    {ζ : ℂ} (hroot : polyEvalC (List.map (fun z : ℤ => (z : ℚ)) ψ) ζ = 0)
    (N₁ : ℕ) (E_rows : List (List (List ℤ))) (hlen : E_rows.length = N₁)
    (E : Matrix (Fin N₁) (Fin N₁) ℂ) (hSymm : Eᵀ = E)
    (hE : ∀ i j : Fin N₁,
      E i j = polyEvalC (List.map (fun z : ℤ => (z : ℚ)) ((E_rows.getD i.1 []).getD j.1 [])) ζ) :
    let selRows := selectIndepRowDataCyc ψ N₁ E_rows
    let d₀ := Module.finrank ℂ (LinearMap.range E.toLin')
    selRows.length = d₀ ∧
      LinearIndependent ℂ (fun i : Fin selRows.length => fun j : Fin N₁ =>
        polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (selRows[i].getD j.1 [])) ζ) ∧
      Submodule.span ℂ (Set.range fun i : Fin selRows.length => fun j : Fin N₁ =>
        polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (selRows[i].getD j.1 [])) ζ) = LinearMap.range E.toLin' := by
  intro selRows d₀
  let ψq : List ℚ := List.map (fun z : ℤ => (z : ℚ)) ψ
  let cRows := E_rows.map (List.map (List.map fun z : ℤ => (z : ℚ)))
  obtain ⟨_, hlt, _, hlin, hspan⟩ := rrefSelect_sound (cycEffOps ψq) (fun p => polyEvalC p ζ)
    (cycEffSound hirr hroot) N₁ cRows
  let sel := rrefSelect (cycEffOps ψq) N₁ cRows
  have hlen_sel : selRows.length = sel.length := by
    dsimp only [selRows, selectIndepRowDataCyc, selectIndepRowsCyc, sel, ψq, cRows]
    rw [List.length_map]
  have hvec_eq : ∀ i : Fin sel.length,
      (fun j : Fin N₁ => polyEvalC (List.map (fun z : ℤ => (z : ℚ))
        ((selRows[i.1]'(hlen_sel.symm ▸ i.2)).getD j.1 [])) ζ) =
        rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) N₁ (cRows.getD sel[i] []) := fun i => by
    ext j
    have hrow : selRows[i.1]'(hlen_sel.symm ▸ i.2) = E_rows.getD sel[i] [] := by
      simp only [selRows, selectIndepRowDataCyc, selectIndepRowsCyc, sel, ψq, cRows, List.getElem_map]
      rfl
    rw [hrow]
    simp only [rowVec, cRows, cycEffOps, list_map_getD_list]
  have hlin' : LinearIndependent ℂ (fun i : Fin selRows.length => fun j : Fin N₁ =>
      polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (selRows[i].getD j.1 [])) ζ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : ∑ k : Fin sel.length, g ⟨k.1, hlen_sel.symm ▸ k.2⟩ •
        rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) N₁ (cRows.getD sel[k] []) = 0 := by
      rw [← hg]
      refine Finset.sum_bij (s := (Finset.univ : Finset (Fin sel.length)))
        (t := (Finset.univ : Finset (Fin selRows.length)))
        (fun k _ => (⟨k.1, hlen_sel.symm ▸ k.2⟩ : Fin selRows.length))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun m _ => ⟨⟨m.1, hlen_sel ▸ m.2⟩, Finset.mem_univ _, rfl⟩)
        (fun k _ => by have h := hvec_eq k; simp only [Fin.getElem_fin] at h ⊢; rw [h])
    exact Fintype.linearIndependent_iff.1 hlin _ hg' ⟨i.1, hlen_sel ▸ i.2⟩
  have hrow_E : ∀ i : Fin N₁,
      E i = rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) N₁ (cRows.getD i.1 []) := fun i => by
    ext j
    rw [hE i j]
    simp only [rowVec, cRows, cycEffOps, list_map_getD_list]
  have hspan' : Submodule.span ℂ (Set.range fun i : Fin selRows.length => fun j : Fin N₁ =>
      polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (selRows[i].getD j.1 [])) ζ) = LinearMap.range E.toLin' := by
    rw [symm_range_eq_rowSpan E hSymm]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hi_sel : i.1 < sel.length := hlen_sel ▸ i.2
      have hi_lt : sel[i.1]'hi_sel < N₁ := by
        simpa [cRows, hlen] using hlt _ (List.getElem_mem hi_sel)
      have h_eq : (fun j : Fin N₁ => polyEvalC (List.map (fun z : ℤ => (z : ℚ))
          (selRows[i].getD j.1 [])) ζ) =
          rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) N₁ (cRows.getD (sel[i.1]'hi_sel) []) := by
        simpa [Fin.getElem_fin] using hvec_eq ⟨i.1, hi_sel⟩
      dsimp only
      rw [h_eq, ← hrow_E ⟨sel[i.1]'hi_sel, hi_lt⟩]
      exact Submodule.subset_span ⟨⟨sel[i.1]'hi_sel, hi_lt⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change E i ∈ _
      rw [hrow_E i]
      have hmem : cRows.getD i.1 [] ∈ cRows := by
        rw [List.getD_eq_getElem _ _ (by dsimp only [cRows]; rw [List.length_map, hlen]; exact i.2)]
        exact List.getElem_mem _
      have hsp := hspan _ hmem
      have hset_eq : (Set.range fun k : Fin sel.length =>
          rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) N₁ (cRows.getD sel[k] [])) =
          (Set.range fun k : Fin selRows.length => fun j : Fin N₁ =>
            polyEvalC (List.map (fun z : ℤ => (z : ℚ)) (selRows[k].getD j.1 [])) ζ) := by
        ext x; constructor
        · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, hlen_sel.symm ▸ k.2⟩, hvec_eq k⟩
        · rintro ⟨k, rfl⟩; exact ⟨⟨k.1, hlen_sel ▸ k.2⟩, (hvec_eq ⟨k.1, hlen_sel ▸ k.2⟩).symm⟩
      rwa [← hset_eq]
  have hdim : selRows.length = d₀ := by
    have hcard := finrank_span_eq_card (R := ℂ) hlin'
    rw [hspan'] at hcard
    simpa using hcard.symm
  exact ⟨hdim, hlin', hspan'⟩

/-- Action of an involution `π : Perm (Fin N₁)` commuting with `E` on a basis `Wθ` of
`range E.toLin'`: `Q` is an involution (`Q * Q = 1`) with trace `(∑ u, E u (π u)) / C`. -/
theorem eTheta_tr_involution {N₁ d₀ : ℕ} (E : Matrix (Fin N₁) (Fin N₁) ℂ) (_hSymm : Eᵀ = E)
    {C : ℂ} (hC : C ≠ 0) (hSq : E * E = C • E)
    (π : Equiv.Perm (Fin N₁)) (hπ_inv : π * π = 1) (hπ_comm : ∀ u v, E (π u) (π v) = E u v)
    (Wθ : Matrix (Fin d₀) (Fin N₁) ℂ) (hW_lin : LinearIndependent ℂ (fun a : Fin d₀ => Wθ a))
    (hW_span : Submodule.span ℂ (Set.range fun a : Fin d₀ => Wθ a) = LinearMap.range E.toLin')
    (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (hQ : ∀ a u, Wθ a (π⁻¹ u) = (Q * Wθ) a u) :
    Q * Q = 1 ∧ Q.trace = (∑ u : Fin N₁, E u (π u)) / C := by
  classical
  have hπ_invol : ∀ u, π (π u) = u := fun u => by
    simpa using congrArg (fun f : Equiv.Perm (Fin N₁) => f u) hπ_inv
  have hπ_symm : ∀ u, π⁻¹ u = π u := fun u => by
    calc π⁻¹ u = π⁻¹ (π (π u)) := by rw [hπ_invol]
      _ = π u := Equiv.symm_apply_apply π (π u)
  have hQQ : Q * Q = 1 := by
    have hmul : (Q * Q) * Wθ = (1 : Matrix (Fin d₀) (Fin d₀) ℂ) * Wθ := by
      ext a u
      have h1 : ((Q * Q) * Wθ) a u = ∑ k : Fin d₀, Q a k * (Q * Wθ) k u := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [h1]
      have h2 : ∀ k : Fin d₀, (Q * Wθ) k u = Wθ k (π⁻¹ u) := fun k => (hQ k u).symm
      simp_rw [h2]
      have h3 : (∑ k : Fin d₀, Q a k * Wθ k (π⁻¹ u)) = (Q * Wθ) a (π⁻¹ u) := by
        rw [Matrix.mul_apply]
      rw [h3, ← hQ a (π⁻¹ u), hπ_symm, hπ_symm, hπ_invol]
      simp [Matrix.one_mul]
    ext i j
    have hrow : ∀ a : Fin d₀, ∑ k : Fin d₀, (Q * Q) a k • Wθ k = Wθ a := fun a => by
      have hmul' : (Q * Q) * Wθ = Wθ := by rw [hmul, Matrix.one_mul]
      ext u
      have := congrArg (fun M : Matrix (Fin d₀) (Fin N₁) ℂ => M a u) hmul'
      simpa [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
    have hlin := Fintype.linearIndependent_iff.1 hW_lin
    have hdiff : ∑ k : Fin d₀, ((Q * Q) i k - (1 : Matrix (Fin d₀) (Fin d₀) ℂ) i k) • Wθ k = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hrow i]
      have h1 : ∑ k : Fin d₀, (1 : Matrix (Fin d₀) (Fin d₀) ℂ) i k • Wθ k = Wθ i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [Ne.symm hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, sub_self]
    have hc := hlin _ hdiff j
    exact sub_eq_zero.1 hc
  let P := C⁻¹ • E
  have hPP : P * P = P := by
    dsimp only [P]; rw [Matrix.smul_mul, Matrix.mul_smul, hSq, smul_smul, smul_smul]
    congr 1; field_simp [hC]
  have hrange : LinearMap.range P.toLin' = LinearMap.range E.toLin' := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; refine ⟨C⁻¹ • v, ?_⟩
      change E *ᵥ (C⁻¹ • v) = P *ᵥ v; dsimp only [P]; rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
    · rintro _ ⟨v, rfl⟩; refine ⟨C • v, ?_⟩
      change P *ᵥ (C • v) = E *ᵥ v; dsimp only [P]
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hC, one_smul]
  let V1 := LinearMap.range P.toLin'
  let V0 := LinearMap.ker P.toLin'
  have hcompl : IsCompl V1 V0 := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨eq_bot_iff.2 fun v ⟨⟨u, hu⟩, hv⟩ => ?_, eq_top_iff.2 fun v _ => ?_⟩
    · rw [Submodule.mem_bot ℂ]
      have h1 : P *ᵥ v = v := by rw [← hu]; change P *ᵥ (P *ᵥ u) = P *ᵥ u; rw [Matrix.mulVec_mulVec, hPP]
      exact h1.symm.trans hv
    · refine Submodule.mem_sup.2 ⟨P *ᵥ v, ⟨v, rfl⟩, v - P *ᵥ v, ?_, add_sub_cancel _ _⟩
      change P *ᵥ (v - P *ᵥ v) = 0
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPP, sub_self]
  let b1 : Module.Basis (Fin d₀) ℂ V1 :=
    Module.Basis.mk (v := fun a : Fin d₀ => ⟨Wθ a, by
      dsimp only [V1]; rw [hrange, ← hW_span]; exact Submodule.subset_span ⟨a, rfl⟩⟩)
      (by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        apply Fintype.linearIndependent_iff.1 hW_lin g
        ext u
        have hg' := congrArg (fun x : V1 => (x.1 : Fin N₁ → ℂ) u) hg
        simpa using hg')
      (by
        rintro ⟨v, hv⟩ _
        dsimp only [V1] at hv
        rw [hrange, ← hW_span] at hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        obtain ⟨c, hc⟩ := hv
        rw [Submodule.mem_span_range_iff_exists_fun]
        refine ⟨c, Subtype.ext ?_⟩
        simpa using hc)
  let eCompl : (V1 × V0) ≃ₗ[ℂ] (Fin N₁ → ℂ) := Submodule.prodEquivOfIsCompl V1 V0 hcompl
  let b := (b1.prod (Module.finBasis ℂ V0)).map eCompl
  let Rπ : Matrix (Fin N₁) (Fin N₁) ℂ := Matrix.of fun u v => if v = π u then 1 else 0
  let T : (Fin N₁ → ℂ) →ₗ[ℂ] (Fin N₁ → ℂ) := (P * Rπ).toLin'
  have hPR_apply : ∀ (v : Fin N₁ → ℂ), Rπ *ᵥ v = fun u => v (π u) := fun v => by
    ext u; simp [Matrix.mulVec, dotProduct, Rπ]
  have hmat : LinearMap.toMatrix b b T =
      Matrix.fromBlocks Qᵀ 0 0 (0 : Matrix (Fin (Module.finrank ℂ V0)) _ ℂ) := by
    ext r s
    rw [LinearMap.toMatrix_apply]
    rcases s with a | j
    · have ha_mem : b (Sum.inl a) = Wθ a := by simp [b, b1, eCompl]
      have hPR_a : T (b (Sum.inl a)) = ∑ k : Fin d₀, Q a k • b (Sum.inl k) := by
        rw [ha_mem]
        change (P * Rπ) *ᵥ Wθ a = _
        have hRw : Rπ *ᵥ Wθ a = (Q * Wθ) a := by
          ext u
          rw [hPR_apply]
          dsimp only
          rw [← hπ_symm u, hQ a u]
        rw [← Matrix.mulVec_mulVec, hRw]
        have hQW : (Q * Wθ) a = ∑ k : Fin d₀, Q a k • Wθ k := by
          ext u; simp [Matrix.mul_apply, Finset.sum_apply]
        rw [hQW, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk_in : Wθ k ∈ V1 := by
          dsimp only [V1]; rw [hrange, ← hW_span]; exact Submodule.subset_span ⟨k, rfl⟩
        obtain ⟨uk, huk⟩ := hk_in
        have hPk : P *ᵥ Wθ k = Wθ k := by
          rw [← huk]; change P *ᵥ (P *ᵥ uk) = P *ᵥ uk; rw [Matrix.mulVec_mulVec, hPP]
        rw [Matrix.mulVec_smul, hPk]
        simp [b, b1, eCompl]
      rw [hPR_a, map_sum]
      simp_rw [map_smul, b.repr_self]
      cases r with
      | inl r1 => simp [Finsupp.single_apply]
      | inr r0 => simp
    · have hj_mem : b (Sum.inr j) ∈ V0 := by
        simp only [b, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
          Function.comp_apply, LinearMap.inr_apply, eCompl]
        change (0 : Fin N₁ → ℂ) + (Module.finBasis ℂ V0 j : Fin N₁ → ℂ) ∈ V0
        rw [zero_add]
        exact (Module.finBasis ℂ V0 j).2
      have hPj : P *ᵥ b (Sum.inr j) = 0 := hj_mem
      have hRP_comm : P * Rπ = Rπ * P := by
        ext u v
        have hL : (P * Rπ) u v = P u (π v) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (π v)]
          · simp [Rπ, hπ_invol]
          · intro j' _ hj'
            have hne : v ≠ π j' := fun h => hj' (by rw [h, hπ_invol])
            simp [Rπ, hne]
          · intro hx; exact absurd (Finset.mem_univ (π v)) hx
        have hR : (Rπ * P) u v = P (π u) v := by
          rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
          · simp [Rπ]
          · intro x _ hx; simp [Rπ, hx]
          · intro hx; exact absurd (Finset.mem_univ (π u)) hx
        rw [hL, hR]
        have hE_eq : E u (π v) = E (π u) v := by
          calc E u (π v) = E (π u) (π (π v)) := (hπ_comm u (π v)).symm
            _ = E (π u) v := by rw [hπ_invol]
        simp [P, hE_eq]
      have hTj : T (b (Sum.inr j)) = 0 := by
        change (P * Rπ) *ᵥ b (Sum.inr j) = 0
        rw [hRP_comm, ← Matrix.mulVec_mulVec, hPj, Matrix.mulVec_zero]
      rw [hTj, map_zero, Finsupp.zero_apply]
      rcases r with r1 | r0 <;> simp
  have htr1 : (P * Rπ).trace = LinearMap.trace ℂ (Fin N₁ → ℂ) T := (Matrix.trace_toLin'_eq (P * Rπ)).symm
  have htr2 : LinearMap.trace ℂ (Fin N₁ → ℂ) T = Q.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b T, hmat]
    simp [Matrix.trace, Fintype.sum_sum_type]
  have htr3 : (P * Rπ).trace = (∑ u : Fin N₁, E u (π u)) / C := by
    have hdiag : ∀ u : Fin N₁, (P * Rπ) u u = C⁻¹ * E u (π u) := fun u => by
      rw [Matrix.mul_apply, Finset.sum_eq_single (π u)]
      · simp [Rπ, hπ_invol, P]
      · intro j' _ hj'
        have hne : u ≠ π j' := fun h => hj' (by rw [h, hπ_invol])
        simp [Rπ, hne]
      · intro hx; exact absurd (Finset.mem_univ (π u)) hx
    simp only [Matrix.trace, Matrix.diag, hdiag, ← Finset.mul_sum, mul_comm, div_eq_mul_inv]
  exact ⟨hQQ, (htr3.symm.trans htr1 |>.trans htr2).symm⟩

end SRGAndETheta

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

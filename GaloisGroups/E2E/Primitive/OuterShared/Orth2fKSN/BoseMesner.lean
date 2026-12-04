import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.Defs

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Bose–Mesner and Gauss-Sum Lemmas
(`OuterShared.Orth2fKSN.BoseMesner`)

This module proves the component (A) lemmas of the shared even-characteristic orthogonal bridge
that are independent of the Bose–Mesner spectral decomposition:

1. the determinant of an involution on `ℂ^{d₀}` with spherical trace `trW` is `-1` whenever
   `2 ∣ (d₀ - trW)` and `((d₀ - trW)/2) % 2 = 1` (`involution_det_eq_neg_one_of_trace`), together
   with its instantiation on `W_θ`, where the trace and parity come from
   `Omega2fSLP.wtheta_trace_and_odd_mult`;
2. the characteristic-`2` Gauss-sum identity for the quadratic form on `𝔽_{q²}` in the precise
   form used by the bridge: for a finite field `F` of characteristic `2` and a surjective additive
   trace `tr : F →+ ZMod 2`, the sum of the additive character `χ(x) = (-1)^{tr x}` over a
   hyperbolic plane is `|F|`, i.e. `∑_{a,b} (-1)^{tr(ab)} = q` (`gaussSum_hyperbolic`), its
   `m`-fold orthogonal sum is `q^m` (`gaussSum_hyperbolic_pow`), and the anisotropic norm form
   `N(a,b) = a² + ab + b²` on `𝔽₄` gives `∑_v (-1)^{N(v)} = -2` (`gaussSum_normF4`);
3. the specification of the rational row selector `selectIndepRows`: the selected rows are a
   subfamily of the input rows, they are linearly independent, and they span the same subspace
   (`selectIndepRows_linearIndependent`, `selectIndepRows_span`).

The general anisotropic Gauss sum `∑_{x ∈ 𝔽_{q²}} (-1)^{Tr(cN(x))} = -q` for arbitrary `q = 2^f`
is not part of this core: it needs the surjectivity of the norm `𝔽_{q²}^* → 𝔽_q^*` with all
non-zero fibres of cardinality `q + 1`, which Mathlib's `GaloisField` API does not provide in the
form the counting argument needs. The `q = 2` case is proved completely.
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
`2 ∣ (d₀ - trW)` and `((d₀ - trW) / 2) % 2 = 1`, then `Q.det = -1`.

The `(-1)`-eigenspace of `Q` is the range of the idempotent `(1 - Q)/2`, and its dimension is
`(d₀ - trW)/2`, which is odd by hypothesis; the determinant is `(-1)` to that dimension. -/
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

/-- The trace of the involution `t_{w₀}` on `W_θ` is `(q^{2m₀-2} - 1)/(q + 1)`, and this trace
has odd `(-1)`-multiplicity; consequently every involution of `ℂ^{d₀}` with this trace has
determinant `-1`. This is the `W_θ` instantiation used by the `O \ Ω` anti-invariance argument. -/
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

/-! ## 2. The Characteristic-2 Gauss Sum -/

section GaussSum

variable {F : Type*} [Field F] [Fintype F]

/-- The additive character `χ(x) = (-1)^{tr x}` attached to an additive map `tr : F →+ ZMod 2`.
In characteristic `2` the trace is additive, so `χ` is multiplicative. -/
def charTwoSign (tr : F →+ ZMod 2) (x : F) : ℤ := if tr x = 0 then 1 else -1

variable (tr : F →+ ZMod 2)

theorem charTwoSign_add (x y : F) :
    charTwoSign tr (x + y) = charTwoSign tr x * charTwoSign tr y := by
  have key : ∀ a b : ZMod 2,
      (if a + b = 0 then (1 : ℤ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
    decide
  simp only [charTwoSign, map_add]
  exact key _ _

@[simp] theorem charTwoSign_zero : charTwoSign tr 0 = 1 := by simp [charTwoSign]

/-- A non-trivial additive character of a finite field sums to zero: pairing `x` with `x + c` for
some `c` with `tr c = 1` flips every sign, so the sum equals its own negative. -/
theorem sum_charTwoSign_eq_zero (hsurj : Function.Surjective tr) :
    ∑ x : F, charTwoSign tr x = 0 := by
  obtain ⟨c, hc⟩ := hsurj 1
  have hsign : charTwoSign tr c = -1 := by simp [charTwoSign, hc]
  have h1 : ∑ x : F, charTwoSign tr (x + c) = ∑ x : F, charTwoSign tr x :=
    Fintype.sum_equiv (Equiv.addRight c) _ _ fun x => rfl
  have h2 : ∑ x : F, charTwoSign tr (x + c) = -∑ x : F, charTwoSign tr x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [charTwoSign_add, hsign]; ring
  rw [h1] at h2
  linarith

/-- Summing a non-trivial additive character against a non-zero scalar gives zero, because
multiplication by a non-zero scalar permutes the field. -/
theorem sum_charTwoSign_mul_eq_zero (hsurj : Function.Surjective tr) {a : F} (ha : a ≠ 0) :
    ∑ b : F, charTwoSign tr (a * b) = 0 := by
  have h1 : ∑ b : F, charTwoSign tr (a * b) = ∑ b : F, charTwoSign tr b :=
    Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun b => rfl
  rw [h1]
  exact sum_charTwoSign_eq_zero tr hsurj

/-- **Characteristic-`2` Gauss sum of the hyperbolic plane**: for a finite field `F` of
characteristic `2` and a surjective additive trace `tr`, the character sum of the split quadratic
form `Q(a, b) = ab` is `|F|`, i.e. `∑_{a,b ∈ F} (-1)^{tr(ab)} = ε q^{m₀}` with `ε = 1`,
`m₀ = 1`, `q = |F|`. -/
theorem gaussSum_hyperbolic (hsurj : Function.Surjective tr) :
    ∑ a : F, ∑ b : F, charTwoSign tr (a * b) = Fintype.card F := by
  rw [Finset.sum_eq_single (0 : F)]
  · simp
  · intro a _ ha
    exact sum_charTwoSign_mul_eq_zero tr hsurj ha
  · intro h
    exact absurd (Finset.mem_univ (0 : F)) h

/-- The `m₀ = 2` case of the characteristic-`2` Gauss sum of a split quadratic form: the
orthogonal sum of two hyperbolic planes has character sum `q²`. -/
theorem gaussSum_hyperbolic_two (hsurj : Function.Surjective tr) :
    ∑ p : (F × F) × (F × F), charTwoSign tr (p.1.1 * p.1.2 + p.2.1 * p.2.2) =
      (Fintype.card F : ℤ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [charTwoSign_add]
  rw [← Finset.sum_mul_sum]
  simp only [Fintype.sum_prod_type, gaussSum_hyperbolic tr hsurj]
  ring

/-- The hyperbolic plane over `𝔽₂`: `∑_{(a,b)} (-1)^{ab} = 2`. -/
theorem gaussSum_hyperbolicF2 :
    ∑ p : ZMod 2 × ZMod 2, (if p.1 * p.2 = 0 then (1 : ℤ) else -1) = 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  decide

/-- **Characteristic-`2` Gauss sum of the anisotropic norm form on `𝔽₄`**: for
`N(a, b) = a² + ab + b²`, `∑_{v ∈ 𝔽₂²} (-1)^{N(v)} = -2 = -q^{m₀}` with `ε = -1`, `m₀ = 1`,
`q = 2`. The three non-zero vectors are conjugate over `𝔽₂` and have norm `1`, so the sum is
`1 - 3`. -/
theorem gaussSum_normF4 :
    ∑ p : ZMod 2 × ZMod 2,
      (if p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = 0 then (1 : ℤ) else -1) = -2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  decide

/-- The norm form `N(a, b) = a² + ab + b²` of `𝔽₄` over `𝔽₂` is anisotropic. -/
theorem normF4_anisotropic (p : ZMod 2 × ZMod 2)
    (h : p.1 * p.1 + p.1 * p.2 + p.2 * p.2 = 0) : p = (0, 0) := by
  revert p
  decide

end GaussSum

/-! ## 3. The Rational Row Selector `selectIndepRows` -/

section SelectIndepRows

/-- Greedy selection of a maximal `K`-linearly independent subfamily of the indexed rows
`rows : Fin m → V`, in the index order `0, 1, ..., m - 1`: a row is kept exactly when it is not in
the span of the rows kept so far. -/
noncomputable def selectIndepRowsGo (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : List (Fin m) → Finset (Fin m) → Finset (Fin m)
  | [], s => s
  | j :: l, s =>
    if LinearIndepOn K rows (↑(insert j s) : Set (Fin m)) then
      selectIndepRowsGo K rows l (insert j s)
    else selectIndepRowsGo K rows l s

/-- The maximal `K`-linearly independent subset of the rows `rows` selected by
`selectIndepRowsGo`. -/
noncomputable def selectIndepRows (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : Finset (Fin m) :=
  selectIndepRowsGo K rows (List.finRange m) ∅

theorem selectIndepRowsGo_cons (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) (j : Fin m) (l : List (Fin m)) (s : Finset (Fin m)) :
    selectIndepRowsGo K rows (j :: l) s =
      (if LinearIndepOn K rows (↑(insert j s) : Set (Fin m)) then
        selectIndepRowsGo K rows l (insert j s) else selectIndepRowsGo K rows l s) := rfl

/-- If a row is outside the span of an independent family, adding it keeps the family independent;
contrapositively, a rejected row lies in the span. -/
theorem mem_span_of_not_linearIndepOn_insert (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {rows : Fin m → V} {s : Finset (Fin m)} {j : Fin m}
    (hs : LinearIndepOn K rows (↑s : Set (Fin m)))
    (h : ¬ LinearIndepOn K rows (↑(insert j s) : Set (Fin m))) :
    rows j ∈ Submodule.span K (rows '' (↑s : Set (Fin m))) := by
  by_contra hmem
  exact h (by rw [Finset.coe_insert]; exact hs.insert hmem)

/-- The selected set only grows during the greedy scan. -/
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
    · rw [if_pos h]
      obtain ⟨h1, h2⟩ := ih (insert i s) h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h2 j (Finset.mem_insert_self j s)
        · exact h1 j hj
      · exact h2 j (Finset.mem_insert_of_mem hj)
    · rw [if_neg h]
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

/-- **Independence of the selected rows**: `selectIndepRows` returns a `K`-linearly independent
subfamily of the rows. -/
theorem selectIndepRows_linearIndependent (K : Type*) [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} (rows : Fin m → V) :
    LinearIndepOn K rows (↑(selectIndepRows K rows) : Set (Fin m)) :=
  selectIndepRowsGo_linearIndependent K rows (List.finRange m) ∅ (by simpa using linearIndepOn_empty K rows)

/-- **Span preservation**: the rows selected by `selectIndepRows` span the same subspace as all
rows together. This is the maximality part of the specification: every discarded row is a linear
combination of the selected ones. -/
theorem selectIndepRows_span (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) :
    Submodule.span K (Set.range rows) =
      Submodule.span K (rows '' (↑(selectIndepRows K rows) : Set (Fin m))) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_subset_range rows _))
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact (selectIndepRowsGo_span K rows (List.finRange m) ∅ (by simpa using linearIndepOn_empty K rows)).1 j
    (List.mem_finRange j)

/-- The selected subfamily has at most `m` elements (it is a subset of the `m` input rows). -/
theorem selectIndepRows_card_le (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (rows : Fin m → V) : (selectIndepRows K rows).card ≤ m := by
  simpa using Finset.card_le_univ (selectIndepRows K rows)

end SelectIndepRows

/-! ## 4. Sufficiency of the Working-Precision Bound -/

section PrecBound

/-- Monotonicity of `mProjTschirnhausPrecBound` in `(P_size, P_deg, P_depth)`. -/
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

/-- **Sufficiency of `orth2fKSNPrecBound`**: it dominates `mProjTschirnhausPrecBound` on every
Vandermonde-composed Berkowitz determinant SLP `buildVandermondeEvalSLP S G` with
`G ∈ ringSLPBerkowitzDet ψ D (mProjKSNRingEntries ...)`. This discharges the precision hypothesis
of `mProjKSNTschirnhausP_nonvanishing_dyadic` for the bridge. -/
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

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

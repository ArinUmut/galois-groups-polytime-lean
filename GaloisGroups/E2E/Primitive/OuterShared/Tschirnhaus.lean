import GaloisGroups.E2E.Primitive.OuterShared.TschirnhausBase

/-!
# `MProjSLP` Tschirnhaus-Rounding & `K_eig` Ring-SLP Bridge

Re-exports the computable definitions, Lagrange interpolation, and SLP composition engine from
`OuterShared.TschirnhausBase`, and establishes the `M_proj` Ring-SLP bridge, `Ω`-invariance,
`O \ Ω`-anti-invariance, sequential rounding non-vanishing, explicit polynomial SLP measure
bounds, and `PolyB` `GProg` cost bound for `mProjTschirnhausP`.
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.Omega2fSLP

private lemma run_pure' {α : Type} (O : GOracle) (a : α) : (pure a : GProg α).run O = a := rfl

private lemma mem_le_foldr_max {l : List ℕ} {a k : ℕ} (ha : a ∈ l) : a ≤ l.foldr max k := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private lemma foldr_max_le_of {l : List ℕ} {k B : ℕ} (hk : k ≤ B) (hl : ∀ a ∈ l, a ≤ B) :
    l.foldr max k ≤ B := by
  induction l with
  | nil => exact hk
  | cons a l ih => exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))

/-! ## Section 4: `M_proj` Ring-SLP Bridge (`eval`, `invariant`, `antiinvariant`) -/

section MProjRingBridge

def mProjB1Mat {K : Type*} [CommRing K] (D S : ℕ) (B₁ : List (List ℤ)) : Matrix (Fin D) (Fin S) K :=
  fun i s => ((B₁.getD i.1 []).getD s.1 0 : K)

def mProjWθMat {K : Type*} [CommRing K] (r d₀ S : ℕ) (Wθ : List (List (List ℤ))) (α : K) : Matrix (Fin d₀) (Fin S) K :=
  fun a s => ∑ m : Fin r, (((Wθ.getD a.1 []).getD s.1 []).getD m.1 0 : K) * α ^ m.1

def mProjVSMat {K : Type*} [CommRing K] (dS S : ℕ) (VS : List (List ℤ)) : Matrix (Fin dS) (Fin S) K :=
  fun b s => ((VS.getD b.1 []).getD s.1 0 : K)

theorem mProjRingEntries_dims (r S : ℕ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) :
    (mProjRingEntries r S B₁ Wθ VS).length = B₁.length ∧
    (∀ row ∈ mProjRingEntries r S B₁ Wθ VS, row.length = Wθ.length + VS.length) ∧
    (∀ row ∈ mProjRingEntries r S B₁ Wθ VS, ∀ e ∈ row, e.length = r) ∧
    (∀ row ∈ mProjRingEntries r S B₁ Wθ VS, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length = S) := by
  unfold mProjRingEntries; refine ⟨by simp, ?_, ?_, ?_⟩
  · intro row hr; rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; simp
  · intro row hr e he; rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; rcases List.mem_map.1 he with ⟨_, _, rfl⟩; simp
  · intro row hr e he lin hlin; rcases List.mem_map.1 hr with ⟨_, _, rfl⟩; rcases List.mem_map.1 he with ⟨_, _, rfl⟩; rcases List.mem_map.1 hlin with ⟨_, _, rfl⟩; simp

/-- Exact correspondence between `OuterShared.ringLinearMatrix` on `mProjRingEntries` and `MProjSLP.mProjMatrix`. -/
theorem ringLinearMatrix_mProjRingEntries {K : Type*} [CommRing K] {r d₀ dS S : ℕ} (hr : 1 ≤ r)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (z : Fin S → K) (α : K) :
    ringLinearMatrix (D := d₀ + dS) r (mProjRingEntries r S B₁ Wθ VS) z α =
      mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat r d₀ S Wθ α) (mProjVSMat dS S VS) z := by
  ext i j; unfold ringLinearMatrix mProjMatrix
  have hi : i.1 < B₁.length := by rw [hB₁]; exact i.2
  have hr0 : r ≠ 0 := by omega
  set vsRing := VS.map fun row => row.map fun c => if r = 0 then [] else c :: List.replicate (r - 1) 0
  set R := Wθ ++ vsRing
  have hj : j.1 < R.length := by simp only [R, vsRing, List.length_append, List.length_map, hWθ, hVS]; exact j.2
  have hentry : ∀ m : Fin r,
      evalLinearForm ((((mProjRingEntries r S B₁ Wθ VS).getD i.1 []).getD j.1 []).getD m.1 (0, [])) z =
      ∑ s : Fin S, ((B₁.getD i.1 []).getD s.1 0 : K) * (((R.getD j.1 []).getD s.1 []).getD m.1 0 : K) * z s := fun m => by
    have hrow : (mProjRingEntries r S B₁ Wθ VS).getD i.1 [] = R.map fun rowR => (List.range r).map fun k =>
        (0, (List.finRange S).map fun s => ((B₁.getD i.1 []).getD s.1 0 * (rowR.getD s.1 []).getD k 0, s)) := by
      unfold mProjRingEntries; dsimp only; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, ← List.getD_eq_getElem B₁ [] hi]
    have hcell : ((mProjRingEntries r S B₁ Wθ VS).getD i.1 []).getD j.1 [] = (List.range r).map fun k =>
        (0, (List.finRange S).map fun s => ((B₁.getD i.1 []).getD s.1 0 * ((R.getD j.1 []).getD s.1 []).getD k 0, s)) := by
      rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, ← List.getD_eq_getElem R [] hj]
    rw [hcell, List.getD_eq_getElem _ _ (by simp [m.2]), List.getElem_map, List.getElem_range]
    unfold evalLinearForm; dsimp only; rw [Int.cast_zero, zero_add, List.map_map, ← Fin.sum_univ_def]
    exact Finset.sum_congr rfl fun _ _ => by simp [Int.cast_mul]
  rw [Finset.sum_congr rfl fun m _ => by rw [hentry m]]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s (fun _ _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ s) h)]; simp only [↓reduceIte, mProjB1Mat]
  have hcol : (∑ m : Fin r, (((R.getD j.1 []).getD s.1 []).getD m.1 0 : K) * α ^ m.1) =
      (Matrix.fromCols (mProjWθMat r d₀ S Wθ α)ᵀ (mProjVSMat dS S VS)ᵀ) s (finSumFinEquiv.symm j) := by
    rcases hsym : finSumFinEquiv.symm j with a | b
    · have hj_eq : j.1 = a.1 := by
        have h := congrArg finSumFinEquiv hsym; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at h
        simpa [Fin.val_castAdd] using congrArg Fin.val h
      simp only [Matrix.fromCols_apply_inl, Matrix.transpose_apply, mProjWθMat]
      exact Finset.sum_congr rfl fun _ _ => by rw [List.getD_append _ _ _ _ (by rw [hWθ, hj_eq]; exact a.2), hj_eq]
    · have hj_eq : j.1 = d₀ + b.1 := by
        have h := congrArg finSumFinEquiv hsym; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at h
        simpa [Fin.val_natAdd] using congrArg Fin.val h
      have hb : b.1 < VS.length := by rw [hVS]; exact b.2
      have hvs_e : (R.getD j.1 []).getD s.1 [] =
          if s.1 < (VS.getD b.1 []).length then ((VS.getD b.1 []).getD s.1 0) :: List.replicate (r - 1) 0 else [] := by
        rw [List.getD_append_right _ _ _ _ (by rw [hWθ, hj_eq]; omega), hWθ, hj_eq, Nat.add_sub_cancel_left]
        have hrowV : vsRing.getD b.1 [] = (VS.getD b.1 []).map fun c => if r = 0 then [] else c :: List.replicate (r - 1) 0 := by
          dsimp only [vsRing]
          rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, ← List.getD_eq_getElem VS [] hb]
        rw [hrowV]; by_cases hlt : s.1 < (VS.getD b.1 []).length
        · simp only [hlt, ↓reduceIte]; rw [List.getD_eq_getElem _ _ (by simp only [List.length_map]; exact hlt), List.getElem_map, ← List.getD_eq_getElem _ 0 hlt]; simp [hr0]
        · simp only [hlt, ↓reduceIte]; rw [List.getD_eq_default _ _ (by simp only [List.length_map]; omega)]
      simp only [Matrix.fromCols_apply_inr, Matrix.transpose_apply, mProjVSMat]
      rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
      · simp only [pow_zero, mul_one, hvs_e]; split_ifs with hlt; rfl; rw [List.getD_eq_default (VS.getD b.1 []) 0 (by omega)]; simp
      · intro m _ hm; rw [hvs_e]; split_ifs with hlt
        · cases hm1 : m.1 with
          | zero => exact absurd (Fin.ext hm1) hm
          | succ m' => rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate, Int.cast_zero, zero_mul]
        · simp
      · intro h0; exact absurd (Finset.mem_univ _) h0
  rw [← hcol, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Entry-bit-length bound for `ringEntryConstBits (mProjRingEntries ...)`. -/
theorem ringEntryConstBits_mProjRingEntries_le {r d₀ dS S M_c : ℕ}
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (hMc : 1 ≤ M_c)
    (hB₁_b : ∀ row ∈ B₁, ∀ a ∈ row, bitLen a ≤ M_c)
    (hWθ_b : ∀ row ∈ Wθ, ∀ e ∈ row, ∀ a ∈ e, bitLen a ≤ M_c)
    (hVS_b : ∀ row ∈ VS, ∀ a ∈ row, bitLen a ≤ M_c) :
    ringEntryConstBits (mProjRingEntries r S B₁ Wθ VS) ≤ (d₀ + dS) ^ 2 * r * (1 + 2 * S * M_c) := by
  have hbm : ∀ a b : ℤ, bitLen (a * b) ≤ bitLen a + bitLen b := fun a b => by
    unfold bitLen; rw [Int.natAbs_mul]
    have := Nat.size_le.2 (by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a.natAbs) (Nat.lt_size_self b.natAbs)); omega
  have hbg : ∀ (l : List ℤ) (k : ℕ), (∀ a ∈ l, bitLen a ≤ M_c) → bitLen (l.getD k 0) ≤ M_c := fun l k hl => by
    by_cases hk : k < l.length
    · rw [List.getD_eq_getElem _ _ hk]; exact hl _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (by omega)]; exact (show bitLen 0 = 1 from rfl).le.trans hMc
  unfold ringEntryConstBits mProjRingEntries; dsimp only
  set vsRing := VS.map fun row => row.map fun c => if r = 0 then [] else c :: List.replicate (r - 1) 0
  set R := Wθ ++ vsRing
  have hRb : ∀ row ∈ R, ∀ e ∈ row, ∀ a ∈ e, bitLen a ≤ M_c := fun row hrow e he a ha => by
    rcases List.mem_append.1 hrow with hw | hv
    · exact hWθ_b row hw e he a ha
    · rcases List.mem_map.1 hv with ⟨rowV, hrowV, rfl⟩; rcases List.mem_map.1 he with ⟨c, hc, rfl⟩
      split_ifs at ha; · simp at ha
      · rcases List.mem_cons.1 ha with hEq | hrep; rw [hEq]; exact hVS_b rowV hrowV c hc
        rw [List.eq_of_mem_replicate hrep]; exact (show bitLen 0 = 1 from rfl).le.trans hMc
  have hRl : R.length = d₀ + dS := by simp [R, vsRing, hWθ, hVS]
  rw [List.map_map]
  refine (SExpr.sum_map_le B₁ _ ((d₀ + dS) * (r * (1 + 2 * S * M_c))) fun rowB hrowB => ?_).trans (by rw [hB₁]; ring_nf; exact le_rfl)
  dsimp only [Function.comp_def]; rw [List.map_map, ← hRl]
  refine SExpr.sum_map_le R _ _ fun rowR hrowR => ?_
  dsimp only [Function.comp_def]; rw [List.map_map]
  refine (SExpr.sum_map_le (List.range r) _ (1 + 2 * S * M_c) fun m _ => ?_).trans (by rw [List.length_range])
  dsimp only [Function.comp_def]; rw [SExpr.bitLen_zero, List.map_map]
  refine Nat.add_le_add_left ((SExpr.sum_map_le (List.finRange S) _ (2 * M_c) fun s _ => by
    dsimp only [Function.comp_def]; have hb1 := hbg rowB s.1 (hB₁_b rowB hrowB)
    have hb2 : bitLen ((rowR.getD s.1 []).getD m 0) ≤ M_c := by
      by_cases hs : s.1 < rowR.length
      · rw [List.getD_eq_getElem _ _ hs]; exact hbg _ m (hRb rowR hrowR _ (List.getElem_mem hs))
      · rw [List.getD_eq_default rowR [] (by omega), List.getD_nil]; exact (show bitLen 0 = 1 from rfl).le.trans hMc
    exact (hbm _ _).trans (by omega)).trans (by simp; ring_nf; exact le_rfl)) 1

/-- Every component `G` of `ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ...)` is homogeneous
of degree `d₀ + dS`, so substituting degree-`≤ 1` univariate polynomials gives `natDegree ≤ d₀ + dS`. -/
theorem mProjBaseSLPs_homogeneous {d₀ dS S : ℕ} (ψ : List ℤ) (hψ : 1 ≤ ψ.length)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1)) :
    ∀ G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS),
      ∀ f : Fin S → ℂ[X], (∀ s, (f s).natDegree ≤ 1) → (G.eval f).natDegree ≤ d₀ + dS := by
  set Gs := ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS)
  obtain ⟨hrows, hcols, hel, _⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ (mProjRingEntries ψ.length S B₁ Wθ VS)
    (by rw [hrows, hB₁]) (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel α hα
  intro G hG f hf
  have hhom : ∀ (c : ℤ) (x : Fin S → ℤ), G.eval (fun s => c * x s) = c ^ (d₀ + dS) * G.eval x := by
    intro c x; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hG
    have hsum1 := hev.2 (fun s => ((c * x s : ℤ) : ℂ)); have hsum2 := hev.2 (fun s => (x s : ℂ))
    rw [ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁ hWθ hVS] at hsum1 hsum2
    have hmul : (mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α)
        (mProjVSMat dS S VS) (fun s => ((c * x s : ℤ) : ℂ))).det =
        (c : ℂ) ^ (d₀ + dS) * (mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α)
          (mProjVSMat dS S VS) (fun s => (x s : ℂ))).det := by
      simpa only [Int.cast_mul] using mProjMatrix_det_homog_deg (K := ℂ)
        (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α) (mProjVSMat dS S VS) (c : ℂ) (fun s => (x s : ℂ))
    rw [hmul, ← hsum2, Finset.mul_sum] at hsum1
    have hcast : ∀ (y : Fin S → ℤ) (k : Fin ψ.length), (Gs.getD k.1 ⟨[]⟩).eval (fun s => (y s : ℂ)) = (((Gs.getD k.1 ⟨[]⟩).eval y : ℤ) : ℂ) :=
      fun y k => by change (Gs.getD k.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ y) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
    have hlin0 : ∑ k : Fin ψ.length, ((((Gs.getD k.1 ⟨[]⟩).eval (fun s => c * x s) : ℤ) : ℚ) -
        ((c ^ (d₀ + dS) * (Gs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℚ)) • α ^ k.1 = 0 := by
      have hterm : ∀ k : Fin ψ.length, ((((Gs.getD k.1 ⟨[]⟩).eval (fun s => c * x s) : ℤ) : ℚ) -
          ((c ^ (d₀ + dS) * (Gs.getD k.1 ⟨[]⟩).eval x : ℤ) : ℚ)) • α ^ k.1 =
          ((Gs.getD k.1 ⟨[]⟩).eval (fun s => ((c * x s : ℤ) : ℂ))) * α ^ k.1 -
          (c : ℂ) ^ (d₀ + dS) * (((Gs.getD k.1 ⟨[]⟩).eval (fun s => (x s : ℂ))) * α ^ k.1) := fun k => by
        rw [Algebra.smul_def, eq_ratCast, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast,
          Int.cast_mul, Int.cast_pow, hcast (fun s => c * x s) k, hcast x k]; ring
      simp_rw [hterm]; rw [Finset.sum_sub_distrib, sub_eq_zero]; exact hsum1
    have hcoeff := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin _ hlin0 ⟨j, hev.1 ▸ hj⟩)
    have hz : (Gs.getD j ⟨[]⟩).eval (fun s => c * x s) = c ^ (d₀ + dS) * (Gs.getD j ⟨[]⟩).eval x := Int.cast_injective hcoeff
    rwa [List.getD_eq_getElem Gs ⟨[]⟩ hj] at hz
  set P := G.toMvPolynomial
  have hsupp : ∀ d ∈ P.support, d.sum (fun _ e => e) = d₀ + dS := fun d0 hd0 => by
    by_contra hne; set k := d0.sum (fun _ e => e)
    let Pk : MvPolynomial (Fin S) ℤ := ∑ d ∈ P.support.filter (fun d => d.sum (fun _ e => e) = k), MvPolynomial.monomial d (P.coeff d)
    have hPk0 : Pk = 0 := mvPolynomial_eq_of_eval_int_eq Pk 0 fun x => by
      let Rx : ℤ[X] := ∑ d ∈ P.support, Polynomial.C (P.coeff d * ∏ s : Fin S, x s ^ d s) * Polynomial.X ^ (d.sum fun _ e => e)
      have hRx : Rx = Polynomial.C (MvPolynomial.eval x P) * Polynomial.X ^ (d₀ + dS) := Polynomial.funext fun c => by
        change (Polynomial.evalRingHom c) Rx = (Polynomial.evalRingHom c) _
        simp only [Rx, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : ∑ d ∈ P.support, P.coeff d * (∏ s : Fin S, x s ^ d s) * c ^ (d.sum fun _ e => e) = MvPolynomial.eval (fun s => c * x s) P := by
          rw [MvPolynomial.eval_eq']; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]
          simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
        rw [h1, SLP.eval_toMvPolynomial, hhom c x, ← SLP.eval_toMvPolynomial]; ring
      have hc0 : Rx.coeff k = 0 := by rw [hRx, Polynomial.coeff_C_mul_X_pow]; simp [hne]
      have hRx_coeff : Rx.coeff k = ∑ d ∈ P.support, (Polynomial.C (P.coeff d * ∏ s : Fin S, x s ^ d s) * Polynomial.X ^ (d.sum fun _ e => e)).coeff k := by
        dsimp only [Rx]; exact map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [map_zero, ← hc0, hRx_coeff]
      simp only [Pk, map_sum, MvPolynomial.eval_monomial, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
      by_cases hdk : d.sum (fun _ e => e) = k
      · simp [hdk]
      · simp [hdk, Ne.symm hdk]
    have hcd : Pk.coeff d0 = P.coeff d0 := by
      simp [Pk, MvPolynomial.coeff_monomial, hd0, k]
    rw [hPk0, AddMonoidAlgebra.coeff_zero] at hcd; exact (MvPolynomial.mem_support_iff.1 hd0) hcd.symm
  rw [← SLP.aeval_toMvPolynomial]; change (MvPolynomial.aeval f P).natDegree ≤ d₀ + dS
  have hasum : MvPolynomial.aeval f P = ∑ d ∈ P.support, Polynomial.C (P.coeff d : ℂ) * ∏ s : Fin S, f s ^ d s := by
    conv_lhs => rw [P.as_sum]; simp only [map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]; rfl
  rw [hasum]; refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le _).2 ⟨Nat.zero_le _, fun d hd => ?_⟩)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  calc ∑ s : Fin S, (f s ^ d s).natDegree ≤ ∑ s : Fin S, d s * (f s).natDegree := Finset.sum_le_sum fun _ _ => Polynomial.natDegree_pow_le
    _ ≤ ∑ s : Fin S, d s := Finset.sum_le_sum fun s _ => by have := hf s; nlinarith
    _ = d.sum (fun _ e => e) := (Finsupp.sum_of_support_subset d (Finset.subset_univ _) (fun _ e => e) (fun _ _ => rfl)).symm
    _ = d₀ + dS := hsupp d hd

private lemma vandermondeSeqRoundP_length_bounds {S : ℕ} (O : GOracle) (P : SLP (S + S)) (D prec : ℕ)
    (cInit yApprox : List (ℚ × ℚ)) :
    let t := (vandermondeSeqRoundP P D prec cInit yApprox).run O
    t.length = S ∧ ∀ c ∈ t, 0 ≤ c ∧ c ≤ (D : ℤ) := by
  unfold vandermondeSeqRoundP; simp only [Prog.run_bind, run_pure']
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  have hfold : ∀ (ls : List (Fin S)) (acc : List (ℚ × ℚ) × List ℤ), (∀ c ∈ acc.2, 0 ≤ c ∧ c ≤ (D : ℤ)) →
      let r := (ls.foldlM (fun (acc : List (ℚ × ℚ) × List ℤ) (j : Fin S) => do
        stepsP (S + D + 1)
        let vals ← vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)
        let bestT := min (argmaxSqNorm vals) D; pure (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)])) acc).run O
      r.2.length = acc.2.length + ls.length ∧ ∀ c ∈ r.2, 0 ≤ c ∧ c ≤ (D : ℤ) := by
    intro ls; induction ls with
    | nil => intro acc h; exact ⟨by simp, h⟩
    | cons j ls ih =>
      intro acc h; rw [List.foldlM_cons, Prog.run_bind]; simp only [Prog.run_bind, run_pure']
      set vals := (vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)).run O
      set bestT : ℕ := min (argmaxSqNorm vals) D
      have hnext : ∀ c ∈ acc.2 ++ [(bestT : ℤ)], 0 ≤ c ∧ c ≤ (D : ℤ) := fun c hc => by
        rcases List.mem_append.1 hc with hc | hc; exact h c hc
        rw [List.mem_singleton.1 hc]; exact ⟨Int.natCast_nonneg bestT, Int.ofNat_le.2 (min_le_right _ _)⟩
      have hrec := ih (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)]) hnext
      exact ⟨by rw [hrec.1]; simp; omega, hrec.2⟩
  simpa using hfold (List.finRange S) (((List.range S).map fun k => cInit.getD k (0, 0)), []) (by simp)

private lemma mProjTschirnhausP_run_snd {n d₀ dS S : ℕ} (O : GOracle)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) :
    ((mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O).2 =
      composeTschirnhausSLPs S pts ((mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O).1
        (ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS)) := by
  unfold mProjTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, run_pure']

/-- **Exact semantic evaluation of `mProjTschirnhausP`**:
`∑_{j < r} F_j(x) α^j = det M_proj(h_t(y(x)))` over every commutative ring `K`. -/
theorem mProjTschirnhausP_eval {n d₀ dS S : ℕ} {K : Type*} [CommRing K] (O : GOracle)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ)
    (α : K) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    let res := (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O
    res.1.length = S ∧ res.2.length = ψ.length ∧
    ∀ x : Fin n → K, ∑ j : Fin ψ.length, ((res.2.getD j.1 ⟨[]⟩).eval x) * α ^ j.1 =
      (mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α) (mProjVSMat dS S VS)
        (fun s => ∑ k : Fin S, (res.1.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1)).det := by
  intro res; obtain ⟨hrows, hcols, hel, _⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := K) ψ hψ (mProjRingEntries ψ.length S B₁ Wθ VS)
    (by rw [hrows, hB₁]) (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel α hα
  set Gs := ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS)
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := mProjTschirnhausP_run_snd O ψ B₁ Wθ VS pts z₀ yApprox prec
  have ht_len : res.1.length = S := by
    unfold res mProjTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, run_pure']
    exact (vandermondeSeqRoundP_length_bounds O _ (d₀ + dS) prec _ _).1
  refine ⟨ht_len, by rw [hres2, (composeTschirnhausSLPs_measure_le S pts res.1 Gs).1, hev.1], fun x => ?_⟩
  rw [hres2]
  have hterm : ∀ j : Fin ψ.length, ((composeTschirnhausSLPs S pts res.1 Gs).getD j.1 ⟨[]⟩).eval x =
      (Gs.getD j.1 ⟨[]⟩).eval (fun s : Fin S => ∑ k : Fin S, (res.1.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1) := fun j => by
    rw [composeTschirnhausSLPs_eval S pts res.1 Gs x j.1 (hev.1.symm ▸ j.2)]; congr 1; funext s
    exact Fintype.sum_equiv (finCongr ht_len) _ _ fun _ => by simp
  simp_rw [hterm]; rw [hev.2, ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁ hWθ hVS]

private lemma composeTschirnhausSLPs_perm_action {n S : ℕ} {K : Type*} [CommRing K]
    (pts : List (SLP n)) (t : List ℤ) (Gs : List (SLP S))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin S)) (sgn : ℤ)
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (hbase : ∀ G ∈ Gs, ∀ z : Fin S → K, G.eval (fun s => z (π_S s)) = (sgn : K) * G.eval z) :
    ∀ F ∈ composeTschirnhausSLPs S pts t Gs, ∀ x : Fin n → K, F.eval (fun i => x (π_n i)) = (sgn : K) * F.eval x := by
  have hpts_R : ∀ (s : Fin S) (x : Fin n → K), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x := fun s x => by
    have hpoly : ((pts.getD s.1 ⟨[]⟩).relabel π_n).toMvPolynomial = (pts.getD (π_S s).1 ⟨[]⟩).toMvPolynomial :=
      mvPolynomial_eq_of_eval_int_eq _ _ fun y => by rw [SLP.eval_toMvPolynomial, SLP.eval_toMvPolynomial, SLP.eval_relabel]; exact hpts_eqv s y
    change (pts.getD s.1 ⟨[]⟩).eval (x ∘ π_n) = _; rw [← SLP.eval_relabel, ← SLP.aeval_toMvPolynomial, hpoly, SLP.aeval_toMvPolynomial]
  intro F hF x; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF
  have hj' : j < Gs.length := (composeTschirnhausSLPs_measure_le S pts t Gs).1 ▸ hj
  rw [← List.getD_eq_getElem _ ⟨[]⟩ hj, composeTschirnhausSLPs_eval S pts t Gs _ j hj', composeTschirnhausSLPs_eval S pts t Gs x j hj']
  set z : Fin S → K := fun s' => ∑ k : Fin t.length, (t.getD k.1 0 : K) * ((pts.getD s'.1 ⟨[]⟩).eval x) ^ k.1
  have harg : (fun s : Fin S => ∑ k : Fin t.length, (t.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i))) ^ k.1) =
      fun s => z (π_S s) := funext fun s => by simp only [hpts_R s x, z]
  rw [harg]; exact hbase (Gs.getD j ⟨[]⟩) (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj') z

/-- **`Ω`-invariance of every component SLP `F ∈ res.2`** produced by `mProjTschirnhausP`. -/
theorem mProjTschirnhausP_invariant {n d₀ dS S : ℕ} (O : GOracle)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁_len : B₁.length = d₀ + dS) (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin S))
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) = (L * mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ a t, mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α a (π_S⁻¹ t) = (Q * mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α) a t)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) dS S VS b (π_S⁻¹ t) = (R * mProjVSMat (K := ℂ) dS S VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    ∀ F ∈ (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x := by
  obtain ⟨hrows, hcols, hel, _⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  have hbase := ringSLPBerkowitzDet_invariant ψ hψ (mProjRingEntries ψ.length S B₁ Wθ VS)
    (by rw [hrows, hB₁_len]) (fun row hr => by rw [hcols row hr, hWθ_len, hVS_len]) hel α hα hlin π_S fun z => by
      rw [ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len,
        ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len]
      exact mProjMatrix_det_invariance _ _ _ (fun s => (z s : ℂ)) π_S L Q R hB₁ hWθ hVS hS_even hQ_one
  intro F hF K _ x; rw [mProjTschirnhausP_run_snd] at hF
  simpa using composeTschirnhausSLPs_perm_action (K := K) pts _ _ π_n π_S 1 hpts_eqv
    (fun G hG z => by simpa using hbase G hG K z) F hF x

/-- **`O \ Ω`-anti-invariance of every component SLP `F ∈ res.2`** produced by `mProjTschirnhausP`. -/
theorem mProjTschirnhausP_antiinvariant {n d₀ dS S : ℕ} (O : GOracle)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁_len : B₁.length = d₀ + dS) (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (π_n : Perm (Fin n)) (π_S : Perm (Fin S))
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) = (L * mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ a t, mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α a (π_S⁻¹ t) = (Q * mProjWθMat (K := ℂ) ψ.length d₀ S Wθ α) a t)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) dS S VS b (π_S⁻¹ t) = (R * mProjVSMat (K := ℂ) dS S VS) b t)
    (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    ∀ F ∈ (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2,
      ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x := by
  obtain ⟨hrows, hcols, hel, _⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  have hbase := ringSLPBerkowitzDet_antiinvariant ψ hψ (mProjRingEntries ψ.length S B₁ Wθ VS)
    (by rw [hrows, hB₁_len]) (fun row hr => by rw [hcols row hr, hWθ_len, hVS_len]) hel α hα hlin π_S fun z => by
      rw [ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len,
        ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len]
      exact mProjMatrix_det_antiinvariance _ _ _ (fun s => (z s : ℂ)) π_S L Q R hB₁ hWθ hVS hS_even hQ_neg
  intro F hF K _ x; rw [mProjTschirnhausP_run_snd] at hF
  simpa using composeTschirnhausSLPs_perm_action (K := K) pts _ _ π_n π_S (-1) hpts_eqv
    (fun G hG z => by simpa using hbase G hG K z) F hF x

end MProjRingBridge

/-! ## Section 5: Sequential Rounding Non-Vanishing, Measure Bounds, and `PolyB` Cost -/

section NonVanishingAndCost

private lemma argmaxSqNorm_spec (vals : List (ℤ × ℤ)) (hne : 0 < vals.length) :
    let idx := argmaxSqNorm vals
    idx < vals.length ∧ ∀ k < vals.length,
      let p := vals.getD k (0, 0); let b := vals.getD idx (0, 0)
      p.1 * p.1 + p.2 * p.2 ≤ b.1 * b.1 + b.2 * b.2 := by
  have hgo : ∀ (l : List (ℤ × ℤ)) (off bestIdx : ℕ) (bestSq : ℤ), bestIdx < off →
      bestSq = (vals.getD bestIdx (0, 0)).1 * (vals.getD bestIdx (0, 0)).1 + (vals.getD bestIdx (0, 0)).2 * (vals.getD bestIdx (0, 0)).2 →
      (∀ k < off, (vals.getD k (0, 0)).1 * (vals.getD k (0, 0)).1 + (vals.getD k (0, 0)).2 * (vals.getD k (0, 0)).2 ≤ bestSq) →
      off + l.length = vals.length → (∀ k < l.length, l.getD k (0, 0) = vals.getD (off + k) (0, 0)) →
      let idx := argmaxSqNormGo l off bestIdx bestSq
      idx < vals.length ∧ ∀ k < vals.length,
        (vals.getD k (0, 0)).1 * (vals.getD k (0, 0)).1 + (vals.getD k (0, 0)).2 * (vals.getD k (0, 0)).2 ≤
        (vals.getD idx (0, 0)).1 * (vals.getD idx (0, 0)).1 + (vals.getD idx (0, 0)).2 * (vals.getD idx (0, 0)).2 := by
    intro l; induction l with
    | nil =>
      intro off bestIdx bestSq hbi hbest hall hlen _; simp only [List.length_nil, add_zero] at hlen; dsimp only [argmaxSqNormGo]
      exact ⟨by omega, fun k hk => by rw [← hbest]; exact hall k (by omega)⟩
    | cons a l ih =>
      intro off bestIdx bestSq hbi hbest hall hlen halign; simp only [argmaxSqNormGo]
      have ha : a = vals.getD off (0, 0) := by simpa using halign 0 (by simp)
      have halign' : ∀ k < l.length, l.getD k (0, 0) = vals.getD (off + 1 + k) (0, 0) := fun k hk => by
        simpa [show off + (k + 1) = off + 1 + k by omega] using halign (k + 1) (by simp; omega)
      split_ifs with hlt
      · exact ih (off + 1) off (a.1 * a.1 + a.2 * a.2) (by omega) (by rw [ha])
          (fun k hk => by rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl; exact (hall k hk').trans hlt.le; rw [← ha])
          (by simp only [List.length_cons] at hlen; omega) halign'
      · exact ih (off + 1) bestIdx bestSq (by omega) hbest
          (fun k hk => by rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl; exact hall k hk'; rw [← ha]; linarith)
          (by simp only [List.length_cons] at hlen; omega) halign'
  cases hvals : vals with
  | nil => simp [hvals] at hne
  | cons v0 rest =>
    have hv0 : (-1 : ℤ) < v0.1 * v0.1 + v0.2 * v0.2 := by linarith [mul_self_nonneg v0.1, mul_self_nonneg v0.2]
    have hg := hgo rest 1 0 (v0.1 * v0.1 + v0.2 * v0.2) (by omega) (by simp [hvals])
      (fun k hk => by rw [show k = 0 by omega, hvals]; simp)
      (by simp only [hvals, List.length_cons]; omega) (fun k hk => by simp [hvals, show 1 + k = k + 1 by omega])
    simp only [argmaxSqNorm, argmaxSqNormGo, hv0, ↓reduceIte]; simpa [hvals] using hg

private lemma norm_le_of_sq_le {prec : ℕ} {p q : ℤ × ℤ} (h : p.1 * p.1 + p.2 * p.2 ≤ q.1 * q.1 + q.2 * q.2) :
    ‖toC ((p.1 : ℚ) / (2 : ℚ) ^ prec, (p.2 : ℚ) / (2 : ℚ) ^ prec)‖ ≤
      ‖toC ((q.1 : ℚ) / (2 : ℚ) ^ prec, (q.2 : ℚ) / (2 : ℚ) ^ prec)‖ := by
  have hsq : ‖toC ((p.1 : ℚ) / (2 : ℚ) ^ prec, (p.2 : ℚ) / (2 : ℚ) ^ prec)‖ ^ 2 ≤
      ‖toC ((q.1 : ℚ) / (2 : ℚ) ^ prec, (q.2 : ℚ) / (2 : ℚ) ^ prec)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [toC, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    have hR : ((p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2) ≤ ((q.1 : ℝ) * q.1 + (q.2 : ℝ) * q.2) := by exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right hR (show (0 : ℝ) ≤ ((2 : ℝ) ^ prec) ^ 2 by positivity)
    linarith [show ((p.1 : ℝ) / (2 : ℝ) ^ prec) * ((p.1 : ℝ) / (2 : ℝ) ^ prec) + ((p.2 : ℝ) / (2 : ℝ) ^ prec) * ((p.2 : ℝ) / (2 : ℝ) ^ prec) =
        ((p.1 : ℝ) * p.1 + (p.2 : ℝ) * p.2) / ((2 : ℝ) ^ prec) ^ 2 by ring,
      show ((q.1 : ℝ) / (2 : ℝ) ^ prec) * ((q.1 : ℝ) / (2 : ℝ) ^ prec) + ((q.2 : ℝ) / (2 : ℝ) ^ prec) * ((q.2 : ℝ) / (2 : ℝ) ^ prec) =
        ((q.1 : ℝ) * q.1 + (q.2 : ℝ) * q.2) / ((2 : ℝ) ^ prec) ^ 2 by ring]
  nlinarith [norm_nonneg (toC ((p.1 : ℚ) / (2 : ℚ) ^ prec, (p.2 : ℚ) / (2 : ℚ) ^ prec)),
    norm_nonneg (toC ((q.1 : ℚ) / (2 : ℚ) ^ prec, (q.2 : ℚ) / (2 : ℚ) ^ prec))]

/-- **Sequential Vandermonde rounding quantitative non-vanishing theorem**. -/
theorem vandermondeSeqRoundP_nonvanishing {O : GOracle} (hO : Level0Spec O) {S : ℕ}
    (P : SLP (S + S)) (D prec : ℕ) (cInit yApprox : List (ℚ × ℚ)) {M δ₀ : ℝ} (hM : 1 ≤ M) (hδ₀ : 0 < δ₀)
    (hc_norm : ∀ k : Fin S, ‖toC (cInit.getD k.1 (0, 0))‖ ≤ M)
    (hy_norm : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ M)
    (hdeg : ∀ (v : Fin S → ℂ) (j : Fin S),
      (P.eval (Fin.append (Function.update (Polynomial.C ∘ v) j Polynomial.X)
        (Polynomial.C ∘ fun s : Fin S => toC (yApprox.getD s.1 (0, 0))))).natDegree ≤ D)
    (hinit : δ₀ ≤ ‖P.eval (Fin.append (fun k : Fin S => toC (cInit.getD k.1 (0, 0)))
      (fun s : Fin S => toC (yApprox.getD s.1 (0, 0))))‖)
    (hprec : let R := max M (D : ℝ); let Λ := (D + 1 : ℝ) * (M + (D : ℝ)) ^ D
      (4 * (2 ^ (P.size + 1) * R) ^ P.deg) ^ P.depth * (2 : ℝ) ^ (-(prec : ℤ)) ≤ min 1 (δ₀ / (4 * (2 * Λ) ^ S))) :
    let t := (vandermondeSeqRoundP P D prec cInit yApprox).run O; let Λ := (D + 1 : ℝ) * (M + (D : ℝ)) ^ D
    t.length = S ∧ (∀ c ∈ t, 0 ≤ c ∧ c ≤ (D : ℤ)) ∧
    δ₀ / (2 * Λ) ^ S ≤ ‖P.eval (Fin.append (fun k : Fin S => (t.getD k.1 0 : ℂ))
      (fun s : Fin S => toC (yApprox.getD s.1 (0, 0))))‖ := by
  set R : ℝ := max M (D : ℝ); set Λ : ℝ := (D + 1 : ℝ) * (M + (D : ℝ)) ^ D
  set err : ℝ := (4 * (2 ^ (P.size + 1) * R) ^ P.deg) ^ P.depth * (2 : ℝ) ^ (-(prec : ℤ))
  set yTilde : Fin S → ℂ := fun s => toC (yApprox.getD s.1 (0, 0))
  have hR1 : 1 ≤ R := hM.trans (le_max_left _ _)
  have hΛ1 : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ D + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
    have : (1 : ℝ) ≤ (M + (D : ℝ)) ^ D := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) D]); nlinarith
  set initBase := (List.range S).map fun k => cInit.getD k (0, 0)
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  set step : List (ℚ × ℚ) × List ℤ → Fin S → GProg (List (ℚ × ℚ) × List ℤ) := fun acc j => do
    stepsP (S + D + 1)
    let vals ← vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)
    let bestT := min (argmaxSqNorm vals) D; pure (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)])
  have hinit_get : ∀ i < S, initBase.getD i (0, 0) = cInit.getD i (0, 0) := fun i hi => by
    dsimp only [initBase]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hys_get : ∀ i < S, ysPad.getD i (0, 0) = yApprox.getD i (0, 0) := fun i hi => by
    dsimp only [ysPad]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hfold : ∀ k ≤ S, let res := (((List.finRange S).take k).foldlM step (initBase, [])).run O
      res.1.length = S ∧ res.2.length = k ∧
      (∀ i < k, res.1.getD i (0, 0) = ((res.2.getD i 0 : ℚ), 0) ∧ 0 ≤ res.2.getD i 0 ∧ res.2.getD i 0 ≤ (D : ℤ)) ∧
      (∀ i, k ≤ i → i < S → res.1.getD i (0, 0) = cInit.getD i (0, 0)) ∧
      δ₀ / (2 * Λ) ^ k ≤ ‖P.eval (Fin.append (fun i : Fin S => toC (res.1.getD i.1 (0, 0))) yTilde)‖ := by
    intro k hk; induction k with
    | zero =>
      simp only [List.take_zero, List.foldlM_nil, run_pure', pow_zero, div_one]
      refine ⟨by simp [initBase], rfl, fun _ h => by omega, fun i _ hi => hinit_get i hi, ?_⟩
      have heq0 : (fun i : Fin S => toC (initBase.getD i.1 (0, 0))) = fun i : Fin S => toC (cInit.getD i.1 (0, 0)) := funext fun i => congrArg toC (hinit_get i.1 i.2)
      rw [heq0]; exact hinit
    | succ k ih =>
      have hk_lt : k < S := hk; have ih_res := ih (Nat.le_of_succ_le hk)
      rw [show (List.finRange S).take (k + 1) = (List.finRange S).take k ++ [⟨k, hk_lt⟩] by
        rw [List.take_succ_eq_append_getElem (by simp [hk_lt])]; simp [List.getElem_finRange], List.foldlM_append, Prog.run_bind]
      generalize hcur_eq : (((List.finRange S).take k).foldlM step (initBase, [])).run O = pcur
      rcases pcur with ⟨curBase, curTs⟩; rw [hcur_eq] at ih_res; obtain ⟨hcb_len, hts_len, hpref, hsuff, hmag⟩ := ih_res
      rw [List.foldlM_cons, Prog.run_bind]; simp only [step, List.foldlM_nil, Prog.run_bind, run_pure']
      set j : Fin S := ⟨k, hk_lt⟩; set v_k : Fin S → ℂ := fun i => toC (curBase.getD i.1 (0, 0))
      set baseZero := curBase.set k (0, 0) ++ ysPad
      set vals := (vandermondeRoundStepP (S := S + S) P D prec baseZero (Fin.castAdd S j)).run O
      have hvs := vandermondeRoundStepP_eval hO P D prec baseZero (Fin.castAdd S j)
      have harg := argmaxSqNorm_spec vals (by rw [hvs.1]; omega)
      set bestT := argmaxSqNorm vals
      have hbest_le : bestT ≤ D := by have h1 : bestT < vals.length := harg.1; have h2 : vals.length = D + 1 := hvs.1; omega
      let valC : ℕ → ℂ := fun t => toC (((vals.getD t (0, 0)).1 : ℚ) / (2 : ℚ) ^ prec, ((vals.getD t (0, 0)).2 : ℚ) / (2 : ℚ) ^ prec)
      let Q : ℂ[X] := P.eval (Fin.append (Function.update (Polynomial.C ∘ v_k) j Polynomial.X) (Polynomial.C ∘ yTilde))
      have hQ_eval : ∀ z : ℂ, Q.eval z = P.eval (Fin.append (Function.update v_k j z) yTilde) := fun z => by
        have hmap := SLP.eval_map (Polynomial.evalRingHom z) P (Fin.append (Function.update (Polynomial.C ∘ v_k) j Polynomial.X) (Polynomial.C ∘ yTilde))
        change (Polynomial.evalRingHom z) Q = _ at hmap; rw [Polynomial.coe_evalRingHom] at hmap; rw [hmap]
        congr 1; funext i; refine Fin.addCases (fun a => ?_) (fun b => by simp only [Fin.append_right, Function.comp_apply, Polynomial.eval_C]) i
        by_cases h : a = j <;> simp [Function.update, h, Fin.append_left]
      have hvj_norm : ‖v_k j‖ ≤ M := by dsimp only [v_k, j]; rw [hsuff k le_rfl hk_lt]; exact hc_norm j
      obtain ⟨tStar, htStar_le, htStar_lb⟩ := poly_eval_le_max_on_grid Q D (hdeg v_k j) (v_k j) (M := M) hvj_norm
      have hyt_eq : ∀ t ≤ D, let yt : Fin (S + S) → ℚ × ℚ := fun s =>
            let b := baseZero.getD s.1 (0, 0); if s = Fin.castAdd S j then (b.1 + (t : ℚ), b.2) else b
          (fun i => toC (yt i)) = Fin.append (Function.update v_k j (t : ℂ)) yTilde ∧ (∀ i, ‖toC (yt i)‖ ≤ R) := fun t ht => by
        dsimp only
        have heq : (fun i : Fin (S + S) => toC (let b := baseZero.getD i.1 (0, 0); if i = Fin.castAdd S j then (b.1 + (t : ℚ), b.2) else b)) =
            Fin.append (Function.update v_k j (t : ℂ)) yTilde := funext fun i => Fin.addCases (fun a => by
          have hga : baseZero.getD a.1 (0, 0) = (curBase.set k (0, 0)).getD a.1 (0, 0) := List.getD_append _ _ _ _ (by simp [hcb_len, a.2])
          by_cases ha : a = j
          · subst ha; simp only [Fin.append_left, Fin.val_castAdd, ↓reduceIte, Function.update_self, hga]; dsimp only [j]
            rw [List.getD_eq_getElem _ _ (by simp [hcb_len, hk_lt]), List.getElem_set_self]; exact Complex.ext (by simp [toC]) (by simp [toC])
          · have hne : Fin.castAdd S a ≠ Fin.castAdd S j := fun h => ha (Fin.ext (by simpa using congrArg Fin.val h))
            simp only [Fin.append_left, Fin.val_castAdd, hne, ↓reduceIte, Function.update_of_ne ha, hga, v_k]
            rw [List.getD_eq_getElem _ _ (by simp [hcb_len, a.2]), List.getElem_set_ne (fun h => ha (Fin.ext h.symm)),
              ← List.getD_eq_getElem curBase (0, 0) (by rw [hcb_len]; exact a.2)])
          (fun b => by
            have hne : Fin.natAdd S b ≠ Fin.castAdd S j := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp only [hne, ↓reduceIte, Fin.append_right, yTilde]
            rw [List.getD_append_right _ _ _ _ (by simp [hcb_len]), List.length_set, hcb_len, Fin.val_natAdd, Nat.add_sub_cancel_left, hys_get b.1 b.2]) i
        refine ⟨heq, fun i => ?_⟩
        rw [congrFun heq i]
        refine Fin.addCases (fun a => ?_) (fun b => by simp only [Fin.append_right, yTilde]; exact (hy_norm b).trans (le_max_left _ _)) i
        by_cases ha : a = j
        · subst ha; simp only [Fin.append_left, Function.update_self, Complex.norm_natCast]; exact (Nat.cast_le.2 ht).trans (le_max_right _ _)
        · simp only [Fin.append_left, Function.update_of_ne ha, v_k]
          by_cases hak : a.1 < k
          · obtain ⟨heqa, hge0, hleD⟩ := hpref a.1 hak
            rw [heqa, show toC ((curTs.getD a.1 0 : ℚ), 0) = ((curTs.getD a.1 0 : ℤ) : ℂ) from Complex.ext (by simp [toC]) (by simp [toC]),
              Complex.norm_intCast, ← Int.cast_abs, abs_of_nonneg hge0]
            exact (by exact_mod_cast hleD : (curTs.getD a.1 0 : ℝ) ≤ (D : ℝ)).trans (le_max_right _ _)
          · rw [hsuff a.1 (by omega) a.2]; exact (hc_norm a).trans (le_max_left _ _)
      have herr_t : ∀ t ≤ D, ‖valC t - Q.eval (t : ℂ)‖ ≤ err := fun t ht => by
        dsimp only [valC, err]; rw [hvs.2 t ht, hQ_eval]; obtain ⟨heq, hnorm⟩ := hyt_eq t ht
        have h := SLP.norm_evalApprox_sub_eval_le_of_deg P (Fin.append (Function.update v_k j (t : ℂ)) yTilde)
          (fun s => let b := baseZero.getD s.1 (0, 0); if s = Fin.castAdd S j then (b.1 + (t : ℚ), b.2) else b)
          prec hR1 (fun i => by rw [← congrFun heq i]; exact hnorm i) le_rfl
          (fun i => by rw [congrFun heq i, sub_self, norm_zero]) (by simpa [zero_add] using hprec.trans (min_le_left _ _))
        simpa [zero_add] using h
      have hQ_best : δ₀ / (2 * Λ) ^ (k + 1) ≤ ‖Q.eval (bestT : ℂ)‖ := by
        have h1 := herr_t tStar htStar_le; have h2 := herr_t bestT hbest_le
        have hcmp : ‖valC tStar‖ ≤ ‖valC bestT‖ := norm_le_of_sq_le (prec := prec) (harg.2 tStar (by rw [hvs.1]; omega))
        have htri1 := norm_sub_norm_le (Q.eval (tStar : ℂ)) (valC tStar); rw [norm_sub_rev] at htri1
        have htri2 := norm_sub_norm_le (valC bestT) (Q.eval (bestT : ℂ))
        have htStar_ge : 2 * (δ₀ / (2 * Λ) ^ (k + 1)) ≤ ‖Q.eval (tStar : ℂ)‖ := by
          have hstep1 : δ₀ / (2 * Λ) ^ k ≤ Λ * ‖Q.eval (tStar : ℂ)‖ := hmag.trans (by rw [← Function.update_eq_self j v_k, ← hQ_eval]; exact htStar_lb)
          have hdiv : (δ₀ / (2 * Λ) ^ k) / Λ ≤ ‖Q.eval (tStar : ℂ)‖ := (div_le_iff₀ (by linarith)).2 (by linarith)
          rw [pow_succ]
          have hfrac : 2 * (δ₀ / ((2 * Λ) ^ k * (2 * Λ))) = (δ₀ / (2 * Λ) ^ k) / Λ := by
            rw [div_div, mul_div_assoc', show (2 * Λ) ^ k * (2 * Λ) = 2 * ((2 * Λ) ^ k * Λ) by ring, mul_div_mul_left _ _ two_ne_zero]
          linarith
        have herr2 : 2 * err ≤ δ₀ / (2 * Λ) ^ (k + 1) := by
          have hinv := div_le_div_of_nonneg_left hδ₀.le (by positivity) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 2 * Λ) hk)
          have hδ := hprec.trans (min_le_right _ _)
          linarith [show 2 * (δ₀ / (4 * (2 * Λ) ^ S)) = (1 / 2) * (δ₀ / (2 * Λ) ^ S) by ring, show (0 : ℝ) ≤ δ₀ / (2 * Λ) ^ S by positivity]
        linarith
      rw [min_eq_left hbest_le]
      refine ⟨by simp [hcb_len], by simp [hts_len], fun i hi => ?_, fun i hik hiS => ?_, ?_⟩
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
        · rw [List.getD_eq_getElem _ _ (by simp [hcb_len]; omega), List.getElem_set_ne (by omega),
            ← List.getD_eq_getElem curBase (0, 0) (by rw [hcb_len]; omega), List.getD_append _ _ _ _ (by rw [hts_len]; omega)]; exact hpref i hik
        · rw [List.getD_eq_getElem _ _ (by simp [hcb_len, hk_lt]), List.getElem_set_self,
            List.getD_append_right _ _ _ _ (by rw [hts_len]), hts_len, Nat.sub_self, List.getD_cons_zero]
          exact ⟨rfl, Int.natCast_nonneg _, Int.ofNat_le.2 hbest_le⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hcb_len, hiS]), List.getElem_set_ne (by omega), ← List.getD_eq_getElem curBase (0, 0) (by rw [hcb_len]; omega)]; exact hsuff i (by omega) hiS
      · have hupd : (fun i : Fin S => toC ((curBase.set k ((bestT : ℚ), 0)).getD i.1 (0, 0))) = Function.update v_k j (bestT : ℂ) := by
          funext i; by_cases hi : i = j
          · subst hi; simp only [Function.update_self, j]; rw [List.getD_eq_getElem _ _ (by simp [hcb_len, hk_lt]), List.getElem_set_self]; exact Complex.ext (by simp [toC]) (by simp [toC])
          · simp only [Function.update_of_ne hi, v_k]; rw [List.getD_eq_getElem _ _ (by simp [hcb_len, i.2]), List.getElem_set_ne (fun h => hi (Fin.ext h.symm)), ← List.getD_eq_getElem curBase (0, 0) (by rw [hcb_len]; exact i.2)]
        rw [hupd, ← hQ_eval]; exact hQ_best
  have hfin := hfold S le_rfl
  rw [show (List.finRange S).take S = List.finRange S from List.take_of_length_le (by simp)] at hfin
  have hrun_eq : (vandermondeSeqRoundP P D prec cInit yApprox).run O = (((List.finRange S).foldlM step (initBase, [])).run O).2 := by
    unfold vandermondeSeqRoundP; simp only [Prog.run_bind, run_pure']; rfl
  rw [hrun_eq]; refine ⟨hfin.2.1, hrun_eq ▸ (vandermondeSeqRoundP_length_bounds O P D prec cInit yApprox).2, ?_⟩
  have hfun : (fun i : Fin S => toC (((((List.finRange S).foldlM step (initBase, [])).run O).1).getD i.1 (0, 0))) =
      fun i : Fin S => (((((List.finRange S).foldlM step (initBase, [])).run O).2).getD i.1 0 : ℂ) :=
    funext fun i => by rw [(hfin.2.2.1 i.1 i.2).1]; exact Complex.ext (by simp [toC]) (by simp [toC])
  rw [← hfun]; exact hfin.2.2.2.2

/-- **Main non-vanishing theorem for `mProjTschirnhausP`**:
whenever a non-vanishing integer witness `z₀` exists, rounding over `{0, ..., D}` finds integer
`t ∈ {0, ..., D}^S` and SLPs `Fs` with `∃ j < ψ.length, (Fs[j].eval ℓ : ℂ) ≠ 0`. -/
theorem mProjTschirnhausP_nonvanishing {O : GOracle} (hO : Level0Spec O) {n d₀ dS S : ℕ}
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α)
      (mProjVSMat dS S VS) (fun s => (z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin S, u ≠ v → toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    {M δ_y : ℝ} (hM : 1 ≤ M) (hδy : 0 ≤ δ_y)
    (hc_norm : ∀ k : Fin S, ‖toC ((lagrangeCoeffsQ ((List.range S).map fun s => yApprox.getD s (0, 0))
      ((List.range S).map fun s => z₀.getD s 0)).getD k.1 (0, 0))‖ ≤ M)
    (hy_norm : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ M)
    (hy_ex_norm : ∀ s : Fin S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ M)
    (hy_approx : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ δ_y)
    (hprec : let D := d₀ + dS; let R := max M (D : ℝ); let Λ := (D + 1 : ℝ) * (M + (D : ℝ)) ^ D
      ∀ G ∈ ringSLPBerkowitzDet ψ D (mProjRingEntries ψ.length S B₁ Wθ VS), let P := buildVandermondeEvalSLP S G
        (4 * (2 ^ (P.size + 1) * R) ^ P.deg) ^ P.depth * (δ_y + 2 * (2 : ℝ) ^ (-(prec : ℤ))) < 1 / (2 * (2 * Λ) ^ S)) :
    let res := (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O
    res.1.length = S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (d₀ + dS : ℤ)) ∧ ∃ j < ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 := by
  set D := d₀ + dS; set Gs := ringSLPBerkowitzDet ψ D (mProjRingEntries ψ.length S B₁ Wθ VS)
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); set zsPad := (List.range S).map fun s => z₀.getD s 0
  set zVec : Fin S → ℤ := fun s => z₀.getD s.1 0
  obtain ⟨hrows, hcols, hel, _⟩ := mProjRingEntries_dims ψ.length S B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ (mProjRingEntries ψ.length S B₁ Wθ VS)
    (by rw [hrows, hB₁]) (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel α hα
  have hlin := linearIndependent_powers_of_monicList ψ hirr hα
  have hex_m0 : ∃ G ∈ Gs, G.eval zVec ≠ 0 := by
    by_contra hall; push Not at hall; have hsum := hev.2 (fun s => (zVec s : ℂ))
    rw [ringLinearMatrix_mProjRingEntries hψ B₁ Wθ VS hB₁ hWθ hVS] at hsum
    exact hz₀ (hsum.symm.trans (Finset.sum_eq_zero fun j _ => by
      have hmem : Gs.getD j.1 ⟨[]⟩ ∈ Gs := by rw [List.getD_eq_getElem _ _ (hev.1.symm ▸ j.2)]; exact List.getElem_mem _
      have hcast : (Gs.getD j.1 ⟨[]⟩).eval (fun s => (zVec s : ℂ)) = (((Gs.getD j.1 ⟨[]⟩).eval zVec : ℤ) : ℂ) := by
        change (Gs.getD j.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ zVec) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
      rw [hcast, hall _ hmem, Int.cast_zero, zero_mul]))
  have ⟨m₀, hm₀_eq⟩ : ∃ m₀, (Gs.findIdx? fun G => decide (G.eval zVec ≠ 0)) = some m₀ := by
    cases h : Gs.findIdx? fun G => decide (G.eval zVec ≠ 0) with
    | some m₀ => exact ⟨m₀, rfl⟩
    | none => exfalso; obtain ⟨G, hG, hne⟩ := hex_m0; have := List.findIdx?_eq_none_iff.mp h G hG; simp [hne] at this
  have hm₀_lt : m₀ < Gs.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hm₀_eq).1
  have hm₀_pred : (Gs.getD m₀ ⟨[]⟩).eval zVec ≠ 0 := by
    rw [List.getD_eq_getElem _ _ hm₀_lt]; simpa using (List.findIdx?_eq_some_iff_getElem.mp hm₀_eq).2.1
  set G0 := Gs.getD m₀ ⟨[]⟩; have hG0_mem : G0 ∈ Gs := by dsimp only [G0]; rw [List.getD_eq_getElem _ _ hm₀_lt]; exact List.getElem_mem hm₀_lt
  set P0 := buildVandermondeEvalSLP S G0; set cInit := lagrangeCoeffsQ ysPad zsPad
  have hysG : ∀ s : Fin S, ysPad.getD s.1 (0, 0) = yApprox.getD s.1 (0, 0) := fun s => by
    dsimp only [ysPad]; rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
  have hzsG : ∀ s : Fin S, zsPad.getD s.1 0 = zVec s := fun s => by
    dsimp only [zsPad, zVec]; rw [List.getD_eq_getElem _ _ (by simp [s.2]), List.getElem_map, List.getElem_range]
  have hinit_ge1 : (1 : ℝ) ≤ ‖P0.eval (Fin.append (fun k : Fin S => toC (cInit.getD k.1 (0, 0))) (fun s : Fin S => toC (ysPad.getD s.1 (0, 0))))‖ := by
    rw [buildVandermondeEvalSLP_eval, show (fun s : Fin S => ∑ k : Fin S, toC (cInit.getD k.1 (0, 0)) * (toC (ysPad.getD s.1 (0, 0))) ^ k.1) =
        fun s => (zVec s : ℂ) from funext fun s => by
      rw [lagrangeCoeffsQ_eval ysPad zsPad (by simp [ysPad]) (fun u v huv => by rw [hysG u, hysG v]; exact hdist u v huv) s, hzsG s],
      show G0.eval (fun s => (zVec s : ℂ)) = ((G0.eval zVec : ℤ) : ℂ) by change G0.eval (⇑(Int.castRingHom ℂ) ∘ zVec) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast Int.natAbs_pos.mpr hm₀_pred
  have hdeg_P0 : ∀ (v : Fin S → ℂ) (j : Fin S),
      (P0.eval (Fin.append (Function.update (Polynomial.C ∘ v) j Polynomial.X) (Polynomial.C ∘ fun s : Fin S => toC (ysPad.getD s.1 (0, 0))))).natDegree ≤ D := fun v j => by
    rw [buildVandermondeEvalSLP_eval]
    refine mProjBaseSLPs_homogeneous ψ hψ B₁ Wθ VS hB₁ hWθ hVS α hα hlin G0 hG0_mem _ fun s =>
      (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le 1).2 ⟨Nat.zero_le _, fun k _ => by
        by_cases hkj : k = j
        · subst hkj; rw [Function.comp_apply, Function.update_self, Function.comp_apply]
          exact Polynomial.natDegree_mul_le.trans (by rw [← map_pow, Polynomial.natDegree_C]; exact (Polynomial.natDegree_X_le).trans (by omega))
        · rw [Function.comp_apply, Function.update_of_ne hkj, Function.comp_apply, Function.comp_apply, ← map_pow, ← map_mul, Polynomial.natDegree_C]; omega⟩)
  set R : ℝ := max M (D : ℝ); set Λ : ℝ := (D + 1 : ℝ) * (M + (D : ℝ)) ^ D
  have hΛ1 : 1 ≤ Λ := by
    have : (1 : ℝ) ≤ D + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
    have : (1 : ℝ) ≤ (M + (D : ℝ)) ^ D := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) D]); nlinarith
  have hprec0 := hprec G0 hG0_mem; dsimp only [D, R, Λ] at hprec0
  have h2ΛS : (1 : ℝ) ≤ (2 * Λ) ^ S := one_le_pow₀ (by linarith)
  have hlt1 : 1 / (2 * (2 * Λ) ^ S) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have herr_lt : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (2 : ℝ) ^ (-(prec : ℤ)) ≤ min 1 (1 / (4 * (2 * Λ) ^ S)) := by
    have h1 := mul_le_mul_of_nonneg_left (show 2 * (2 : ℝ) ^ (-(prec : ℤ)) ≤ δ_y + 2 * (2 : ℝ) ^ (-(prec : ℤ)) by linarith)
      (show (0 : ℝ) ≤ (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth by positivity)
    exact le_min (by linarith) (by linarith [show 1 / (4 * (2 * Λ) ^ S) = (1 / (2 * (2 * Λ) ^ S)) / 2 by ring])
  have hseq := vandermondeSeqRoundP_nonvanishing hO P0 D prec cInit ysPad hM zero_lt_one hc_norm
    (fun s => by rw [hysG s]; exact hy_norm s) hdeg_P0 hinit_ge1 herr_lt
  set res := (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O
  have hres1 : res.1 = (vandermondeSeqRoundP P0 D prec cInit ysPad).run O := by
    unfold res mProjTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, run_pure']
    change (vandermondeSeqRoundP (buildVandermondeEvalSLP S (Gs.getD ((Gs.findIdx? fun G => decide (G.eval zVec ≠ 0)).getD 0) ⟨[]⟩)) D prec cInit ysPad).run O = _
    rw [hm₀_eq, Option.getD_some]
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := mProjTschirnhausP_run_snd O ψ B₁ Wθ VS pts z₀ yApprox prec
  refine ⟨hres1 ▸ hseq.1, hres1 ▸ hseq.2.1, m₀, hev.1 ▸ hm₀_lt, ?_⟩
  set tC : Fin S → ℂ := fun k => (res.1.getD k.1 0 : ℂ); set yTilde : Fin S → ℂ := fun s => toC (ysPad.getD s.1 (0, 0))
  set yEx : Fin S → ℂ := fun s => (pts.getD s.1 ⟨[]⟩).eval ℓ
  set yRat : Fin (S + S) → ℚ × ℚ := Fin.append (fun k => ((res.1.getD k.1 0 : ℚ), 0)) (fun s => ysPad.getD s.1 (0, 0))
  have ht_norm : ∀ k : Fin S, ‖tC k‖ ≤ R := fun k => by
    have hk_lt : k.1 < res.1.length := by rw [hres1, hseq.1]; exact k.2
    have hmem : res.1.getD k.1 0 ∈ res.1 := by rw [List.getD_eq_getElem _ _ hk_lt]; exact List.getElem_mem hk_lt
    obtain ⟨hge, hle⟩ := (hres1 ▸ hseq.2.1) _ hmem
    simp only [tC, Complex.norm_intCast, ← Int.cast_abs, abs_of_nonneg hge]; exact (by exact_mod_cast hle : (res.1.getD k.1 0 : ℝ) ≤ (D : ℝ)).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := hM.trans (le_max_left _ _)
  have happ1 := SLP.norm_evalApprox_sub_eval_le_of_deg P0 (Fin.append tC yTilde) yRat prec hR1
    (fun i => Fin.addCases (fun k => by simp only [Fin.append_left]; exact ht_norm k) (fun s => by simp only [Fin.append_right, yTilde, hysG s]; exact (hy_norm s).trans (le_max_left _ _)) i)
    le_rfl (fun i => Fin.addCases (fun k => by simp only [yRat, Fin.append_left, tC, toC_intCast, sub_self, norm_zero, le_rfl]) (fun s => by simp only [yRat, Fin.append_right, yTilde, sub_self, norm_zero, le_rfl]) i)
    (by simpa [zero_add] using herr_lt.trans (min_le_left _ _))
  have hsmall2 : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (δ_y + (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
    have := mul_le_mul_of_nonneg_left (show δ_y + (2 : ℝ) ^ (-(prec : ℤ)) ≤ δ_y + 2 * (2 : ℝ) ^ (-(prec : ℤ)) by linarith) (show (0 : ℝ) ≤ (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth by positivity); linarith
  have happ2 := SLP.norm_evalApprox_sub_eval_le_of_deg P0 (Fin.append tC yEx) yRat prec hR1
    (fun i => Fin.addCases (fun k => by simp only [Fin.append_left]; exact ht_norm k) (fun s => by simp only [Fin.append_right, yEx]; exact (hy_ex_norm s).trans (le_max_left _ _)) i)
    hδy (fun i => Fin.addCases (fun k => by simp only [yRat, Fin.append_left, tC, toC_intCast, sub_self, norm_zero, hδy]) (fun s => by simp only [yRat, Fin.append_right, yEx, hysG s]; exact hy_approx s) i) hsmall2
  have hdiff : ‖P0.eval (Fin.append tC yEx) - P0.eval (Fin.append tC yTilde)‖ < 1 / (2 * (2 * Λ) ^ S) := by
    have htri : ‖P0.eval (Fin.append tC yEx) - P0.eval (Fin.append tC yTilde)‖ ≤
        ‖toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yEx)‖ + ‖toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yTilde)‖ := by
      rw [show P0.eval (Fin.append tC yEx) - P0.eval (Fin.append tC yTilde) = -(toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yEx)) + (toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yTilde)) by ring]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [show (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (δ_y + (2 : ℝ) ^ (-(prec : ℤ))) +
      (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (0 + (2 : ℝ) ^ (-(prec : ℤ))) =
      (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (δ_y + 2 * (2 : ℝ) ^ (-(prec : ℤ))) by ring]
  have hP0_pos : 0 < ‖P0.eval (Fin.append tC yEx)‖ := by
    have htri := norm_sub_norm_le (P0.eval (Fin.append tC yTilde)) (P0.eval (Fin.append tC yEx)); rw [norm_sub_rev] at htri
    linarith [show 1 / (2 * Λ) ^ S ≤ ‖P0.eval (Fin.append tC yTilde)‖ by simpa [hres1, tC, yTilde] using hseq.2.2,
      show (0 : ℝ) < 1 / (2 * (2 * Λ) ^ S) by positivity, show 1 / (2 * Λ) ^ S - 1 / (2 * (2 * Λ) ^ S) = 1 / (2 * (2 * Λ) ^ S) by ring]
  rw [show ((res.2.getD m₀ ⟨[]⟩).eval ℓ : ℂ) = P0.eval (Fin.append tC yEx) by
    rw [hres2, composeTschirnhausSLPs_eval S pts res.1 Gs ℓ m₀ hm₀_lt, buildVandermondeEvalSLP_eval]
    congr 1; funext s; exact Fintype.sum_equiv (finCongr (hres1 ▸ hseq.1)) _ _ fun _ => by simp [tC, yEx]]
  exact norm_pos_iff.mp hP0_pos

/-- Explicit dyadic-precision corollary of `mProjTschirnhausP_nonvanishing`. -/
theorem mProjTschirnhausP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O) {n d₀ dS S : ℕ}
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec M_bits : ℕ)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjMatrix (mProjB1Mat (d₀ + dS) S B₁) (mProjWθMat ψ.length d₀ S Wθ α)
      (mProjVSMat dS S VS) (fun s => (z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin S, u ≠ v → toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin S, ‖toC ((lagrangeCoeffsQ ((List.range S).map fun s => yApprox.getD s (0, 0))
      ((List.range S).map fun s => z₀.getD s 0)).getD k.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_norm : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_ex_norm : ∀ s : Fin S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_approx : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ (-(prec : ℤ)))
    (hprec : ∀ G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjRingEntries ψ.length S B₁ Wθ VS),
      let P := buildVandermondeEvalSLP S G; mProjTschirnhausPrecBound (d₀ + dS) S M_bits P.size P.deg P.depth ≤ prec) :
    let res := (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O
    res.1.length = S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (d₀ + dS : ℤ)) ∧ ∃ j < ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 := by
  refine mProjTschirnhausP_nonvanishing hO ψ hψ B₁ Wθ VS hB₁ hWθ hVS pts z₀ yApprox prec α hα hirr ℓ
    hz₀ hdist (one_le_pow₀ (by norm_num)) (by positivity) hc_norm hy_norm hy_ex_norm hy_approx fun G hG => ?_
  set D := d₀ + dS; set P := buildVandermondeEvalSLP S G; have hp := hprec G hG; unfold mProjTschirnhausPrecBound at hp
  have hD_p : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.lt_two_pow_self.le
  have hD1_p : (D + 1 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  have hMD : (2 : ℝ) ^ M_bits + (D : ℝ) ≤ (2 : ℝ) ^ (M_bits + D + 1) := by
    rw [pow_succ]; linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show M_bits ≤ M_bits + D by omega),
      hD_p.trans (pow_le_pow_right₀ (by norm_num) (show D ≤ M_bits + D by omega))]
  have hR_le : max ((2 : ℝ) ^ M_bits) (D : ℝ) ≤ (2 : ℝ) ^ (M_bits + D) :=
    max_le (pow_le_pow_right₀ (by norm_num) (by omega)) (hD_p.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h2ΛS : 2 * (2 * ((D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D)) ^ S ≤ (2 : ℝ) ^ (1 + S * (2 + D + D * (M_bits + D + 1))) := by
    have hΛ : (D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D ≤ (2 : ℝ) ^ (D + 1 + D * (M_bits + D + 1)) := by
      calc _ ≤ (2 : ℝ) ^ (D + 1) * ((2 : ℝ) ^ (M_bits + D + 1)) ^ D := mul_le_mul hD1_p (pow_le_pow_left₀ (by positivity) hMD D) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (D + 1 + D * (M_bits + D + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h2Λ : 2 * ((D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D) ≤ (2 : ℝ) ^ (2 + D + D * (M_bits + D + 1)) := by
      rw [show 2 + D + D * (M_bits + D + 1) = (D + 1 + D * (M_bits + D + 1)) + 1 by omega, pow_succ']; linarith
    calc 2 * (2 * ((D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D)) ^ S
        ≤ 2 * ((2 : ℝ) ^ (2 + D + D * (M_bits + D + 1))) ^ S := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2Λ S) zero_le_two
      _ = (2 : ℝ) ^ (1 + S * (2 + D + D * (M_bits + D + 1))) := by rw [← pow_mul, ← pow_succ']; congr 1; ring
  have hBP : (4 * (2 ^ (P.size + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ)) ^ P.deg) ^ P.depth ≤
      (2 : ℝ) ^ (P.depth * (2 + P.deg * (P.size + 1 + M_bits + D))) := by
    have h1 : (2 : ℝ) ^ (P.size + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ) ≤ (2 : ℝ) ^ (P.size + 1 + M_bits + D) := by
      calc _ ≤ (2 : ℝ) ^ (P.size + 1) * (2 : ℝ) ^ (M_bits + D) := mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ = (2 : ℝ) ^ (P.size + 1 + M_bits + D) := by rw [← pow_add]; congr 1; omega
    have h4 : 4 * ((2 : ℝ) ^ (P.size + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ)) ^ P.deg ≤ (2 : ℝ) ^ (2 + P.deg * (P.size + 1 + M_bits + D)) := by
      calc _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (P.size + 1 + M_bits + D)) ^ P.deg := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 P.deg) (by positivity)
        _ = (2 : ℝ) ^ (2 + P.deg * (P.size + 1 + M_bits + D)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    calc _ ≤ ((2 : ℝ) ^ (2 + P.deg * (P.size + 1 + M_bits + D))) ^ P.depth := pow_le_pow_left₀ (by positivity) h4 P.depth
      _ = (2 : ℝ) ^ (P.depth * (2 + P.deg * (P.size + 1 + M_bits + D))) := by rw [← pow_mul]; congr 1; ring
  set A := P.depth * (2 + P.deg * (P.size + 1 + M_bits + D)); set B := 1 + S * (2 + D + D * (M_bits + D + 1))
  have hAB : A + B + 2 ≤ prec := by dsimp only [A, B, P, D] at hp ⊢; omega
  have hmul_le : (2 : ℝ) ^ A * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 / (2 : ℝ) ^ B := by
    rw [one_div, ← zpow_natCast (2 : ℝ) B, ← _root_.zpow_neg, ← zpow_natCast (2 : ℝ) A, ← zpow_natCast (2 : ℝ) 2,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h1 : (4 * (2 ^ (P.size + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ)) ^ P.deg) ^ P.depth *
      ((2 : ℝ) ^ (-(prec : ℤ)) + 2 * (2 : ℝ) ^ (-(prec : ℤ))) < (2 : ℝ) ^ A * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (-(prec : ℤ))) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hBP (by positivity))
      (mul_lt_mul_of_pos_left (by
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
        linarith) (by positivity))
  have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity) h2ΛS; linarith

/-- **Explicit polynomial SLP measure bounds** for every `F ∈ (mProjTschirnhausP ...).run O |>.2`. -/
theorem mProjTschirnhausP_measure_le {n d₀ dS S : ℕ} (O : GOracle)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) :
    let D := d₀ + dS; let rr := ψ.length; let Bψ := (ψ.map bitLen).foldr max 2
    let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum
    let ptsCB := ((List.range S).map fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1
    let hG := S * (2 * S + 3) + 1; let Dz := (2 * S + 3) * (ptsD + 1)
    let Gtot := 1 + (ptsG + S * (hG + 2)) + Gbase + 1
    ∀ F ∈ (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2,
      F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧
      F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧
      F.size ≤ 3 + (ptsG + S * (hG + 2)) + (ptsCB + S * (S * bitLen (D : ℤ) + 2 * S + 6)) +
        (Gbase + ringEntryConstBits (mProjRingEntries rr S B₁ Wθ VS) + Bψ * Gbase) + 2 := by
  intro D rr Bψ Gbase ptsG ptsCB ptsD hG Dz Gtot F hF
  obtain ⟨hrows, hcols, hel, hterms⟩ := mProjRingEntries_dims rr S B₁ Wθ VS
  have hmeas := ringSLPBerkowitzDet_measure_le (maxTerms := S) ψ hψ (mProjRingEntries rr S B₁ Wθ VS)
    (by rw [hrows, hB₁]) (fun row hr => by rw [hcols row hr, hWθ, hVS]) hel (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl))
  set Gs := ringSLPBerkowitzDet ψ D (mProjRingEntries rr S B₁ Wθ VS)
  set res := (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).run O
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := mProjTschirnhausP_run_snd O ψ B₁ Wθ VS pts z₀ yApprox prec
  have ht_spec : res.1.length = S ∧ ∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (D : ℤ) := by
    unfold res mProjTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, run_pure']
    exact vandermondeSeqRoundP_length_bounds O _ D prec _ _
  have ht_cb : (res.1.map bitLen).sum ≤ S * bitLen (D : ℤ) :=
    (SExpr.sum_map_le res.1 bitLen (bitLen (D : ℤ)) fun c hc => by
      obtain ⟨hge, hle⟩ := ht_spec.2 c hc; unfold bitLen; exact Nat.succ_le_succ (Nat.size_le_size (by omega))).trans (by rw [ht_spec.1])
  have hcomp := composeTschirnhausSLPs_measure_le S pts res.1 Gs
  rw [hres2] at hF; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF
  have hj' : j < Gs.length := hcomp.1 ▸ hj
  obtain ⟨hGg, _, hGd, hGs⟩ := hmeas (Gs.getD j ⟨[]⟩) (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj')
  obtain ⟨hFg, hFs, hFd⟩ := hcomp.2 j hj'
  rw [List.getD_eq_getElem _ ⟨[]⟩ hj, ht_spec.1] at hFg hFs hFd
  have hmul : S * ((res.1.map bitLen).sum + 2 * S + 1 + 5) ≤ S * (S * bitLen (D : ℤ) + 2 * S + 6) := Nat.mul_le_mul_left S (by omega)
  have hGs' : (Gs.getD j ⟨[]⟩).size ≤ Gbase + ringEntryConstBits (mProjRingEntries rr S B₁ Wθ VS) + Bψ * Gbase := hGs
  dsimp only [D, rr, Gtot, hG, ptsG, ptsCB, Gbase, Bψ] at hFg hFs hGg hGs' hmul ⊢
  refine ⟨by omega, (depth_le_length _).trans (by omega), hFd.trans (max_le_max_left Dz (Nat.mul_le_mul_right _ hGd)), by omega⟩

private lemma ratSize_mul_pow2_of_den_dvd {q : ℚ} {prec M : ℕ} (hd : q.den ∣ 2 ^ prec) (hb : |(q : ℝ)| ≤ (2 : ℝ) ^ M) :
    ratSize (q * (2 : ℚ) ^ prec) ≤ M + prec + 4 := by
  obtain ⟨m, hm⟩ := hd
  have hq : q * (2 : ℚ) ^ prec = ((q.num * (m : ℤ) : ℤ) : ℚ) := by
    calc q * (2 : ℚ) ^ prec = q * ((q.den : ℚ) * (m : ℚ)) := by exact_mod_cast congrArg (fun n : ℕ => q * (n : ℚ)) hm
      _ = (q * (q.den : ℚ)) * (m : ℚ) := by ring
      _ = ((q.num * (m : ℤ) : ℤ) : ℚ) := by rw [Rat.mul_den_eq_num]; push_cast; ring
  rw [hq]; set z : ℤ := q.num * (m : ℤ)
  have hna : z.natAbs ≤ 2 ^ (M + prec) := by
    have hzR : |(z : ℝ)| = |(q : ℝ)| * (2 : ℝ) ^ prec := by
      have h1 : (z : ℝ) = (q : ℝ) * (2 : ℝ) ^ prec := by exact_mod_cast hq.symm
      rw [h1, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) prec)]
    have hle : (z.natAbs : ℝ) ≤ (2 : ℝ) ^ (M + prec) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, hzR, pow_add]; exact mul_le_mul_of_nonneg_right hb (by positivity)
    exact_mod_cast hle
  have hb1 := bitLen_le_of_natAbs_le hna
  unfold ratSize; simp only [Rat.num_intCast, Rat.den_intCast]; change bitLen z + bitLen 1 ≤ _; rw [SExpr.bitLen_one]; omega

private lemma vandermondeRoundStepP_cost_of_norm {O : GOracle} {K₀ : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) {N : ℕ} (P : SLP N) (D prec M_in : ℕ)
    (base : List (ℚ × ℚ)) (j : Fin N) (hbase : ∀ i : Fin N, ‖toC (base.getD i.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_in) :
    (vandermondeRoundStepP P D prec base j).cost O ≤
      ((D + 1) * (P.size + N + 1) + 2 * D + 3) * (K₀ * ((P.deg * (P.size + M_in + D + 3) + prec + 5) + 2) ^ K₀) := by
  set M_out := P.deg * (P.size + M_in + D + 3)
  refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (by rw [vandermondeRoundStepP_queries]; exact Nat.mul_le_mul_right _ (by omega))
  unfold vandermondeRoundStepP; rw [allQ_bind]; refine ⟨allQ_mono O (fun q hq => by omega) _ (allQ_stepsP O _), ?_⟩
  rw [allQ_mapM]; intro w hw; rcases List.mem_map.1 hw with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
  set yt : Fin N → ℚ × ℚ := fun s => let b := base.getD s.1 (0, 0); if s = j then (b.1 + (t : ℚ), b.2) else b
  set C : ℝ := (2 : ℝ) ^ (P.size + M_in + D + 3)
  have hC2 : (2 : ℝ) ≤ C := (by norm_num : (2 : ℝ) = 2 ^ 1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hyt : ∀ s : Fin N, ‖toC (yt s)‖ + 2 ≤ C := fun s => by
    have h1 : ‖toC (yt s)‖ ≤ (2 : ℝ) ^ (M_in + D + 1) := by
      dsimp only [yt]; split_ifs
      · rw [show toC ((base.getD s.1 (0, 0)).1 + (t : ℚ), (base.getD s.1 (0, 0)).2) = toC (base.getD s.1 (0, 0)) + (t : ℂ) from Complex.ext (by simp [toC]) (by simp [toC]), pow_succ]
        have ha := (hbase s).trans (pow_le_pow_right₀ (by norm_num) (show M_in ≤ M_in + D by omega))
        have hb : ‖(t : ℂ)‖ ≤ (2 : ℝ) ^ (M_in + D) := by
          rw [Complex.norm_natCast]
          exact (Nat.cast_le.2 (by omega : t ≤ D)).trans ((by exact_mod_cast Nat.lt_two_pow_self.le : (D : ℝ) ≤ (2 : ℝ) ^ D).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        exact (norm_add_le _ _).trans (by linarith)
      · exact (hbase s).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (M_in + D + 1) := (by norm_num : (2 : ℝ) = 2 ^ 1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h3 : (2 : ℝ) ^ (M_in + D + 1) * 2 ≤ C := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hc : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ + 1 ≤ C := fun c hc => by
    have h1 := (SLP.abs_le_two_pow_bitLen c).trans (pow_le_pow_right₀ (by norm_num) (constBits_le_size P hc))
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ P.size := one_le_pow₀ (by norm_num)
    have h3 : (2 : ℝ) ^ P.size * 2 ≤ C := by rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hnorm_w : ‖toC (P.evalApprox prec yt)‖ ≤ (2 : ℝ) ^ M_out := by
    have h := norm_evalApprox_le P prec yt hC2 hyt hc
    rw [show C ^ P.deg = (2 : ℝ) ^ M_out by dsimp [C, M_out]; rw [← pow_mul]; congr 1; ring] at h; linarith
  have hden := den_evalApprox_dvd P prec yt
  have hq1 : ratSize ((P.evalApprox prec yt).1 * (2 : ℚ) ^ prec) ≤ M_out + prec + 4 := ratSize_mul_pow2_of_den_dvd hden.1 ((Complex.abs_re_le_norm _).trans hnorm_w)
  have hq2 : ratSize ((P.evalApprox prec yt).2 * (2 : ℚ) ^ prec) ≤ M_out + prec + 4 := ratSize_mul_pow2_of_den_dvd hden.2 ((Complex.abs_im_le_norm _).trans hnorm_w)
  dsimp only [M_out] at hq1 hq2
  rw [allQ_bind]; refine ⟨by change ratSize _ ≤ _ ∧ True; exact ⟨hq1.trans (by omega), trivial⟩, ?_⟩
  rw [allQ_bind]; exact ⟨by change ratSize _ ≤ _ ∧ True; exact ⟨hq2.trans (by omega), trivial⟩, trivial⟩

private lemma vandermondeSeqRoundP_cost_of_norm {O : GOracle} {K₀ : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) {S : ℕ} (P : SLP (S + S)) (D prec M_in : ℕ)
    (cInit yApprox : List (ℚ × ℚ)) (hDM : D ≤ M_in)
    (hc : ∀ k < S, ‖toC (cInit.getD k (0, 0))‖ ≤ (2 : ℝ) ^ M_in)
    (hy : ∀ s < S, ‖toC (yApprox.getD s (0, 0))‖ ≤ (2 : ℝ) ^ M_in) :
    (vandermondeSeqRoundP P D prec cInit yApprox).cost O ≤
      S * ((S + D + 1) * (K₀ * 3 ^ K₀) +
        ((D + 1) * (P.size + (S + S) + 1) + 2 * D + 3) * (K₀ * ((P.deg * (P.size + M_in + D + 3) + prec + 5) + 2) ^ K₀)) := by
  unfold vandermondeSeqRoundP; rw [Prog.cost_bind, Prog.cost_pure', add_zero]
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  let Inv : List (ℚ × ℚ) × List ℤ → Prop := fun acc => acc.1.length = S ∧ ∀ q ∈ acc.1, ‖toC q‖ ≤ (2 : ℝ) ^ M_in
  refine (cost_foldlM_le_inv O Inv _ (List.finRange S) _ ?_ ?_ ?_).trans (by rw [List.length_finRange])
  · refine ⟨by simp, fun q hq => ?_⟩; rcases List.mem_map.1 hq with ⟨k, hk, rfl⟩; exact hc k (List.mem_range.1 hk)
  · intro s hs j _; simp only [Prog.run_bind, run_pure']; refine ⟨by simp [hs.1], fun q hq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    by_cases hij : i = j.1
    · simp only [hij, List.getElem_set_self]
      set m := min (argmaxSqNorm ((vandermondeRoundStepP P D prec (s.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)).run O)) D
      rw [show toC ((m : ℚ), 0) = (m : ℂ) from Complex.ext (by simp [toC]) (by simp [toC]), Complex.norm_natCast]
      exact (Nat.cast_le.2 (min_le_right _ _)).trans ((by exact_mod_cast Nat.lt_two_pow_self.le : (D : ℝ) ≤ (2 : ℝ) ^ D).trans (pow_le_pow_right₀ (by norm_num) hDM))
    · rw [List.getElem_set_ne (Ne.symm hij)]; exact hs.2 _ (List.getElem_mem (by simp at hi; omega))
  · intro s hs j _; rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hbase_n : ∀ i : Fin (S + S), ‖toC ((s.1.set j.1 (0, 0) ++ ysPad).getD i.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_in := fun i => by
      by_cases hlt : i.1 < S
      · rw [List.getD_append _ _ _ _ (by simp [hs.1, hlt]), List.getD_eq_getElem _ _ (by simp [hs.1, hlt])]
        by_cases hij : i.1 = j.1
        · simp only [hij, List.getElem_set_self, toC_zero, norm_zero]; positivity
        · rw [List.getElem_set_ne (Ne.symm hij)]; exact hs.2 _ (List.getElem_mem (by omega))
      · rw [List.getD_append_right _ _ _ _ (by simp [hs.1]; omega), List.length_set, hs.1,
          List.getD_eq_getElem _ _ (by simp [ysPad]; omega), List.getElem_map, List.getElem_range]; exact hy (i.1 - S) (by omega)
    exact Nat.add_le_add (cost_stepsP hK₀ _) (vandermondeRoundStepP_cost_of_norm hK₀ P D prec M_in _ (Fin.castAdd S j) hbase_n)

private lemma mProjTschirnhausP_cost_of_bound {O : GOracle} {K₀ n d₀ dS S M : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ)
    (hψ : 1 ≤ ψ.length) (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (hM2 : 2 ≤ M) (hDM : d₀ + dS ≤ M) (hSM : S ≤ M) (hrM : ψ.length ≤ M)
    (hψM : (ψ.map bitLen).foldr max 2 ≤ M) (hcbM : ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) ≤ M)
    (hptsM : (pts.map SLP.size).sum ≤ M) (hzM : (z₀.map bitLen).foldr max 1 ≤ M)
    (hyM : (yApprox.map approxSize).foldr max 1 ≤ M) (hpM : prec ≤ M) :
    (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).cost O ≤
      (25000000 * M ^ 18) * (K₀ * 3 ^ K₀) + (2100 * M ^ 9) * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by
  set D := d₀ + dS; set rr := ψ.length; set entries := mProjRingEntries rr S B₁ Wθ VS
  set Gs := ringSLPBerkowitzDet ψ D entries
  have hpow : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hM_pow : ∀ k, 1 ≤ k → M ≤ M ^ k := fun k hk => by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) hk
  have h1M : ∀ k, 1 ≤ M ^ k := fun k => Nat.one_le_pow k M (by omega)
  obtain ⟨hrows, hcols, hel, hterms⟩ := mProjRingEntries_dims rr S B₁ Wθ VS
  have hrows' : entries.length = D := by rw [hrows, hB₁]
  have hcols' : ∀ row ∈ entries, row.length = D := fun row hr => by rw [hcols row hr, hWθ, hVS]
  have hGs_len : Gs.length = rr := (ringSLPBerkowitzDet_eval (K := ZMod 1) ψ hψ entries hrows' hcols' hel 0 (Subsingleton.elim _ _)).1
  have hmeas := ringSLPBerkowitzDet_measure_le (maxTerms := S) ψ hψ entries hrows' hcols' hel (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl))
  have hGbase_le : D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4 ≤ 500 * M ^ 6 := by
    have h1 : D ^ 2 * rr ≤ M ^ 3 := (Nat.mul_le_mul (Nat.pow_le_pow_left hDM 2) hrM).trans (by ring_nf; exact le_rfl)
    have h2 : 4 * D ^ 2 * rr * S ≤ 4 * M ^ 4 := by
      calc 4 * D ^ 2 * rr * S = 4 * ((D ^ 2 * rr) * S) := by ring
        _ ≤ 4 * (M ^ 3 * M) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 hSM)
        _ = 4 * M ^ 4 := by ring
    have h3 : (D + 1) ^ 4 * (22 * rr ^ 2 + 12) ≤ 400 * M ^ 6 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 4)
        (show 22 * rr ^ 2 + 12 ≤ 25 * M ^ 2 by have := Nat.pow_le_pow_left hrM 2; nlinarith)).trans (by ring_nf; exact le_rfl)
    have := hpow (a := 4) (b := 6) (by omega); have := hpow (a := 3) (b := 6) (by omega)
    have := hM_pow 6 (by omega); have := h1M 6; omega
  have hG_le : ∀ G ∈ Gs, G.gates.length ≤ 500 * M ^ 6 ∧ G.deg ≤ 40 * M ^ 3 ∧ G.size ≤ 1000 * M ^ 7 := fun G hG => by
    obtain ⟨hGg, _, hGd, hGs⟩ := hmeas G hG
    have hGd' : G.deg ≤ 40 * M ^ 3 := hGd.trans (by
      have h1 : (D + 1) ^ 2 * (2 + S + 3 * rr + D + 6) ≤ 36 * M ^ 3 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 2) (show 2 + S + 3 * rr + D + 6 ≤ 9 * M by omega)).trans (by ring_nf; exact le_rfl)
      dsimp only [rr] at h1; have := h1M 3; omega)
    have hGs' : G.size ≤ 1000 * M ^ 7 := by
      have hGs0 : G.size ≤ (D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4) +
          ringEntryConstBits entries + ((ψ.map bitLen).foldr max 2) * (D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4) := hGs
      have hmul : ((ψ.map bitLen).foldr max 2) * (D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4) ≤ 500 * M ^ 7 :=
        (Nat.mul_le_mul hψM hGbase_le).trans (by ring_nf; exact le_rfl)
      have hM67 : 2 * M ^ 6 ≤ M ^ 7 := by rw [show M ^ 7 = M * M ^ 6 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      have := hM_pow 7 (by omega); omega
    exact ⟨hGg.trans hGbase_le, hGd', hGs'⟩
  have htotTerms : (entries.map fun row => (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum).sum ≤ 2 * M ^ 4 := by
    have h1 := SExpr.sum_map_le entries (fun row => (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum) (D * (rr * (S + 1))) fun row hrow =>
      (SExpr.sum_map_le row (fun e => (e.map fun lin => lin.2.length + 1).sum) (rr * (S + 1)) fun e he =>
        (SExpr.sum_map_le e (fun lin => lin.2.length + 1) (S + 1) fun lin hlin => by rw [hterms row hrow e he lin hlin]).trans
          (by rw [hel row hrow e he])).trans (by rw [hcols' row hrow])
    rw [hrows'] at h1
    exact h1.trans ((Nat.mul_le_mul hDM (Nat.mul_le_mul hDM (Nat.mul_le_mul hrM (show S + 1 ≤ 2 * M by omega)))).trans (by ring_nf; exact le_rfl))
  unfold mProjTschirnhausP
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hrun_Gs : (ringSLPBerkowitzDetP ψ D entries).run O = Gs := by unfold ringSLPBerkowitzDetP; simp only [Prog.run_bind, run_pure', Gs]
  rw [hrun_Gs]
  have hc1 : (ringSLPBerkowitzDetP ψ D entries).cost O ≤ (70 * M ^ 6) * (K₀ * 3 ^ K₀) :=
    (ringSLPBerkowitzDetP_cost hK₀ ψ D entries).trans (Nat.mul_le_mul_right _ (by
      have h1 : (D + 1) ^ 4 * (rr + 1) ^ 2 ≤ 64 * M ^ 6 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 4) (Nat.pow_le_pow_left (show rr + 1 ≤ 2 * M by omega) 2)).trans (by ring_nf; exact le_rfl)
      dsimp only [rr] at h1; have := hpow (a := 4) (b := 6) (by omega); have := h1M 6; omega))
  have hmaxDeg : (Gs.map SLP.deg).foldr max 1 ≤ 40 * M ^ 3 :=
    foldr_max_le_of (by have := h1M 3; omega) fun a ha => by rcases List.mem_map.1 ha with ⟨G, hG, rfl⟩; exact (hG_le G hG).2.1
  have hmaxSz : (Gs.map SLP.size).foldr max 1 ≤ 1000 * M ^ 7 :=
    foldr_max_le_of (by have := h1M 7; omega) fun a ha => by rcases List.mem_map.1 ha with ⟨G, hG, rfl⟩; exact (hG_le G hG).2.2
  have htotG : (Gs.map fun G => G.gates.length).sum ≤ 500 * M ^ 7 :=
    (SExpr.sum_map_le Gs _ (500 * M ^ 6) fun G hG => (hG_le G hG).1).trans (by rw [hGs_len]; exact (Nat.mul_le_mul_right _ hrM).trans (by ring_nf; exact le_rfl))
  have hc2 : (stepsP ((Gs.map fun G => G.gates.length).sum * (Gs.map SLP.deg).foldr max 1 *
      ((Gs.map SLP.size).foldr max 1 + (z₀.map bitLen).foldr max 1) +
      S ^ 3 * ((yApprox.map approxSize).foldr max 1 + (z₀.map bitLen).foldr max 1 + 1) + 1)).cost O ≤
      (21000000 * M ^ 18) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      have hsz_z : (Gs.map SLP.size).foldr max 1 + (z₀.map bitLen).foldr max 1 ≤ 1001 * M ^ 7 := by
        have := hM_pow 7 (by omega); omega
      have h1 : (Gs.map fun G => G.gates.length).sum * (Gs.map SLP.deg).foldr max 1 *
          ((Gs.map SLP.size).foldr max 1 + (z₀.map bitLen).foldr max 1) ≤ 20020000 * M ^ 17 :=
        (Nat.mul_le_mul (Nat.mul_le_mul htotG hmaxDeg) hsz_z).trans (by ring_nf; exact le_rfl)
      have h2 : S ^ 3 * ((yApprox.map approxSize).foldr max 1 + (z₀.map bitLen).foldr max 1 + 1) ≤ 3 * M ^ 4 :=
        (Nat.mul_le_mul (Nat.pow_le_pow_left hSM 3) (show _ ≤ 3 * M by omega)).trans (by ring_nf; exact le_rfl)
      have := hpow (a := 17) (b := 18) (by omega); have := hpow (a := 4) (b := 18) (by omega); have := h1M 18; omega))
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); set zsPad := (List.range S).map fun s => z₀.getD s 0
  set G0 := Gs.getD ((Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0) ⟨[]⟩
  set P0 := buildVandermondeEvalSLP S G0
  have hG0_le : G0.size ≤ 1000 * M ^ 7 ∧ G0.deg ≤ 40 * M ^ 3 := by
    by_cases hlt : (Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0 < Gs.length
    · have hm : G0 ∈ Gs := by dsimp [G0]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      exact ⟨(hG_le G0 hm).2.2, (hG_le G0 hm).2.1⟩
    · have : G0 = ⟨[]⟩ := List.getD_eq_default Gs ⟨[]⟩ (by omega); rw [this]; exact ⟨by simp [SLP.size], by simp [SLP.deg, SLP.degs]⟩
  have hP0_meas := buildVandermondeEvalSLP_measure_le S G0
  have hP0_sz : P0.size ≤ 1020 * M ^ 7 := hP0_meas.2.1.trans (by
    have h1 : S * (S * (2 * S + 3) + 1) ≤ 5 * M ^ 3 := by
      have ha : S * (2 * S + 3) ≤ 4 * M ^ 2 := (Nat.mul_le_mul hSM (show 2 * S + 3 ≤ 4 * M by omega)).trans (by ring_nf; exact le_rfl)
      have hb : S * (2 * S + 3) + 1 ≤ 5 * M ^ 2 := by have := h1M 2; omega
      exact (Nat.mul_le_mul hSM hb).trans (by ring_nf; exact le_rfl)
    have h2 : S * (2 * S + 1) ≤ 3 * M ^ 2 := (Nat.mul_le_mul hSM (show 2 * S + 1 ≤ 3 * M by omega)).trans (by ring_nf; exact le_rfl)
    have := hpow (a := 3) (b := 7) (by omega); have := hpow (a := 2) (b := 7) (by omega); have := h1M 7; omega)
  have hP0_deg : P0.deg ≤ 160 * M ^ 4 := hP0_meas.2.2.trans (max_le (by have := hM_pow 4 (by omega); have := h1M 4; omega)
    ((Nat.mul_le_mul hG0_le.2 (show 2 * S + 4 ≤ 4 * M by omega)).trans (by ring_nf; exact le_rfl)))
  have hysPad_size : (ysPad.map approxSize).foldr max 0 ≤ 4 * M := by
    refine foldr_max_le fun a ha => ?_; rcases List.mem_map.1 ha with ⟨q, hq, rfl⟩; rcases List.mem_map.1 hq with ⟨s, _, rfl⟩
    by_cases hs : s < yApprox.length
    · rw [List.getD_eq_getElem _ _ hs]
      have hle : approxSize yApprox[s] ≤ (yApprox.map approxSize).foldr max 1 :=
        mem_le_foldr_max (List.mem_map.2 ⟨yApprox[s], List.getElem_mem hs, rfl⟩)
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      have : approxSize (0, 0) = 6 := by unfold approxSize ratSize; simp [SExpr.bitLen_zero, SExpr.bitLen_one]
      omega
  have hzsPad_size : (zsPad.map bitLen).foldr max 0 ≤ M := by
    refine foldr_max_le fun a ha => ?_; rcases List.mem_map.1 ha with ⟨z, hz, rfl⟩; rcases List.mem_map.1 hz with ⟨s, _, rfl⟩
    by_cases hs : s < z₀.length
    · rw [List.getD_eq_getElem _ _ hs]; exact (mem_le_foldr_max (List.mem_map.2 ⟨_, List.getElem_mem hs, rfl⟩)).trans hzM
    · rw [List.getD_eq_default _ _ (by omega)]; have : bitLen 0 = 1 := rfl; omega
  set Min := 20 * M ^ 2
  have hc3_raw := vandermondeSeqRoundP_cost_of_norm hK₀ P0 D prec Min (lagrangeCoeffsQ ysPad zsPad) ysPad
    (by have := hM_pow 2 (by omega); dsimp [Min]; omega)
    (fun k hk => by
      have hk' : k < (lagrangeCoeffsQ ysPad zsPad).length := by rw [lagrangeCoeffsQ_length]; simp [ysPad, hk]
      rw [List.getD_eq_getElem _ _ hk']
      refine (lagrangeCoeffsQ_norm_le ysPad zsPad _ (List.getElem_mem hk')).trans (pow_le_pow_right₀ (by norm_num) ?_)
      have hlen : ysPad.length = S := by simp [ysPad]
      rw [hlen]
      have hmul : 3 * S * (ysPad.map approxSize).foldr max 0 ≤ 12 * M ^ 2 :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hSM) hysPad_size).trans (by ring_nf; exact le_rfl)
      have := hM_pow 2 (by omega); dsimp [Min]; omega)
    (fun s hs => by
      have hs' : s < ysPad.length := by simp [ysPad, hs]
      rw [List.getD_eq_getElem _ _ hs']
      exact (norm_toC_le_two_pow' _).trans (pow_le_pow_right₀ (by norm_num)
        ((le_foldr_max (List.mem_map.2 ⟨_, List.getElem_mem hs', rfl⟩)).trans
          (hysPad_size.trans (by have := hM_pow 2 (by omega); dsimp [Min]; omega)))))
  have hc3 : (vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad).cost O ≤
      (3 * M ^ 2) * (K₀ * 3 ^ K₀) + (2100 * M ^ 9) * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by
    have hq_le : P0.deg * (P0.size + Min + D + 3) + prec + 5 ≤ 200000 * M ^ 11 := by
      have h1 : P0.size + Min + D + 3 ≤ 1050 * M ^ 7 := by
        have := hpow (a := 2) (b := 7) (by omega); have := hM_pow 7 (by omega); have := h1M 7; dsimp [Min]; omega
      have h2 : P0.deg * (P0.size + Min + D + 3) ≤ 168000 * M ^ 11 := (Nat.mul_le_mul hP0_deg h1).trans (by ring_nf; exact le_rfl)
      have := hM_pow 11 (by omega); have := h1M 11; omega
    have hmul_le : (D + 1) * (P0.size + (S + S) + 1) + 2 * D + 3 ≤ 2100 * M ^ 8 := by
      have h1 : P0.size + (S + S) + 1 ≤ 1030 * M ^ 7 := by have := hM_pow 7 (by omega); have := h1M 7; omega
      have h2 : (D + 1) * (P0.size + (S + S) + 1) ≤ 2060 * M ^ 8 := (Nat.mul_le_mul (show D + 1 ≤ 2 * M by omega) h1).trans (by ring_nf; exact le_rfl)
      have := hM_pow 8 (by omega); have := h1M 8; omega
    have hstep := Nat.add_le_add (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (show S + D + 1 ≤ 3 * M by omega))
      (Nat.mul_le_mul hmul_le (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hq_le 2) K₀)))
    refine hc3_raw.trans ((Nat.mul_le_mul hSM hstep).trans ?_)
    rw [Nat.mul_add]
    have h1 : M * (3 * M * (K₀ * 3 ^ K₀)) = 3 * M ^ 2 * (K₀ * 3 ^ K₀) := by ring
    have h2 : M * (2100 * M ^ 8 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀)) = 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by ring
    omega
  have ht_len : ((vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad).run O).length = S :=
    (vandermondeSeqRoundP_length_bounds O P0 D prec _ _).1
  have hc4 : (stepsP ((pts.map SLP.size).sum + S * (((vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad).run O).length + 1) ^ 2 +
      Gs.length * ((pts.map SLP.size).sum + S * (((vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad).run O).length + 1) ^ 2 +
      (Gs.map SLP.size).foldr max 1 + 1) + 1)).cost O ≤ (1100 * M ^ 8) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by
      rw [ht_len, hGs_len]
      have h1 : S * (S + 1) ^ 2 ≤ 4 * M ^ 3 :=
        (Nat.mul_le_mul hSM (Nat.pow_le_pow_left (show S + 1 ≤ 2 * M by omega) 2)).trans (by ring_nf; exact le_rfl)
      have h2 : rr * ((pts.map SLP.size).sum + S * (S + 1) ^ 2 + (Gs.map SLP.size).foldr max 1 + 1) ≤ 1010 * M ^ 8 :=
        (Nat.mul_le_mul hrM (show _ ≤ 1010 * M ^ 7 by
          have := hpow (a := 3) (b := 7) (by omega); have := hM_pow 7 (by omega); have := h1M 7; omega)).trans (by ring_nf; exact le_rfl)
      have := hpow (a := 3) (b := 8) (by omega); have := hM_pow 8 (by omega); have := h1M 8; omega))
  have hM6 : M ^ 6 ≤ M ^ 18 := hpow (by omega); have hM8 : M ^ 8 ≤ M ^ 18 := hpow (by omega); have hM2 : M ^ 2 ≤ M ^ 18 := hpow (by omega)
  have hsum : (70 * M ^ 6 + 21000000 * M ^ 18 + 3 * M ^ 2 + 1100 * M ^ 8) * (K₀ * 3 ^ K₀) ≤
      (25000000 * M ^ 18) * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ (by omega)
  linarith [show (70 * M ^ 6 + 21000000 * M ^ 18 + 3 * M ^ 2 + 1100 * M ^ 8) * (K₀ * 3 ^ K₀) =
      70 * M ^ 6 * (K₀ * 3 ^ K₀) + 21000000 * M ^ 18 * (K₀ * 3 ^ K₀) +
      3 * M ^ 2 * (K₀ * 3 ^ K₀) + 1100 * M ^ 8 * (K₀ * 3 ^ K₀) by ring]

/-- **Polynomial (`PolyB`) `GProg` cost bound for `mProjTschirnhausP`** under `Level0Spec O`. -/
theorem mProjTschirnhausP_cost {O : GOracle} (hO : Level0Spec O)
    {B_d₀ B_dS B_S B_r B_mat B_pts B_z B_y B_p : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S) (hr : PolyB B_r)
    (hmat : PolyB B_mat) (hpts : PolyB B_pts) (hz : PolyB B_z) (hy : PolyB B_y) (hp : PolyB B_p) :
    ∃ K : ℕ, ∀ (X n d₀ dS S : ℕ) (ψ : List ℤ)
      (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
      (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ),
      1 ≤ ψ.length → B₁.length = d₀ + dS → Wθ.length = d₀ → VS.length = dS →
      d₀ ≤ B_d₀ X → dS ≤ B_dS X → S ≤ B_S X → ψ.length ≤ B_r X →
      (ψ.map bitLen).foldr max 2 ≤ B_mat X →
      ringEntryConstBits (mProjRingEntries ψ.length S B₁ Wθ VS) ≤ B_mat X →
      (pts.map SLP.size).sum ≤ B_pts X →
      (z₀.map bitLen).foldr max 1 ≤ B_z X →
      (yApprox.map approxSize).foldr max 1 ≤ B_y X → prec ≤ B_p X →
      (mProjTschirnhausP d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let B : ℕ → ℕ := fun X => B_d₀ X + B_dS X + B_S X + B_r X + B_mat X + B_pts X + B_z X + B_y X + B_p X + 2
  have hB : PolyB B := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    hd₀ hdS) hS) hr) hmat) hpts) hz) hy) hp) (polyB_const 2)
  obtain ⟨K, hK⟩ : PolyB fun X =>
      (25000000 * B X ^ 18) * (K₀ * 3 ^ K₀) + (2100 * B X ^ 9) * (K₀ * (200000 * B X ^ 11 + 2) ^ K₀) :=
    polyB_add (polyB_mul (polyB_mul (polyB_const 25000000) (polyB_pow hB 18)) (polyB_const (K₀ * 3 ^ K₀)))
      (polyB_mul (polyB_mul (polyB_const 2100) (polyB_pow hB 9))
        (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 200000) (polyB_pow hB 11)) (polyB_const 2)) K₀)))
  exact ⟨K, fun X n d₀ dS S ψ B₁ Wθ VS pts z₀ yApprox prec hψ hB₁ hWθ hVS hd0X hdSX hSX hrX hψX hcbX hptsX hzX hyX hpX =>
    (mProjTschirnhausP_cost_of_bound hK₀ ψ B₁ Wθ VS pts z₀ yApprox prec hψ hB₁ hWθ hVS
      (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
      (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
      (by dsimp [B]; omega) (by dsimp [B]; omega)).trans (hK X)⟩

end NonVanishingAndCost

end GaloisGroups.E2E.Primitive.OuterShared

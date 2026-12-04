import GaloisGroups.E2E.Primitive.OuterShared.Tschirnhaus

/-! # `K_{SN}`-Coupled `M_proj` Ring-SLP + Tschirnhaus-Rounding Engine (`OuterShared.TschirnhausKSN`) -/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP

private lemma ksn_run_pure' {α : Type} (O : GOracle) (a : α) : (pure a : GProg α).run O = a := rfl
private lemma ksn_mem_max {l : List ℕ} {a k : ℕ} (ha : a ∈ l) : a ≤ l.foldr max k := by
  induction l with | nil => simp at ha | cons _ _ ih => rcases List.mem_cons.1 ha with rfl | h; exact le_max_left _ _; exact (ih h).trans (le_max_right _ _)
private lemma ksn_max_le {l : List ℕ} {k B : ℕ} (hk : k ≤ B) (hl : ∀ a ∈ l, a ≤ B) : l.foldr max k ≤ B := by
  induction l with | nil => exact hk | cons a _ ih => exact max_le (hl a List.mem_cons_self) (ih fun b hb => hl b (List.mem_cons_of_mem _ hb))
private lemma ksn_sum3 {A B C M : Type*} [Fintype A] [Fintype B] [Fintype C] [AddCommMonoid M] (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
private lemma ksn_sum4 {A B C D M : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M] (f : A → B → C → D → M) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ d, ∑ c, ∑ b, ∑ a, f a b c d := by
  rw [Finset.sum_congr rfl fun _ _ => ksn_sum3 _, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
section ComputableDefs
def ksnCoeff {S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (rowB : List ℤ) (rowW : List (List ℤ)) (s' : Fin S) (m : ℕ) : ℤ :=
  (List.finRange N₁).foldl (fun acc w => acc + rowB.getD (transvAct w s').1 0 * (rowW.getD w.1 []).getD m 0) 0
def mProjKSNRingEntries (r S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) : List (List (List (ℤ × List (ℤ × Fin S)))) :=
  B₁.map fun rowB =>
    (Wθ.map fun rowW => (List.range r).map fun m => (0, (List.finRange S).map fun s' => (ksnCoeff transvAct rowB rowW s' m, s'))) ++
    (VS.map fun rowVS => (List.range r).map fun m => (0, (List.finRange S).map fun s => (rowB.getD s.1 0 * (if m == 0 then rowVS.getD s.1 0 else 0), s)))
def mProjKSNTschirnhausP {n : ℕ} (d₀ dS S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S) (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) : GProg (List ℤ × List (SLP n)) := do
  let D := d₀ + dS; let entries := mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS; stepsP (D * D * ψ.length * S * (N₁ + 1) + 1)
  let Gs ← ringSLPBerkowitzDetP ψ D entries; let zVec : Fin S → ℤ := fun s => z₀.getD s.1 0
  let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); let zsPad := (List.range S).map fun s => z₀.getD s 0
  let totalGates := (Gs.map fun G => G.gates.length).sum; let maxDeg := (Gs.map SLP.deg).foldr max 1; let maxSz := (Gs.map SLP.size).foldr max 1
  stepsP (totalGates * maxDeg * (maxSz + (z₀.map bitLen).foldr max 1) + S ^ 3 * ((yApprox.map approxSize).foldr max 1 + (z₀.map bitLen).foldr max 1 + 1) + 1)
  let m₀ := (Gs.findIdx? fun G => decide (G.eval zVec ≠ 0)).getD 0; let P0 : SLP (S + S) := buildVandermondeEvalSLP S (Gs.getD m₀ ⟨[]⟩)
  let t ← vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad zsPad) ysPad; let Fs := composeTschirnhausSLPs S pts t Gs
  stepsP ((pts.map SLP.size).sum + S * (t.length + 1) ^ 2 + Gs.length * ((pts.map SLP.size).sum + S * (t.length + 1) ^ 2 + maxSz + 1) + 1); pure (t, Fs)
#assert_computable ksnCoeff mProjKSNRingEntries mProjKSNTschirnhausP
end ComputableDefs
section KSNMatrix
def mProjKSNOp {K : Type*} [CommRing K] {S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (x : Fin S → K) : Matrix (Fin S) (Fin N₁) K := fun s w => x (transvAct w s)
def mProjKSNWθMat {K : Type*} [CommRing K] (r d₀ N₁ : ℕ) (Wθ : List (List (List ℤ))) (α : K) : Matrix (Fin d₀) (Fin N₁) K :=
  fun a w => ∑ m : Fin r, (((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * α ^ m.1
def mProjKSNMatrix {K : Type*} [CommRing K] {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K)
    (Wθ : Matrix (Fin d₀) (Fin N₁) K) (VS : Matrix (Fin dS) (Fin S) K) (x : Fin S → K) : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K :=
  (Matrix.fromCols (B₁ * mProjKSNOp transvAct x * Wθᵀ) (B₁ * Matrix.diagonal x * VSᵀ)).submatrix id finSumFinEquiv.symm

theorem mProjKSNMatrix_equivariant {K : Type*} [CommRing K] {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K) (Wθ : Matrix (Fin d₀) (Fin N₁) K) (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π_S : Perm (Fin S)) (π_N : Perm (Fin N₁)) (hact : ∀ w s, π_S (transvAct w s) = transvAct (π_N w) (π_S s))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K) (Q : Matrix (Fin d₀) (Fin d₀) K) (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π_S⁻¹ t) = (L * B₁) r t) (hWθ : ∀ a u, Wθ a (π_N⁻¹ u) = (Q * Wθ) a u) (hVS : ∀ b t, VS b (π_S⁻¹ t) = (R * VS) b t) :
    mProjKSNMatrix transvAct B₁ Wθ VS (fun s => x (π_S s)) =
      L * mProjKSNMatrix transvAct B₁ Wθ VS x * Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) := by
  ext i j; obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j; simp only [mProjKSNMatrix, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rw [Matrix.mul_apply, Fintype.sum_equiv finSumFinEquiv.symm _ (fun x₁ : Fin d₀ ⊕ Fin dS =>
    (∑ x₂ : Fin (d₀ + dS), L i x₂ * (Matrix.fromCols (B₁ * mProjKSNOp transvAct x * Wθᵀ) (B₁ * Matrix.diagonal x * VSᵀ)) x₂ x₁) *
    (Matrix.fromBlocks Qᵀ 0 0 Rᵀ) x₁ j') (fun _ => by simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply])]
  rcases j' with a | b
  · simp only [Matrix.fromCols_apply_inl, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]; symm
    calc ∑ k : Fin d₀, (∑ x₂ : Fin (d₀ + dS), L i x₂ * ∑ u : Fin N₁, (∑ t : Fin S, B₁ x₂ t * mProjKSNOp transvAct x t u) * Wθ k u) * Q a k
        = ∑ k : Fin d₀, ∑ x₂ : Fin (d₀ + dS), ∑ u : Fin N₁, ∑ t : Fin S, L i x₂ * B₁ x₂ t * mProjKSNOp transvAct x t u * (Q a k * Wθ k u) := by
          simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ t : Fin S, ∑ u : Fin N₁, ∑ x₂ : Fin (d₀ + dS), ∑ k : Fin d₀, L i x₂ * B₁ x₂ t * mProjKSNOp transvAct x t u * (Q a k * Wθ k u) := ksn_sum4 _
      _ = ∑ t : Fin S, ∑ u : Fin N₁, B₁ i (π_S⁻¹ t) * x (transvAct u t) * Wθ a (π_N⁻¹ u) := Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by
          symm; rw [hB₁ i t, hWθ a u, Matrix.mul_apply, Matrix.mul_apply]; simp only [Finset.sum_mul, Finset.mul_sum, mProjKSNOp]; rw [Finset.sum_comm]
      _ = ∑ w : Fin N₁, (∑ s : Fin S, B₁ i s * x (π_S (transvAct w s))) * Wθ a w := by
          rw [Finset.sum_comm]; refine Fintype.sum_equiv π_N⁻¹ _ _ fun u => ?_; rw [Finset.sum_mul]; refine Fintype.sum_equiv π_S⁻¹ _ _ fun t => ?_
          have hh : π_S (transvAct (π_N⁻¹ u) (π_S⁻¹ t)) = transvAct u t := by simpa using hact (π_N⁻¹ u) (π_S⁻¹ t)
          exact congrArg (fun y => B₁ i (π_S⁻¹ t) * y * Wθ a (π_N⁻¹ u)) (congrArg x hh.symm)
  · simp only [Matrix.fromCols_apply_inr, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have hdiag : ∀ (f : Fin S → K) (r : Fin (d₀ + dS)) (t : Fin S), (∑ k : Fin S, B₁ r k * (if k = t then f k else 0)) = B₁ r t * f t := fun f r t => by rw [Finset.sum_eq_single t (fun _ _ hk => by simp [hk]) (fun ht => absurd (Finset.mem_univ t) ht)]; simp
    simp_rw [hdiag]; symm
    calc ∑ k : Fin dS, (∑ x₂ : Fin (d₀ + dS), L i x₂ * ∑ t : Fin S, B₁ x₂ t * x t * VS k t) * R b k
        = ∑ k : Fin dS, ∑ x₂ : Fin (d₀ + dS), ∑ t : Fin S, L i x₂ * B₁ x₂ t * x t * (R b k * VS k t) := by
          simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ t : Fin S, ∑ x₂ : Fin (d₀ + dS), ∑ k : Fin dS, L i x₂ * B₁ x₂ t * x t * (R b k * VS k t) := ksn_sum3 _
      _ = ∑ t : Fin S, B₁ i (π_S⁻¹ t) * x t * VS b (π_S⁻¹ t) := Finset.sum_congr rfl fun t _ => by
          symm; rw [hB₁ i t, hVS b t, Matrix.mul_apply, Matrix.mul_apply]; simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ s : Fin S, B₁ i s * x (π_S s) * VS b s := Fintype.sum_equiv π_S⁻¹ _ _ fun t => by simp [Equiv.apply_symm_apply]

theorem mProjKSNMatrix_det_mul {K : Type*} [CommRing K] {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K) (Wθ : Matrix (Fin d₀) (Fin N₁) K) (VS : Matrix (Fin dS) (Fin S) K)
    (x : Fin S → K) (π_S : Perm (Fin S)) (π_N : Perm (Fin N₁)) (hact : ∀ w s, π_S (transvAct w s) = transvAct (π_N w) (π_S s))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) K) (Q : Matrix (Fin d₀) (Fin d₀) K) (R : Matrix (Fin dS) (Fin dS) K)
    (hB₁ : ∀ r t, B₁ r (π_S⁻¹ t) = (L * B₁) r t) (hWθ : ∀ a u, Wθ a (π_N⁻¹ u) = (Q * Wθ) a u) (hVS : ∀ b t, VS b (π_S⁻¹ t) = (R * VS) b t) :
    (mProjKSNMatrix transvAct B₁ Wθ VS (fun s => x (π_S s))).det = L.det * Q.det * R.det * (mProjKSNMatrix transvAct B₁ Wθ VS x).det := by
  rw [mProjKSNMatrix_equivariant transvAct B₁ Wθ VS x π_S π_N hact L Q R hB₁ hWθ hVS, Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose, Matrix.det_transpose]; ring

theorem mProjKSNMatrix_det_homog {K : Type*} [CommRing K] {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (B₁ : Matrix (Fin (d₀ + dS)) (Fin S) K) (Wθ : Matrix (Fin d₀) (Fin N₁) K) (VS : Matrix (Fin dS) (Fin S) K) (c : K) (x : Fin S → K) :
    (mProjKSNMatrix transvAct B₁ Wθ VS (fun s => c * x s)).det = c ^ (d₀ + dS) * (mProjKSNMatrix transvAct B₁ Wθ VS x).det := by
  have hm : mProjKSNMatrix transvAct B₁ Wθ VS (fun s => c * x s) = c • mProjKSNMatrix transvAct B₁ Wθ VS x := by
    ext i j; obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j; simp only [mProjKSNMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
    rcases j' with a | b
    · simp only [Matrix.fromCols_apply_inl, Matrix.mul_apply, Matrix.transpose_apply, mProjKSNOp, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Matrix.fromCols_apply_inr, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  rw [hm, Matrix.det_smul, Fintype.card_fin]
end KSNMatrix
section KSNBridgeAndProofs
private lemma ksnCoeff_foldl_eq (N₁ : ℕ) {S : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (rowB : List ℤ) (rowW : List (List ℤ)) (s' : Fin S) (m : ℕ) :
    ∀ (l : List (Fin N₁)) (acc : ℤ), l.foldl (fun a w => a + rowB.getD (transvAct w s').1 0 * (rowW.getD w.1 []).getD m 0) acc = acc + (l.map fun w => rowB.getD (transvAct w s').1 0 * (rowW.getD w.1 []).getD m 0).sum
  | [], _ => by simp | _ :: l, _ => by rw [List.foldl_cons, ksnCoeff_foldl_eq N₁ transvAct rowB rowW s' m l, List.map_cons, List.sum_cons]; ring
theorem mProjKSNRingEntries_dims (r S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) :
    (mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).length = B₁.length ∧ (∀ row ∈ mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS, row.length = Wθ.length + VS.length) ∧
    (∀ row ∈ mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS, ∀ e ∈ row, e.length = r) ∧ (∀ row ∈ mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length = S) := by
  unfold mProjKSNRingEntries; refine ⟨by simp, fun r h => by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; simp,
    fun r h e he => by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; rcases List.mem_append.1 he with he | he <;> rcases List.mem_map.1 he with ⟨_, _, rfl⟩ <;> simp,
    fun r h e he l hl => by rcases List.mem_map.1 h with ⟨_, _, rfl⟩; rcases List.mem_append.1 he with he | he <;> rcases List.mem_map.1 he with ⟨_, _, rfl⟩ <;> rcases List.mem_map.1 hl with ⟨_, _, rfl⟩ <;> simp⟩

theorem ringLinearMatrix_mProjKSNRingEntries {K : Type*} [CommRing K] {r d₀ dS S N₁ : ℕ} (hr : 1 ≤ r) (transvAct : Fin N₁ → Fin S → Fin S)
    (hinv : ∀ w s, transvAct w (transvAct w s) = s) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (z : Fin S → K) (α : K) :
    ringLinearMatrix (D := d₀ + dS) r (mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS) z α =
      mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁) (mProjKSNWθMat r d₀ N₁ Wθ α) (mProjVSMat dS S VS) z := by
  ext i j; obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j; have hi : i.1 < B₁.length := by rw [hB₁]; exact i.2
  have hrow : (mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).getD i.1 [] =
      (Wθ.map fun rowW => (List.range r).map fun m => (0, (List.finRange S).map fun s' => (ksnCoeff transvAct (B₁.getD i.1 []) rowW s' m, s'))) ++
      (VS.map fun rowVS => (List.range r).map fun m => (0, (List.finRange S).map fun s => ((B₁.getD i.1 []).getD s.1 0 * (if m == 0 then rowVS.getD s.1 0 else 0), s))) := by
    unfold mProjKSNRingEntries; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, ← List.getD_eq_getElem B₁ [] hi]
  unfold ringLinearMatrix mProjKSNMatrix; simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  rcases j' with a | b
  · have ha : a.1 < Wθ.length := by rw [hWθ]; exact a.2
    have hcell : ((mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).getD i.1 []).getD (finSumFinEquiv (Sum.inl a : Fin d₀ ⊕ Fin dS)).1 [] =
        (List.range r).map fun m => (0, (List.finRange S).map fun s' => (ksnCoeff transvAct (B₁.getD i.1 []) (Wθ.getD a.1 []) s' m, s')) := by
      rw [hrow]; simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]; rw [List.getD_append _ _ _ _ (by simp [ha]), List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_map, ← List.getD_eq_getElem Wθ [] ha]
    have hm_eval : ∀ m : Fin r, evalLinearForm ((((mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).getD i.1 []).getD (finSumFinEquiv (Sum.inl a : Fin d₀ ⊕ Fin dS)).1 []).getD m.1 (0, [])) z =
        ∑ s' : Fin S, ∑ w : Fin N₁, ((B₁.getD i.1 []).getD (transvAct w s').1 0 : K) * (((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * z s' := fun m => by
      rw [hcell, List.getD_eq_getElem _ _ (by simp [m.2]), List.getElem_map, List.getElem_range]; unfold evalLinearForm ksnCoeff; dsimp only; rw [Int.cast_zero, zero_add, List.map_map, ← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun s' _ => ?_; dsimp only [Function.comp_def]; rw [ksnCoeff_foldl_eq N₁ transvAct _ _ s' m.1 (List.finRange N₁) 0, zero_add]; push_cast
      rw [List.map_map, ← Fin.sum_univ_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ => by simp [Int.cast_mul]
    simp only [Matrix.fromCols_apply_inl, Matrix.mul_apply, Matrix.transpose_apply, mProjKSNOp, mProjB1Mat, mProjKSNWθMat]
    calc ∑ m : Fin r, evalLinearForm _ z * α ^ m.1
        = ∑ m : Fin r, ∑ s' : Fin S, ∑ w : Fin N₁, ((B₁.getD i.1 []).getD (transvAct w s').1 0 : K) * z s' * ((((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * α ^ m.1) :=
          Finset.sum_congr rfl fun m _ => by rw [hm_eval m]; simp only [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ w : Fin N₁, ∑ s' : Fin S, ∑ m : Fin r, ((B₁.getD i.1 []).getD (transvAct w s').1 0 : K) * z s' * ((((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * α ^ m.1) := ksn_sum3 _
      _ = ∑ w : Fin N₁, (∑ s' : Fin S, ((B₁.getD i.1 []).getD (transvAct w s').1 0 : K) * z s') * ∑ m : Fin r, (((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * α ^ m.1 := Finset.sum_congr rfl fun _ _ => by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = ∑ w : Fin N₁, (∑ s : Fin S, ((B₁.getD i.1 []).getD s.1 0 : K) * z (transvAct w s)) * ∑ m : Fin r, (((Wθ.getD a.1 []).getD w.1 []).getD m.1 0 : K) * α ^ m.1 :=
          Finset.sum_congr rfl fun w _ => congrArg (· * _) (Fintype.sum_equiv ⟨transvAct w, transvAct w, hinv w, hinv w⟩ _ _ fun s' => by simp [hinv w s'])
  · have hb : b.1 < VS.length := by rw [hVS]; exact b.2
    have hcell : ((mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).getD i.1 []).getD (finSumFinEquiv (Sum.inr b : Fin d₀ ⊕ Fin dS)).1 [] =
        (List.range r).map fun m => (0, (List.finRange S).map fun s => ((B₁.getD i.1 []).getD s.1 0 * (if m == 0 then (VS.getD b.1 []).getD s.1 0 else 0), s)) := by
      rw [hrow]; simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; rw [List.getD_append_right _ _ _ _ (by simp [hWθ]), List.length_map, hWθ, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map, ← List.getD_eq_getElem VS [] hb]
    have hm_eval : ∀ m : Fin r, evalLinearForm ((((mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS).getD i.1 []).getD (finSumFinEquiv (Sum.inr b : Fin d₀ ⊕ Fin dS)).1 []).getD m.1 (0, [])) z =
        if m.1 = 0 then ∑ s : Fin S, ((B₁.getD i.1 []).getD s.1 0 : K) * ((VS.getD b.1 []).getD s.1 0 : K) * z s else 0 := fun m => by
      rw [hcell, List.getD_eq_getElem _ _ (by simp [m.2]), List.getElem_map, List.getElem_range]; unfold evalLinearForm; dsimp only; rw [Int.cast_zero, zero_add, List.map_map, ← Fin.sum_univ_def]; by_cases hm0 : m.1 = 0 <;> simp [hm0]
    rw [Finset.sum_congr rfl fun m _ => by rw [hm_eval m], Finset.sum_eq_single ⟨0, hr⟩ (fun m _ hm => by simp [Fin.ext_iff] at hm; simp [hm]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [↓reduceIte, pow_zero, mul_one, Matrix.fromCols_apply_inr, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mProjB1Mat, mProjVSMat]
    refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_eq_single s (fun _ _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ s) h)]; simp only [↓reduceIte]; ring

private lemma ksn_seqRound_bounds {S : ℕ} (O : GOracle) (P : SLP (S + S)) (D prec : ℕ) (cInit yApprox : List (ℚ × ℚ)) :
    let t := (vandermondeSeqRoundP P D prec cInit yApprox).run O; t.length = S ∧ ∀ c ∈ t, 0 ≤ c ∧ c ≤ (D : ℤ) := by
  unfold vandermondeSeqRoundP; simp only [Prog.run_bind]; set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  have hfold : ∀ (ls : List (Fin S)) (acc : List (ℚ × ℚ) × List ℤ), (∀ c ∈ acc.2, 0 ≤ c ∧ c ≤ (D : ℤ)) →
      let r := (ls.foldlM (fun (acc : List (ℚ × ℚ) × List ℤ) (j : Fin S) => do stepsP (S + D + 1); let vals ← vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j); let bestT := min (argmaxSqNorm vals) D; pure (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)])) acc).run O
      r.2.length = acc.2.length + ls.length ∧ ∀ c ∈ r.2, 0 ≤ c ∧ c ≤ (D : ℤ) := by
    intro ls; induction ls with | nil => intro acc h; exact ⟨by rw [List.foldlM_nil, ksn_run_pure']; simp, h⟩ | cons j ls ih =>
      intro acc h; rw [List.foldlM_cons, Prog.run_bind]; simp only [Prog.run_bind, ksn_run_pure']
      set bestT : ℕ := min (argmaxSqNorm ((vandermondeRoundStepP (S := S + S) P D prec (acc.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)).run O)) D
      have hrec := ih (acc.1.set j.1 ((bestT : ℚ), 0), acc.2 ++ [(bestT : ℤ)]) fun c hc => by rcases List.mem_append.1 hc with hc | hc; exact h c hc; rw [List.mem_singleton.1 hc]; exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 (min_le_right _ _)⟩
      exact ⟨by rw [hrec.1]; simp; omega, hrec.2⟩
  simpa [ksn_run_pure'] using hfold (List.finRange S) (((List.range S).map fun k => cInit.getD k (0, 0)), []) (by simp)

theorem mProjKSNTschirnhausP_eval {n d₀ dS S N₁ : ℕ} {K : Type*} [CommRing K] (O : GOracle) (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) (α : K) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) :
    let res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O
    res.1.length = S ∧ res.2.length = ψ.length ∧ ∀ x : Fin n → K, ∑ j : Fin ψ.length, ((res.2.getD j.1 ⟨[]⟩).eval x) * α ^ j.1 =
      (mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁) (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS) (fun s => ∑ k : Fin S, (res.1.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1)).det := by
  set res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O; obtain ⟨hrows, hcols, hel, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := K) ψ hψ (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) (hrows.trans hB₁) (fun row hr => (hcols row hr).trans (by rw [hWθ, hVS])) hel α hα
  set Gs := ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS); let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  let P0 := buildVandermondeEvalSLP S (Gs.getD ((Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0) ⟨[]⟩)
  have hres1 : res.1 = (vandermondeSeqRoundP P0 (d₀ + dS) prec (lagrangeCoeffsQ ysPad ((List.range S).map fun s => z₀.getD s 0)) ysPad).run O := by dsimp [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', Gs, P0, ysPad]
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := by dsimp [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', Gs]
  have ht_len : res.1.length = S := hres1 ▸ (ksn_seqRound_bounds O P0 (d₀ + dS) prec _ ysPad).1
  refine ⟨ht_len, by rw [hres2, (composeTschirnhausSLPs_measure_le S pts res.1 Gs).1, hev.1], fun x => ?_⟩; rw [hres2]
  have hterm : ∀ j : Fin ψ.length, ((composeTschirnhausSLPs S pts res.1 Gs).getD j.1 ⟨[]⟩).eval x = (Gs.getD j.1 ⟨[]⟩).eval (fun s : Fin S => ∑ k : Fin S, (res.1.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval x) ^ k.1) := fun j => by
    rw [composeTschirnhausSLPs_eval S pts res.1 Gs x j.1 (hev.1.symm ▸ j.2)]; congr 1; funext s; exact Fintype.sum_equiv (finCongr ht_len) _ _ fun k => rfl
  simp_rw [hterm]; rw [hev.2, ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁ hWθ hVS]

private lemma ksn_perm_action {n d₀ dS S N₁ : ℕ} {K : Type*} [CommRing K] (O : GOracle) (transvAct : Fin N₁ → Fin S → Fin S)
    (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) (π_n : Perm (Fin n)) (π_S : Perm (Fin S))
    (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (sgn : ℤ) (hbase : ∀ G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS), ∀ z : Fin S → K, G.eval (fun s => z (π_S s)) = (sgn : K) * G.eval z) :
    ∀ F ∈ (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2, ∀ x : Fin n → K, F.eval (fun i => x (π_n i)) = (sgn : K) * F.eval x := by
  intro F hF x; set Gs := ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS)
  set res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := by dsimp [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', Gs]
  rw [hres2] at hF; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF; have hj' : j < Gs.length := (composeTschirnhausSLPs_measure_le S pts res.1 Gs).1 ▸ hj
  have hptsR : ∀ (s : Fin S) (y : Fin n → K), (pts.getD s.1 ⟨[]⟩).eval (fun i => y (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval y := fun s y => by
    have hp : ((pts.getD s.1 ⟨[]⟩).relabel π_n).toMvPolynomial = (pts.getD (π_S s).1 ⟨[]⟩).toMvPolynomial := mvPolynomial_eq_of_eval_int_eq _ _ fun w => by rw [SLP.eval_toMvPolynomial, SLP.eval_toMvPolynomial, SLP.eval_relabel]; exact hpts_eqv s w
    change (pts.getD s.1 ⟨[]⟩).eval (y ∘ π_n) = _; rw [← SLP.eval_relabel, ← SLP.aeval_toMvPolynomial, hp, SLP.aeval_toMvPolynomial]
  rw [← List.getD_eq_getElem _ ⟨[]⟩ hj, composeTschirnhausSLPs_eval S pts res.1 Gs _ j hj', composeTschirnhausSLPs_eval S pts res.1 Gs x j hj']
  set z : Fin S → K := fun s' => ∑ k : Fin res.1.length, (res.1.getD k.1 0 : K) * ((pts.getD s'.1 ⟨[]⟩).eval x) ^ k.1
  rw [show (fun s : Fin S => ∑ k : Fin res.1.length, (res.1.getD k.1 0 : K) * ((pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i))) ^ k.1) = fun s => z (π_S s) from funext fun s => by simp only [hptsR s x, z]]
  exact hbase (Gs.getD j ⟨[]⟩) (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj') z

private lemma ksn_det_perm {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁_len : B₁.length = d₀ + dS) (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS)
    (α : ℂ) (π_S : Perm (Fin S)) (π_N : Perm (Fin N₁)) (hact : ∀ w s, π_S (transvAct w s) = transvAct (π_N w) (π_S s))
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) = (L * mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ a u, mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α a (π_N⁻¹ u) = (Q * mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α) a u)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) dS S VS b (π_S⁻¹ t) = (R * mProjVSMat (K := ℂ) dS S VS) b t) (hS_even : L.det * R.det = 1) (c : ℂ) (hc : Q.det = c) (z : Fin S → ℤ) :
    (ringLinearMatrix (D := d₀ + dS) ψ.length (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) (fun s => (z (π_S s) : ℂ)) α).det =
      c * (ringLinearMatrix (D := d₀ + dS) ψ.length (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) (fun s => (z s : ℂ)) α).det := by
  rw [ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁_len hWθ_len hVS_len, ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁_len hWθ_len hVS_len,
    mProjKSNMatrix_det_mul transvAct _ _ _ (fun s => (z s : ℂ)) π_S π_N hact L Q R hB₁ hWθ hVS, show L.det * Q.det * R.det = Q.det * (L.det * R.det) by ring, hc, hS_even, mul_one]

theorem mProjKSNTschirnhausP_invariant {n d₀ dS S N₁ : ℕ} (O : GOracle) (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁_len : B₁.length = d₀ + dS) (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1)) (π_n : Perm (Fin n)) (π_S : Perm (Fin S)) (π_N : Perm (Fin N₁))
    (hact : ∀ w s, π_S (transvAct w s) = transvAct (π_N w) (π_S s)) (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) = (L * mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ a u, mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α a (π_N⁻¹ u) = (Q * mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α) a u)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) dS S VS b (π_S⁻¹ t) = (R * mProjVSMat (K := ℂ) dS S VS) b t) (hS_even : L.det * R.det = 1) (hQ_one : Q.det = 1) :
    ∀ F ∈ (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = F.eval x := by
  obtain ⟨hrows, hcols, hel, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS; intro F hF K _ x
  have hb := ringSLPBerkowitzDet_invariant ψ hψ _ (hrows.trans hB₁_len) (fun r hr => (hcols r hr).trans (by rw [hWθ_len, hVS_len])) hel α hα hlin π_S fun z => by
    simpa using ksn_det_perm transvAct hinv ψ hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len α π_S π_N hact L Q R hB₁ hWθ hVS hS_even 1 hQ_one z
  simpa using ksn_perm_action O transvAct ψ B₁ Wθ VS pts z₀ yApprox prec π_n π_S hpts_eqv 1 (fun G hG z => by simpa using hb G hG K z) F hF x

theorem mProjKSNTschirnhausP_antiinvariant {n d₀ dS S N₁ : ℕ} (O : GOracle) (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁_len : B₁.length = d₀ + dS) (hWθ_len : Wθ.length = d₀) (hVS_len : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1)) (π_n : Perm (Fin n)) (π_S : Perm (Fin S)) (π_N : Perm (Fin N₁))
    (hact : ∀ w s, π_S (transvAct w s) = transvAct (π_N w) (π_S s)) (hpts_eqv : ∀ (s : Fin S) (x : Fin n → ℤ), (pts.getD s.1 ⟨[]⟩).eval (fun i => x (π_n i)) = (pts.getD (π_S s).1 ⟨[]⟩).eval x)
    (L : Matrix (Fin (d₀ + dS)) (Fin (d₀ + dS)) ℂ) (Q : Matrix (Fin d₀) (Fin d₀) ℂ) (R : Matrix (Fin dS) (Fin dS) ℂ)
    (hB₁ : ∀ r t, mProjB1Mat (K := ℂ) (d₀ + dS) S B₁ r (π_S⁻¹ t) = (L * mProjB1Mat (K := ℂ) (d₀ + dS) S B₁) r t)
    (hWθ : ∀ a u, mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α a (π_N⁻¹ u) = (Q * mProjKSNWθMat (K := ℂ) ψ.length d₀ N₁ Wθ α) a u)
    (hVS : ∀ b t, mProjVSMat (K := ℂ) dS S VS b (π_S⁻¹ t) = (R * mProjVSMat (K := ℂ) dS S VS) b t) (hS_even : L.det * R.det = 1) (hQ_neg : Q.det = -1) :
    ∀ F ∈ (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2, ∀ (K : Type*) [CommRing K] (x : Fin n → K), F.eval (fun i => x (π_n i)) = -F.eval x := by
  obtain ⟨hrows, hcols, hel, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS; intro F hF K _ x
  have hb := ringSLPBerkowitzDet_antiinvariant ψ hψ _ (hrows.trans hB₁_len) (fun r hr => (hcols r hr).trans (by rw [hWθ_len, hVS_len])) hel α hα hlin π_S fun z => by
    simpa using ksn_det_perm transvAct hinv ψ hψ B₁ Wθ VS hB₁_len hWθ_len hVS_len α π_S π_N hact L Q R hB₁ hWθ hVS hS_even (-1) hQ_neg z
  simpa using ksn_perm_action O transvAct ψ B₁ Wθ VS pts z₀ yApprox prec π_n π_S hpts_eqv (-1) (fun G hG z => by simpa using hb G hG K z) F hF x

private lemma ksn_base_homog {d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0) (hlin : LinearIndependent ℚ (fun j : Fin ψ.length => α ^ j.1))
    (G : SLP S) (hG : G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS)) (f : Fin S → ℂ[X]) (hf : ∀ s, (f s).natDegree ≤ 1) :
    (MvPolynomial.aeval f G.toMvPolynomial).natDegree ≤ d₀ + dS := by
  set Gs := ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS); obtain ⟨hrows, hcols, hel, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) (hrows.trans hB₁) (fun row hr => (hcols row hr).trans (by rw [hWθ, hVS])) hel α hα
  have hhom : ∀ (c : ℤ) (x : Fin S → ℤ), G.eval (fun s => c * x s) = c ^ (d₀ + dS) * G.eval x := fun c x => by
    let v : Fin ψ.length → ℚ := fun j => ((Gs.getD j.1 ⟨[]⟩).eval (fun s : Fin S => c * x s) - c ^ (d₀ + dS) * (Gs.getD j.1 ⟨[]⟩).eval x : ℤ)
    have hv0 : ∑ j : Fin ψ.length, v j • α ^ j.1 = 0 := by
      have hi : ∀ (z : Fin S → ℤ) (j : Fin ψ.length), (Gs.getD j.1 ⟨[]⟩).eval (fun s => (z s : ℂ)) = (((Gs.getD j.1 ⟨[]⟩).eval z : ℤ) : ℂ) :=
        fun z j => by change (Gs.getD j.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ z) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
      have hs1 := hev.2 (fun s => (c : ℂ) * (x s : ℂ)); have hs2 := hev.2 (fun s => (x s : ℂ))
      rw [ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁ hWθ hVS] at hs1 hs2; rw [mProjKSNMatrix_det_homog, ← hs2] at hs1
      have hterm_eq : ∀ j : Fin ψ.length, v j • α ^ j.1 = ((Gs.getD j.1 ⟨[]⟩).eval (fun s => (c : ℂ) * (x s : ℂ)) * α ^ j.1 - (c : ℂ) ^ (d₀ + dS) * ((Gs.getD j.1 ⟨[]⟩).eval (fun s => (x s : ℂ)) * α ^ j.1)) := fun j => by
        simp only [v, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]; push_cast; rw [← hi (fun s => c * x s) j, ← hi x j]; simp only [Int.cast_mul]; ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]; rw [hs1, sub_self]
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hG
    have hvj := linearIndependent_iff'.1 hlin Finset.univ v hv0 ⟨j, hev.1 ▸ hj⟩ (Finset.mem_univ _); dsimp only [v] at hvj; rw [List.getD_eq_getElem _ _ hj] at hvj; exact sub_eq_zero.1 (Int.cast_injective (α := ℚ) hvj)
  set P := G.toMvPolynomial
  have hsupp : ∀ d ∈ P.support, d.sum (fun _ e => e) = d₀ + dS := fun d0 hd0 => by
    by_contra hne; set k := d0.sum (fun _ e => e); let Pk : MvPolynomial (Fin S) ℤ := ∑ d ∈ P.support.filter (fun d => d.sum (fun _ e => e) = k), MvPolynomial.monomial d (P.coeff d)
    have hPk0 : Pk = 0 := mvPolynomial_eq_of_eval_int_eq Pk 0 fun x => by
      let Rx : ℤ[X] := ∑ d ∈ P.support, Polynomial.C (P.coeff d * ∏ s : Fin S, x s ^ d s) * Polynomial.X ^ (d.sum fun _ e => e)
      have hRx : Rx = Polynomial.C (MvPolynomial.eval x P) * Polynomial.X ^ (d₀ + dS) := Polynomial.funext fun c => by
        change (Polynomial.evalRingHom c) Rx = (Polynomial.evalRingHom c) _; simp only [Rx, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : ∑ d ∈ P.support, P.coeff d * (∏ s : Fin S, x s ^ d s) * c ^ (d.sum fun _ e => e) = MvPolynomial.eval (fun s => c * x s) P := by
          rw [MvPolynomial.eval_eq']; exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => rfl)]; simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
        rw [h1, SLP.eval_toMvPolynomial, hhom c x, ← SLP.eval_toMvPolynomial]; ring
      have hc0 := congrArg (fun p : ℤ[X] => p.coeff k) hRx; rw [Polynomial.coeff_C_mul_X_pow] at hc0; simp only [hne, ↓reduceIte] at hc0
      have hRx_k : Rx.coeff k = ∑ d ∈ P.support, (Polynomial.C (P.coeff d * ∏ s : Fin S, x s ^ d s) * Polynomial.X ^ (d.sum fun _ e => e)).coeff k := map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [map_zero, ← hc0, hRx_k]; simp only [Pk, map_sum, MvPolynomial.eval_monomial, Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]; by_cases hdk : d.sum (fun _ e => e) = k <;> simp [hdk, Ne.symm]
    have hcd : Pk.coeff d0 = P.coeff d0 := by simp [Pk, MvPolynomial.coeff_monomial, hd0, k]
    rw [hPk0, AddMonoidAlgebra.coeff_zero] at hcd; exact (MvPolynomial.mem_support_iff.1 hd0) hcd.symm
  have hasum : MvPolynomial.aeval f P = ∑ d ∈ P.support, Polynomial.C (P.coeff d : ℂ) * ∏ s : Fin S, f s ^ d s := by
    conv_lhs => rw [P.as_sum]; simp only [map_sum, MvPolynomial.aeval_monomial]
    exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]; rfl
  rw [hasum]; refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le _).2 ⟨Nat.zero_le _, fun d hd => (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)⟩)
  calc ∑ s : Fin S, (f s ^ d s).natDegree ≤ ∑ s : Fin S, d s * (f s).natDegree := Finset.sum_le_sum fun _ _ => Polynomial.natDegree_pow_le
    _ ≤ ∑ s : Fin S, d s := Finset.sum_le_sum fun s _ => by have := hf s; nlinarith
    _ = d.sum (fun _ e => e) := (Finsupp.sum_of_support_subset d (Finset.subset_univ _) (fun _ e => e) (fun _ _ => rfl)).symm
    _ = d₀ + dS := hsupp d hd

private lemma ksn_prec_bound_ineq {D S M_bits prec sz dg dp : ℕ} (hp : mProjTschirnhausPrecBound D S M_bits sz dg dp ≤ prec) :
    let R := max ((2 : ℝ) ^ M_bits) (D : ℝ); let Λ := (D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D
    (4 * (2 ^ (sz + 1) * R) ^ dg) ^ dp * ((2 : ℝ) ^ (-(prec : ℤ)) + 2 * (2 : ℝ) ^ (-(prec : ℤ))) < 1 / (2 * (2 * Λ) ^ S) := by
  have hD : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.lt_two_pow_self.le
  have hD1 : (D + 1 : ℝ) ≤ (2 : ℝ) ^ (D + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
  have hMD : (2 : ℝ) ^ M_bits + (D : ℝ) ≤ (2 : ℝ) ^ (M_bits + D + 1) := by rw [pow_succ]; linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show M_bits ≤ M_bits + D by omega), hD.trans (pow_le_pow_right₀ (by norm_num) (show D ≤ M_bits + D by omega))]
  have hR : max ((2 : ℝ) ^ M_bits) (D : ℝ) ≤ (2 : ℝ) ^ (M_bits + D) := max_le (pow_le_pow_right₀ (by norm_num) (by omega)) (hD.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have h2ΛS : 2 * (2 * ((D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D)) ^ S ≤ (2 : ℝ) ^ (1 + S * (2 + D + D * (M_bits + D + 1))) := by
    have hΛ := (mul_le_mul hD1 (pow_le_pow_left₀ (by positivity) hMD D) (by positivity) (by positivity)).trans (by rw [← pow_mul, ← pow_add, mul_comm (M_bits + D + 1) D])
    have h2Λ : 2 * ((D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D) ≤ (2 : ℝ) ^ (2 + D + D * (M_bits + D + 1)) := by rw [show 2 + D + D * (M_bits + D + 1) = (D + 1 + D * (M_bits + D + 1)) + 1 by omega, pow_succ']; linarith
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2Λ S) zero_le_two).trans (by rw [← pow_mul, ← pow_succ', show 1 + S * (2 + D + D * (M_bits + D + 1)) = (2 + D + D * (M_bits + D + 1)) * S + 1 by ring])
  have hBP : (4 * (2 ^ (sz + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ)) ^ dg) ^ dp ≤ (2 : ℝ) ^ (dp * (2 + dg * (sz + 1 + M_bits + D))) := by
    have h1 : (2 : ℝ) ^ (sz + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ) ≤ (2 : ℝ) ^ (sz + 1 + M_bits + D) := (mul_le_mul_of_nonneg_left hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (sz + 1))).trans (by rw [← pow_add, show sz + 1 + (M_bits + D) = sz + 1 + M_bits + D by omega])
    have h4 : (4 : ℝ) * ((2 : ℝ) ^ (sz + 1) * max ((2 : ℝ) ^ M_bits) (D : ℝ)) ^ dg ≤ (2 : ℝ) ^ (2 + dg * (sz + 1 + M_bits + D)) :=
      (mul_le_mul (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2) (pow_le_pow_left₀ (by positivity) h1 dg) (by positivity) (by positivity)).trans (by rw [← pow_mul, ← pow_add, show 2 + (sz + 1 + M_bits + D) * dg = 2 + dg * (sz + 1 + M_bits + D) by ring])
    exact (pow_le_pow_left₀ (by positivity) h4 dp).trans (by rw [← pow_mul, mul_comm])
  have hprec_nat : dp * (2 + dg * (sz + 1 + M_bits + D)) + 2 + (1 + S * (2 + D + D * (M_bits + D + 1))) ≤ prec := by dsimp only [mProjTschirnhausPrecBound] at hp; omega
  have hmul : (2 : ℝ) ^ (dp * (2 + dg * (sz + 1 + M_bits + D))) * ((2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 / (2 : ℝ) ^ (1 + S * (2 + D + D * (M_bits + D + 1))) := by
    rw [one_div, ← zpow_natCast (2 : ℝ) (1 + S * _), ← _root_.zpow_neg, ← zpow_natCast (2 : ℝ) (dp * _), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
  have h3lt : (2 : ℝ) ^ (-(prec : ℤ)) + 2 * (2 : ℝ) ^ (-(prec : ℤ)) < (2 : ℝ) ^ (2 : ℤ) * (2 : ℝ) ^ (-(prec : ℤ)) := by rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]; linarith
  have hlt1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hBP (by positivity)) (mul_lt_mul_of_pos_left h3lt (by positivity))
  have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity) h2ΛS; linarith

theorem mProjKSNTschirnhausP_nonvanishing_dyadic {O : GOracle} (hO : Level0Spec O) {n d₀ dS S N₁ : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec M_bits : ℕ) (α : ℂ) (hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hirr : Irreducible ((monicPolyOfList ψ).map (Int.castRingHom ℚ))) (ℓ : Fin n → ℂ)
    (hz₀ : (mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁) (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS) (fun s => (z₀.getD s.1 0 : ℂ))).det ≠ 0)
    (hdist : ∀ u v : Fin S, u ≠ v → toC (yApprox.getD u.1 (0, 0)) ≠ toC (yApprox.getD v.1 (0, 0)))
    (hc_norm : ∀ k : Fin S, ‖toC ((lagrangeCoeffsQ ((List.range S).map fun s => yApprox.getD s (0, 0)) ((List.range S).map fun s => z₀.getD s 0)).getD k.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_norm : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_bits) (hy_ex_norm : ∀ s : Fin S, ‖(pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ M_bits)
    (hy_approx : ∀ s : Fin S, ‖toC (yApprox.getD s.1 (0, 0)) - (pts.getD s.1 ⟨[]⟩).eval ℓ‖ ≤ (2 : ℝ) ^ (-(prec : ℤ)))
    (hprec : ∀ G ∈ ringSLPBerkowitzDet ψ (d₀ + dS) (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS), let P := buildVandermondeEvalSLP S G; mProjTschirnhausPrecBound (d₀ + dS) S M_bits P.size P.deg P.depth ≤ prec) :
    let res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O
    res.1.length = S ∧ (∀ c ∈ res.1, 0 ≤ c ∧ c ≤ (d₀ + dS : ℤ)) ∧ ∃ j < ψ.length, ((res.2.getD j ⟨[]⟩).eval ℓ : ℂ) ≠ 0 := by
  set D := d₀ + dS; set Gs := ringSLPBerkowitzDet ψ D (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS)
  set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); set zsPad := (List.range S).map fun s => z₀.getD s 0; set zVec : Fin S → ℤ := fun s => z₀.getD s.1 0
  obtain ⟨hrows, hcols, hel, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  have hev := ringSLPBerkowitzDet_eval (K := ℂ) ψ hψ (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) (hrows.trans hB₁) (fun row hr => (hcols row hr).trans (by rw [hWθ, hVS])) hel α hα
  have hlin := linearIndependent_powers_of_monicList ψ hirr hα
  have hex_m0 : ∃ G ∈ Gs, G.eval zVec ≠ 0 := by
    by_contra hall; push Not at hall; have hsum := hev.2 (fun s => (zVec s : ℂ)); rw [ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁ hWθ hVS] at hsum
    exact hz₀ (hsum.symm.trans (Finset.sum_eq_zero fun j _ => by
      have hmem : Gs.getD j.1 ⟨[]⟩ ∈ Gs := by rw [List.getD_eq_getElem _ _ (hev.1.symm ▸ j.2)]; exact List.getElem_mem _
      have hc : (Gs.getD j.1 ⟨[]⟩).eval (fun s => (zVec s : ℂ)) = (((Gs.getD j.1 ⟨[]⟩).eval zVec : ℤ) : ℂ) := by change (Gs.getD j.1 ⟨[]⟩).eval (⇑(Int.castRingHom ℂ) ∘ zVec) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl
      rw [hc, hall _ hmem, Int.cast_zero, zero_mul]))
  have ⟨m₀, hm₀_eq⟩ : ∃ m₀, (Gs.findIdx? fun G => decide (G.eval zVec ≠ 0)) = some m₀ := by
    cases h : Gs.findIdx? fun G => decide (G.eval zVec ≠ 0) with | some m₀ => exact ⟨m₀, rfl⟩ | none => exfalso; obtain ⟨G, hG, hne⟩ := hex_m0; have := List.findIdx?_eq_none_iff.mp h G hG; simp [hne] at this
  have hm₀_lt : m₀ < Gs.length := (List.findIdx?_eq_some_iff_getElem.mp hm₀_eq).1
  have hm₀_pred : (Gs.getD m₀ ⟨[]⟩).eval zVec ≠ 0 := by rw [List.getD_eq_getElem _ _ hm₀_lt]; simpa using (List.findIdx?_eq_some_iff_getElem.mp hm₀_eq).2.1
  let G0 := Gs.getD m₀ ⟨[]⟩; let P0 := buildVandermondeEvalSLP S G0; let cInit := lagrangeCoeffsQ ysPad zsPad
  have hG0_mem : G0 ∈ Gs := by change Gs.getD m₀ ⟨[]⟩ ∈ Gs; rw [List.getD_eq_getElem _ _ hm₀_lt]; exact List.getElem_mem hm₀_lt
  have hys_get : ∀ i < S, ysPad.getD i (0, 0) = yApprox.getD i (0, 0) := fun i hi => by dsimp only [ysPad]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hzs_get : ∀ i < S, zsPad.getD i 0 = z₀.getD i 0 := fun i hi => by dsimp only [zsPad]; rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
  have hδ₀ : (1 : ℝ) ≤ ‖P0.eval (Fin.append (fun k => toC (cInit.getD k.1 (0, 0))) fun s => toC (ysPad.getD s.1 (0, 0)))‖ := by
    rw [buildVandermondeEvalSLP_eval, show (fun s : Fin S => ∑ k : Fin S, toC (cInit.getD k.1 (0, 0)) * toC (ysPad.getD s.1 (0, 0)) ^ k.1) = fun s => (zVec s : ℂ) from funext fun s => by rw [lagrangeCoeffsQ_eval ysPad zsPad (by simp [ysPad]) (fun u v huv => by rw [hys_get u.1 u.2, hys_get v.1 v.2]; exact hdist u v huv) s, hzs_get s.1 s.2],
      show G0.eval (fun s => (zVec s : ℂ)) = ((G0.eval zVec : ℤ) : ℂ) by change G0.eval (⇑(Int.castRingHom ℂ) ∘ zVec) = _; rw [← SLP.eval_map (Int.castRingHom ℂ)]; rfl,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; exact_mod_cast Int.natAbs_pos.mpr hm₀_pred
  have hprec_raw := ksn_prec_bound_ineq (hprec G0 hG0_mem); set R : ℝ := max ((2 : ℝ) ^ M_bits) (D : ℝ); set Λ : ℝ := (D + 1 : ℝ) * ((2 : ℝ) ^ M_bits + (D : ℝ)) ^ D
  have hR1 : 1 ≤ R := (one_le_pow₀ (by norm_num)).trans (le_max_left _ _); have h3 : (1 : ℝ) ≤ 2 * (2 * Λ) ^ S := by have hL1 : (1 : ℝ) ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) D]) (one_le_pow₀ (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := M_bits), Nat.cast_nonneg (α := ℝ) D])); have : (1 : ℝ) ≤ (2 * Λ) ^ S := one_le_pow₀ (by linarith); linarith
  have hprec_seq : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (2 : ℝ) ^ (-(prec : ℤ)) ≤ min 1 (1 / (4 * (2 * Λ) ^ S)) := by
    have hA1 : (1 : ℝ) ≤ (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth := one_le_pow₀ (by have : (1 : ℝ) ≤ (2 ^ (P0.size + 1) * R) ^ P0.deg := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hR1); linarith)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(prec : ℤ)) := by positivity
    exact le_min ((div_le_one_of_le₀ h3 (by positivity)).trans' (by nlinarith : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * (2 : ℝ) ^ (-(prec : ℤ)) < 1 / (2 * (2 * Λ) ^ S)).le) (by nlinarith [hprec_raw, hpos, hA1, show 1 / (4 * (2 * Λ) ^ S) = (1 / 2) * (1 / (2 * (2 * Λ) ^ S)) by ring])
  have hdeg_P0 : ∀ (v : Fin S → ℂ) (j : Fin S), (P0.eval (Fin.append (Function.update (Polynomial.C ∘ v) j Polynomial.X) (Polynomial.C ∘ fun s : Fin S => toC (ysPad.getD s.1 (0, 0))))).natDegree ≤ D := fun v j => by
    rw [buildVandermondeEvalSLP_eval, ← SLP.aeval_toMvPolynomial]; refine ksn_base_homog transvAct hinv ψ hψ B₁ Wθ VS hB₁ hWθ hVS α hα hlin G0 hG0_mem _ fun s => (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le 1).2 ⟨Nat.zero_le _, fun k _ => by
      by_cases hkj : k = j
      · subst hkj; rw [Function.comp_apply, Function.update_self, Function.comp_apply]; exact Polynomial.natDegree_mul_le.trans (by rw [← map_pow, Polynomial.natDegree_C]; exact (Polynomial.natDegree_X_le).trans (by omega))
      · rw [Function.comp_apply, Function.update_of_ne hkj, Function.comp_apply, Function.comp_apply, ← map_pow, ← map_mul, Polynomial.natDegree_C]; omega⟩)
  have hseq := vandermondeSeqRoundP_nonvanishing hO P0 D prec cInit ysPad (one_le_pow₀ (by norm_num)) zero_lt_one hc_norm (fun s => by rw [hys_get s.1 s.2]; exact hy_norm s) hdeg_P0 hδ₀ hprec_seq
  set res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O
  have hres1 : res.1 = (vandermondeSeqRoundP P0 D prec cInit ysPad).run O := by dsimp only [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', D, Gs, zVec, G0, P0, cInit, ysPad, zsPad, hm₀_eq, Option.getD_some]
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := by dsimp only [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', D, Gs]
  refine ⟨hres1 ▸ hseq.1, fun c hc => by rw [hres1] at hc; exact hseq.2.1 c hc, m₀, hev.1 ▸ hm₀_lt, ?_⟩
  set tC : Fin S → ℂ := fun k => (res.1.getD k.1 0 : ℂ); set yEx : Fin S → ℂ := fun s => (pts.getD s.1 ⟨[]⟩).eval ℓ; set yTilde : Fin S → ℂ := fun s => toC (ysPad.getD s.1 (0, 0)); set yRat : Fin (S + S) → ℚ × ℚ := Fin.append (fun k => ((res.1.getD k.1 0 : ℚ), 0)) (fun s => ysPad.getD s.1 (0, 0))
  have ht_nb : ∀ k : Fin S, ‖tC k‖ ≤ R := fun k => by
    have hlt : k.1 < res.1.length := by rw [hres1, hseq.1]; exact k.2
    obtain ⟨hk1, hk2⟩ := hseq.2.1 _ (by rw [← hres1]; exact List.getD_eq_getElem res.1 0 hlt ▸ List.getElem_mem hlt)
    rw [show tC k = (res.1.getD k.1 0 : ℂ) from rfl, Complex.norm_intCast, abs_of_nonneg (Int.cast_nonneg hk1)]; exact (Int.cast_le.2 hk2).trans (le_max_right _ _)
  have hsm1_le : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * ((0 : ℝ) + (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 := by rw [zero_add]; exact hprec_seq.trans (min_le_left _ _)
  have hsm2_le : (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * ((2 : ℝ) ^ (-(prec : ℤ)) + (2 : ℝ) ^ (-(prec : ℤ))) ≤ 1 := (mul_le_mul_of_nonneg_left (by rw [← two_mul]; exact le_add_of_nonneg_left (by positivity)) (by positivity)).trans (hprec_raw.le.trans (div_le_one_of_le₀ h3 (by positivity)))
  have hsm1 := SLP.norm_evalApprox_sub_eval_le_of_deg P0 (Fin.append tC yTilde) yRat prec hR1 (fun i => Fin.addCases (fun k => by simp only [Fin.append_left]; exact ht_nb k) (fun s => by simp only [Fin.append_right, yTilde, hys_get s.1 s.2]; exact (hy_norm s).trans (le_max_left _ _)) i) le_rfl (fun i => Fin.addCases (fun k => by simp only [yRat, Fin.append_left, tC, toC_intCast, sub_self, norm_zero, le_rfl]) (fun s => by simp only [yRat, Fin.append_right, yTilde, sub_self, norm_zero, le_rfl]) i) hsm1_le
  have hsm2 := SLP.norm_evalApprox_sub_eval_le_of_deg P0 (Fin.append tC yEx) yRat prec hR1 (fun i => Fin.addCases (fun k => by simp only [Fin.append_left]; exact ht_nb k) (fun s => by simp only [Fin.append_right, yEx]; exact (hy_ex_norm s).trans (le_max_left _ _)) i) (by positivity) (fun i => Fin.addCases (fun k => by simp only [yRat, Fin.append_left, tC, toC_intCast, sub_self, norm_zero]; positivity) (fun s => by simp only [yRat, Fin.append_right, yEx, hys_get s.1 s.2]; exact hy_approx s) i) hsm2_le
  have hdiff : ‖P0.eval (Fin.append tC yEx) - P0.eval (Fin.append tC yTilde)‖ < 1 / (2 * (2 * Λ) ^ S) := by
    have htri := (norm_add_le (-(toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yEx))) (toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yTilde))).trans (by rw [norm_neg]); rw [show -(toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yEx)) + (toC (P0.evalApprox prec yRat) - P0.eval (Fin.append tC yTilde)) = P0.eval (Fin.append tC yEx) - P0.eval (Fin.append tC yTilde) by ring] at htri
    linarith [hsm1, hsm2, hprec_raw, show (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * ((2 : ℝ) ^ (-(prec : ℤ)) + (2 : ℝ) ^ (-(prec : ℤ))) + (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * ((0 : ℝ) + (2 : ℝ) ^ (-(prec : ℤ))) = (4 * (2 ^ (P0.size + 1) * R) ^ P0.deg) ^ P0.depth * ((2 : ℝ) ^ (-(prec : ℤ)) + 2 * (2 : ℝ) ^ (-(prec : ℤ))) by ring]
  have hP0_pos : 0 < ‖P0.eval (Fin.append tC yEx)‖ := by have htri := norm_sub_norm_le (P0.eval (Fin.append tC yTilde)) (P0.eval (Fin.append tC yEx)); rw [norm_sub_rev] at htri; linarith [show 1 / (2 * Λ) ^ S ≤ ‖P0.eval (Fin.append tC yTilde)‖ by simpa [hres1, tC, yTilde] using hseq.2.2, show (0 : ℝ) < 1 / (2 * (2 * Λ) ^ S) by positivity, show 1 / (2 * Λ) ^ S - 1 / (2 * (2 * Λ) ^ S) = 1 / (2 * (2 * Λ) ^ S) by ring]
  rw [show ((res.2.getD m₀ ⟨[]⟩).eval ℓ : ℂ) = P0.eval (Fin.append tC yEx) by rw [hres2, composeTschirnhausSLPs_eval S pts res.1 Gs ℓ m₀ hm₀_lt, buildVandermondeEvalSLP_eval]; congr 1; funext s; exact Fintype.sum_equiv (finCongr (hres1 ▸ hseq.1)) _ _ fun k => rfl]; exact norm_pos_iff.mp hP0_pos

theorem mProjKSNTschirnhausP_measure_le {n d₀ dS S N₁ : ℕ} (O : GOracle) (transvAct : Fin N₁ → Fin S → Fin S) (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ) :
    let D := d₀ + dS; let rr := ψ.length; let Bψ := (ψ.map bitLen).foldr max 2; let Gbase := D ^ 2 * rr + 4 * D ^ 2 * rr * S + (D + 1) ^ 4 * (22 * rr ^ 2 + 12) + rr + 4
    let ptsG := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).gates.length).sum; let ptsCB := ((List.range S).map fun s => ((pts.getD s ⟨[]⟩).gates.map SLPGate.constBits).sum).sum
    let ptsD := ((List.range S).map fun s => (pts.getD s ⟨[]⟩).deg).foldr max 1; let hG := S * (2 * S + 3) + 1; let Dz := (2 * S + 3) * (ptsD + 1); let Gtot := 1 + (ptsG + S * (hG + 2)) + Gbase + 1
    ∀ F ∈ (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O |>.2, F.gates.length ≤ Gtot ∧ F.depth ≤ Gtot ∧ F.deg ≤ max Dz (((D + 1) ^ 2 * (2 + S + 3 * rr + D + 6) + 2) * (Dz + 1)) ∧ F.size ≤ 3 + (ptsG + S * (hG + 2)) + (ptsCB + S * (S * bitLen (D : ℤ) + 2 * S + 6)) + (Gbase + ringEntryConstBits (mProjKSNRingEntries rr S N₁ transvAct B₁ Wθ VS) + Bψ * Gbase) + 2 := by
  intro D rr Bψ Gbase ptsG ptsCB ptsD hG Dz Gtot F hF; obtain ⟨hrows, hcols, hel, hterms⟩ := mProjKSNRingEntries_dims rr S N₁ transvAct B₁ Wθ VS
  have hmeas := ringSLPBerkowitzDet_measure_le (maxTerms := S) ψ hψ (mProjKSNRingEntries rr S N₁ transvAct B₁ Wθ VS) (hrows.trans hB₁) (fun row hr => (hcols row hr).trans (by rw [hWθ, hVS])) hel (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl))
  set Gs := ringSLPBerkowitzDet ψ D (mProjKSNRingEntries rr S N₁ transvAct B₁ Wθ VS); set res := (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).run O; let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); let P0 := buildVandermondeEvalSLP S (Gs.getD ((Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0) ⟨[]⟩)
  have hres1 : res.1 = (vandermondeSeqRoundP P0 D prec (lagrangeCoeffsQ ysPad ((List.range S).map fun s => z₀.getD s 0)) ysPad).run O := by dsimp [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', D, rr, Gs, P0, ysPad]
  have hres2 : res.2 = composeTschirnhausSLPs S pts res.1 Gs := by dsimp [res]; unfold mProjKSNTschirnhausP ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', D, rr, Gs]
  have ht_spec := hres1 ▸ ksn_seqRound_bounds O P0 D prec _ ysPad
  have ht_cb : (res.1.map bitLen).sum ≤ S * bitLen (D : ℤ) := (SExpr.sum_map_le res.1 bitLen (bitLen (D : ℤ)) fun c hc => by obtain ⟨_, _⟩ := ht_spec.2 c hc; exact Nat.succ_le_succ (Nat.size_le_size (by omega))).trans (by rw [ht_spec.1])
  have hcomp := composeTschirnhausSLPs_measure_le S pts res.1 Gs; rw [hres2] at hF; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hF
  have hj' : j < Gs.length := hcomp.1 ▸ hj; obtain ⟨hGg, _, hGd, hGs⟩ := hmeas (Gs.getD j ⟨[]⟩) (by rw [List.getD_eq_getElem _ _ hj']; exact List.getElem_mem hj'); obtain ⟨hFg, hFs, hFd⟩ := hcomp.2 j hj'
  rw [List.getD_eq_getElem _ ⟨[]⟩ hj, ht_spec.1] at hFg hFs hFd
  have hmul : S * ((res.1.map bitLen).sum + 2 * S + 1 + 5) ≤ S * (S * bitLen (D : ℤ) + 2 * S + 6) := Nat.mul_le_mul_left S (by omega)
  have hGs' : (Gs.getD j ⟨[]⟩).size ≤ Gbase + ringEntryConstBits (mProjKSNRingEntries rr S N₁ transvAct B₁ Wθ VS) + Bψ * Gbase := hGs
  dsimp only [D, rr, Gtot, hG, ptsG, ptsCB, Gbase, Bψ] at hFg hFs hGg hGs' hmul ⊢
  refine ⟨by omega, (depth_le_length _).trans (by omega), hFd.trans (max_le_max_left Dz (Nat.mul_le_mul_right _ hGd)), by omega⟩

private lemma ksn_seqRound_cost {O : GOracle} {K₀ : ℕ} (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    {S : ℕ} (P : SLP (S + S)) (D prec M_in : ℕ) (cInit yApprox : List (ℚ × ℚ)) (hDM : D ≤ M_in)
    (hc : ∀ k < S, ‖toC (cInit.getD k (0, 0))‖ ≤ (2 : ℝ) ^ M_in) (hy : ∀ s < S, ‖toC (yApprox.getD s (0, 0))‖ ≤ (2 : ℝ) ^ M_in) :
    (vandermondeSeqRoundP P D prec cInit yApprox).cost O ≤ S * ((S + D + 1) * (K₀ * 3 ^ K₀) + ((D + 1) * (P.size + (S + S) + 1) + 2 * D + 3) * (K₀ * ((P.deg * (P.size + M_in + D + 3) + prec + 5) + 2) ^ K₀)) := by
  unfold vandermondeSeqRoundP; rw [Prog.cost_bind, Prog.cost_pure', add_zero]; set ysPad := (List.range S).map fun s => yApprox.getD s (0, 0)
  let Inv : List (ℚ × ℚ) × List ℤ → Prop := fun acc => acc.1.length = S ∧ ∀ q ∈ acc.1, ‖toC q‖ ≤ (2 : ℝ) ^ M_in
  refine (cost_foldlM_le_inv O Inv _ (List.finRange S) _ ⟨by simp, fun q hq => by rcases List.mem_map.1 hq with ⟨k, hk, rfl⟩; exact hc k (List.mem_range.1 hk)⟩ ?_ ?_).trans (by rw [List.length_finRange])
  · intro s hs j _; simp only [Prog.run_bind, ksn_run_pure']; refine ⟨by simp [hs.1], fun q hq => ?_⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hq
    by_cases hij : i = j.1
    · simp only [hij, List.getElem_set_self]; set m := min (argmaxSqNorm ((vandermondeRoundStepP P D prec (s.1.set j.1 (0, 0) ++ ysPad) (Fin.castAdd S j)).run O)) D
      rw [show toC ((m : ℚ), 0) = (m : ℂ) from Complex.ext (by simp [toC]) (by simp [toC]), Complex.norm_natCast]; exact (Nat.cast_le.2 (min_le_right _ _)).trans ((by exact_mod_cast Nat.lt_two_pow_self.le : (D : ℝ) ≤ (2 : ℝ) ^ D).trans (pow_le_pow_right₀ (by norm_num) hDM))
    · rw [List.getElem_set_ne (Ne.symm hij)]; exact hs.2 _ (List.getElem_mem (by simp at hi; omega))
  · intro s hs j _; rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    have hbase_n : ∀ i : Fin (S + S), ‖toC ((s.1.set j.1 (0, 0) ++ ysPad).getD i.1 (0, 0))‖ ≤ (2 : ℝ) ^ M_in := fun i => by
      by_cases hlt : i.1 < S
      · rw [List.getD_append _ _ _ _ (by simp [hs.1, hlt]), List.getD_eq_getElem _ _ (by simp [hs.1, hlt])]; by_cases hij : i.1 = j.1; simp only [hij, List.getElem_set_self, toC_zero, norm_zero]; positivity; rw [List.getElem_set_ne (Ne.symm hij)]; exact hs.2 _ (List.getElem_mem (by omega))
      · rw [List.getD_append_right _ _ _ _ (by simp [hs.1]; omega), List.length_set, hs.1, List.getD_eq_getElem _ _ (by simp [ysPad]; omega), List.getElem_map, List.getElem_range]; exact hy (i.1 - S) (by omega)
    refine Nat.add_le_add (cost_stepsP hK₀ _) ((cost_le_of_allQ_size O hK₀ _ ?_).trans (by rw [vandermondeRoundStepP_queries]; exact Nat.mul_le_mul_right _ (by omega)))
    unfold vandermondeRoundStepP; rw [allQ_bind]; refine ⟨allQ_mono O (fun q _ => by omega) _ (allQ_stepsP O _), ?_⟩
    rw [allQ_mapM]; intro w hw; rcases List.mem_map.1 hw with ⟨t, ht, rfl⟩; rw [List.mem_range] at ht
    set base := s.1.set j.1 (0, 0) ++ ysPad; set yt : Fin (S + S) → ℚ × ℚ := fun u => let b := base.getD u.1 (0, 0); if u = Fin.castAdd S j then (b.1 + (t : ℚ), b.2) else b; set C : ℝ := (2 : ℝ) ^ (P.size + M_in + D + 3)
    have hC2 : (2 : ℝ) ≤ C := (by norm_num : (2 : ℝ) = 2 ^ 1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hyt : ∀ u : Fin (S + S), ‖toC (yt u)‖ + 2 ≤ C := fun u => by
      have h1 : ‖toC (yt u)‖ ≤ (2 : ℝ) ^ (M_in + D + 1) := by
        dsimp only [yt]; split_ifs
        · rw [show toC ((base.getD u.1 (0, 0)).1 + (t : ℚ), (base.getD u.1 (0, 0)).2) = toC (base.getD u.1 (0, 0)) + (t : ℂ) from Complex.ext (by simp [toC]) (by simp [toC]), pow_succ]
          have hb : ‖(t : ℂ)‖ ≤ (2 : ℝ) ^ (M_in + D) := by rw [Complex.norm_natCast]; exact (Nat.cast_le.2 (by omega : t ≤ D)).trans ((by exact_mod_cast Nat.lt_two_pow_self.le : (D : ℝ) ≤ (2 : ℝ) ^ D).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
          exact (norm_add_le _ _).trans (by linarith [(hbase_n u).trans (pow_le_pow_right₀ (by norm_num) (show M_in ≤ M_in + D by omega))])
        · exact (hbase_n u).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2 : (2 : ℝ) ^ (M_in + D + 1) * 2 ≤ C := by rw [← pow_succ]; dsimp [C]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ (M_in + D + 1) := (by norm_num : (2 : ℝ) = 2 ^ 1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega)); linarith
    have hc0 : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ + 1 ≤ C := fun c hc0 => by
      have h1 : ‖(c : ℂ)‖ ≤ (2 : ℝ) ^ P.size := (by simpa using (SLP.abs_le_two_pow_bitLen c).trans (pow_le_pow_right₀ (by norm_num) (constBits_le_size P hc0)))
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ P.size := one_le_pow₀ (by norm_num); have h3 : (2 : ℝ) ^ P.size * 2 ≤ C := by rw [← pow_succ]; dsimp [C]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hnorm_w := (norm_evalApprox_le P prec yt hC2 hyt hc0).trans (sub_le_self _ zero_le_one); rw [show C ^ P.deg = (2 : ℝ) ^ (P.deg * (P.size + M_in + D + 3)) by dsimp [C]; rw [← pow_mul]; congr 1; ring] at hnorm_w
    have hden := den_evalApprox_dvd P prec yt
    have hrat : ∀ q : ℚ, q.den ∣ 2 ^ prec → |(q : ℝ)| ≤ (2 : ℝ) ^ (P.deg * (P.size + M_in + D + 3)) → ratSize (q * (2 : ℚ) ^ prec) ≤ P.deg * (P.size + M_in + D + 3) + prec + 4 := fun q hqd hqb => by
      obtain ⟨m, hm⟩ := hqd; have hq : q * (2 : ℚ) ^ prec = ((q.num * (m : ℤ) : ℤ) : ℚ) := by rw [show (2 : ℚ) ^ prec = (q.den : ℚ) * (m : ℚ) by exact_mod_cast hm, ← mul_assoc, Rat.mul_den_eq_num]; push_cast; ring
      rw [hq]; set z : ℤ := q.num * (m : ℤ); have hna_R : (z.natAbs : ℝ) ≤ (2 : ℝ) ^ (P.deg * (P.size + M_in + D + 3) + prec) := by
        have h1 : (z : ℝ) = (q : ℝ) * (2 : ℝ) ^ prec := by exact_mod_cast hq.symm
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, show |(z : ℝ)| = |(q : ℝ)| * (2 : ℝ) ^ prec by rw [h1, abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) prec)], pow_add]; exact mul_le_mul_of_nonneg_right hqb (by positivity)
      have hb1 := bitLen_le_of_natAbs_le (by exact_mod_cast hna_R); unfold ratSize; simp only [Rat.num_intCast, Rat.den_intCast]; change bitLen z + bitLen 1 ≤ _; rw [SExpr.bitLen_one]; omega
    rw [allQ_bind]; refine ⟨by change ratSize _ ≤ _ ∧ True; exact ⟨(hrat _ hden.1 ((Complex.abs_re_le_norm _).trans hnorm_w)).trans (by omega), trivial⟩, ?_⟩
    rw [allQ_bind]; exact ⟨by change ratSize _ ≤ _ ∧ True; exact ⟨(hrat _ hden.2 ((Complex.abs_im_le_norm _).trans hnorm_w)).trans (by omega), trivial⟩, trivial⟩

private lemma ksn_cost_arith (K₀ M D S N₁ rr prec ptsS zB yB Gtot gd gm p0s p0d totT : ℕ) (hM2 : 2 ≤ M)
    (hDM : D ≤ M) (hSM : S ≤ M) (hN1M : N₁ ≤ M) (hrM : rr ≤ M) (hpM : prec ≤ M) (hptsM : ptsS ≤ M) (hzM : zB ≤ M) (hyM : yB ≤ M)
    (htotT : totT ≤ 2 * M ^ 4) (hGtot : Gtot ≤ 500 * M ^ 7) (hgd : gd ≤ 40 * M ^ 3) (hgm : gm ≤ 1000 * M ^ 7) (hp0s : p0s ≤ 1020 * M ^ 7) (hp0d : p0d ≤ 160 * M ^ 4)
    (c0 c1 c2 c3 c4 : ℕ) (hc0 : c0 ≤ (D * D * rr * S * (N₁ + 1) + 1) * (K₀ * 3 ^ K₀)) (hc1 : c1 ≤ ((D + 1) ^ 4 * (rr + 1) ^ 2 + totT + 1) * (K₀ * 3 ^ K₀))
    (hc2 : c2 ≤ (Gtot * gd * (gm + zB) + S ^ 3 * (yB + zB + 1) + 1) * (K₀ * 3 ^ K₀))
    (hc3 : c3 ≤ S * ((S + D + 1) * (K₀ * 3 ^ K₀) + ((D + 1) * (p0s + (S + S) + 1) + 2 * D + 3) * (K₀ * ((p0d * (p0s + 20 * M ^ 2 + D + 3) + prec + 5) + 2) ^ K₀)))
    (hc4 : c4 ≤ (ptsS + S * (S + 1) ^ 2 + rr * (ptsS + S * (S + 1) ^ 2 + gm + 1) + 1) * (K₀ * 3 ^ K₀)) :
    c0 + (c1 + (c2 + (c3 + c4))) ≤ 30000000 * M ^ 18 * (K₀ * 3 ^ K₀) + 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by
  have hp : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have h1 : ∀ k, 1 ≤ M ^ k := fun k => Nat.one_le_pow k M (by omega); have hMp : ∀ k, 1 ≤ k → M ≤ M ^ k := fun k hk => by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) hk
  have hc0' : c0 ≤ 3 * M ^ 5 * (K₀ * 3 ^ K₀) := hc0.trans (Nat.mul_le_mul_right _ (by have ha : D * D * rr * S * (N₁ + 1) ≤ 2 * M ^ 5 := (Nat.mul_le_mul ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hDM hDM) hrM) hSM).trans (by ring_nf; exact le_rfl)) (show N₁ + 1 ≤ 2 * M by omega)).trans (by ring_nf; exact le_rfl); have := h1 5; omega))
  have hc1' : c1 ≤ 70 * M ^ 6 * (K₀ * 3 ^ K₀) := hc1.trans (Nat.mul_le_mul_right _ (by have ha : (D + 1) ^ 4 * (rr + 1) ^ 2 ≤ 64 * M ^ 6 := (Nat.mul_le_mul (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 4) (Nat.pow_le_pow_left (show rr + 1 ≤ 2 * M by omega) 2)).trans (by ring_nf; exact le_rfl); have := hp (a := 4) (b := 6) (by omega); have := h1 6; omega))
  have hc2' : c2 ≤ 21000000 * M ^ 18 * (K₀ * 3 ^ K₀) := hc2.trans (Nat.mul_le_mul_right _ (by have ha : Gtot * gd * (gm + zB) ≤ 20020000 * M ^ 17 := (Nat.mul_le_mul (Nat.mul_le_mul hGtot hgd) (by have := hMp 7 (by omega); omega : gm + zB ≤ 1001 * M ^ 7)).trans (by ring_nf; exact le_rfl); have hb : S ^ 3 * (yB + zB + 1) ≤ 3 * M ^ 4 := (Nat.mul_le_mul (Nat.pow_le_pow_left hSM 3) (show yB + zB + 1 ≤ 3 * M by omega)).trans (by ring_nf; exact le_rfl); have := hp (a := 17) (b := 18) (by omega); have := hp (a := 4) (b := 18) (by omega); have := h1 18; omega))
  have hc3' : c3 ≤ 3 * M ^ 2 * (K₀ * 3 ^ K₀) + 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by
    have hq : p0d * (p0s + 20 * M ^ 2 + D + 3) + prec + 5 ≤ 200000 * M ^ 11 := by
      have ha : p0s + 20 * M ^ 2 + D + 3 ≤ 1050 * M ^ 7 := by have := hp (a := 2) (b := 7) (by omega); have := hMp 7 (by omega); have := h1 7; omega
      have hb : p0d * (p0s + 20 * M ^ 2 + D + 3) ≤ 168000 * M ^ 11 := (Nat.mul_le_mul hp0d ha).trans (by rw [show 160 * M ^ 4 * (1050 * M ^ 7) = 168000 * M ^ 11 by ring])
      have := hMp 11 (by omega); have := h1 11; omega
    have hm : (D + 1) * (p0s + (S + S) + 1) + 2 * D + 3 ≤ 2100 * M ^ 8 := by
      have ha : p0s + (S + S) + 1 ≤ 1030 * M ^ 7 := by have := hMp 7 (by omega); have := h1 7; omega
      have hb : (D + 1) * (p0s + (S + S) + 1) ≤ 2060 * M ^ 8 := (Nat.mul_le_mul (show D + 1 ≤ 2 * M by omega) ha).trans (by rw [show 2 * M * (1030 * M ^ 7) = 2060 * M ^ 8 by ring])
      have := hMp 8 (by omega); have := h1 8; omega
    refine hc3.trans ((Nat.mul_le_mul hSM (Nat.add_le_add (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (show S + D + 1 ≤ 3 * M by omega)) (Nat.mul_le_mul hm (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (Nat.add_le_add_right hq 2) K₀))))).trans ?_)
    rw [Nat.mul_add, show M * (3 * M * (K₀ * 3 ^ K₀)) = 3 * M ^ 2 * (K₀ * 3 ^ K₀) by ring, show M * (2100 * M ^ 8 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀)) = 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) by ring]
  have hc4' : c4 ≤ 1100 * M ^ 8 * (K₀ * 3 ^ K₀) := hc4.trans (Nat.mul_le_mul_right _ (by have h1a : S * (S + 1) ^ 2 ≤ 4 * M ^ 3 := (Nat.mul_le_mul hSM (Nat.pow_le_pow_left (show S + 1 ≤ 2 * M by omega) 2)).trans (by ring_nf; exact le_rfl); have h2a : rr * (ptsS + S * (S + 1) ^ 2 + gm + 1) ≤ 1010 * M ^ 8 := (Nat.mul_le_mul hrM (show ptsS + S * (S + 1) ^ 2 + gm + 1 ≤ 1010 * M ^ 7 by have := hp (a := 3) (b := 7) (by omega); have := hMp 7 (by omega); have := h1 7; omega)).trans (by ring_nf; exact le_rfl); have := hp (a := 3) (b := 8) (by omega); have := hMp 8 (by omega); have := h1 8; omega))
  have := hp (a := 5) (b := 18) (by omega); have := hp (a := 6) (b := 18) (by omega); have := hp (a := 8) (b := 18) (by omega); have := hp (a := 2) (b := 18) (by omega)
  have hmul := Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (show 3 * M ^ 5 + 70 * M ^ 6 + 21000000 * M ^ 18 + 3 * M ^ 2 + 1100 * M ^ 8 ≤ 30000000 * M ^ 18 by omega)
  exact (Nat.add_le_add hc0' (Nat.add_le_add hc1' (Nat.add_le_add hc2' (Nat.add_le_add hc3' hc4')))).trans (by rw [show 3 * M ^ 5 * (K₀ * 3 ^ K₀) + (70 * M ^ 6 * (K₀ * 3 ^ K₀) + (21000000 * M ^ 18 * (K₀ * 3 ^ K₀) + ((3 * M ^ 2 * (K₀ * 3 ^ K₀) + 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀)) + 1100 * M ^ 8 * (K₀ * 3 ^ K₀)))) = (3 * M ^ 5 + 70 * M ^ 6 + 21000000 * M ^ 18 + 3 * M ^ 2 + 1100 * M ^ 8) * (K₀ * 3 ^ K₀) + 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) by ring]; exact Nat.add_le_add_right hmul _)
private lemma ksn_gs_bounds {M D S rr : ℕ} (hM2 : 2 ≤ M) (hDM : D ≤ M) (hSM : S ≤ M) (hrM : rr ≤ M) (hψ : 1 ≤ rr) (ψ : List ℤ) (hrr : ψ.length = rr) (hψM : (ψ.map bitLen).foldr max 2 ≤ M) (entries : List (List (List (ℤ × List (ℤ × Fin S))))) (hrows : entries.length = D) (hcols : ∀ row ∈ entries, row.length = D) (hel : ∀ row ∈ entries, ∀ e ∈ row, e.length = rr) (hterms : ∀ row ∈ entries, ∀ e ∈ row, ∀ lin ∈ e, lin.2.length = S) (hcbM : ringEntryConstBits entries ≤ M) (z₀ : List ℤ) :
    let Gs := ringSLPBerkowitzDet ψ D entries; let G0 := Gs.getD ((Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0) ⟨[]⟩; let P0 := buildVandermondeEvalSLP S G0
    Gs.length = rr ∧ (Gs.map fun G => G.gates.length).sum ≤ 500 * M ^ 7 ∧ (Gs.map SLP.deg).foldr max 1 ≤ 40 * M ^ 3 ∧ (Gs.map SLP.size).foldr max 1 ≤ 1000 * M ^ 7 ∧ P0.size ≤ 1020 * M ^ 7 ∧ P0.deg ≤ 160 * M ^ 4 ∧ (entries.map fun row => (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum).sum ≤ 2 * M ^ 4 := by
  subst hrr; intro Gs G0 P0; have hGs_len : Gs.length = ψ.length := (ringSLPBerkowitzDet_eval (K := ZMod 1) ψ hψ entries hrows hcols hel 0 (Subsingleton.elim _ _)).1
  have hmeas := ringSLPBerkowitzDet_measure_le (maxTerms := S) ψ hψ entries hrows hcols hel (fun row hr e he lin hl => le_of_eq (hterms row hr e he lin hl))
  have hp : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => Nat.pow_le_pow_right (by omega) h; have h1 : ∀ k, 1 ≤ M ^ k := fun k => Nat.one_le_pow k M (by omega); have hMp : ∀ k, 1 ≤ k → M ≤ M ^ k := fun k hk => by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ M) hk
  have hM2sq : 4 ≤ M ^ 2 := by nlinarith
  have hGbase_le : D ^ 2 * ψ.length + 4 * D ^ 2 * ψ.length * S + (D + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4 ≤ 500 * M ^ 6 := by
    have ha : D ^ 2 * ψ.length ≤ M ^ 3 := (Nat.mul_le_mul (Nat.pow_le_pow_left hDM 2) hrM).trans (by ring_nf; exact le_rfl)
    have hb : 4 * D ^ 2 * ψ.length * S ≤ 4 * M ^ 4 := by rw [show 4 * D ^ 2 * ψ.length * S = 4 * (D ^ 2 * ψ.length * S) by ring]; exact (Nat.mul_le_mul_left 4 (Nat.mul_le_mul ha hSM)).trans (by rw [show 4 * (M ^ 3 * M) = 4 * M ^ 4 by ring])
    have hc1 : (D + 1) ^ 4 ≤ 16 * M ^ 4 := (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 4).trans (by rw [show (2 * M) ^ 4 = 16 * M ^ 4 by ring])
    have hc2 : 22 * ψ.length ^ 2 + 12 ≤ 25 * M ^ 2 := by have := Nat.pow_le_pow_left hrM 2; nlinarith
    have hc : (D + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) ≤ 400 * M ^ 6 := (Nat.mul_le_mul hc1 hc2).trans (by rw [show 16 * M ^ 4 * (25 * M ^ 2) = 400 * M ^ 6 by ring])
    have := hp (a := 3) (b := 6) (by omega); have := hp (a := 4) (b := 6) (by omega); have := hMp 6 (by omega); have := h1 6; omega
  have hG_le : ∀ G ∈ Gs, G.gates.length ≤ 500 * M ^ 6 ∧ G.deg ≤ 40 * M ^ 3 ∧ G.size ≤ 1000 * M ^ 7 := fun G hG => by
    obtain ⟨hGg, _, hGd, hGs⟩ := hmeas G hG
    have hGd' : G.deg ≤ 40 * M ^ 3 := hGd.trans (by have ha : (D + 1) ^ 2 * (2 + S + 3 * ψ.length + D + 6) ≤ 36 * M ^ 3 := (Nat.mul_le_mul (Nat.pow_le_pow_left (show D + 1 ≤ 2 * M by omega) 2) (show _ ≤ 9 * M by omega)).trans (by ring_nf; exact le_rfl); have := h1 3; omega)
    have hGs' : G.size ≤ 1000 * M ^ 7 := by have hGs0 : G.size ≤ (D ^ 2 * ψ.length + 4 * D ^ 2 * ψ.length * S + (D + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) + ringEntryConstBits entries + (ψ.map bitLen).foldr max 2 * (D ^ 2 * ψ.length + 4 * D ^ 2 * ψ.length * S + (D + 1) ^ 4 * (22 * ψ.length ^ 2 + 12) + ψ.length + 4) := hGs; have ha := (Nat.mul_le_mul hψM hGbase_le).trans (by rw [show M * (500 * M ^ 6) = 500 * M ^ 7 by ring]); have hcb7 := hcbM.trans (hMp 7 (by omega)); have h67 : 500 * M ^ 6 ≤ 250 * M ^ 7 := (by rw [show M ^ 7 = M ^ 6 * M by ring]; nlinarith [h1 6]); omega
    exact ⟨hGg.trans hGbase_le, hGd', hGs'⟩
  have hG0_le : G0.size ≤ 1000 * M ^ 7 ∧ G0.deg ≤ 40 * M ^ 3 := by
    by_cases hlt : (Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0 < Gs.length
    · have hm : G0 ∈ Gs := by dsimp [G0]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
      exact ⟨(hG_le G0 hm).2.2, (hG_le G0 hm).2.1⟩
    · have : G0 = ⟨[]⟩ := List.getD_eq_default Gs ⟨[]⟩ (by omega); rw [this]; exact ⟨by simp [SLP.size], by simp [SLP.deg, SLP.degs]⟩
  have hP0_meas := buildVandermondeEvalSLP_measure_le S G0
  have hP0_sz : P0.size ≤ 1020 * M ^ 7 := hP0_meas.2.1.trans (by have h1a : S * (2 * S + 3) ≤ 4 * M ^ 2 := (Nat.mul_le_mul hSM (show 2 * S + 3 ≤ 4 * M by omega)).trans (by ring_nf; exact le_rfl); have h2a : S * (S * (2 * S + 3) + 1) ≤ 5 * M ^ 3 := (Nat.mul_le_mul hSM (by have := h1 2; omega : S * (2 * S + 3) + 1 ≤ 5 * M ^ 2)).trans (by rw [show M * (5 * M ^ 2) = 5 * M ^ 3 by ring]); have h3a : S * (2 * S + 1) ≤ 3 * M ^ 2 := (Nat.mul_le_mul hSM (show 2 * S + 1 ≤ 3 * M by omega)).trans (by ring_nf; exact le_rfl); have := hp (a := 2) (b := 7) (by omega); have := hp (a := 3) (b := 7) (by omega); have := h1 7; omega)
  have hP0_deg : P0.deg ≤ 160 * M ^ 4 := hP0_meas.2.2.trans (max_le ((show 2 * S + 3 ≤ 4 * M by omega).trans ((Nat.mul_le_mul_left 4 (hMp 4 (by omega))).trans (Nat.mul_le_mul_right (M ^ 4) (by decide)))) ((Nat.mul_le_mul hG0_le.2 (show 2 * S + 4 ≤ 4 * M by omega)).trans (by ring_nf; exact le_rfl)))
  have htotT : (entries.map fun row => (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum).sum ≤ 2 * M ^ 4 := by
    have h1a := SExpr.sum_map_le entries (fun row => (row.map fun e => (e.map fun lin => lin.2.length + 1).sum).sum) (D * (ψ.length * (S + 1))) fun row hrow => (SExpr.sum_map_le row _ (ψ.length * (S + 1)) fun e he => (SExpr.sum_map_le e _ (S + 1) fun lin hl => by rw [hterms row hrow e he lin hl]).trans (by rw [hel row hrow e he])).trans (by rw [hcols row hrow])
    rw [hrows] at h1a; exact h1a.trans ((Nat.mul_le_mul hDM (Nat.mul_le_mul hDM (Nat.mul_le_mul hrM (show S + 1 ≤ 2 * M by omega)))).trans (by ring_nf; exact le_rfl))
  refine ⟨hGs_len, (SExpr.sum_map_le Gs _ (500 * M ^ 6) fun G hG => (hG_le G hG).1).trans (by rw [hGs_len]; exact (Nat.mul_le_mul_right _ hrM).trans (by ring_nf; exact le_rfl)), ksn_max_le (by have := h1 3; omega) fun a ha => by rcases List.mem_map.1 ha with ⟨G, hG, rfl⟩; exact (hG_le G hG).2.1, ksn_max_le (by have := h1 7; omega) fun a ha => by rcases List.mem_map.1 ha with ⟨G, hG, rfl⟩; exact (hG_le G hG).2.2, hP0_sz, hP0_deg, htotT⟩
private lemma ksn_cost_prep {O : GOracle} (K₀ : ℕ) (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) {n d₀ dS : ℕ} (M D S N₁ rr prec : ℕ) (hM2 : 2 ≤ M) (hDM : D ≤ M) (hSM : S ≤ M) (hN1M : N₁ ≤ M) (hrM : rr ≤ M) (hpM : prec ≤ M) (transvAct : Fin N₁ → Fin S → Fin S) (ψ : List ℤ) (hψ : 1 ≤ ψ.length) (hrr : ψ.length = rr) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (hB₁ : B₁.length = D) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS) (hD : d₀ + dS = D) (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (hψM : (ψ.map bitLen).foldr max 2 ≤ M) (hcbM : ringEntryConstBits (mProjKSNRingEntries rr S N₁ transvAct B₁ Wθ VS) ≤ M) (hptsM : (pts.map SLP.size).sum ≤ M) (hzM : (z₀.map bitLen).foldr max 1 ≤ M) (hyM : (yApprox.map approxSize).foldr max 1 ≤ M) :
    (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).cost O ≤ 30000000 * M ^ 18 * (K₀ * 3 ^ K₀) + 2100 * M ^ 9 * (K₀ * (200000 * M ^ 11 + 2) ^ K₀) := by
  subst hrr; subst hD; let entries := mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS; let Gs := ringSLPBerkowitzDet ψ (d₀ + dS) entries
  let G0 := Gs.getD ((Gs.findIdx? fun G => decide (G.eval (fun s : Fin S => z₀.getD s.1 0) ≠ 0)).getD 0) ⟨[]⟩; let P0 := buildVandermondeEvalSLP S G0
  obtain ⟨hrows, hcols, hel, hterms⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  obtain ⟨hGs_len, htotG, hmaxDeg, hmaxSz, hP0_sz, hP0_deg, htotT⟩ := ksn_gs_bounds hM2 hDM hSM hrM hψ ψ rfl hψM entries (hrows.trans hB₁) (fun row hr => (hcols row hr).trans (by rw [hWθ, hVS])) hel hterms hcbM z₀
  let ysPad := (List.range S).map fun s => yApprox.getD s (0, 0); let zsPad := (List.range S).map fun s => z₀.getD s 0
  have hys : (ysPad.map approxSize).foldr max 0 ≤ 4 * M := foldr_max_le fun a ha => by
    rcases List.mem_map.1 ha with ⟨q, hq, rfl⟩; rcases List.mem_map.1 hq with ⟨s, _, rfl⟩; by_cases hs : s < yApprox.length
    · rw [List.getD_eq_getElem _ _ hs]; have hm : approxSize yApprox[s] ≤ (yApprox.map approxSize).foldr max 1 := ksn_mem_max (List.mem_map.2 ⟨yApprox[s], List.getElem_mem hs, rfl⟩); omega
    · rw [List.getD_eq_default _ _ (by omega)]; have h0 : approxSize (0, 0) = 6 := by unfold approxSize ratSize; simp [SExpr.bitLen_zero, SExpr.bitLen_one]
      omega
  have hzs : (zsPad.map bitLen).foldr max 0 ≤ M := foldr_max_le fun a ha => by
    rcases List.mem_map.1 ha with ⟨q, hq, rfl⟩; rcases List.mem_map.1 hq with ⟨s, _, rfl⟩; by_cases hs : s < z₀.length
    · rw [List.getD_eq_getElem _ _ hs]; have hm : bitLen z₀[s] ≤ (z₀.map bitLen).foldr max 1 := ksn_mem_max (List.mem_map.2 ⟨z₀[s], List.getElem_mem hs, rfl⟩); omega
    · rw [List.getD_eq_default _ _ (by omega), SExpr.bitLen_zero]; omega
  have hc3_raw : (vandermondeSeqRoundP P0 (d₀ + dS) prec (lagrangeCoeffsQ ysPad zsPad) ysPad).cost O ≤ S * ((S + (d₀ + dS) + 1) * (K₀ * 3 ^ K₀) + (((d₀ + dS) + 1) * (P0.size + (S + S) + 1) + 2 * (d₀ + dS) + 3) * (K₀ * ((P0.deg * (P0.size + 20 * M ^ 2 + (d₀ + dS) + 3) + prec + 5) + 2) ^ K₀)) := by
    refine ksn_seqRound_cost hK₀ P0 (d₀ + dS) prec (20 * M ^ 2) _ ysPad (by nlinarith) ?_ ?_
    · intro k hk; have hk' : k < (lagrangeCoeffsQ ysPad zsPad).length := by rw [lagrangeCoeffsQ_length]; simp [ysPad, hk]
      rw [List.getD_eq_getElem _ _ hk']; refine (lagrangeCoeffsQ_norm_le ysPad zsPad _ (List.getElem_mem hk')).trans (pow_le_pow_right₀ (by norm_num) ?_)
      have ha : 3 * ysPad.length * (ysPad.map approxSize).foldr max 0 ≤ 12 * M ^ 2 := (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by simp [ysPad]; exact hSM)) hys).trans (by rw [show 3 * M * (4 * M) = 12 * M ^ 2 by ring])
      have hb : ysPad.length ≤ M := by simp [ysPad]; exact hSM
      have hM_sq : M ≤ M ^ 2 := by nlinarith
      omega
    · intro s hs; have hs' : s < ysPad.length := by simp [ysPad, hs]
      rw [List.getD_eq_getElem _ _ hs']
      have h1 : approxSize ysPad[s] ≤ (ysPad.map approxSize).foldr max 0 := ksn_mem_max (List.mem_map.2 ⟨ysPad[s], List.getElem_mem hs', rfl⟩)
      have hMsq : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M (by omega)
      have h4M : 4 * M ≤ 20 * M ^ 2 := by omega
      exact (norm_toC_le_two_pow' ysPad[s]).trans (pow_le_pow_right₀ (by norm_num) (h1.trans (hys.trans h4M)))
  have ht_len : ((vandermondeSeqRoundP P0 (d₀ + dS) prec (lagrangeCoeffsQ ysPad zsPad) ysPad).run O).length = S := (ksn_seqRound_bounds O P0 (d₀ + dS) prec _ ysPad).1
  unfold mProjKSNTschirnhausP; rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
  have hrun_Gs : (ringSLPBerkowitzDetP ψ (d₀ + dS) entries).run O = Gs := by unfold ringSLPBerkowitzDetP; simp only [Prog.run_bind, ksn_run_pure', Gs]
  rw [hrun_Gs]; exact ksn_cost_arith K₀ M (d₀ + dS) S N₁ ψ.length prec (pts.map SLP.size).sum ((z₀.map bitLen).foldr max 1) ((yApprox.map approxSize).foldr max 1) (Gs.map fun (G : SLP S) => G.gates.length).sum ((Gs.map SLP.deg).foldr max 1) ((Gs.map SLP.size).foldr max 1) P0.size P0.deg _ hM2 hDM hSM hN1M hrM hpM hptsM hzM hyM htotT htotG hmaxDeg hmaxSz hP0_sz hP0_deg _ _ _ _ _ (cost_stepsP hK₀ _) (ringSLPBerkowitzDetP_cost hK₀ ψ (d₀ + dS) entries) (cost_stepsP hK₀ _) hc3_raw (by rw [ht_len, hGs_len]; exact cost_stepsP hK₀ _)
theorem mProjKSNTschirnhausP_cost {O : GOracle} (hO : Level0Spec O) {B_d₀ B_dS B_S B_N1 B_r B_mat B_pts B_z B_y B_p : ℕ → ℕ}
    (hd₀ : PolyB B_d₀) (hdS : PolyB B_dS) (hS : PolyB B_S) (hN1 : PolyB B_N1) (hr : PolyB B_r) (hmat : PolyB B_mat) (hpts : PolyB B_pts) (hz : PolyB B_z) (hy : PolyB B_y) (hp : PolyB B_p) :
    ∃ K : ℕ, ∀ (X n d₀ dS S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S) (ψ : List ℤ) (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) (pts : List (SLP n)) (z₀ : List ℤ) (yApprox : List (ℚ × ℚ)) (prec : ℕ),
      1 ≤ ψ.length → B₁.length = d₀ + dS → Wθ.length = d₀ → VS.length = dS → d₀ ≤ B_d₀ X → dS ≤ B_dS X → S ≤ B_S X → N₁ ≤ B_N1 X → ψ.length ≤ B_r X →
      (ψ.map bitLen).foldr max 2 ≤ B_mat X → ringEntryConstBits (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) ≤ B_mat X → (pts.map SLP.size).sum ≤ B_pts X → (z₀.map bitLen).foldr max 1 ≤ B_z X → (yApprox.map approxSize).foldr max 1 ≤ B_y X → prec ≤ B_p X →
      (mProjKSNTschirnhausP d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost; let B : ℕ → ℕ := fun X => B_d₀ X + B_dS X + B_S X + B_N1 X + B_r X + B_mat X + B_pts X + B_z X + B_y X + B_p X + 2
  have hB : PolyB B := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add hd₀ hdS) hS) hN1) hr) hmat) hpts) hz) hy) hp) (polyB_const 2)
  obtain ⟨K, hK⟩ : PolyB fun X => 30000000 * B X ^ 18 * (K₀ * 3 ^ K₀) + 2100 * B X ^ 9 * (K₀ * (200000 * B X ^ 11 + 2) ^ K₀) :=
    polyB_add (polyB_mul (polyB_mul (polyB_const 30000000) (polyB_pow hB 18)) (polyB_const (K₀ * 3 ^ K₀))) (polyB_mul (polyB_mul (polyB_const 2100) (polyB_pow hB 9)) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add (polyB_mul (polyB_const 200000) (polyB_pow hB 11)) (polyB_const 2)) K₀)))
  refine ⟨K, fun X n d₀ dS S N₁ transvAct ψ B₁ Wθ VS pts z₀ yApprox prec hψ hB₁ hWθ hVS hd₀X hdSX hSX hN1X hrX hψX hcbX hptsX hzX hyX hpX => (ksn_cost_prep K₀ hK₀ (B X) (d₀ + dS) S N₁ ψ.length prec (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) transvAct ψ hψ rfl B₁ Wθ VS hB₁ hWθ hVS rfl pts z₀ yApprox (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)).trans (hK X)⟩
end KSNBridgeAndProofs
end GaloisGroups.E2E.Primitive.OuterShared

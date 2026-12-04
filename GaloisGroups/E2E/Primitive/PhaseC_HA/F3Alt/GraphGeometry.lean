import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Model

set_option autoImplicit false

/-!
# Four-root lift, C(0, z), heavyAdj, and parallelogram geometry (PhaseC_HA/F3Alt/GraphGeometry.lean)
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section GraphGeometry

/-! ### Section 3: Four-root literal lift and exact `C(0, z)` / `heavyAdj` characterization -/

/-- Canonical indicator vector `e_i - e_j` in `Fin c → ZMod p`. -/
def stdRoot (p c : ℕ) (i j : Fin c) : Fin c → ZMod p :=
  fun k => (if k = i then (1 : ZMod p) else 0) - if k = j then 1 else 0

lemma tensorVec_zero_right {p a b : ℕ} (u : Fin a → ZMod p) :
    tensorVec p a b u 0 = 0 := by
  funext k; simp [tensorVec, matToVec]

lemma tensorVec_neg_left {p a b : ℕ} (u : Fin a → ZMod p) (w : Fin b → ZMod p) :
    tensorVec p a b (-u) w = -tensorVec p a b u w := by
  funext k; simp [tensorVec, matToVec]

lemma tensorVec_neg_right {p a b : ℕ} (u : Fin a → ZMod p) (w : Fin b → ZMod p) :
    tensorVec p a b u (-w) = -tensorVec p a b u w := by
  funext k; simp [tensorVec, matToVec]

lemma tensorVec_sub_right {p a b : ℕ} (u : Fin a → ZMod p) (w₁ w₂ : Fin b → ZMod p) :
    tensorVec p a b u (w₁ - w₂) = tensorVec p a b u w₁ - tensorVec p a b u w₂ := by
  rw [sub_eq_add_neg, tensorVec_add_right, tensorVec_neg_right, ← sub_eq_add_neg]

lemma tensorVec_rootVecA_neg {p c b : ℕ} (i j : Fin c) (w : Fin b → ZMod p) :
    tensorVec p (altDim p c) b (rootVecA p c j i) w =
      -tensorVec p (altDim p c) b (rootVecA p c i j) w := by
  rw [rootVecA_neg, tensorVec_neg_left]

lemma tensorVec_rootVecA_neg_neg {p c b : ℕ} (i j : Fin c) (w : Fin b → ZMod p) :
    tensorVec p (altDim p c) b (rootVecA p c j i) (-w) =
      tensorVec p (altDim p c) b (rootVecA p c i j) w := by
  rw [tensorVec_rootVecA_neg, tensorVec_neg_right, neg_neg]

/-- Any relation among at most 4 root vectors in `Fin (altDim p c) → ZMod p` (`9 ≤ c`) holds
literally in `Fin c → ZMod p` with zero constant-vector shift. -/
lemma rootVecA_four_sum_zero {p c : ℕ} [Fact p.Prime] (hc : 9 ≤ c)
    (a₁ a₂ a₃ a₄ : ZMod p) (i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : Fin c)
    (h : a₁ • rootVecA p c i₁ j₁ + a₂ • rootVecA p c i₂ j₂ +
         a₃ • rootVecA p c i₃ j₃ + a₄ • rootVecA p c i₄ j₄ = 0) :
    a₁ • stdRoot p c i₁ j₁ + a₂ • stdRoot p c i₂ j₂ +
    a₃ • stdRoot p c i₃ j₃ + a₄ • stdRoot p c i₄ j₄ = 0 := by
  set v : Fin c → ZMod p :=
    a₁ • stdRoot p c i₁ j₁ + a₂ • stdRoot p c i₂ j₂ +
    a₃ • stdRoot p c i₃ j₃ + a₄ • stdRoot p c i₄ j₄
  have hv_sum : ∑ k : Fin c, v k = 0 := by
    have hstd : ∀ i j : Fin c, ∑ k : Fin c, stdRoot p c i j k = 0 := fun i j => by
      simp [stdRoot, Finset.sum_sub_distrib]
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hstd, mul_zero, add_zero]
  have hv_proj : projAltVec p c v = 0 := by
    dsimp only [v]
    rw [projAltVec_add, projAltVec_add, projAltVec_add,
      projAltVec_smul, projAltVec_smul, projAltVec_smul, projAltVec_smul]
    exact h
  obtain ⟨r, hr⟩ := liftAltVec_projAltVec_add_const (by omega : 3 ≤ c) v hv_sum
  have h0 : liftAltVec p c (projAltVec p c v) = 0 := by
    rw [hv_proj]; funext k; unfold liftAltVec; split_ifs <;> simp
  rw [h0] at hr
  have hv_const : ∀ k : Fin c, v k = -r := fun k => by
    have := congrFun hr k; simp only [Pi.zero_apply, Pi.add_apply] at this; linear_combination -this
  let S : Finset (Fin c) := {i₁, j₁, i₂, j₂, i₃, j₃, i₄, j₄}
  have hScard : S.card < Fintype.card (Fin c) := by
    rw [Fintype.card_fin]
    have h1 : S.card ≤ 8 := by
      dsimp only [S]
      have h1' := Finset.card_insert_le i₁ {j₁, i₂, j₂, i₃, j₃, i₄, j₄}
      have h2 := Finset.card_insert_le j₁ {i₂, j₂, i₃, j₃, i₄, j₄}
      have h3 := Finset.card_insert_le i₂ {j₂, i₃, j₃, i₄, j₄}
      have h4 := Finset.card_insert_le j₂ {i₃, j₃, i₄, j₄}
      have h5 := Finset.card_insert_le i₃ {j₃, i₄, j₄}
      have h6 := Finset.card_insert_le j₃ {i₄, j₄}
      have h7 := Finset.card_insert_le i₄ ({j₄} : Finset (Fin c))
      simp only [Finset.card_singleton] at h7; omega
    omega
  obtain ⟨x, hx⟩ : ∃ x : Fin c, x ∉ S := by
    by_contra hall; push Not at hall
    have : (Finset.univ : Finset (Fin c)) ⊆ S := fun x _ => hall x
    have := Finset.card_le_card this; rw [Finset.card_univ] at this; omega
  have hne : x ≠ i₁ ∧ x ≠ j₁ ∧ x ≠ i₂ ∧ x ≠ j₂ ∧ x ≠ i₃ ∧ x ≠ j₃ ∧ x ≠ i₄ ∧ x ≠ j₄ := by
    simpa [S] using hx
  have hvx : v x = 0 := by simp [v, stdRoot, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
    hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
  have hr0 : -r = 0 := by rw [← hv_const x, hvx]
  funext k; rw [hv_const k, hr0]; rfl

/-- Tensor version of `rootVecA_four_sum_zero`: any 4-term relation in `A ⊗ B` (`9 ≤ c`, `1 ≤ b`)
holds literally at every coordinate `(k, s) : Fin c × Fin b`. -/
lemma tensorVec_rootVecA_four_sum_zero {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    (w₁ w₂ w₃ w₄ : Fin b → ZMod p) (i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : Fin c)
    (h : tensorVec p (altDim p c) b (rootVecA p c i₁ j₁) w₁ +
         tensorVec p (altDim p c) b (rootVecA p c i₂ j₂) w₂ +
         tensorVec p (altDim p c) b (rootVecA p c i₃ j₃) w₃ +
         tensorVec p (altDim p c) b (rootVecA p c i₄ j₄) w₄ = 0) :
    ∀ k : Fin c,
      stdRoot p c i₁ j₁ k • w₁ + stdRoot p c i₂ j₂ k • w₂ +
      stdRoot p c i₃ j₃ k • w₃ + stdRoot p c i₄ j₄ k • w₄ = 0 := by
  intro k; funext s
  have hs : w₁ s • rootVecA p c i₁ j₁ + w₂ s • rootVecA p c i₂ j₂ +
            w₃ s • rootVecA p c i₃ j₃ + w₄ s • rootVecA p c i₄ j₄ = 0 := by
    funext i
    have hi := congrFun (congrArg (fun v => vecToMat p (altDim p c) b v i) h) s
    simp only [vecToMat, Pi.add_apply, Pi.zero_apply, tensorVec, matToVec] at hi
    have hdiv : (i.1 * b + s.1) / b = i.1 := by
      rw [mul_comm i.1 b, Nat.mul_add_div (by omega), Nat.div_eq_of_lt s.isLt, add_zero]
    have hmod : (i.1 * b + s.1) % b = s.1 := by
      rw [mul_comm i.1 b, Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]
    simp only [hdiv, hmod, Fin.eta] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination hi
  have hlit := congrFun (rootVecA_four_sum_zero hc _ _ _ _ i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ hs) k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hlit ⊢
  linear_combination hlit

lemma tensorVec_rootVecA_eq_iff {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {i j k l : Fin c} (hij : i ≠ j) (hkl : k ≠ l) {w₁ w₂ : Fin b → ZMod p}
    (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    tensorVec p (altDim p c) b (rootVecA p c i j) w₁ =
      tensorVec p (altDim p c) b (rootVecA p c k l) w₂ ↔
    ((i = k ∧ j = l ∧ w₁ = w₂) ∨ (i = l ∧ j = k ∧ w₁ = -w₂)) := by
  constructor
  · intro heq
    have h0 : tensorVec p (altDim p c) b (rootVecA p c i j) w₁ +
              tensorVec p (altDim p c) b (rootVecA p c l k) w₂ +
              tensorVec p (altDim p c) b (rootVecA p c i i) 0 +
              tensorVec p (altDim p c) b (rootVecA p c i i) 0 = 0 := by
      rw [tensorVec_rootVecA_neg k l w₂, tensorVec_zero_right, heq]; abel
    have hlit := tensorVec_rootVecA_four_sum_zero hc hb w₁ w₂ 0 0 i j l k i i i i h0
    have hi := hlit i; simp only [stdRoot, ↓reduceIte, hij, sub_zero, one_smul, smul_zero, add_zero] at hi
    by_cases hil : i = l
    · subst hil
      simp only [↓reduceIte, hkl.symm, sub_zero, one_smul] at hi
      have hw : w₁ = -w₂ := eq_neg_of_add_eq_zero_left hi
      have hj := hlit j; simp only [stdRoot, hij.symm, ↓reduceIte, zero_sub, neg_smul, one_smul,
        smul_zero, add_zero, hw, neg_neg] at hj
      have hjk : j = k := by
        by_contra hne; simp [hne] at hj; exact hw₂ hj
      exact Or.inr ⟨rfl, hjk, hw⟩
    · have hik : i = k := by
        by_contra hne; simp [hil, hne] at hi; exact hw₁ hi
      subst hik
      simp only [hil, ↓reduceIte, zero_sub, neg_smul, one_smul] at hi
      have hw : w₁ = w₂ := sub_eq_zero.1 (by simpa [sub_eq_add_neg] using hi)
      have hj := hlit j; simp only [stdRoot, hij.symm, ↓reduceIte, zero_sub, neg_smul, one_smul,
        smul_zero, add_zero, hw] at hj
      have hjl : j = l := by
        by_contra hne; simp [hne] at hj; exact hw₂ hj
      exact Or.inl ⟨rfl, hjl, hw⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · exact tensorVec_rootVecA_neg_neg j i w₂

lemma tensorVec_rootVecA_ne_zero {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {i j : Fin c} (hij : i ≠ j) {w : Fin b → ZMod p} (hw : w ≠ 0) :
    tensorVec p (altDim p c) b (rootVecA p c i j) w ≠ 0 := by
  intro h0
  have h4 : tensorVec p (altDim p c) b (rootVecA p c i j) w +
            tensorVec p (altDim p c) b (rootVecA p c i i) 0 +
            tensorVec p (altDim p c) b (rootVecA p c i i) 0 +
            tensorVec p (altDim p c) b (rootVecA p c i i) 0 = 0 := by
    rw [h0, tensorVec_zero_right]; abel
  have hi := tensorVec_rootVecA_four_sum_zero hc hb w 0 0 0 i j i i i i i i h4 i
  simp [stdRoot, hij] at hi; exact hw hi

lemma rootVecA_span {p c : ℕ} [Fact p.Prime] (hc : 3 ≤ c) :
    Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)} = ⊤ := by
  rw [eq_top_iff]; intro u _
  have hm : altVecEquivDeletedPerm p c hc u ∈
      Submodule.span (ZMod p) {delBasisElt p c i j | (i : Fin c) (j : Fin c)} := by
    rw [delBasisElt_span (by omega)]; trivial
  have hmap : Submodule.map (altVecEquivDeletedPerm p c hc).symm.toLinearMap
      (Submodule.span (ZMod p) {delBasisElt p c i j | (i : Fin c) (j : Fin c)}) =
      Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)} := by
    rw [Submodule.map_span]; congr 1; ext v; simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, ⟨i, j, rfl⟩, rfl⟩
      refine ⟨i, j, ?_⟩
      apply (altVecEquivDeletedPerm p c hc).injective
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, altVecEquivDeletedPerm_rootVecA]
    · rintro ⟨i, j, rfl⟩
      refine ⟨delBasisElt p c i j, ⟨i, j, rfl⟩, ?_⟩
      apply (altVecEquivDeletedPerm p c hc).injective
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, altVecEquivDeletedPerm_rootVecA]
  rw [← hmap]
  exact ⟨_, hm, LinearEquiv.symm_apply_apply _ _⟩

/-- Exact 3-root tensor decomposition (`9 ≤ c`): if `r_{ij} ⊗ w = r_{kl} ⊗ w₁ + r_{mn} ⊗ w₂` with
`i ≠ j, k ≠ l, m ≠ n` and `w, w₁, w₂ ≠ 0`, then either `{k, l} = {i, j} = {m, n}` (collinear) or
`r_{kl} ⊗ w₁` lies in `L(i, j, w) = {r_{i t} ⊗ w}` or `R(i, j, w) = {r_{t j} ⊗ w}` (`t ∉ {i, j}`). -/
lemma tensorVec_rootVecA_sum_cases {p c b : ℕ} [Fact p.Prime] (hc : 9 ≤ c) (hb : 1 ≤ b)
    {i j k l m n : Fin c} (hij : i ≠ j) (hkl : k ≠ l) (hmn : m ≠ n)
    {w w₁ w₂ : Fin b → ZMod p} (hw : w ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (heq : tensorVec p (altDim p c) b (rootVecA p c i j) w =
           tensorVec p (altDim p c) b (rootVecA p c k l) w₁ +
           tensorVec p (altDim p c) b (rootVecA p c m n) w₂) :
    (∃ w' : Fin b → ZMod p,
        tensorVec p (altDim p c) b (rootVecA p c k l) w₁ =
          tensorVec p (altDim p c) b (rootVecA p c i j) w' ∧
        tensorVec p (altDim p c) b (rootVecA p c m n) w₂ =
          tensorVec p (altDim p c) b (rootVecA p c i j) (w - w') ∧
        (w' = w₁ ∨ w' = -w₁)) ∨
    (∃ t : Fin c, t ≠ i ∧ t ≠ j ∧
        (tensorVec p (altDim p c) b (rootVecA p c k l) w₁ =
          tensorVec p (altDim p c) b (rootVecA p c i t) w ∨
         tensorVec p (altDim p c) b (rootVecA p c k l) w₁ =
          tensorVec p (altDim p c) b (rootVecA p c t j) w)) := by
  have h4 : tensorVec p (altDim p c) b (rootVecA p c i j) w +
            tensorVec p (altDim p c) b (rootVecA p c l k) w₁ +
            tensorVec p (altDim p c) b (rootVecA p c n m) w₂ +
            tensorVec p (altDim p c) b (rootVecA p c i i) 0 = 0 := by
    rw [tensorVec_rootVecA_neg k l w₁, tensorVec_rootVecA_neg m n w₂, tensorVec_zero_right, heq]; abel
  have hlit := tensorVec_rootVecA_four_sum_zero hc hb w w₁ w₂ 0 i j l k n m i i h4
  have check_ext : ∀ (a b' : Fin c) (wa : Fin b → ZMod p),
      a ≠ b' → wa ≠ 0 → a ≠ i → a ≠ j →
      (∀ x, stdRoot p c i j x • w + stdRoot p c b' a x • wa + stdRoot p c n m x • w₂ = 0) →
      tensorVec p (altDim p c) b (rootVecA p c a b') wa =
        tensorVec p (altDim p c) b (rootVecA p c i a) w ∨
      tensorVec p (altDim p c) b (rootVecA p c a b') wa =
        tensorVec p (altDim p c) b (rootVecA p c a j) w := by
    intro a b' wa hab hwa hai haj hlin
    have ha := hlin a; simp only [stdRoot, hai, haj, ↓reduceIte, sub_self, zero_smul, zero_add,
      hab, zero_sub, neg_smul, one_smul] at ha
    have hamn : a = n ∨ a = m := by
      by_contra hno; push Not at hno; simp [hno.1, hno.2] at ha; exact hwa ha
    rcases hamn with rfl | rfl
    · simp only [↓reduceIte, hmn.symm, sub_zero, one_smul] at ha
      have hw2 : w₂ = wa := by linear_combination ha
      have hb' := hlin b'; rw [hw2] at hb'
      simp only [stdRoot, ↓reduceIte, hab.symm, sub_zero, one_smul] at hb'
      by_cases hbm : b' = m
      · subst hbm; simp only [↓reduceIte, zero_sub, neg_smul, one_smul, add_neg_cancel_right] at hb'
        have hst0 : stdRoot p c i j b' = 0 := by
          change stdRoot p c i j b' • w = 0 at hb'
          exact (smul_eq_zero.1 hb').resolve_right hw
        have hi := hlin i; rw [hw2] at hi
        have hbi : i ≠ b' := by intro h; subst h; simp [stdRoot, hij] at hst0
        simp only [stdRoot, ↓reduceIte, hij, sub_zero, one_smul, hbi, hai.symm, sub_self, zero_smul, add_zero] at hi
        exact absurd hi hw
      · have hbi_or : b' = i ∨ b' = j := by
          by_contra hno; push Not at hno
          simp only [hno.1, hno.2, hbm, ↓reduceIte, sub_self, zero_smul, zero_add, add_zero] at hb'
          exact hwa hb'
        rcases hbi_or with rfl | rfl
        · left
          simp only [hij, ↓reduceIte, sub_zero, one_smul, hbm, zero_sub, sub_self,
            zero_smul, add_zero] at hb'
          have hwa_w : wa = -w := eq_neg_of_add_eq_zero_right hb'
          rw [hwa_w]; exact tensorVec_rootVecA_neg_neg b' a w
        · right
          simp only [hij.symm, ↓reduceIte, zero_sub, neg_smul, one_smul, hbm,
            sub_self, zero_smul, add_zero] at hb'
          have hwa_w : wa = w := (eq_of_neg_add_eq_zero hb').symm
          rw [hwa_w]
    · simp only [hmn, ↓reduceIte, zero_sub, neg_smul, one_smul] at ha
      have hw2 : w₂ = -wa := by linear_combination -ha
      have hb' := hlin b'; rw [hw2] at hb'
      simp only [stdRoot, ↓reduceIte, hab.symm, sub_zero, one_smul] at hb'
      by_cases hbn : b' = n
      · subst hbn; simp only [↓reduceIte, sub_zero, one_smul, add_neg_cancel_right] at hb'
        have h1 : b' ≠ i ∧ b' ≠ j := by
          constructor <;> (intro h; subst h; simp [hij, hij.symm] at hb'; exact hw hb')
        have hi := hlin i; rw [hw2] at hi
        simp only [stdRoot, ↓reduceIte, hij, sub_zero, one_smul, h1.1.symm, hai.symm, sub_self, zero_smul, add_zero] at hi
        exact absurd hi hw
      · have hbi_or : b' = i ∨ b' = j := by
          by_contra hno; push Not at hno
          simp only [hno.1, hno.2, hbn, ↓reduceIte, sub_self, zero_smul, zero_add, add_zero] at hb'
          exact hwa hb'
        rcases hbi_or with rfl | rfl
        · left
          simp only [hij, ↓reduceIte, sub_zero, one_smul, hbn, sub_self,
            zero_smul, add_zero] at hb'
          have hwa_w : wa = -w := eq_neg_of_add_eq_zero_right hb'
          rw [hwa_w]; exact tensorVec_rootVecA_neg_neg b' a w
        · right
          simp only [hij.symm, ↓reduceIte, zero_sub, neg_smul, one_smul, hbn,
            sub_self, zero_smul, add_zero] at hb'
          have hwa_w : wa = w := (eq_of_neg_add_eq_zero hb').symm
          rw [hwa_w]
  have hlin0 : ∀ x, stdRoot p c i j x • w + stdRoot p c l k x • w₁ + stdRoot p c n m x • w₂ = 0 :=
    fun x => by simpa using hlit x
  by_cases hki : k = i ∨ k = j
  · by_cases hli : l = i ∨ l = j
    · left
      rcases hki with rfl | rfl <;> rcases hli with rfl | rfl
      · exact absurd rfl hkl
      · refine ⟨w₁, rfl, ?_, Or.inl rfl⟩
        rw [tensorVec_sub_right]; linear_combination heq.symm
      · refine ⟨-w₁, (tensorVec_rootVecA_neg_neg k l w₁).symm, ?_, Or.inr rfl⟩
        have hkl_eq : tensorVec p (altDim p c) b (rootVecA p c k l) w₁ =
            tensorVec p (altDim p c) b (rootVecA p c l k) (-w₁) :=
          (tensorVec_rootVecA_neg_neg k l w₁).symm
        rw [hkl_eq] at heq; rw [tensorVec_sub_right]; linear_combination heq.symm
      · exact absurd rfl hkl
    · push Not at hli
      right; refine ⟨l, hli.1, hli.2, ?_⟩
      have hlin1 : ∀ x, stdRoot p c i j x • w + stdRoot p c k l x • (-w₁) + stdRoot p c n m x • w₂ = 0 := fun x => by
        have hx := hlin0 x
        have hswap : stdRoot p c k l x • (-w₁) = stdRoot p c l k x • w₁ := by
          simp [stdRoot, smul_neg, sub_smul]
        rwa [hswap]
      have hres := check_ext l k (-w₁) hkl.symm (neg_ne_zero.2 hw₁) hli.1 hli.2 hlin1
      rwa [tensorVec_rootVecA_neg_neg k l w₁] at hres
  · push Not at hki
    right; exact ⟨k, hki.1, hki.2, check_ext k l w₁ hkl hw₁ hki.1 hki.2 hlin0⟩

/-- Exact characterization of `heavyAdj` on `N_Γ(0)` of `Γ_model` (`10 ≤ c`, `p ^ b + 3 < c`):
two neighbours `r_{ij} ⊗ w₁` and `r_{kl} ⊗ w₂` satisfy `heavyAdj` iff they lie in the same slice
`±w₁ = ±w₂` and share one endpoint with matching orientation (`u - v ∈ S_{±w₁}`). -/
lemma heavyAdj_model_iff {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b + 3 < c) {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    {i j k l : Fin c} (hij : i ≠ j) (hkl : k ≠ l) {w₁ w₂ : Fin b → ZMod p}
    (hw₁ : w₁ ∈ OB) (hw₂ : w₂ ∈ OB) :
    let m := altDim p c * b
    let e := zvecEquivFin p m hp
    let Γ := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
    let x0 : Fin Γ.N := e 0
    let u : Fin Γ.N := e (tensorVec p (altDim p c) b (rootVecA p c i j) w₁)
    let v : Fin Γ.N := e (tensorVec p (altDim p c) b (rootVecA p c k l) w₂)
    heavyAdj Γ x0 c u v = true ↔
      ∃ t : Fin c, t ≠ i ∧ t ≠ j ∧
        (tensorVec p (altDim p c) b (rootVecA p c k l) w₂ =
          tensorVec p (altDim p c) b (rootVecA p c i t) w₁ ∨
         tensorVec p (altDim p c) b (rootVecA p c k l) w₂ =
          tensorVec p (altDim p c) b (rootVecA p c t j) w₁) := by
  intro m e Γ x0 u v
  have hmem_W : ∀ z : Fin m → ZMod p,
      z ∈ genW2Tensor p c b OB ↔
      ∃ w ∈ OB, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ z = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w := by
    intro z; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw, a₁, a₂, h⟩; split_ifs at h with h12
      · exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩
    · rintro ⟨w, hw, a₁, a₂, h12, rfl⟩
      exact ⟨w, hw, a₁, a₂, by simp [h12]⟩
  have hW_neg : ∀ z, z ∈ genW2Tensor p c b OB → -z ∈ genW2Tensor p c b OB := by
    intro z hz; obtain ⟨w, hw, a₁, a₂, h12, rfl⟩ := (hmem_W z).1 hz
    exact (hmem_W _).2 ⟨w, hw, a₂, a₁, h12.symm, (tensorVec_rootVecA_neg a₁ a₂ w).symm⟩
  have hadj_iff : ∀ a d : Fin m → ZMod p,
      gAdj Γ (e a) (e d) = true ↔ d - a ∈ genW2Tensor p c b OB := fun a d => by
    dsimp only [Γ, e, m]
    rw [modelGraphOfGenList_adj_iff]
    simp only [Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact h1
      · simpa [neg_sub] using hW_neg _ h2
    · intro h1
      refine ⟨fun h => ?_, Or.inl h1⟩
      subst h; rw [sub_self] at h1
      obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W 0).1 h1
      exact tensorVec_rootVecA_ne_zero (by omega) hb h12 (hOB0 w hw) heq.symm
  have hu_base : gAdj Γ x0 u = true := by
    rw [hadj_iff, sub_zero]; exact (hmem_W _).2 ⟨w₁, hw₁, i, j, hij, rfl⟩
  have hv_base : gAdj Γ x0 v = true := by
    rw [hadj_iff, sub_zero]; exact (hmem_W _).2 ⟨w₂, hw₂, k, l, hkl, rfl⟩
  constructor
  · intro hh
    simp only [heavyAdj, Bool.and_eq_true, decide_eq_true_eq] at hh
    have huv0 : gAdj Γ u v = true := hh.1.2
    have huv : _ ∈ genW2Tensor p c b OB := (hadj_iff _ _).1 huv0
    obtain ⟨w₃, hw₃, m', n', hmn, hdiff⟩ := (hmem_W _).1 huv
    have heq : tensorVec p (altDim p c) b (rootVecA p c i j) w₁ =
        tensorVec p (altDim p c) b (rootVecA p c k l) w₂ +
        tensorVec p (altDim p c) b (rootVecA p c n' m') w₃ := by
      rw [tensorVec_rootVecA_neg m' n' w₃, ← hdiff]; abel
    rcases tensorVec_rootVecA_sum_cases (by omega) hb hij hkl hmn.symm (hOB0 w₁ hw₁)
        (hOB0 w₂ hw₂) (hOB0 w₃ hw₃) heq with ⟨w', hw'k, _, _⟩ | hgood
    · exfalso
      have hw'_ne : w' ≠ w₁ := by
        intro hweq; subst hweq
        have huv_eq : u = v := congrArg e hw'k.symm
        rw [huv_eq, gAdj] at huv0; simp at huv0
      have hw'_ne0 : w' ≠ 0 := by
        intro h0; subst h0
        rw [tensorVec_zero_right] at hw'k
        exact tensorVec_rootVecA_ne_zero (by omega) hb hkl (hOB0 w₂ hw₂) hw'k
      let S_col : Finset (Fin Γ.N) :=
        Finset.univ.image fun w'' : Fin b → ZMod p => e (tensorVec p (altDim p c) b (rootVecA p c i j) w'')
      have hsub : ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).toFinset ⊆ S_col := by
        intro z hz
        simp only [List.mem_toFinset, List.mem_filter, commonNbrs, List.mem_finRange, true_and,
          Bool.and_eq_true] at hz
        obtain ⟨⟨hzu, hzv⟩, hz0⟩ := hz
        obtain ⟨zv, rfl⟩ := e.surjective z
        rw [hadj_iff, sub_zero] at hz0
        rw [hadj_iff] at hzu hzv
        obtain ⟨wz, hwz, a₁, a₂, h12, rfl⟩ := (hmem_W zv).1 hz0
        obtain ⟨wu, hwu, b₁, b₂, hb12, hdu⟩ := (hmem_W _).1 hzu
        obtain ⟨wv, hwv, d₁, d₂, hd12, hdv⟩ := (hmem_W _).1 hzv
        have hsum_u : tensorVec p (altDim p c) b (rootVecA p c i j) w₁ =
            tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) wz +
            tensorVec p (altDim p c) b (rootVecA p c b₂ b₁) wu := by
          rw [tensorVec_rootVecA_neg b₁ b₂ wu, ← hdu]; abel
        rcases tensorVec_rootVecA_sum_cases (by omega) hb hij h12 hb12.symm (hOB0 w₁ hw₁)
            (hOB0 wz hwz) (hOB0 wu hwu) hsum_u with ⟨w'', hw'', _, _⟩ | ⟨t, hti, htj, hLR⟩
        · exact Finset.mem_image.2 ⟨w'', Finset.mem_univ _, by rw [hw'']⟩
        · exfalso
          have hsum_v : tensorVec p (altDim p c) b (rootVecA p c i j) w' =
              tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) wz +
              tensorVec p (altDim p c) b (rootVecA p c d₂ d₁) wv := by
            rw [tensorVec_rootVecA_neg d₁ d₂ wv, ← hdv, ← hw'k]; abel
          rcases tensorVec_rootVecA_sum_cases (by omega) hb hij h12 hd12.symm hw'_ne0
              (hOB0 wz hwz) (hOB0 wv hwv) hsum_v with ⟨w'', hw'', _, _⟩ | ⟨t', ht'i, ht'j, hLR'⟩
          · rcases hLR with hL | hR
            · rw [hL] at hw''
              have hw''0 : w'' ≠ 0 := fun h0 => by
                subst h0; rw [tensorVec_zero_right] at hw''
                exact tensorVec_rootVecA_ne_zero (by omega) hb hti.symm (hOB0 w₁ hw₁) hw''
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb hti.symm hij (hOB0 w₁ hw₁) hw''0).1 hw'' with
                ⟨_, rfl, _⟩ | ⟨h1, _, _⟩
              · exact htj rfl
              · exact hij h1
            · rw [hR] at hw''
              have hw''0 : w'' ≠ 0 := fun h0 => by
                subst h0; rw [tensorVec_zero_right] at hw''
                exact tensorVec_rootVecA_ne_zero (by omega) hb htj (hOB0 w₁ hw₁) hw''
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb htj hij (hOB0 w₁ hw₁) hw''0).1 hw'' with
                ⟨rfl, _, _⟩ | ⟨_, h2, _⟩
              · exact hti rfl
              · exact hij h2.symm
          · rcases hLR with hL | hR <;> rcases hLR' with hL' | hR'
            · rw [hL] at hL'
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb hti.symm ht'i.symm (hOB0 w₁ hw₁) hw'_ne0).1 hL' with
                ⟨_, _, he⟩ | ⟨h1, _, _⟩
              · exact hw'_ne he.symm
              · exact ht'i h1.symm
            · rw [hL] at hR'
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb hti.symm ht'j (hOB0 w₁ hw₁) hw'_ne0).1 hR' with
                ⟨h1, _, _⟩ | ⟨h1, _, _⟩
              · exact ht'i h1.symm
              · exact hij h1
            · rw [hR] at hL'
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb htj ht'i.symm (hOB0 w₁ hw₁) hw'_ne0).1 hL' with
                ⟨h1, _, _⟩ | ⟨_, h2, _⟩
              · exact hti h1
              · exact hij h2.symm
            · rw [hR] at hR'
              rcases (tensorVec_rootVecA_eq_iff (by omega) hb htj ht'j (hOB0 w₁ hw₁) hw'_ne0).1 hR' with
                ⟨_, _, he⟩ | ⟨_, h2, _⟩
              · exact hw'_ne he.symm
              · exact ht'j h2.symm
      have hnd : ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).Nodup :=
        ((List.nodup_finRange Γ.N).filter _).filter _
      have hcard_le : ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).length ≤ p ^ b := by
        rw [← List.toFinset_card_of_nodup hnd]
        calc _ ≤ S_col.card := Finset.card_le_card hsub
          _ ≤ Fintype.card (Fin b → ZMod p) := Finset.card_image_le
          _ = p ^ b := by simp [Fintype.card_pi, ZMod.card]
      omega
    · exact hgood
  · rintro ⟨t, hti, htj, hLR⟩
    simp only [heavyAdj, hu_base, hv_base, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    have hdiff_L : ∀ a b₁ b₂ : Fin c,
        tensorVec p (altDim p c) b (rootVecA p c a b₂) w₁ -
        tensorVec p (altDim p c) b (rootVecA p c a b₁) w₁ =
        tensorVec p (altDim p c) b (rootVecA p c b₁ b₂) w₁ := fun a b₁ b₂ => by
      rw [← rootVecA_add_chain b₁ a b₂, tensorVec_add_left, tensorVec_rootVecA_neg a b₁ w₁]; abel
    have hdiff_R : ∀ a₁ a₂ b₀ : Fin c,
        tensorVec p (altDim p c) b (rootVecA p c a₂ b₀) w₁ -
        tensorVec p (altDim p c) b (rootVecA p c a₁ b₀) w₁ =
        tensorVec p (altDim p c) b (rootVecA p c a₂ a₁) w₁ := fun a₁ a₂ b₀ => by
      rw [← rootVecA_add_chain a₂ b₀ a₁, tensorVec_add_left, tensorVec_rootVecA_neg a₁ b₀ w₁]; abel
    rcases hLR with hL | hR
    · have huv : gAdj Γ u v = true := by
        rw [hadj_iff, hL, hdiff_L i j t]
        exact (hmem_W _).2 ⟨w₁, hw₁, j, t, htj.symm, rfl⟩
      refine ⟨huv, ?_⟩
      let goodSet : Finset (Fin c) := (Finset.univ.erase i).erase j |>.erase t
      have hgood_card : goodSet.card = c - 3 := by
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
        have ht : t ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.2 ⟨htj, Finset.mem_erase.2 ⟨hti, Finset.mem_univ _⟩⟩
        rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]; omega
      let f_emb : Fin c → Fin Γ.N := fun r => e (tensorVec p (altDim p c) b (rootVecA p c i r) w₁)
      have hsub : goodSet.image f_emb ⊆ ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).toFinset := by
        intro z hz; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
        simp only [goodSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        obtain ⟨hrt, hrj, hri⟩ := hr
        simp only [List.mem_toFinset, List.mem_filter, commonNbrs, List.mem_finRange, true_and,
          Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hadj_iff, hdiff_L i j r]; exact (hmem_W _).2 ⟨w₁, hw₁, j, r, hrj.symm, rfl⟩
        · rw [hadj_iff, hL, hdiff_L i t r]; exact (hmem_W _).2 ⟨w₁, hw₁, t, r, hrt.symm, rfl⟩
        · rw [hadj_iff, sub_zero]; exact (hmem_W _).2 ⟨w₁, hw₁, i, r, hri.symm, rfl⟩
      have hinj : Set.InjOn f_emb (goodSet : Set (Fin c)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, goodSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr₁ hr₂
        have heq' := e.injective heq
        rcases (tensorVec_rootVecA_eq_iff (by omega) hb hr₁.2.2.symm hr₂.2.2.symm (hOB0 w₁ hw₁) (hOB0 w₁ hw₁)).1 heq' with
          ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        · exact h2
        · exact absurd h1.symm hr₂.2.2
      have hnd : ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).Nodup :=
        ((List.nodup_finRange Γ.N).filter _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      calc c - 3 = goodSet.card := hgood_card.symm
        _ = (goodSet.image f_emb).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
    · have huv : gAdj Γ u v = true := by
        rw [hadj_iff, hR, hdiff_R i t j]
        exact (hmem_W _).2 ⟨w₁, hw₁, t, i, hti, rfl⟩
      refine ⟨huv, ?_⟩
      let goodSet : Finset (Fin c) := (Finset.univ.erase i).erase j |>.erase t
      have hgood_card : goodSet.card = c - 3 := by
        have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ _⟩
        have ht : t ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.2 ⟨htj, Finset.mem_erase.2 ⟨hti, Finset.mem_univ _⟩⟩
        rw [Finset.card_erase_of_mem ht, Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]; omega
      let f_emb : Fin c → Fin Γ.N := fun r => e (tensorVec p (altDim p c) b (rootVecA p c r j) w₁)
      have hsub : goodSet.image f_emb ⊆ ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).toFinset := by
        intro z hz; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hz
        simp only [goodSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr
        obtain ⟨hrt, hrj, hri⟩ := hr
        simp only [List.mem_toFinset, List.mem_filter, commonNbrs, List.mem_finRange, true_and,
          Bool.and_eq_true]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hadj_iff, hdiff_R i r j]; exact (hmem_W _).2 ⟨w₁, hw₁, r, i, hri, rfl⟩
        · rw [hadj_iff, hR, hdiff_R t r j]; exact (hmem_W _).2 ⟨w₁, hw₁, r, t, hrt, rfl⟩
        · rw [hadj_iff, sub_zero]; exact (hmem_W _).2 ⟨w₁, hw₁, r, j, hrj, rfl⟩
      have hinj : Set.InjOn f_emb (goodSet : Set (Fin c)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        simp only [Finset.mem_coe, goodSet, Finset.mem_erase, Finset.mem_univ, and_true] at hr₁ hr₂
        have heq' := e.injective heq
        rcases (tensorVec_rootVecA_eq_iff (by omega) hb hr₁.2.1 hr₂.2.1 (hOB0 w₁ hw₁) (hOB0 w₁ hw₁)).1 heq' with
          ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · exact h1
        · exact absurd h2.symm hr₂.2.1
      have hnd : ((commonNbrs Γ u v).filter fun z => gAdj Γ x0 z).Nodup :=
        ((List.nodup_finRange Γ.N).filter _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      calc c - 3 = goodSet.card := hgood_card.symm
        _ = (goodSet.image f_emb).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub

/-- Disjoint-pair parallelogram uniqueness (`10 ≤ c`): if `u = r_{ij} ⊗ w₁` and `v = r_{kl} ⊗ w₂`
have disjoint root pairs `{i, j} ∩ {k, l} = ∅`, then `u + v` is the UNIQUE common neighbour of
`u` and `v` in `Γ_model` outside `{0} ∪ N(0)`. -/
lemma para_unique_model {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {OB : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB, w ≠ 0)
    {i j k l : Fin c} (hij : i ≠ j) (hkl : k ≠ l)
    (hdisj : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l)
    {w₁ w₂ : Fin b → ZMod p} (hw₁ : w₁ ∈ OB) (hw₂ : w₂ ∈ OB) :
    let m := altDim p c * b
    let e := zvecEquivFin p m hp
    let Γ := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
    let u := tensorVec p (altDim p c) b (rootVecA p c i j) w₁
    let v := tensorVec p (altDim p c) b (rootVecA p c k l) w₂
    ∀ z : Fin m → ZMod p,
      (gAdj Γ (e u) (e z) = true ∧ gAdj Γ (e v) (e z) = true ∧ z ≠ 0 ∧ gAdj Γ (e 0) (e z) = false) ↔
      z = u + v := by
  intro m e Γ u v z
  have hmem_W : ∀ x : Fin m → ZMod p,
      x ∈ genW2Tensor p c b OB ↔
      ∃ w ∈ OB, ∃ a₁ a₂ : Fin c, a₁ ≠ a₂ ∧ x = tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) w := by
    intro x; simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨w, hw, a₁, a₂, h⟩; split_ifs at h with h12
      · exact ⟨w, hw, a₁, a₂, h12, (Option.some.inj h).symm⟩
    · rintro ⟨w, hw, a₁, a₂, h12, rfl⟩; exact ⟨w, hw, a₁, a₂, by simp [h12]⟩
  have hW_neg : ∀ x, x ∈ genW2Tensor p c b OB → -x ∈ genW2Tensor p c b OB := by
    intro x hx; obtain ⟨w, hw, a₁, a₂, h12, rfl⟩ := (hmem_W x).1 hx
    exact (hmem_W _).2 ⟨w, hw, a₂, a₁, h12.symm, (tensorVec_rootVecA_neg a₁ a₂ w).symm⟩
  have hadj_iff : ∀ a d : Fin m → ZMod p,
      gAdj Γ (e a) (e d) = true ↔ d - a ∈ genW2Tensor p c b OB := fun a d => by
    dsimp only [Γ, e, m]
    rw [modelGraphOfGenList_adj_iff]
    simp only [Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact h1
      · simpa [neg_sub] using hW_neg _ h2
    · intro h1; refine ⟨fun h => ?_, Or.inl h1⟩
      subst h; rw [sub_self] at h1
      obtain ⟨w, hw, a₁, a₂, h12, heq⟩ := (hmem_W 0).1 h1
      exact tensorVec_rootVecA_ne_zero (by omega) hb h12 (hOB0 w hw) heq.symm
  have huv_ne0 : u + v ≠ 0 := by
    intro h0
    have h4 : u + v + tensorVec p (altDim p c) b (rootVecA p c i i) 0 +
        tensorVec p (altDim p c) b (rootVecA p c i i) 0 = 0 := by
      rw [h0, tensorVec_zero_right]; abel
    have hi := tensorVec_rootVecA_four_sum_zero (by omega) hb w₁ w₂ 0 0 i j k l i i i i h4 i
    simp [stdRoot, hij, hdisj.1, hdisj.2.1] at hi; exact hOB0 w₁ hw₁ hi
  have huv_notW : u + v ∉ genW2Tensor p c b OB := by
    intro hmem; obtain ⟨w₃, hw₃, a₁, a₂, h12, heq⟩ := (hmem_W _).1 hmem
    have h4 : u + v + tensorVec p (altDim p c) b (rootVecA p c a₂ a₁) w₃ +
        tensorVec p (altDim p c) b (rootVecA p c i i) 0 = 0 := by
      rw [tensorVec_rootVecA_neg a₁ a₂ w₃, ← heq, tensorVec_zero_right]; abel
    have hlit := tensorVec_rootVecA_four_sum_zero (by omega) hb w₁ w₂ w₃ 0 i j k l a₂ a₁ i i h4
    have hsub : ∀ x ∈ ({i, j, k, l} : Finset (Fin c)), x = a₁ ∨ x = a₂ := by
      intro x hx
      by_contra hno; push Not at hno
      have hx' := hlit x
      simp only [stdRoot, hno.1, hno.2, ↓reduceIte, sub_self, zero_smul, add_zero] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [hij, hdisj.1, hdisj.2.1] at hx'; exact hOB0 w₁ hw₁ hx'
      · simp [hij.symm, hdisj.2.2.1, hdisj.2.2.2] at hx'; exact hOB0 w₁ hw₁ hx'
      · simp [hkl, hdisj.1.symm, hdisj.2.2.1.symm] at hx'; exact hOB0 w₂ hw₂ hx'
      · simp [hkl.symm, hdisj.2.1.symm, hdisj.2.2.2.symm] at hx'; exact hOB0 w₂ hw₂ hx'
    have hcard4 : ({i, j, k, l} : Finset (Fin c)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [hij, hkl, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
    have hle2 : ({i, j, k, l} : Finset (Fin c)).card ≤ ({a₁, a₂} : Finset (Fin c)).card :=
      Finset.card_le_card fun x hx => by simpa using hsub x hx
    have : ({a₁, a₂} : Finset (Fin c)).card ≤ 2 := Finset.card_le_two
    omega
  constructor
  · rintro ⟨huz, hvz, hz0, hnz⟩
    rw [hadj_iff] at huz hvz
    obtain ⟨wa, hwa, a₁, a₂, ha12, hza⟩ := (hmem_W _).1 huz
    obtain ⟨wb, hwb, b₁, b₂, hb12, hzb⟩ := (hmem_W _).1 hvz
    have h4 : tensorVec p (altDim p c) b (rootVecA p c i j) w₁ +
              tensorVec p (altDim p c) b (rootVecA p c l k) w₂ +
              tensorVec p (altDim p c) b (rootVecA p c a₁ a₂) wa +
              tensorVec p (altDim p c) b (rootVecA p c b₂ b₁) wb = 0 := by
      rw [tensorVec_rootVecA_neg k l w₂, tensorVec_rootVecA_neg b₁ b₂ wb, ← hza, ← hzb]
      change u + -v + (z - u) + -(z - v) = 0; abel
    have hlit := tensorVec_rootVecA_four_sum_zero (by omega) hb w₁ w₂ wa wb i j l k a₁ a₂ b₂ b₁ h4
    have hcov : ∀ x ∈ ({i, j, k, l} : Finset (Fin c)), x ∈ ({a₁, a₂, b₁, b₂} : Finset (Fin c)) := by
      intro x hx; by_contra hno
      have hne : x ≠ a₁ ∧ x ≠ a₂ ∧ x ≠ b₁ ∧ x ≠ b₂ := by simpa using hno
      have hx' := hlit x
      simp only [stdRoot, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte, sub_self, zero_smul, add_zero] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · simp [hij, hdisj.1, hdisj.2.1] at hx'; exact hOB0 w₁ hw₁ hx'
      · simp [hij.symm, hdisj.2.2.1, hdisj.2.2.2] at hx'; exact hOB0 w₁ hw₁ hx'
      · simp [hkl, hdisj.1.symm, hdisj.2.2.1.symm] at hx'; exact hOB0 w₂ hw₂ hx'
      · simp [hkl.symm, hdisj.2.1.symm, hdisj.2.2.2.symm] at hx'; exact hOB0 w₂ hw₂ hx'
    have hcard4 : ({i, j, k, l} : Finset (Fin c)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton] <;> simp [hij, hkl, hdisj.1, hdisj.2.1, hdisj.2.2.1, hdisj.2.2.2]
    have hset_eq : ({i, j, k, l} : Finset (Fin c)) = {a₁, a₂, b₁, b₂} := by
      refine Finset.eq_of_subset_of_card_le hcov ?_
      rw [hcard4]
      have h1 := Finset.card_insert_le a₁ {a₂, b₁, b₂}
      have h2 := Finset.card_insert_le a₂ {b₁, b₂}
      have h3 := Finset.card_le_two (a := b₁) (b := b₂)
      omega
    have ha_sub : a₁ ∈ ({i, j, k, l} : Finset (Fin c)) ∧ a₂ ∈ ({i, j, k, l} : Finset (Fin c)) := by
      rw [hset_eq]; simp
    have hdisj_ab : a₁ ≠ b₁ ∧ a₁ ≠ b₂ ∧ a₂ ≠ b₁ ∧ a₂ ≠ b₂ := by
      have h4' : ({a₁, a₂, b₁, b₂} : Finset (Fin c)).card = 4 := by rw [← hset_eq, hcard4]
      have hnot : a₁ ∉ ({a₂, b₁, b₂} : Finset (Fin c)) ∧ a₂ ∉ ({b₁, b₂} : Finset (Fin c)) := by
        constructor
        · intro h; rw [Finset.insert_eq_of_mem h] at h4'
          have := Finset.card_insert_le a₂ {b₁, b₂}; have := Finset.card_le_two (a := b₁) (b := b₂); omega
        · intro h; have : ({a₁, a₂, b₁, b₂} : Finset (Fin c)) = {a₁, b₁, b₂} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
            rcases h with rfl | rfl <;> tauto
          rw [this] at h4'
          have := Finset.card_insert_le a₁ {b₁, b₂}; have := Finset.card_le_two (a := b₁) (b := b₂); omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact ⟨hnot.1.2.1, hnot.1.2.2, hnot.2.1, hnot.2.2⟩
    have hnz_W : z ∉ genW2Tensor p c b OB := fun hm => by
      have htrue : gAdj Γ (e 0) (e z) = true := (hadj_iff 0 z).2 (by rwa [sub_zero])
      rw [hnz] at htrue; cases htrue
    -- Rule out any case where `a₁` or `a₂` lies in `{i, j}` in one unified helper.
    have contra_in_ij : ∀ (x₁ x₂ : Fin c) (wx : Fin b → ZMod p),
        x₁ ≠ x₂ → x₁ ≠ b₁ → x₁ ≠ b₂ →
        z - u = tensorVec p (altDim p c) b (rootVecA p c x₁ x₂) wx →
        (∀ x, stdRoot p c i j x • w₁ + stdRoot p c l k x • w₂ +
              stdRoot p c x₁ x₂ x • wx + stdRoot p c b₂ b₁ x • wb = 0) →
        (x₁ = i ∨ x₁ = j) → False := by
      intro x₁ x₂ wx hx12 hxb1 hxb2 hzx hlinx hxij
      rcases hxij with hx1i | hx1j
      · subst x₁
        have hi := hlinx i
        simp only [stdRoot, ↓reduceIte, hij, hdisj.1, hdisj.2.1, hx12, hxb1, hxb2,
          sub_zero, sub_self, one_smul, zero_smul, add_zero] at hi
        have hwx : wx = -w₁ := eq_neg_of_add_eq_zero_right hi
        by_cases hx2j : x₂ = j
        · subst x₂
          have hz_eq : z = 0 := by
            have : z = u + tensorVec p (altDim p c) b (rootVecA p c i j) (-w₁) := by
              rw [← hwx, ← hzx]; abel
            rw [this, tensorVec_neg_right]; change u + -u = 0; abel
          exact hz0 hz_eq
        · have hz_eq : z = tensorVec p (altDim p c) b (rootVecA p c x₂ j) w₁ := by
            have : z = u + tensorVec p (altDim p c) b (rootVecA p c i x₂) (-w₁) := by
              rw [← hwx, ← hzx]; abel
            rw [this, tensorVec_rootVecA_neg_neg x₂ i w₁, add_comm]
            dsimp only [u]; rw [← tensorVec_add_left, rootVecA_add_chain]
          exact hnz_W (hz_eq ▸ (hmem_W _).2 ⟨w₁, hw₁, x₂, j, hx2j, rfl⟩)
      · subst x₁
        have hj := hlinx j
        simp only [stdRoot, ↓reduceIte, hij.symm, hdisj.2.2.1, hdisj.2.2.2, hx12, hxb1, hxb2,
          zero_sub, sub_zero, sub_self, neg_smul, one_smul, zero_smul, add_zero] at hj
        have hwx : wx = w₁ := (eq_of_neg_add_eq_zero hj).symm
        by_cases hx2i : x₂ = i
        · subst x₂
          have hz_eq : z = 0 := by
            have : z = u + tensorVec p (altDim p c) b (rootVecA p c j i) w₁ := by
              rw [← hwx, ← hzx]; abel
            rw [this, tensorVec_rootVecA_neg i j w₁]; change u + -u = 0; abel
          exact hz0 hz_eq
        · have hz_eq : z = tensorVec p (altDim p c) b (rootVecA p c i x₂) w₁ := by
            have : z = u + tensorVec p (altDim p c) b (rootVecA p c j x₂) w₁ := by
              rw [← hwx, ← hzx]; abel
            rw [this]; dsimp only [u]; rw [← tensorVec_add_left, rootVecA_add_chain]
          exact hnz_W (hz_eq ▸ (hmem_W _).2 ⟨w₁, hw₁, i, x₂, Ne.symm hx2i, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_sub
    have ha1_not_ij : a₁ ≠ i ∧ a₁ ≠ j :=
      ⟨fun h => contra_in_ij a₁ a₂ wa ha12 hdisj_ab.1 hdisj_ab.2.1 hza hlit (Or.inl h),
       fun h => contra_in_ij a₁ a₂ wa ha12 hdisj_ab.1 hdisj_ab.2.1 hza hlit (Or.inr h)⟩
    have ha2_not_ij : a₂ ≠ i ∧ a₂ ≠ j := by
      have hza_neg : z - u = tensorVec p (altDim p c) b (rootVecA p c a₂ a₁) (-wa) := by
        rw [tensorVec_rootVecA_neg_neg, hza]
      have hlit_neg : ∀ x, stdRoot p c i j x • w₁ + stdRoot p c l k x • w₂ +
          stdRoot p c a₂ a₁ x • (-wa) + stdRoot p c b₂ b₁ x • wb = 0 := fun x => by
        have hswap : stdRoot p c a₂ a₁ x • (-wa) = stdRoot p c a₁ a₂ x • wa := by
          simp [stdRoot, smul_neg, sub_smul]
        rw [hswap]; exact hlit x
      exact ⟨fun h => contra_in_ij a₂ a₁ (-wa) ha12.symm hdisj_ab.2.2.1 hdisj_ab.2.2.2 hza_neg hlit_neg (Or.inl h),
             fun h => contra_in_ij a₂ a₁ (-wa) ha12.symm hdisj_ab.2.2.1 hdisj_ab.2.2.2 hza_neg hlit_neg (Or.inr h)⟩
    have ha1_kl : a₁ = k ∨ a₁ = l := by
      rcases ha_sub.1 with h | h | h | h
      · exact absurd h ha1_not_ij.1
      · exact absurd h ha1_not_ij.2
      · exact Or.inl h
      · exact Or.inr h
    have ha2_kl : a₂ = k ∨ a₂ = l := by
      rcases ha_sub.2 with h | h | h | h
      · exact absurd h ha2_not_ij.1
      · exact absurd h ha2_not_ij.2
      · exact Or.inl h
      · exact Or.inr h
    rcases ha1_kl with ha1k | ha1l <;> rcases ha2_kl with ha2k | ha2l
    · subst a₁ a₂; exact absurd rfl ha12
    · subst a₁ a₂
      have hk := hlit k
      simp only [stdRoot, ↓reduceIte, hkl, hdisj.1.symm, hdisj.2.2.1.symm, hdisj_ab.1, hdisj_ab.2.1,
        zero_sub, sub_zero, sub_self, neg_smul, one_smul, zero_smul, zero_add, add_zero] at hk
      have hwa2 : wa = w₂ := (eq_of_neg_add_eq_zero hk).symm
      rw [hwa2] at hza; linear_combination hza
    · subst a₁ a₂
      have hl := hlit l
      simp only [stdRoot, ↓reduceIte, hkl.symm, hdisj.2.1.symm, hdisj.2.2.2.symm, hdisj_ab.1, hdisj_ab.2.1,
        sub_zero, sub_self, one_smul, zero_smul, zero_add, add_zero] at hl
      have hwa2 : wa = -w₂ := eq_neg_of_add_eq_zero_right hl
      rw [hwa2, tensorVec_rootVecA_neg_neg k l w₂] at hza; linear_combination hza
    · subst a₁ a₂; exact absurd rfl ha12
  · rintro rfl
    refine ⟨?_, ?_, huv_ne0, ?_⟩
    · rw [hadj_iff, add_sub_cancel_left]; exact (hmem_W _).2 ⟨w₂, hw₂, k, l, hkl, rfl⟩
    · rw [hadj_iff, add_sub_cancel_right]; exact (hmem_W _).2 ⟨w₁, hw₁, i, j, hij, rfl⟩
    · rw [Bool.eq_false_iff]; intro h; rw [hadj_iff, sub_zero] at h; exact huv_notW h


end GraphGeometry

end GaloisGroups.E2E.Primitive.PhaseC_HA

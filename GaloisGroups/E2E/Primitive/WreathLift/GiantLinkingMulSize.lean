import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase
import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingJoin

/-!
# Polynomial size of `nfPolyMul`

Every coefficient of `nfPolyMul` is `Small D 2 M` with a fixed denominator exponent `2` and a
base `M` linear in the coefficient counts.  This file turns that into a polynomial bound on the
bit size of the output.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-- A coefficient list all of whose entries are `Small D k m`. -/
def SmallList (D k m : ℕ) (l : List ℚ) : Prop := ∀ q ∈ l, Core.Small D k m q

namespace SmallList

lemma mono {D k m k' m' : ℕ} {l : List ℚ} (h : SmallList D k m l) (hk : k ≤ k') (hm : m ≤ m') :
    SmallList D k' m' l := fun q hq => (h q hq).mono hk hm

end SmallList

/-- A polynomial all of whose coefficient lists are `SmallList`. -/
def SmallPoly (D k m : ℕ) (p : NFPoly) : Prop := ∀ x ∈ p, SmallList D k m x

namespace SmallPoly

lemma mono {D k m k' m' : ℕ} {p : NFPoly} (h : SmallPoly D k m p) (hk : k ≤ k') (hm : m ≤ m') :
    SmallPoly D k' m' p := fun x hx => SmallList.mono (h x hx) hk hm

end SmallPoly

/-- Sum of the coefficient bit sizes. -/
abbrev csum (l : List ℚ) : ℕ := (l.map ratSize).sum

lemma sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_mul, one_mul]
    omega

lemma small_qpolyAdd_same {D k m₁ m₂ : ℕ} {a b : List ℚ}
    (ha : SmallList D k m₁ a) (hb : SmallList D k m₂ b) :
    SmallList D k (max m₁ m₂ + 1) (qpolyAdd a b) := by
  induction a generalizing b with
  | nil => exact SmallList.mono hb le_rfl (by omega)
  | cons x a ih =>
    cases b with
    | nil => exact SmallList.mono ha le_rfl (by omega)
    | cons y b =>
      intro q hq
      simp only [qpolyAdd, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Core.Small.mono (Core.Small.add
          ((ha x (by simp)).mono le_rfl (le_max_left _ _))
          ((hb y (by simp)).mono le_rfl (le_max_right _ _))) le_rfl (by omega)
      · exact ih (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) q hq

lemma ratSize_pos' (q : ℚ) : 0 < ratSize q := by
  unfold ratSize
  have h1 : 0 < bitLen q.num := by unfold bitLen; omega
  omega

lemma small_addNF_same {D k m₁ m₂ : ℕ} {p q : NFPoly}
    (hp : SmallPoly D k m₁ p) (hq : SmallPoly D k m₂ q) :
    SmallPoly D k (max m₁ m₂ + 1) (nfPolyAdd p q) := by
  induction p generalizing q with
  | nil => exact SmallPoly.mono hq le_rfl (by omega)
  | cons a p ih =>
    cases q with
    | nil => exact SmallPoly.mono hp le_rfl (by omega)
    | cons b q =>
      intro x hx
      change x ∈ qpolyAdd a b :: nfPolyAdd p q at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact small_qpolyAdd_same (hp a (by simp)) (hq b (by simp))
      · exact ih (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy])) x hx

lemma length_nfPolyAdd_le (p q : NFPoly) : (nfPolyAdd p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp [nfPolyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [nfPolyAdd]
    | cons b q =>
      simp only [nfPolyAdd, List.length_cons]
      have := ih q
      omega

lemma length_mem_nfPolyAdd_le {p q : NFPoly} {A B : ℕ}
    (hp : ∀ x ∈ p, x.length ≤ A) (hq : ∀ x ∈ q, x.length ≤ B) :
    ∀ x ∈ nfPolyAdd p q, x.length ≤ max A B := by
  induction p generalizing q with
  | nil => intro x hx; exact (hq x hx).trans (le_max_right _ _)
  | cons a p ih =>
    cases q with
    | nil => intro x hx; exact (hp x hx).trans (le_max_left _ _)
    | cons b q =>
      intro x hx
      simp only [nfPolyAdd, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (length_qpolyAdd_le a b).trans (max_le
          ((hp a (by simp)).trans (le_max_left _ _))
          ((hq b (by simp)).trans (le_max_right _ _)))
      · exact ih (fun y hy => hp y (by simp [hy])) (fun y hy => hq y (by simp [hy])) x hx

lemma nfPolyMulAux_nil_right (c : NFPoly) :
    nfPolyMulAux c [] = c.map (fun _ => ([] : List ℚ)) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    simp only [nfPolyMulAux, List.map_cons]
    rw [ih]
    rfl

lemma length_nfPolyMulAux_le (c d : NFPoly) :
    (nfPolyMulAux c d).length ≤ c.length + d.length := by
  induction c with
  | nil => simp [nfPolyMulAux]
  | cons a c ih =>
    simp only [nfPolyMulAux, List.length_map, List.length_cons]
    have h1 := length_nfPolyAdd_le (d.map fun y => qpolyMul a y) ([] :: nfPolyMulAux c d)
    simp only [List.length_cons, List.length_map] at h1
    have := ih
    omega

lemma length_mem_nfPolyMulAux_le (c d : NFPoly) (s t : ℕ)
    (hc : ∀ x ∈ c, x.length ≤ s) (hd : ∀ x ∈ d, x.length ≤ t) :
    ∀ x ∈ nfPolyMulAux c d, x.length ≤ s + t := by
  induction c with
  | nil => simp [nfPolyMulAux]
  | cons a c ih =>
    simp only [nfPolyMulAux]
    have hmap : ∀ y ∈ d.map (fun y => qpolyMul a y), y.length ≤ s + t := by
      intro y hy
      rcases List.mem_map.1 hy with ⟨z, hz, rfl⟩
      have h1 := hc a (by simp)
      have h2 := hd z hz
      have h3 := length_qpolyMul_le a z
      omega
    have hrec : ∀ y ∈ [] :: nfPolyMulAux c d, y.length ≤ s + t := by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · simp
      · exact ih (fun x hx => hc x (by simp [hx])) y hy
    · intro x hx
      exact (length_mem_nfPolyAdd_le hmap hrec x hx).trans (le_of_eq (max_self (s + t)))

/-- Every coefficient of `nfPolyMulAux c d` is `Small` with denominator exponent `2` and a base
that is linear in the coefficient counts. -/
lemma small_nfPolyMulAux (c d : NFPoly) (W : ℕ) {D : ℕ}
    (hc : ∀ x ∈ c, SmallList D 1 W x) (hd : ∀ x ∈ d, SmallList D 1 W x)
    (hlc : ∀ x ∈ c, x.length ≤ W) (hld : ∀ x ∈ d, x.length ≤ W) :
    SmallPoly D 2 (c.length + d.length + 3 * W + c.length * d.length + 2)
      (nfPolyMulAux c d) := by
  by_cases hd0 : d = []
  · subst hd0
    rw [nfPolyMulAux_nil_right]
    intro x hx
    rcases List.mem_map.1 hx with ⟨y, _, rfl⟩
    intro q hq
    simp at hq
  · induction c with
    | nil =>
      intro x hx
      simp [nfPolyMulAux] at hx
    | cons a c ih =>
      simp only [nfPolyMulAux]
      have hdpos : 1 ≤ d.length := by
        rcases d with _ | ⟨b, bs⟩
        · exact absurd rfl hd0
        · simp
      have hmap : SmallPoly D 2 (a.length + 2 * W) (d.map fun y => qpolyMul a y) := by
        intro x hx
        rcases List.mem_map.1 hx with ⟨y, hy, rfl⟩
        exact SmallList.mono (small_qpolyMul (hc a (by simp)) (hd y hy)) (by omega) (by omega)
      have hrec : SmallPoly D 2 (c.length + d.length + 3 * W + c.length * d.length + 2 + 1)
          ([] :: nfPolyMulAux c d) := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · intro q hq; simp at hq
        · exact SmallList.mono (ih (fun y hy => hc y (by simp [hy]))
            (fun y hy => hlc y (by simp [hy])) x hx) le_rfl (by omega)
      have hadd := small_addNF_same hmap hrec
      refine SmallPoly.mono hadd le_rfl ?_
      simp only [List.length_cons]
      have h1 : a.length + 2 * W + 1 ≤
          (c.length + 1) + d.length + 3 * W + (c.length + 1) * d.length + 2 := by
        have := hlc a (by simp); omega
      have h2 : (c.length + d.length + 3 * W + c.length * d.length + 2 + 1) + 1 ≤
          (c.length + 1) + d.length + 3 * W + (c.length + 1) * d.length + 2 := by
        have := hdpos; nlinarith
      have hmax : max (a.length + 2 * W)
          (c.length + d.length + 3 * W + c.length * d.length + 2 + 1) + 1 ≤
          (c.length + 1) + d.length + 3 * W + (c.length + 1) * d.length + 2 := by
        rcases le_total (a.length + 2 * W)
          (c.length + d.length + 3 * W + c.length * d.length + 2 + 1) with hle | hle
        · rw [max_eq_right hle]; exact h2
        · rw [max_eq_left hle]; exact h1
      exact hmax

lemma csum_le_of_bound (x : List ℚ) {B : ℕ} (h : ∀ q ∈ x, ratSize q ≤ B) :
    csum x ≤ x.length * B := by
  unfold csum
  induction x with
  | nil => simp
  | cons a x ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a (by simp)
    have hx := ih (fun q hq => h q (by simp [hq]))
    nlinarith

lemma csum_le_of_smallList {D dlog M : ℕ} (hD : 0 < D) (hDd : D ≤ 2 ^ dlog)
    {x : List ℚ} (h : SmallList D 2 M x) :
    csum x ≤ x.length * (M + 4 * dlog + 4) := by
  refine csum_le_of_bound x ?_
  intro q hq
  have := ratSize_le_of_small hD hDd (h q hq)
  omega

lemma length_le_sum_ratSize (l : List ℚ) : l.length ≤ (l.map ratSize).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := ratSize_pos' a
    omega

lemma flatten_sum_le_size (g : NFPoly) : (g.flatten.map ratSize).sum ≤ g.size := by
  induction g with
  | nil => simp [NFPoly.size]
  | cons c cs ih =>
    unfold NFPoly.size at ih ⊢
    simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have hc : (c.map ratSize).sum + 1 = listSize c := rfl
    omega

lemma length_coeff_le_size {c : List ℚ} {g : NFPoly} (hc : c ∈ g) : c.length ≤ g.size := by
  have h1 : c.length ≤ listSize c := listSize_ge_length c
  have h2 : listSize c ≤ g.size := by
    have := List.le_sum_of_mem (List.mem_map_of_mem hc : listSize c ∈ g.map listSize)
    unfold NFPoly.size at this ⊢
    omega
  exact h1.trans h2

lemma sum_map_add_one (g : NFPoly) :
    (g.map (fun c => (c.map ratSize).sum + 1)).sum =
      (g.map (fun c => (c.map ratSize).sum)).sum + g.length := by
  induction g with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih]
    omega

lemma nfPoly_size_eq (g : NFPoly) :
    g.size = (g.map (fun c => (c.map ratSize).sum)).sum + g.length + 1 := by
  have h1 : g.size = (g.map (fun c => (c.map ratSize).sum + 1)).sum + 1 := rfl
  rw [h1, sum_map_add_one]

/-- Concrete polynomial size bound of `nfPolyMul`. -/
lemma nfPolyMul_size_aux (g₁ g₂ : NFPoly) :
    (nfPolyMul g₁ g₂).size ≤
      (g₁.size + g₂.size + 2) * ((g₁.size + g₂.size + 2) *
        (160 * (g₁.size + g₂.size + 2) ^ 2)) + (g₁.size + g₂.size + 2) + 1 := by
  classical
  set X := g₁.size + g₂.size + 2 with hX
  have hXge : 2 ≤ X := by omega
  have hlen₁ : g₁.length ≤ X := by
    have := nfPoly_len_le_size g₁; omega
  have hlen₂ : g₂.length ≤ X := by
    have := nfPoly_len_le_size g₂; omega
  set W := g₁.size + g₂.size + 4 with hW
  have hWle : W ≤ 2 * X := by dsimp only [W]; omega
  set ls := (g₁.flatten ++ g₂.flatten).map (fun q => (q, (0 : ℚ))) with hls
  set D := listDen ls with hDdef
  set dlog := 2 * ls.length * W with hdlog
  have hDpos : 0 < D := listDen_pos ls
  have hlsW : ∀ z ∈ ls, approxSize z ≤ W := by
    intro z hz
    rcases List.mem_map.1 hz with ⟨q, hq, rfl⟩
    simp only [approxSize]
    have hq' : q ∈ g₁.flatten ++ g₂.flatten := hq
    have h1 : ratSize q ≤ g₁.size + g₂.size := by
      rcases List.mem_append.1 hq' with hq' | hq'
      · have h2 := List.le_sum_of_mem (List.mem_map_of_mem hq' : ratSize q ∈ g₁.flatten.map ratSize)
        have h3 := flatten_sum_le_size g₁
        omega
      · have h2 := List.le_sum_of_mem (List.mem_map_of_mem hq' : ratSize q ∈ g₂.flatten.map ratSize)
        have h3 := flatten_sum_le_size g₂
        omega
    have hr0 : ratSize (0 : ℚ) = 3 := by decide
    have h3 : 3 ≤ W := by dsimp only [W]; omega
    omega
  have hDle : D ≤ 2 ^ dlog := listDen_le ls hlsW
  have hsmall : ∀ c ∈ g₁ ++ g₂, SmallList D 1 W c := by
    intro c hc q hq
    have hmem : (q, (0 : ℚ)) ∈ ls := by
      rw [hls, List.mem_map]
      refine ⟨q, ?_, rfl⟩
      rcases List.mem_append.1 hc with hc | hc
      · exact List.mem_append_left _ (List.mem_flatten.2 ⟨c, hc, hq⟩)
      · exact List.mem_append_right _ (List.mem_flatten.2 ⟨c, hc, hq⟩)
    exact (cSmall_of_mem_listDen ls hlsW hmem).1
  have hc₁ : ∀ x ∈ g₁, SmallList D 1 W x := fun x hx => hsmall x (by simp [hx])
  have hc₂ : ∀ x ∈ g₂, SmallList D 1 W x := fun x hx => hsmall x (by simp [hx])
  have hcoeff := small_nfPolyMulAux g₁ g₂ W hc₁ hc₂
    (fun x hx => (length_coeff_le_size hx).trans (by dsimp only [W]; omega))
    (fun x hx => (length_coeff_le_size hx).trans (by dsimp only [W]; omega))
  set M := g₁.length + g₂.length + 3 * W + g₁.length * g₂.length + 2 with hM
  set B := M + 4 * dlog + 4 with hB
  have hlen_ls : ls.length ≤ X := by
    rw [hls, List.length_map]
    have h1 : g₁.flatten.length ≤ g₁.size :=
      (length_le_sum_ratSize g₁.flatten).trans (flatten_sum_le_size g₁)
    have h2 : g₂.flatten.length ≤ g₂.size :=
      (length_le_sum_ratSize g₂.flatten).trans (flatten_sum_le_size g₂)
    rw [List.length_append]
    omega
  have hM_le : M ≤ 20 * X ^ 2 := by
    have h1 : g₁.length + g₂.length ≤ 2 * X := by omega
    have h2 : 3 * W ≤ 6 * X := by omega
    have h3 : g₁.length * g₂.length ≤ X ^ 2 := by
      have := Nat.mul_le_mul hlen₁ hlen₂
      nlinarith
    have h4 : 2 ≤ 2 * X ^ 2 := by nlinarith
    dsimp only [M]
    nlinarith
  have hdlog_le : dlog ≤ 8 * X ^ 2 := by
    have h1 : ls.length ≤ X := hlen_ls
    have h2 : W ≤ 2 * X := hWle
    have h4 : (2 * ls.length) * W ≤ 8 * X ^ 2 := by
      have h3 : (2 * ls.length) * W ≤ (2 * X) * (2 * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      nlinarith
    dsimp only [dlog]
    nlinarith [h4]
  have hB_le : B ≤ 160 * X ^ 2 := by
    have := hM_le
    have := hdlog_le
    dsimp only [B]
    nlinarith
  have hcoeff_len : ∀ x ∈ nfPolyMulAux g₁ g₂, x.length ≤ g₁.size + g₂.size :=
    length_mem_nfPolyMulAux_le g₁ g₂ g₁.size g₂.size
      (fun x hx => length_coeff_le_size hx) (fun x hx => length_coeff_le_size hx)
  have hsize_coeff : ∀ x ∈ nfPolyMulAux g₁ g₂, (x.map ratSize).sum ≤ X * B := by
    intro x hx
    refine (csum_le_of_smallList hDpos hDle (hcoeff x hx)).trans ?_
    have hxl : x.length ≤ X := by
      have := hcoeff_len x hx
      omega
    exact Nat.mul_le_mul_right _ hxl
  have hlen_out : (nfPolyMulAux g₁ g₂).length ≤ X := by
    have hl₁ : g₁.length ≤ g₁.size := nfPoly_len_le_size g₁
    have hl₂ : g₂.length ≤ g₂.size := nfPoly_len_le_size g₂
    have := length_nfPolyMulAux_le g₁ g₂
    dsimp only [X]
    omega
  have hsum_out : ((nfPolyMulAux g₁ g₂).map csum).sum ≤ X * (X * B) := by
    have h := List.sum_le_sum (l := nfPolyMulAux g₁ g₂) (f := csum)
      (g := fun _ => X * B) (fun x hx => hsize_coeff x hx)
    rw [sum_map_const] at h
    exact h.trans (Nat.mul_le_mul_right _ hlen_out)
  have hsize : (nfPolyMul g₁ g₂).size ≤ X * (X * B) + X + 1 := by
    rw [nfPoly_size_eq]
    change (List.map csum (nfPolyMulAux g₁ g₂)).sum +
      List.length (nfPolyMulAux g₁ g₂) + 1 ≤ X * (X * B) + X + 1
    nlinarith
  have hbound : X * (X * B) + X + 1 ≤ X * (X * (160 * X ^ 2)) + X + 1 := by
    have h1 : X * B ≤ X * (160 * X ^ 2) := Nat.mul_le_mul_left X hB_le
    have h2 : X * (X * B) ≤ X * (X * (160 * X ^ 2)) := Nat.mul_le_mul_left X h1
    exact Nat.add_le_add_right (Nat.add_le_add_right h2 X) 1
  have hgoal : X * (X * (160 * X ^ 2)) + X + 1 =
      (g₁.size + g₂.size + 2) * ((g₁.size + g₂.size + 2) *
        (160 * (g₁.size + g₂.size + 2) ^ 2)) + (g₁.size + g₂.size + 2) + 1 := by
    rw [← hX]
  exact hsize.trans (hbound.trans (le_of_eq hgoal))

lemma final_bound (X B : ℕ) (hB : B ≤ 160 * X ^ 2) (hX : 2 ≤ X) :
    X * (X * B) + X + 1 ≤ 160 * X ^ 8 := by
  have hquad : X * (X * B) ≤ 160 * X ^ 4 := by
    calc X * (X * B) ≤ X * (X * (160 * X ^ 2)) := by gcongr
      _ = 160 * X ^ 4 := by ring
  have hlin : X + 1 ≤ 2 * X ^ 2 := by
    have h1 : X ≤ X ^ 2 := by nlinarith
    have h2 : 1 ≤ X ^ 2 := by nlinarith
    omega
  have hfour : (160 : ℕ) * X ^ 4 ≤ 160 * X ^ 8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have htwo : 2 * X ^ 2 ≤ 2 * X ^ 8 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  nlinarith

/-- The same concrete bound with the size parameter abstract, to keep the glue lemma small. -/
lemma nfPolyMul_size_auxX (X : ℕ) (g₁ g₂ : NFPoly) (hX : X = g₁.size + g₂.size + 2) :
    (nfPolyMul g₁ g₂).size ≤ X * (X * (160 * X ^ 2)) + X + 1 := by
  subst hX
  exact nfPolyMul_size_aux g₁ g₂

lemma nfPolyMul_size_le (g₁ g₂ : NFPoly) :
    ∃ K : ℕ, (nfPolyMul g₁ g₂).size ≤ K * (g₁.size + g₂.size + 2) ^ K := by
  refine ⟨160, ?_⟩
  have hX : 2 ≤ g₁.size + g₂.size + 2 := by omega
  have h1 := nfPolyMul_size_auxX (g₁.size + g₂.size + 2) g₁ g₂ rfl
  have h2 := final_bound (g₁.size + g₂.size + 2)
    (160 * (g₁.size + g₂.size + 2) ^ 2) le_rfl hX
  have h3 : 160 * (g₁.size + g₂.size + 2) ^ 8 ≤
      160 * (g₁.size + g₂.size + 2) ^ 160 :=
    Nat.mul_le_mul_left 160 (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (h2.trans h3)

end GaloisGroups.E2E.Primitive

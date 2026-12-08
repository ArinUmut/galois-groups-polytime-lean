import Mathlib
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreBSGS

/-!
# Base Infrastructure for `SimpleQuotients` (`Full_B_Algorithm.md` Lemma 2.1(2))

This module provides:
1. `pairPerm`, `fstPerm`, `sndPerm`, `pairSwapPerm`, and `siftLeftChainP`: computable
   product-permutation operations in `Perm (Fin (a + b))` and BSGS left-projection sifting
   to evaluate homomorphisms `ρ : G →* Perm (Fin b)` represented by diagonal generator sets
   `{(g, ρ(g))}`.
2. `restrictPerm`: computable restriction of a permutation to a stable `Nodup` subset `O : List (Fin n)`.
3. `allGroupEltsP`: computable enumeration of all elements of `⟨gens⟩` when `|⟨gens⟩| ≤ cap`.
4. `isSolvable_of_card_lt_60` and `sixty_le_card_of_simple_perfect`: elementary CFSG-free
   proof from Sylow's theorems that every finite nonabelian simple group has order `≥ 60`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Product Permutations and BSGS Sifting -/

section PairPerm

/-- Embed `(g, h) ∈ Perm (Fin a) × Perm (Fin b)` into `Perm (Fin (a + b))` acting on the
first `a` points by `g` and on the shifted `b` points by `h`. -/
def pairPerm {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) : Perm (Fin (a + b)) where
  toFun i :=
    if hi : i.1 < a then Fin.castAdd b (g ⟨i.1, hi⟩)
    else Fin.natAdd a (h ⟨i.1 - a, by omega⟩)
  invFun i :=
    if hi : i.1 < a then Fin.castAdd b (g⁻¹ ⟨i.1, hi⟩)
    else Fin.natAdd a (h⁻¹ ⟨i.1 - a, by omega⟩)
  left_inv i := by
    dsimp only
    split_ifs with hi h1 h2
    · have hgi : g⁻¹ (g ⟨i.1, hi⟩) = ⟨i.1, hi⟩ := by
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      apply Fin.ext; simp [hgi]
    · exfalso; simp only [Fin.val_castAdd, Fin.isLt, not_true_eq_false] at h1
    · exfalso; simp only [Fin.val_natAdd] at h2; omega
    · have heq : (⟨(Fin.natAdd a (h ⟨i.1 - a, by omega⟩)).1 - a, by
          have := (Fin.natAdd a (h ⟨i.1 - a, by omega⟩)).isLt; omega⟩ : Fin b) =
          h ⟨i.1 - a, by omega⟩ := by
        apply Fin.ext; simp
      rw [heq]
      have hhi : h⁻¹ (h ⟨i.1 - a, by omega⟩) = ⟨i.1 - a, by omega⟩ := by
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      rw [hhi]
      apply Fin.ext; simp; omega
  right_inv i := by
    dsimp only
    split_ifs with hi h1 h2
    · apply Fin.ext; simp
    · exfalso; simp only [Fin.val_castAdd, Fin.isLt, not_true_eq_false] at h1
    · exfalso; simp only [Fin.val_natAdd] at h2; omega
    · have heq : (⟨(Fin.natAdd a (h⁻¹ ⟨i.1 - a, by omega⟩)).1 - a, by
          have := (Fin.natAdd a (h⁻¹ ⟨i.1 - a, by omega⟩)).isLt; omega⟩ : Fin b) =
          h⁻¹ ⟨i.1 - a, by omega⟩ := by
        apply Fin.ext; simp
      rw [heq]
      have hhi : h (h⁻¹ ⟨i.1 - a, by omega⟩) = ⟨i.1 - a, by omega⟩ := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      rw [hhi]
      apply Fin.ext; simp; omega

@[simp] theorem pairPerm_castAdd {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) (i : Fin a) :
    pairPerm g h (Fin.castAdd b i) = Fin.castAdd b (g i) := by
  simp [pairPerm, i.isLt]

@[simp] theorem pairPerm_natAdd {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) (j : Fin b) :
    pairPerm g h (Fin.natAdd a j) = Fin.natAdd a (h j) := by
  dsimp only [pairPerm, Equiv.coe_fn_mk]
  split_ifs with hlt
  · simp at hlt
  · apply Fin.ext; simp

@[simp] theorem pairPerm_one (a b : ℕ) :
    pairPerm (1 : Perm (Fin a)) (1 : Perm (Fin b)) = 1 := by
  ext i
  dsimp only [pairPerm, Equiv.coe_fn_mk]
  split_ifs
  · simp
  · simp; omega

theorem pairPerm_mul {a b : ℕ} (g₁ g₂ : Perm (Fin a)) (h₁ h₂ : Perm (Fin b)) :
    pairPerm (g₁ * g₂) (h₁ * h₂) = pairPerm g₁ h₁ * pairPerm g₂ h₂ := by
  ext i
  by_cases hi : i.1 < a
  · have hi' : i = Fin.castAdd b ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hi']
    simp only [Perm.mul_apply, pairPerm_castAdd]
  · have hi' : i = Fin.natAdd a ⟨i.1 - a, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi']
    simp only [Perm.mul_apply, pairPerm_natAdd]

theorem pairPerm_inv {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) :
    pairPerm g⁻¹ h⁻¹ = (pairPerm g h)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.1
  rw [← pairPerm_mul, inv_mul_cancel, inv_mul_cancel, pairPerm_one]

/-- Group homomorphism `Perm (Fin a) × Perm (Fin b) →* Perm (Fin (a + b))`. -/
def pairPermHom (a b : ℕ) : Perm (Fin a) × Perm (Fin b) →* Perm (Fin (a + b)) where
  toFun p := pairPerm p.1 p.2
  map_one' := pairPerm_one a b
  map_mul' p q := pairPerm_mul p.1 q.1 p.2 q.2

theorem pairPermHom_injective (a b : ℕ) : Function.Injective (pairPermHom a b) := by
  rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ heq
  refine Prod.ext (Perm.ext fun i => ?_) (Perm.ext fun i => ?_)
  · have h := congrArg (fun p : Perm (Fin (a + b)) => p (Fin.castAdd b i)) heq
    simp only [pairPermHom, MonoidHom.coe_mk, OneHom.coe_mk, pairPerm_castAdd, Fin.castAdd_inj] at h
    exact h
  · have h := congrArg (fun p : Perm (Fin (a + b)) => p (Fin.natAdd a i)) heq
    simp only [pairPermHom, MonoidHom.coe_mk, OneHom.coe_mk, pairPerm_natAdd, Fin.natAdd_inj] at h
    exact h

/-- Swap blocks in `Perm (Fin (a + b))` to `Perm (Fin (b + a))`. -/
def pairSwapPerm {a b : ℕ} (p : Perm (Fin (a + b))) : Perm (Fin (b + a)) :=
  Equiv.permCongr ((finSumFinEquiv.symm.trans (Equiv.sumComm (Fin a) (Fin b))).trans finSumFinEquiv) p

theorem pairSwapPerm_pairPerm {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) :
    pairSwapPerm (pairPerm g h) = pairPerm h g := by
  ext i
  by_cases hi : i.1 < b
  · have hi' : i = Fin.castAdd a ⟨i.1, hi⟩ := Fin.ext rfl
    rw [hi']
    have hsymm1 : (finSumFinEquiv.symm (Fin.castAdd a (⟨i.1, hi⟩ : Fin b)) : Fin b ⊕ Fin a) =
        Sum.inl ⟨i.1, hi⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
    have hsymm2 : (finSumFinEquiv.symm (Fin.natAdd a (h ⟨i.1, hi⟩)) : Fin a ⊕ Fin b) =
        Sum.inr (h ⟨i.1, hi⟩) := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
    simp only [pairSwapPerm, Equiv.permCongr_apply, Equiv.coe_trans, Function.comp_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, hsymm1, Equiv.sumComm_symm, Equiv.sumComm_apply,
      Sum.swap_inl, finSumFinEquiv_apply_right, pairPerm_natAdd, hsymm2, Sum.swap_inr,
      finSumFinEquiv_apply_left, pairPerm_castAdd]
  · have hi' : i = Fin.natAdd b ⟨i.1 - b, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hi']
    have hsymm1 : (finSumFinEquiv.symm (Fin.natAdd b (⟨i.1 - b, by omega⟩ : Fin a)) : Fin b ⊕ Fin a) =
        Sum.inr ⟨i.1 - b, by omega⟩ := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
    have hsymm2 : (finSumFinEquiv.symm (Fin.castAdd b (g ⟨i.1 - b, by omega⟩)) : Fin a ⊕ Fin b) =
        Sum.inl (g ⟨i.1 - b, by omega⟩) := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
    simp only [pairSwapPerm, Equiv.permCongr_apply, Equiv.coe_trans, Function.comp_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, hsymm1, Equiv.sumComm_symm, Equiv.sumComm_apply,
      Sum.swap_inr, finSumFinEquiv_apply_left, pairPerm_castAdd, hsymm2, Sum.swap_inl,
      finSumFinEquiv_apply_right, pairPerm_natAdd]

/-- A permutation `p : Perm (Fin (a + b))` preserves the `[0..a-1]` / `[a..a+b-1]` split. -/
def PairStableElt (a b : ℕ) (p : Perm (Fin (a + b))) : Prop :=
  ∀ i : Fin a, (p (Fin.castAdd b i)).1 < a

theorem pairStableElt_one (a b : ℕ) : PairStableElt a b 1 := by
  intro i; simp [i.isLt]

theorem pairStableElt_mul {a b : ℕ} {p q : Perm (Fin (a + b))}
    (hp : PairStableElt a b p) (hq : PairStableElt a b q) :
    PairStableElt a b (p * q) := by
  intro i
  have hqi : q (Fin.castAdd b i) = Fin.castAdd b ⟨(q (Fin.castAdd b i)).1, hq i⟩ := Fin.ext rfl
  rw [Perm.mul_apply, hqi]
  exact hp _

theorem pairStableElt_inv {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p) :
    PairStableElt a b p⁻¹ := by
  intro i
  by_contra hnot
  let S : Finset (Fin (a + b)) := Finset.univ.image (Fin.castAdd b)
  have hmap : S.image p ⊆ S := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
    exact Finset.mem_image.2 ⟨⟨(p (Fin.castAdd b k)).1, hp k⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hcard : (S.image p).card = S.card := Finset.card_image_of_injective S p.injective
  have heq : S.image p = S := Finset.eq_of_subset_of_card_le hmap hcard.symm.le
  have him : Fin.castAdd b i ∈ S.image p := by
    rw [heq]; exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rcases Finset.mem_image.1 him with ⟨x, hx, hpx⟩
  rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
  have hinv := congrArg (fun q => p⁻¹ q) hpx
  simp only [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hinv
  have hk : (p⁻¹ (Fin.castAdd b i)).1 = k.1 := by simpa using congrArg Fin.val hinv.symm
  omega

theorem pairStableElt_natAdd {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p)
    (j : Fin b) : a ≤ (p (Fin.natAdd a j)).1 := by
  by_contra hlt
  have hinv := pairStableElt_inv hp ⟨(p (Fin.natAdd a j)).1, by omega⟩
  have heq : Fin.castAdd b ⟨(p (Fin.natAdd a j)).1, by omega⟩ = p (Fin.natAdd a j) := Fin.ext rfl
  rw [heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] at hinv
  simp only [Fin.val_natAdd] at hinv
  omega

theorem pairStableElt_genGroup {a b : ℕ} {gens : List (Perm (Fin (a + b)))}
    (hgens : ∀ p ∈ gens, PairStableElt a b p) :
    ∀ p ∈ genGroup gens, PairStableElt a b p := by
  intro p hp
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx => exact hgens x hx
  | one => exact pairStableElt_one a b
  | mul x y _ _ hx hy => exact pairStableElt_mul hx hy
  | inv x _ hx => exact pairStableElt_inv hx

private lemma natAdd_sub_eq {a b : ℕ} (x : Fin (a + b)) (hx : a ≤ x.1) :
    Fin.natAdd a ⟨x.1 - a, by have := x.isLt; omega⟩ = x := by
  apply Fin.ext; simp; omega

/-- Project a stable element of `Perm (Fin (a + b))` onto its first `Fin a` component;
returns `1` if not stable. -/
def fstPerm (a b : ℕ) (p : Perm (Fin (a + b))) : Perm (Fin a) :=
  if h : (∀ i : Fin a, (p (Fin.castAdd b i)).1 < a) ∧
         (∀ i : Fin a, (p⁻¹ (Fin.castAdd b i)).1 < a) then
    { toFun := fun i => ⟨(p (Fin.castAdd b i)).1, h.1 i⟩
      invFun := fun i => ⟨(p⁻¹ (Fin.castAdd b i)).1, h.2 i⟩
      left_inv := fun i => by
        apply Fin.ext
        have heq : Fin.castAdd b ⟨(p (Fin.castAdd b i)).1, h.1 i⟩ = p (Fin.castAdd b i) := Fin.ext rfl
        change (p⁻¹ (Fin.castAdd b ⟨(p (Fin.castAdd b i)).1, h.1 i⟩)).1 = i.1
        rw [heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        simp
      right_inv := fun i => by
        apply Fin.ext
        have heq : Fin.castAdd b ⟨(p⁻¹ (Fin.castAdd b i)).1, h.2 i⟩ = p⁻¹ (Fin.castAdd b i) := Fin.ext rfl
        change (p (Fin.castAdd b ⟨(p⁻¹ (Fin.castAdd b i)).1, h.2 i⟩)).1 = i.1
        rw [heq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        simp }
  else 1

/-- Project a stable element of `Perm (Fin (a + b))` onto its second `Fin b` component;
returns `1` if not stable. -/
def sndPerm (a b : ℕ) (p : Perm (Fin (a + b))) : Perm (Fin b) :=
  if h : (∀ j : Fin b, a ≤ (p (Fin.natAdd a j)).1) ∧
         (∀ j : Fin b, a ≤ (p⁻¹ (Fin.natAdd a j)).1) then
    { toFun := fun j => ⟨(p (Fin.natAdd a j)).1 - a, by have := h.1 j; have := (p (Fin.natAdd a j)).isLt; omega⟩
      invFun := fun j => ⟨(p⁻¹ (Fin.natAdd a j)).1 - a, by have := h.2 j; have := (p⁻¹ (Fin.natAdd a j)).isLt; omega⟩
      left_inv := fun j => by
        apply Fin.ext
        have heq := natAdd_sub_eq (p (Fin.natAdd a j)) (h.1 j)
        change (p⁻¹ (Fin.natAdd a ⟨(p (Fin.natAdd a j)).1 - a, _⟩)).1 - a = j.1
        rw [heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
        simp
      right_inv := fun j => by
        apply Fin.ext
        have heq := natAdd_sub_eq (p⁻¹ (Fin.natAdd a j)) (h.2 j)
        change (p (Fin.natAdd a ⟨(p⁻¹ (Fin.natAdd a j)).1 - a, _⟩)).1 - a = j.1
        rw [heq, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        simp }
  else 1

theorem fstPerm_pairPerm {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) :
    fstPerm a b (pairPerm g h) = g := by
  have h1 : (∀ i : Fin a, (pairPerm g h (Fin.castAdd b i)).1 < a) ∧
      (∀ i : Fin a, ((pairPerm g h)⁻¹ (Fin.castAdd b i)).1 < a) := by
    constructor
    · intro i; simp
    · intro i; rw [← pairPerm_inv]; simp
  apply Perm.ext; intro i; apply Fin.ext
  unfold fstPerm
  split_ifs
  simp

theorem sndPerm_pairPerm {a b : ℕ} (g : Perm (Fin a)) (h : Perm (Fin b)) :
    sndPerm a b (pairPerm g h) = h := by
  have h1 : (∀ j : Fin b, a ≤ (pairPerm g h (Fin.natAdd a j)).1) ∧
      (∀ j : Fin b, a ≤ ((pairPerm g h)⁻¹ (Fin.natAdd a j)).1) := by
    constructor
    · intro j; simp
    · intro j; rw [← pairPerm_inv]; simp
  apply Perm.ext; intro j; apply Fin.ext
  unfold sndPerm
  split_ifs
  simp

theorem pairPerm_fst_snd_eq {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p) :
    pairPerm (fstPerm a b p) (sndPerm a b p) = p := by
  have hp_inv := pairStableElt_inv hp
  have h1 : (∀ i : Fin a, (p (Fin.castAdd b i)).1 < a) ∧
      (∀ i : Fin a, (p⁻¹ (Fin.castAdd b i)).1 < a) := ⟨hp, hp_inv⟩
  have h2 : (∀ j : Fin b, a ≤ (p (Fin.natAdd a j)).1) ∧
      (∀ j : Fin b, a ≤ (p⁻¹ (Fin.natAdd a j)).1) :=
    ⟨pairStableElt_natAdd hp, pairStableElt_natAdd hp_inv⟩
  ext x
  by_cases hx : x.1 < a
  · have hx' : x = Fin.castAdd b ⟨x.1, hx⟩ := Fin.ext rfl
    rw [hx', pairPerm_castAdd]
    unfold fstPerm
    split_ifs
    rfl
  · have hx' : x = Fin.natAdd a ⟨x.1 - a, by omega⟩ := by apply Fin.ext; simp; omega
    rw [hx', pairPerm_natAdd]
    have hsnd_val : (sndPerm a b p ⟨x.1 - a, by omega⟩).1 =
        (p (Fin.natAdd a ⟨x.1 - a, by omega⟩)).1 - a := by
      unfold sndPerm; split_ifs; simp
    simp only [Fin.val_natAdd, hsnd_val]
    have hnat := h2.1 ⟨x.1 - a, by omega⟩
    omega

theorem fstPerm_one (a b : ℕ) : fstPerm a b 1 = 1 := by
  have h := fstPerm_pairPerm (1 : Perm (Fin a)) (1 : Perm (Fin b))
  rwa [pairPerm_one] at h

theorem sndPerm_one (a b : ℕ) : sndPerm a b 1 = 1 := by
  have h := sndPerm_pairPerm (1 : Perm (Fin a)) (1 : Perm (Fin b))
  rwa [pairPerm_one] at h

theorem fstPerm_mul {a b : ℕ} {p q : Perm (Fin (a + b))}
    (hp : PairStableElt a b p) (hq : PairStableElt a b q) :
    fstPerm a b (p * q) = fstPerm a b p * fstPerm a b q := by
  have hmul := pairPerm_mul (fstPerm a b p) (fstPerm a b q) (sndPerm a b p) (sndPerm a b q)
  rw [pairPerm_fst_snd_eq hp, pairPerm_fst_snd_eq hq] at hmul
  rw [← hmul, fstPerm_pairPerm]

theorem sndPerm_mul {a b : ℕ} {p q : Perm (Fin (a + b))}
    (hp : PairStableElt a b p) (hq : PairStableElt a b q) :
    sndPerm a b (p * q) = sndPerm a b p * sndPerm a b q := by
  have hmul := pairPerm_mul (fstPerm a b p) (fstPerm a b q) (sndPerm a b p) (sndPerm a b q)
  rw [pairPerm_fst_snd_eq hp, pairPerm_fst_snd_eq hq] at hmul
  rw [← hmul, sndPerm_pairPerm]

theorem fstPerm_inv {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p) :
    fstPerm a b p⁻¹ = (fstPerm a b p)⁻¹ := by
  have hinv := pairPerm_inv (fstPerm a b p) (sndPerm a b p)
  rw [pairPerm_fst_snd_eq hp] at hinv
  rw [← hinv, fstPerm_pairPerm]

theorem sndPerm_inv {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p) :
    sndPerm a b p⁻¹ = (sndPerm a b p)⁻¹ := by
  have hinv := pairPerm_inv (fstPerm a b p) (sndPerm a b p)
  rw [pairPerm_fst_snd_eq hp] at hinv
  rw [← hinv, sndPerm_pairPerm]

theorem fstPerm_eq_one_iff {a b : ℕ} {p : Perm (Fin (a + b))} (hp : PairStableElt a b p) :
    fstPerm a b p = 1 ↔ ∀ i : Fin a, p (Fin.castAdd b i) = Fin.castAdd b i := by
  have h1 : (∀ i : Fin a, (p (Fin.castAdd b i)).1 < a) ∧
      (∀ i : Fin a, (p⁻¹ (Fin.castAdd b i)).1 < a) := ⟨hp, pairStableElt_inv hp⟩
  unfold fstPerm
  split_ifs
  rw [Equiv.Perm.ext_iff]
  constructor
  · intro h i
    have hi := congrArg (Fin.val : Fin a → ℕ) (h i)
    exact Fin.ext hi
  · intro h i
    apply Fin.ext
    simpa using congrArg Fin.val (h i)

/-- Pure sifting along a `StabChain (a + b)` on the first `a` base coordinates to recover the
`Fin b` projection of a graph element `(u, ρ(u))`. -/
def siftLeftAux (a b : ℕ) :
    StabChain (a + b) → Perm (Fin (a + b)) → Perm (Fin (a + b)) → Perm (Fin b)
  | [], _, acc => sndPerm a b acc
  | (pt, L) :: rest, w, acc =>
    if pt.1 < a then
      match L.find? fun e => decide (e.1 = w pt) with
      | none => 1
      | some e => siftLeftAux a b rest (normPerm (e.2⁻¹ * w)) (normPerm (acc * e.2))
    else sndPerm a b acc

/-- Computable BSGS evaluation `ρ(u) : Perm (Fin b)` from a precomputed stabilizer chain of
`{(g, ρ(g))} ≤ Perm (Fin (a + b))`.

Uncharged local steps: walking at most `a` stabilizer levels and searching orbits of size
`≤ a + b`, charged by `stepsLinP (a * (a + b + 1) + 1)`. -/
def siftLeftChainP (a b : ℕ) (chain : StabChain (a + b)) (u : Perm (Fin a)) :
    GProg (Perm (Fin b)) := do
  stepsLinP (a * (a + b + 1) + 1)
  pure (siftLeftAux a b chain (pairPerm u 1) 1)

private lemma drop_finRange_succ {n k : ℕ} (hk : k < n) :
    (List.finRange n).drop k = ⟨k, hk⟩ :: (List.finRange n).drop (k + 1) := by
  have hlen : k < (List.finRange n).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hlen]
  simp

private lemma mem_drop_finRange_le {n k : ℕ} {x : Fin n} (hx : x ∈ (List.finRange n).drop k) :
    k ≤ x.1 := by
  have hidx := List.mem_iff_getElem.1 hx
  obtain ⟨i, hi, hget⟩ := hidx
  have hk : k + i < n := by
    have : i < n - k := by simpa [List.length_drop, List.length_finRange] using hi
    omega
  have hx' : x.1 = k + i := by
    have := congrArg Fin.val hget
    rw [List.getElem_drop, List.getElem_finRange] at this
    simpa using this.symm
  omega

private lemma siftLeftAux_correct {a b : ℕ} {H : Subgroup (Perm (Fin (a + b)))}
    (hHstab : ∀ p ∈ H, PairStableElt a b p)
    (hGraph : ∀ p ∈ H, fstPerm a b p = 1 → sndPerm a b p = 1)
    {u : Perm (Fin a)} {q : Perm (Fin b)} :
    ∀ (k : ℕ) (K : Subgroup (Perm (Fin (a + b))))
      (chain : StabChain (a + b)) (w acc uq : Perm (Fin (a + b))),
      K ≤ H →
      ChainInv K ((List.finRange (a + b)).drop k) chain →
      (∀ x : Fin a, Fin.castAdd b x ∉ (List.finRange (a + b)).drop k →
        ∀ g ∈ K, g (Fin.castAdd b x) = Fin.castAdd b x) →
      uq ∈ K →
      (∀ i : Fin a, w (Fin.castAdd b i) = uq (Fin.castAdd b i)) →
      acc * uq = pairPerm u q →
      siftLeftAux a b chain w acc = q := by
  intro k
  induction hk_nat : (a + b - k) generalizing k with
  | zero =>
    intro K chain w acc uq hKH hchain hfix huq _ hprod
    have hdrop : (List.finRange (a + b)).drop k = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]; omega
    rw [hdrop] at hchain hfix
    cases chain with
    | cons _ _ => exact False.elim hchain
    | nil =>
      have huq_H : uq ∈ H := hKH huq
      have hfst : fstPerm a b uq = 1 :=
        (fstPerm_eq_one_iff (hHstab uq huq_H)).2 fun x => hfix x List.not_mem_nil uq huq
      have hsnd : sndPerm a b uq = 1 := hGraph uq huq_H hfst
      have huq1 : uq = 1 := by
        rw [← pairPerm_fst_snd_eq (hHstab uq huq_H), hfst, hsnd, pairPerm_one]
      rw [huq1, mul_one] at hprod
      rw [siftLeftAux, hprod, sndPerm_pairPerm]
  | succ m ih =>
    intro K chain w acc uq hKH hchain hfix huq hw hprod
    have hk : k < a + b := by omega
    rw [drop_finRange_succ hk] at hchain hfix
    cases chain with
    | nil => exact False.elim hchain
    | cons p rest =>
      rcases p with ⟨pt, L⟩
      rcases hchain with ⟨rfl, S, rfl, hv, hc, hb, -, hrest⟩
      by_cases hlt : (⟨k, hk⟩ : Fin (a + b)).1 < a
      · simp only [siftLeftAux, hlt, ↓reduceIte]
        have hwpt : w ⟨k, hk⟩ = uq ⟨k, hk⟩ := by
          have hk' : (⟨k, hk⟩ : Fin (a + b)) = Fin.castAdd b ⟨k, hlt⟩ := Fin.ext rfl
          rw [hk']
          exact hw ⟨k, hlt⟩
        have hmem_orb : w ⟨k, hk⟩ ∈ orbKeys L := by
          rw [hwpt]
          exact (mem_orbKeys_iff hv hc hb (uq ⟨k, hk⟩)).2 ⟨uq, huq, rfl⟩
        obtain ⟨e, heL, he1⟩ := mem_orbKeys.1 hmem_orb
        cases hfind : L.find? fun e => decide (e.1 = w ⟨k, hk⟩) with
        | none =>
          have := List.find?_eq_none.1 hfind e heL
          simp [he1] at this
        | some e' =>
          have he'L := List.mem_of_find?_eq_some hfind
          have he'1 : e'.1 = w ⟨k, hk⟩ := by simpa using List.find?_some hfind
          obtain ⟨he'S, he'val⟩ := hv e' he'L
          simp only [normPerm_eq]
          refine ih (k + 1) (by omega)
            (genGroup S ⊓ MulAction.stabilizer (Perm (Fin (a + b))) (⟨k, hk⟩ : Fin (a + b)))
            rest (e'.2⁻¹ * w) (acc * e'.2) (e'.2⁻¹ * uq)
            (inf_le_left.trans hKH) hrest ?_ ?_ ?_ ?_
          · intro x hx g hg
            rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def] at hg
            by_cases hxk : x.1 = k
            · have : Fin.castAdd b x = ⟨k, hk⟩ := Fin.ext hxk
              rw [this]; exact hg.2
            · refine hfix x ?_ g hg.1
              intro hmem
              rcases List.mem_cons.1 hmem with heq | hmem
              · exact hxk (by simpa using congrArg Fin.val heq)
              · exact hx hmem
          · refine Subgroup.mem_inf.2 ⟨(genGroup S).mul_mem ((genGroup S).inv_mem he'S) huq, ?_⟩
            rw [MulAction.mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply, Perm.inv_eq_iff_eq,
              he'val, he'1, hwpt]
          · intro i
            simp only [Perm.mul_apply, hw i]
          · group; exact hprod
      · simp only [siftLeftAux, hlt, ↓reduceIte]
        have huq_H : uq ∈ H := hKH huq
        have hfst : fstPerm a b uq = 1 := by
          refine (fstPerm_eq_one_iff (hHstab uq huq_H)).2 fun x => hfix x ?_ uq huq
          intro hmem
          have hka : a ≤ k := by simpa using hlt
          have hxk := x.isLt
          rcases List.mem_cons.1 hmem with heq | hmem
          · have hxk' : x.1 = k := by simpa using congrArg Fin.val heq
            omega
          · have hkle := mem_drop_finRange_le hmem
            have hval : (Fin.castAdd b x).1 = x.1 := rfl
            rw [hval] at hkle
            omega
        have hsnd : sndPerm a b uq = 1 := hGraph uq huq_H hfst
        have huq1 : uq = 1 := by
          rw [← pairPerm_fst_snd_eq (hHstab uq huq_H), hfst, hsnd, pairPerm_one]
        rw [huq1, mul_one] at hprod
        rw [hprod, sndPerm_pairPerm]

theorem siftLeftChainP_spec (O : GOracle) {a b : ℕ} (diagGens : List (Perm (Fin (a + b))))
    (hStab : ∀ p ∈ diagGens, PairStableElt a b p)
    (hGraph : ∀ p ∈ genGroup diagGens, fstPerm a b p = 1 → sndPerm a b p = 1)
    {u : Perm (Fin a)} {q : Perm (Fin b)} (huq : pairPerm u q ∈ genGroup diagGens) :
    (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O = q := by
  simp only [siftLeftChainP, Prog.run_bind, Prog.run_pure']
  refine siftLeftAux_correct (pairStableElt_genGroup hStab) hGraph 0 (genGroup diagGens)
    (stabChain (a + b) diagGens) (pairPerm u 1) 1 (pairPerm u q) le_rfl
    (by simpa [List.drop_zero] using stabChain_spec (a + b) diagGens)
    (fun x hx => absurd (by rw [List.drop_zero]; exact List.mem_finRange _) hx)
    huq (fun i => by simp) (one_mul _)

private lemma siftLeftAux_mem {a b : ℕ} {H : Subgroup (Perm (Fin (a + b)))}
    (hHstab : ∀ p ∈ H, PairStableElt a b p)
    {u : Perm (Fin a)} {q : Perm (Fin b)} :
    ∀ (k : ℕ) (K : Subgroup (Perm (Fin (a + b))))
      (chain : StabChain (a + b)) (w acc uq : Perm (Fin (a + b))),
      K ≤ H → acc ∈ H →
      ChainInv K ((List.finRange (a + b)).drop k) chain →
      (∀ x : Fin a, Fin.castAdd b x ∉ (List.finRange (a + b)).drop k →
        ∀ g ∈ K, g (Fin.castAdd b x) = Fin.castAdd b x) →
      uq ∈ K →
      (∀ i : Fin a, w (Fin.castAdd b i) = uq (Fin.castAdd b i)) →
      acc * uq = pairPerm u q →
      pairPerm u (siftLeftAux a b chain w acc) ∈ H := by
  intro k
  induction hk_nat : (a + b - k) generalizing k with
  | zero =>
    intro K chain w acc uq hKH hacc hchain hfix huq _ hprod
    have hdrop : (List.finRange (a + b)).drop k = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]; omega
    rw [hdrop] at hchain hfix
    cases chain with
    | cons _ _ => exact False.elim hchain
    | nil =>
      have huq_H : uq ∈ H := hKH huq
      have hfst : fstPerm a b uq = 1 :=
        (fstPerm_eq_one_iff (hHstab uq huq_H)).2 fun x => hfix x List.not_mem_nil uq huq
      have hfst_prod : fstPerm a b acc = u := by
        have hp := congrArg (fstPerm a b) hprod
        rw [fstPerm_mul (hHstab acc hacc) (hHstab uq huq_H), hfst, mul_one, fstPerm_pairPerm] at hp
        exact hp
      rw [siftLeftAux, ← hfst_prod, pairPerm_fst_snd_eq (hHstab acc hacc)]
      exact hacc
  | succ m ih =>
    intro K chain w acc uq hKH hacc hchain hfix huq hw hprod
    have hk : k < a + b := by omega
    rw [drop_finRange_succ hk] at hchain hfix
    cases chain with
    | nil => exact False.elim hchain
    | cons p rest =>
      rcases p with ⟨pt, L⟩
      rcases hchain with ⟨rfl, S, rfl, hv, hc, hb, -, hrest⟩
      by_cases hlt : (⟨k, hk⟩ : Fin (a + b)).1 < a
      · simp only [siftLeftAux, hlt, ↓reduceIte]
        have hwpt : w ⟨k, hk⟩ = uq ⟨k, hk⟩ := by
          have hk' : (⟨k, hk⟩ : Fin (a + b)) = Fin.castAdd b ⟨k, hlt⟩ := Fin.ext rfl
          rw [hk']
          exact hw ⟨k, hlt⟩
        have hmem_orb : w ⟨k, hk⟩ ∈ orbKeys L := by
          rw [hwpt]
          exact (mem_orbKeys_iff hv hc hb (uq ⟨k, hk⟩)).2 ⟨uq, huq, rfl⟩
        obtain ⟨e, heL, he1⟩ := mem_orbKeys.1 hmem_orb
        cases hfind : L.find? fun e => decide (e.1 = w ⟨k, hk⟩) with
        | none =>
          have := List.find?_eq_none.1 hfind e heL
          simp [he1] at this
        | some e' =>
          have he'L := List.mem_of_find?_eq_some hfind
          have he'1 : e'.1 = w ⟨k, hk⟩ := by simpa using List.find?_some hfind
          obtain ⟨he'S, he'val⟩ := hv e' he'L
          simp only [normPerm_eq]
          refine ih (k + 1) (by omega)
            (genGroup S ⊓ MulAction.stabilizer (Perm (Fin (a + b))) (⟨k, hk⟩ : Fin (a + b)))
            rest (e'.2⁻¹ * w) (acc * e'.2) (e'.2⁻¹ * uq)
            (inf_le_left.trans hKH) (H.mul_mem hacc (hKH he'S)) hrest ?_ ?_ ?_ ?_
          · intro x hx g hg
            rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Perm.smul_def] at hg
            by_cases hxk : x.1 = k
            · have : Fin.castAdd b x = ⟨k, hk⟩ := Fin.ext hxk
              rw [this]; exact hg.2
            · refine hfix x ?_ g hg.1
              intro hmem
              rcases List.mem_cons.1 hmem with heq | hmem
              · exact hxk (by simpa using congrArg Fin.val heq)
              · exact hx hmem
          · refine Subgroup.mem_inf.2 ⟨(genGroup S).mul_mem ((genGroup S).inv_mem he'S) huq, ?_⟩
            rw [MulAction.mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply, Perm.inv_eq_iff_eq,
              he'val, he'1, hwpt]
          · intro i
            simp only [Perm.mul_apply, hw i]
          · group; exact hprod
      · simp only [siftLeftAux, hlt, ↓reduceIte]
        have huq_H : uq ∈ H := hKH huq
        have hka : a ≤ k := by simpa using hlt
        have hfst : fstPerm a b uq = 1 := by
          refine (fstPerm_eq_one_iff (hHstab uq huq_H)).2 fun x => hfix x ?_ uq huq
          intro hmem
          have hxk := x.isLt
          rcases List.mem_cons.1 hmem with heq | hmem
          · have hxk' : x.1 = k := by simpa using congrArg Fin.val heq
            omega
          · have hkle := mem_drop_finRange_le hmem
            have hval : (Fin.castAdd b x).1 = x.1 := rfl
            rw [hval] at hkle
            omega
        have hfst_prod : fstPerm a b acc = u := by
          have hp := congrArg (fstPerm a b) hprod
          rw [fstPerm_mul (hHstab acc hacc) (hHstab uq huq_H), hfst, mul_one, fstPerm_pairPerm] at hp
          exact hp
        rw [← hfst_prod, pairPerm_fst_snd_eq (hHstab acc hacc)]
        exact hacc

theorem siftLeftChainP_preimage (O : GOracle) {a b : ℕ} (diagGens : List (Perm (Fin (a + b))))
    (hStab : ∀ p ∈ diagGens, PairStableElt a b p)
    {u : Perm (Fin a)} {q : Perm (Fin b)} (huq : pairPerm u q ∈ genGroup diagGens) :
    pairPerm u ((siftLeftChainP a b (stabChain (a + b) diagGens) u).run O) ∈
      genGroup diagGens := by
  simp only [siftLeftChainP, Prog.run_bind, Prog.run_pure']
  exact siftLeftAux_mem (pairStableElt_genGroup hStab) 0 (genGroup diagGens)
    (stabChain (a + b) diagGens) (pairPerm u 1) 1 (pairPerm u q) le_rfl
    (genGroup diagGens).one_mem
    (by simpa [List.drop_zero] using stabChain_spec (a + b) diagGens)
    (fun x hx => absurd (by rw [List.drop_zero]; exact List.mem_finRange _) hx)
    huq (fun i => by simp) (one_mul _)

theorem cost_siftLeftChainP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (a b : ℕ) (chain : StabChain (a + b)) (u : Perm (Fin a)),
      (siftLeftChainP a b chain u).cost O ≤ K * (a + b + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  refine ⟨2 * (K₀ * 3 ^ K₀) + 2, fun a b chain u => ?_⟩
  simp only [siftLeftChainP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_stepsLinP hK₀ _).trans ?_
  set N := a + b + 2
  have hN1 : 1 ≤ N := by omega
  have hlen : a * (a + b + 1) + 1 ≤ 2 * N ^ 2 := by
    have ha : a ≤ N := by omega
    have hab : a + b + 1 ≤ N := by omega
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    nlinarith
  calc (a * (a + b + 1) + 1) * (K₀ * 3 ^ K₀)
      ≤ (2 * N ^ 2) * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hlen
    _ = 2 * (K₀ * 3 ^ K₀) * N ^ 2 := by ring
    _ ≤ (2 * (K₀ * 3 ^ K₀) + 2) * N ^ (2 * (K₀ * 3 ^ K₀) + 2) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega))

/-- Build `stabChainP (a + b) diagGens` and evaluate `ρ(u)` for every `u ∈ uList`.

Uncharged local steps: those of `stabChainP` and `siftLeftChainP`. -/
def siftLeftListP (a b : ℕ) (diagGens : List (Perm (Fin (a + b)))) (uList : List (Perm (Fin a))) :
    GProg (List (Perm (Fin b))) := do
  let chain ← stabChainP (a + b) diagGens
  uList.mapM (siftLeftChainP a b chain)

theorem siftLeftListP_spec (O : GOracle) {a b : ℕ} (diagGens : List (Perm (Fin (a + b))))
    (hStab : ∀ p ∈ diagGens, PairStableElt a b p)
    (hGraph : ∀ p ∈ genGroup diagGens, fstPerm a b p = 1 → sndPerm a b p = 1)
    {uList : List (Perm (Fin a))}
    (huList : ∀ u ∈ uList, ∃ q : Perm (Fin b), pairPerm u q ∈ genGroup diagGens) :
    ((siftLeftListP a b diagGens uList).run O).length = uList.length ∧
    ∀ (i : Fin uList.length),
      pairPerm uList[i] (((siftLeftListP a b diagGens uList).run O)[i]'(by
        have hlen : ((siftLeftListP a b diagGens uList).run O).length = uList.length := by
          simp [siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
        omega)) ∈ genGroup diagGens := by
  have hrun : (siftLeftListP a b diagGens uList).run O =
      uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O := by
    simp [siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
  refine ⟨by rw [hrun, List.length_map], fun i => ?_⟩
  obtain ⟨q, hq⟩ := huList uList[i] (List.getElem_mem _)
  have hget : ((siftLeftListP a b diagGens uList).run O)[i.1]'(by
      rw [hrun, List.length_map]; exact i.isLt) = q := by
    have hlen_m : i.1 < (uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O).length := by
      rw [List.length_map]; exact i.isLt
    have hget_m : ((siftLeftListP a b diagGens uList).run O)[i.1]'(by
        rw [hrun, List.length_map]; exact i.isLt) =
        (uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O)[i.1]'hlen_m :=
      (show ∀ (l₁ l₂ : List (Perm (Fin b))) (h : l₁ = l₂) (h₁ : i.1 < l₁.length) (h₂ : i.1 < l₂.length),
        l₁[i.1]'h₁ = l₂[i.1]'h₂ from fun _ _ h _ _ => by subst h; rfl) _ _ hrun _ hlen_m
    rw [hget_m, List.getElem_map]
    exact siftLeftChainP_spec O diagGens hStab hGraph hq
  change pairPerm uList[i] (((siftLeftListP a b diagGens uList).run O)[i.1]'_) ∈ genGroup diagGens
  rwa [hget]

theorem siftLeftListP_preimage (O : GOracle) {a b : ℕ} (diagGens : List (Perm (Fin (a + b))))
    (hStab : ∀ p ∈ diagGens, PairStableElt a b p)
    {uList : List (Perm (Fin a))}
    (huList : ∀ u ∈ uList, ∃ q : Perm (Fin b), pairPerm u q ∈ genGroup diagGens) :
    ((siftLeftListP a b diagGens uList).run O).length = uList.length ∧
    ∀ (i : Fin uList.length),
      pairPerm uList[i] (((siftLeftListP a b diagGens uList).run O)[i]'(by
        have hlen : ((siftLeftListP a b diagGens uList).run O).length = uList.length := by
          simp [siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
        omega)) ∈ genGroup diagGens := by
  have hrun : (siftLeftListP a b diagGens uList).run O =
      uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O := by
    simp [siftLeftListP, Prog.run_bind, run_stabChainP, Prog.run_mapM]
  refine ⟨by rw [hrun, List.length_map], fun i => ?_⟩
  obtain ⟨q, hq⟩ := huList uList[i] (List.getElem_mem _)
  have hlen_m : i.1 < (uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O).length := by
    rw [List.length_map]; exact i.isLt
  have hget_m : ((siftLeftListP a b diagGens uList).run O)[i.1]'(by
      rw [hrun, List.length_map]; exact i.isLt) =
      (uList.map fun u => (siftLeftChainP a b (stabChain (a + b) diagGens) u).run O)[i.1]'hlen_m :=
    (show ∀ (l₁ l₂ : List (Perm (Fin b))) (h : l₁ = l₂) (h₁ : i.1 < l₁.length) (h₂ : i.1 < l₂.length),
      l₁[i.1]'h₁ = l₂[i.1]'h₂ from fun _ _ h _ _ => by subst h; rfl) _ _ hrun _ hlen_m
  change pairPerm uList[i] (((siftLeftListP a b diagGens uList).run O)[i.1]'_) ∈ genGroup diagGens
  rw [hget_m, List.getElem_map]
  exact siftLeftChainP_preimage O diagGens hStab hq

theorem cost_siftLeftListP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (a b : ℕ) (diagGens : List (Perm (Fin (a + b)))) (uList : List (Perm (Fin a))),
      (siftLeftListP a b diagGens uList).cost O ≤
        K * (a + b + diagGens.length + uList.length + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := cost_stabChainP hO
  obtain ⟨Kl, hKl⟩ := cost_siftLeftChainP hO
  let F : ℕ → ℕ := fun X => Ks * (X + 2) ^ Ks + (X + 2) * (Kl * (X + 2) ^ Kl)
  have hF : PolyB F :=
    polyB_add (polyB_mul (polyB_const Ks) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Ks))
      (polyB_mul (polyB_add polyB_id (polyB_const 2))
        (polyB_mul (polyB_const Kl) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kl)))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun a b diagGens uList => ?_⟩
  set X := a + b + diagGens.length + uList.length
  have h1 : (stabChainP (a + b) diagGens).cost O ≤ Ks * (X + 2) ^ Ks :=
    (hKs (a + b) diagGens).trans (Nat.mul_le_mul_left Ks (Nat.pow_le_pow_left (by omega) Ks))
  have h2 : (uList.mapM (siftLeftChainP a b (stabChain (a + b) diagGens))).cost O ≤
      (X + 2) * (Kl * (X + 2) ^ Kl) := by
    refine (Prog.cost_mapM_le O _ uList (c := Kl * (X + 2) ^ Kl) fun u _ =>
      (hKl a b _ u).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left (by omega) Kl))).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [siftLeftListP, Prog.cost_bind, run_stabChainP]
  exact (Nat.add_le_add h1 h2).trans (hK X)

end PairPerm

/-! ## 2. Subset Restriction and Small-Group Enumeration -/

section SubsetAndEnum

/-- Restrict a permutation `g : Perm (Fin n)` to a `Nodup` list `O : List (Fin n)`; returns `1`
if `O` is not `g`-invariant or has duplicates. -/
def restrictPerm {n : ℕ} (O : List (Fin n)) (g : Perm (Fin n)) : Perm (Fin O.length) :=
  if h : O.Nodup ∧ (∀ i : Fin O.length, g O[i] ∈ O) ∧ (∀ i : Fin O.length, g⁻¹ O[i] ∈ O) then
    { toFun := fun i => ⟨listIdxOf (g O[i]) O, listIdxOf_lt (h.2.1 i)⟩
      invFun := fun i => ⟨listIdxOf (g⁻¹ O[i]) O, listIdxOf_lt (h.2.2 i)⟩
      left_inv := fun i => by
        have hg : O[listIdxOf (g O[i]) O]'(listIdxOf_lt (h.2.1 i)) = g O[i] :=
          getElem_listIdxOf (h.2.1 i)
        have hlt1 := listIdxOf_lt (h.2.1 i)
        have hj : listIdxOf (g⁻¹ O[listIdxOf (g O[i]) O]) O = i.1 := by
          rw [hg, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
          have hmem : O[i.1] ∈ O := List.getElem_mem _
          have hget : O[listIdxOf O[i.1] O]'(listIdxOf_lt hmem) = O[i.1] :=
            getElem_listIdxOf hmem
          have hinj := List.nodup_iff_injective_getElem.1 h.1
          have hfin : (⟨listIdxOf O[i.1] O, listIdxOf_lt hmem⟩ : Fin O.length) = i :=
            hinj (by simpa using hget)
          exact congrArg Fin.val hfin
        exact Fin.ext hj
      right_inv := fun i => by
        have hg : O[listIdxOf (g⁻¹ O[i]) O]'(listIdxOf_lt (h.2.2 i)) = g⁻¹ O[i] :=
          getElem_listIdxOf (h.2.2 i)
        have hlt2 := listIdxOf_lt (h.2.2 i)
        have hj : listIdxOf (g O[listIdxOf (g⁻¹ O[i]) O]) O = i.1 := by
          rw [hg, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
          have hmem : O[i.1] ∈ O := List.getElem_mem _
          have hget : O[listIdxOf O[i.1] O]'(listIdxOf_lt hmem) = O[i.1] :=
            getElem_listIdxOf hmem
          have hinj := List.nodup_iff_injective_getElem.1 h.1
          have hfin : (⟨listIdxOf O[i.1] O, listIdxOf_lt hmem⟩ : Fin O.length) = i :=
            hinj (by simpa using hget)
          exact congrArg Fin.val hfin
        exact Fin.ext hj }
  else 1

theorem restrictPerm_apply {n : ℕ} {O : List (Fin n)} (hnd : O.Nodup)
    {g : Perm (Fin n)} (hinv : ∀ x ∈ O, g x ∈ O ∧ g⁻¹ x ∈ O) (i : Fin O.length) :
    O[(restrictPerm O g i).1] = g O[i] := by
  have h1 : O.Nodup ∧ (∀ j : Fin O.length, g O[j] ∈ O) ∧ (∀ j : Fin O.length, g⁻¹ O[j] ∈ O) :=
    ⟨hnd, fun j => (hinv O[j] (List.getElem_mem _)).1, fun j => (hinv O[j] (List.getElem_mem _)).2⟩
  unfold restrictPerm
  split_ifs with h
  · exact getElem_listIdxOf (h.2.1 i)
  · exact absurd h1 h

/-- Group homomorphism `H →* Perm (Fin O.length)` restricting a subgroup `H` that preserves `O`. -/
def restrictPermHom {n : ℕ} (O : List (Fin n)) (hnd : O.Nodup) (H : Subgroup (Perm (Fin n)))
    (hH : ∀ g ∈ H, ∀ x ∈ O, g x ∈ O) : H →* Perm (Fin O.length) where
  toFun g := restrictPerm O g.1
  map_one' := by
    ext i
    have hinj := List.nodup_iff_injective_getElem.1 hnd
    have hinv : ∀ x ∈ O, (1 : Perm (Fin n)) x ∈ O ∧ (1 : Perm (Fin n))⁻¹ x ∈ O := by
      intro x hx; simp [hx]
    have h1 := restrictPerm_apply hnd hinv i
    simp only [Perm.one_apply] at h1 ⊢
    exact congrArg Fin.val (hinj (by simpa using h1))
  map_mul' g₁ g₂ := by
    ext i
    have hinj := List.nodup_iff_injective_getElem.1 hnd
    have hinv12 : ∀ x ∈ O, (g₁.1 * g₂.1) x ∈ O ∧ (g₁.1 * g₂.1)⁻¹ x ∈ O := fun x hx =>
      ⟨hH (g₁ * g₂).1 (H.mul_mem g₁.2 g₂.2) x hx,
       hH (g₁ * g₂)⁻¹.1 (H.inv_mem (H.mul_mem g₁.2 g₂.2)) x hx⟩
    have hinv1 : ∀ x ∈ O, g₁.1 x ∈ O ∧ g₁.1⁻¹ x ∈ O := fun x hx =>
      ⟨hH g₁.1 g₁.2 x hx, hH g₁.1⁻¹ (H.inv_mem g₁.2) x hx⟩
    have hinv2 : ∀ x ∈ O, g₂.1 x ∈ O ∧ g₂.1⁻¹ x ∈ O := fun x hx =>
      ⟨hH g₂.1 g₂.2 x hx, hH g₂.1⁻¹ (H.inv_mem g₂.2) x hx⟩
    have hl := restrictPerm_apply hnd hinv12 i
    have hr2 : O[(restrictPerm O g₂.1 i)] = g₂.1 O[i] := restrictPerm_apply hnd hinv2 i
    have hr1 := restrictPerm_apply hnd hinv1 (restrictPerm O g₂.1 i)
    have hget_rhs : O[((restrictPerm O g₁.1 * restrictPerm O g₂.1) i).1] =
        O[(restrictPerm O g₁.1 (restrictPerm O g₂.1 i)).1] :=
      congrArg (fun k : Fin O.length => O[k.1]) (Perm.mul_apply (restrictPerm O g₁.1) (restrictPerm O g₂.1) i)
    have hEq : O[(restrictPerm O (g₁.1 * g₂.1) i).1] =
        O[((restrictPerm O g₁.1 * restrictPerm O g₂.1) i).1] := by
      rw [hget_rhs, hl, hr1, hr2, Perm.mul_apply]
    exact congrArg Fin.val (hinj (by simpa using hEq))

/-- Enumerate all elements of `⟨gens⟩ ≤ Perm (Fin d)` when `|⟨gens⟩| ≤ cap`.

Uncharged local steps: those of `actionOrbitBFSP` on the left-regular action. -/
def allGroupEltsP (d : ℕ) (gens : List (Perm (Fin d))) (cap : ℕ) :
    GProg (List (Perm (Fin d))) := do
  let orb ← actionOrbitBFSP (fun g x => normPerm (g * x)) gens (1 : Perm (Fin d)) cap
  pure (orb.map Prod.fst)

theorem allGroupEltsP_spec (O : GOracle) {d : ℕ} (gens : List (Perm (Fin d))) {cap : ℕ}
    (hcap : 1 ≤ cap) (hcard : Nat.card (genGroup gens) ≤ cap) :
    let elts := (allGroupEltsP d gens cap).run O
    elts.Nodup ∧
    elts.length = Nat.card (genGroup gens) ∧
    elts.length ≤ cap ∧
    (∀ x : Perm (Fin d), x ∈ elts ↔ x ∈ genGroup gens) := by
  classical
  intro elts
  have hact : IsLeftActionOn (genGroup gens) (fun (g x : Perm (Fin d)) => normPerm (g * x)) :=
    ⟨fun x => by simp [normPerm_eq], fun g h _ _ x => by simp [normPerm_eq, mul_assoc]⟩
  have hfin : ∃ S : Finset (Perm (Fin d)), S.card ≤ cap ∧
      ∀ g ∈ genGroup gens, normPerm (g * 1) ∈ S := by
    let S : Finset (Perm (Fin d)) := (genGroup gens : Set (Perm (Fin d))).toFinset
    refine ⟨S, ?_, fun g hg => ?_⟩
    · rw [← Nat.card_eq_card_toFinset]
      exact hcard
    · simp only [S, Set.mem_toFinset, SetLike.mem_coe, normPerm_eq, mul_one]
      exact hg
  have hspec := actionOrbitBFSP_spec O hcap hact hfin
  obtain ⟨hnd, hlen, hval, hcov, -⟩ := hspec
  have helts_eq : elts = ((actionOrbitBFSP (fun g x => normPerm (g * x)) gens (1 : Perm (Fin d)) cap).run O).map Prod.fst := by
    simp [elts, allGroupEltsP]
  rw [← helts_eq] at hnd
  have hiff : ∀ x : Perm (Fin d), x ∈ elts ↔ x ∈ genGroup gens := by
    intro x
    rw [helts_eq, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hg, hpx⟩ := hval p hp
      simp only [normPerm_eq, mul_one] at hpx
      rw [← hpx]
      exact hg
    · intro hx
      obtain ⟨p, hp, hpx⟩ := hcov x hx
      refine ⟨p, hp, ?_⟩
      simpa [normPerm_eq, mul_one] using hpx
  have hlen_card : elts.length = Nat.card (genGroup gens) := by
    have hto : elts.toFinset = (genGroup gens : Set (Perm (Fin d))).toFinset := by
      ext x; simp [hiff]
    calc elts.length = elts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (genGroup gens : Set (Perm (Fin d))).toFinset.card := congrArg Finset.card hto
      _ = Nat.card (genGroup gens) := (Nat.card_eq_card_toFinset _).symm
  refine ⟨hnd, hlen_card, ?_, hiff⟩
  calc elts.length = ((actionOrbitBFSP (fun g x => normPerm (g * x)) gens (1 : Perm (Fin d)) cap).run O).length := by
        rw [helts_eq, List.length_map]
    _ ≤ cap := hlen

theorem cost_allGroupEltsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (d : ℕ) (gens : List (Perm (Fin d))) (cap : ℕ),
      (allGroupEltsP d gens cap).cost O ≤ K * (cap + d + gens.length + 2) ^ K := by
  obtain ⟨K, hK⟩ := cost_actionOrbitBFSP hO
  refine ⟨K, fun d gens cap => ?_⟩
  simp only [allGroupEltsP, Prog.cost_bind, Prog.cost_pure', add_zero]
  exact hK d (fun g x => normPerm (g * x)) gens 1 cap

end SubsetAndEnum

/-! ## 3. Elementary CFSG-Free Proof That Every Finite Nonabelian Simple Group Has Order `≥ 60` -/

section SmallSimpleGroups

private def primesLt60 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private lemma primesLt60_prime : ∀ p ∈ primesLt60, p.Prime := by decide

private lemma prime_mem_primesLt60 : ∀ p ∈ List.range 60, p.Prime → p ∈ primesLt60 := by decide

private lemma sylow_card_dvd_factorial {p n : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    (hcard : Nat.card Q = n) (hsimp : IsSimpleGroup Q) (hk_gt1 : 1 < Nat.card (Sylow p Q)) :
    n ∣ (Nat.card (Sylow p Q)).factorial := by
  classical
  have hker_bot : (MulAction.toPermHom Q (Sylow p Q)).ker = ⊥ := by
    rcases hsimp.eq_bot_or_eq_top_of_normal (MulAction.toPermHom Q (Sylow p Q)).ker with
      hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := Q)
      let _ : Fintype (Sylow p Q) := Fintype.ofFinite _
      have : Nontrivial (Sylow p Q) := Fintype.one_lt_card_iff_nontrivial.1 (by rwa [← Nat.card_eq_fintype_card])
      obtain ⟨P₂, hP₂⟩ := exists_ne P
      have : IsPretransitive Q (Sylow p Q) := Sylow.isPretransitive_of_finite
      obtain ⟨g, hg⟩ := exists_smul_eq Q P P₂
      have hgin : g ∈ (MulAction.toPermHom Q (Sylow p Q)).ker := by rw [htop]; trivial
      rw [MonoidHom.mem_ker] at hgin
      have h1 : g • P = P := by
        have hp1 := congrArg (fun π : Perm (Sylow p Q) => π P) hgin
        simpa [MulAction.toPermHom_apply] using hp1
      exact hP₂ (h1.symm.trans hg).symm
  have hinj : Function.Injective (MulAction.toPermHom Q (Sylow p Q)) :=
    (MonoidHom.ker_eq_bot_iff (f := MulAction.toPermHom Q (Sylow p Q))).1 hker_bot
  have hcard_dvd_perm : n ∣ Nat.card (Perm (Sylow p Q)) := by
    rw [← hcard]
    exact Subgroup.card_dvd_of_injective _ hinj
  rwa [Nat.card_perm] at hcard_dvd_perm

private lemma sylow_pow_mul_card_dvd {n p : ℕ} (hp : p.Prime) (hn_pos : 0 < n)
    {Q : Type*} [Group Q] [Finite Q] [Fact p.Prime] (hcard : Nat.card Q = n)
    (P : Sylow p Q) (e : ℕ) (he : p ^ e ∣ n) :
    p ^ e * Nat.card (Sylow p Q) ∣ n := by
  have he_le : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn_pos.ne').1 he
  have hP_card : Nat.card (P : Subgroup Q) = p ^ n.factorization p := by
    rw [← hcard]; exact Sylow.card_eq_multiplicity P
  have hP_dvd_norm : Nat.card (P : Subgroup Q) ∣ Nat.card (Subgroup.normalizer ((P : Subgroup Q) : Set Q)) :=
    Subgroup.card_dvd_of_le Subgroup.le_normalizer
  have hnorm_mul : Nat.card (Subgroup.normalizer ((P : Subgroup Q) : Set Q)) * Nat.card (Sylow p Q) = n := by
    rw [Sylow.card_eq_index_normalizer P, ← hcard]
    exact Subgroup.card_mul_index _
  rcases (show p ^ e ∣ Nat.card (P : Subgroup Q) by rw [hP_card]; exact Nat.pow_dvd_pow p he_le).trans
      hP_dvd_norm with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  calc n = Nat.card (Subgroup.normalizer ((P : Subgroup Q) : Set Q)) * Nat.card (Sylow p Q) := hnorm_mul.symm
    _ = (p ^ e * m) * Nat.card (Sylow p Q) := by rw [hm]
    _ = p ^ e * Nat.card (Sylow p Q) * m := by ring

private lemma sylow_card_gt_one_of_simple {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) (hn_pos : 0 < n)
    {Q : Type*} [Group Q] [Finite Q] [Fact p.Prime] (hcard : Nat.card Q = n)
    (hsimp : IsSimpleGroup Q) (hnotpp : ¬ ∃ q k, q.Prime ∧ 0 < k ∧ q ^ k = n) :
    1 < Nat.card (Sylow p Q) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := Q)
  have hP_card : Nat.card (P : Subgroup Q) = p ^ n.factorization p := by
    rw [← hcard]; exact Sylow.card_eq_multiplicity P
  by_contra hk1
  have hk_pos : 0 < Nat.card (Sylow p Q) := Nat.card_pos
  have hkeq1 : Nat.card (Sylow p Q) = 1 := by omega
  have : Subsingleton (Sylow p Q) := (Nat.card_eq_one_iff_unique.1 hkeq1).1
  have hnormP : (P : Subgroup Q).Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hsm : g • P = P := Subsingleton.elim _ _
    have hmem : g ∈ Subgroup.normalizer (P : Subgroup Q) := Sylow.smul_eq_iff_mem_normalizer.1 hsm
    exact (Subgroup.mem_normalizer_iff.1 hmem x).1 hx
  have hv_pos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn_pos.ne' hdvd
  have hP_ne_bot : (P : Subgroup Q) ≠ ⊥ := by
    intro hbot
    have h1 : p ^ n.factorization p = 1 := by rw [← hP_card, hbot, Subgroup.card_bot]
    have hle : p ^ 1 ≤ p ^ n.factorization p := Nat.pow_le_pow_right hp.pos hv_pos
    rw [h1, pow_one] at hle
    have hp2 := hp.two_le
    omega
  have : (P : Subgroup Q).Normal := hnormP
  have hP_top : (P : Subgroup Q) = ⊤ := (hsimp.eq_bot_or_eq_top_of_normal (P : Subgroup Q)).resolve_left hP_ne_bot
  have hcard_top : Nat.card (P : Subgroup Q) = n := by rw [hP_top, Subgroup.card_top, hcard]
  exact hnotpp ⟨p, n.factorization p, hp, hv_pos, by rw [← hP_card, hcard_top]⟩

private lemma card_sylow_constraints_for_simple_lt_60 {n : ℕ} (_hn : n < 60) (hn2 : 2 ≤ n)
    {Q : Type*} [Group Q] [Finite Q] (hcard : Nat.card Q = n)
    (hsimp : IsSimpleGroup Q) (hnotpp : ¬ ∃ p k, p.Prime ∧ 0 < k ∧ p ^ k = n) :
    ∀ p : ℕ, p.Prime → p ∣ n →
      1 < Nat.card (Sylow p Q) ∧ Nat.card (Sylow p Q) % p = 1 ∧
        p * Nat.card (Sylow p Q) ∣ n ∧ n ∣ (Nat.card (Sylow p Q)).factorial ∧
        (∀ e : ℕ, p ^ e ∣ n → p ^ e * Nat.card (Sylow p Q) ∣ n) := by
  classical
  intro p hp hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := Q)
  have hk_mod : Nat.card (Sylow p Q) ≡ 1 [MOD p] := card_sylow_modEq_one p Q
  have hk_mod_eq : Nat.card (Sylow p Q) % p = 1 := by
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hk_mod
    exact hk_mod
  have hk_gt1 : 1 < Nat.card (Sylow p Q) :=
    sylow_card_gt_one_of_simple hp hdvd (by omega) hcard hsimp hnotpp
  have hpk_dvd : ∀ e : ℕ, p ^ e ∣ n → p ^ e * Nat.card (Sylow p Q) ∣ n :=
    sylow_pow_mul_card_dvd hp (by omega) hcard P
  have hfac_dvd : n ∣ (Nat.card (Sylow p Q)).factorial :=
    sylow_card_dvd_factorial hcard hsimp hk_gt1
  have hp1_dvd : p * Nat.card (Sylow p Q) ∣ n := by
    have := hpk_dvd 1 (by simpa using hdvd)
    simpa using this
  exact ⟨hk_gt1, hk_mod_eq, hp1_dvd, hfac_dvd, hpk_dvd⟩

private lemma order_30_or_56_of_sylow :
    ∀ n ∈ List.range 60, 2 ≤ n →
      (∀ p ∈ primesLt60, ∀ e ∈ List.range 7, 1 ≤ e → p ^ e ≠ n) →
      (∀ p ∈ primesLt60, n % p = 0 →
        ∃ k ∈ List.range 30, 1 < k ∧ k % p = 1 ∧
          p * k ∣ n ∧ (k ≤ 4 → n ∣ k.factorial) ∧
          ∀ e ∈ List.range 7, p ^ e ∣ n → p ^ e * k ∣ n) →
      n = 30 ∨ n = 56 := by
  decide

private lemma distinct_sylow_prime_order_elements {Q : Type*} [Group Q] [Finite Q]
    (p : ℕ) (hp : p.Prime) (hp_dvd : p ∣ Nat.card Q) (hp2 : ¬ p ^ 2 ∣ Nat.card Q) :
    ∃ S : Finset Q, S.card = Nat.card (Sylow p Q) * (p - 1) ∧
      ∀ x ∈ S, orderOf x = p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  have hP_card : ∀ P : Sylow p Q, Nat.card (P : Subgroup Q) = p := by
    intro P
    rw [Sylow.card_eq_multiplicity P]
    have hv : (Nat.card Q).factorization p = 1 := by
      have hpos : 0 < (Nat.card Q).factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' hp_dvd
      by_contra hne
      have h2 : 2 ≤ (Nat.card Q).factorization p := by omega
      exact hp2 ((Nat.pow_dvd_pow p h2).trans (Nat.ordProj_dvd (Nat.card Q) p))
    rw [hv, pow_one]
  let eltSet (P : Sylow p Q) : Finset Q := (P : Set Q).toFinset.erase 1
  have helt_card : ∀ P : Sylow p Q, (eltSet P).card = p - 1 := by
    intro P
    have h1 : (1 : Q) ∈ (P : Set Q).toFinset := by simp
    have hP_to : (P : Set Q).toFinset.card = Nat.card (P : Subgroup Q) := by
      rw [← Nat.card_eq_card_toFinset]; rfl
    rw [Finset.card_erase_of_mem h1, hP_to, hP_card P]
  have helt_ord : ∀ P : Sylow p Q, ∀ x ∈ eltSet P, orderOf x = p := by
    intro P x hx
    rw [Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hx
    have hord_dvd : orderOf x ∣ Nat.card (P : Subgroup Q) := by
      let H : Subgroup Q := P
      let _ : Fintype H := Fintype.ofFinite H
      change orderOf (↑(⟨x, hx.2⟩ : H) : Q) ∣ Nat.card H
      rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    rw [hP_card P] at hord_dvd
    rcases (Nat.dvd_prime hp).1 hord_dvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.1 h1) hx.1
    · exact hp'
  have helt_disj : ∀ {P₁ P₂ : Sylow p Q}, P₁ ≠ P₂ → Disjoint (eltSet P₁) (eltSet P₂) := by
    intro P₁ P₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_erase, Set.mem_toFinset, SetLike.mem_coe] at hx₁ hx₂
    let H₁ : Subgroup Q := P₁
    let H₂ : Subgroup Q := P₂
    have hsub : H₁ ⊓ H₂ ≤ H₁ := inf_le_left
    have hdvd : Nat.card (H₁ ⊓ H₂ : Subgroup Q) ∣ p := by
      rw [← hP_card P₁]; exact Subgroup.card_dvd_of_le hsub
    rcases (Nat.dvd_prime hp).1 hdvd with h1 | hp'
    · have hbot : H₁ ⊓ H₂ = ⊥ := Subgroup.card_eq_one.1 h1
      have hx_inf : x ∈ H₁ ⊓ H₂ := ⟨hx₁.2, hx₂.2⟩
      rw [hbot, Subgroup.mem_bot] at hx_inf
      exact hx₁.1 hx_inf
    · have hge : Nat.card H₁ ≤ Nat.card (H₁ ⊓ H₂ : Subgroup Q) := by
        rw [hP_card P₁, hp']
      have heq1 : H₁ ⊓ H₂ = H₁ := Subgroup.eq_of_le_of_card_ge hsub hge
      have hP12 : (P₁ : Subgroup Q) ≤ P₂ := by change H₁ ≤ H₂; rw [← heq1]; exact inf_le_right
      exact hne (Sylow.ext (P₁.maximal_isPGroup.eq_of_ge P₂.isPGroup hP12).symm)
  let _ : Fintype (Sylow p Q) := Fintype.ofFinite _
  refine ⟨Finset.univ.biUnion eltSet, ?_, ?_⟩
  · rw [Finset.card_biUnion (fun P₁ _ P₂ _ hne => helt_disj hne)]
    simp only [helt_card, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  · intro x hx
    rcases Finset.mem_biUnion.1 hx with ⟨P, _, hxP⟩
    exact helt_ord P x hxP

private lemma simple_not_card_30 {Q : Type*} [Group Q] [Finite Q]
    (hcard : Nat.card Q = 30) (hsimp : IsSimpleGroup Q)
    (hnotpp : ¬ ∃ p k, p.Prime ∧ 0 < k ∧ p ^ k = 30) : False := by
  classical
  let _ : Fintype Q := Fintype.ofFinite _
  obtain ⟨hk5_1, hk5_mod, hk5_dvd, _, _⟩ :=
    card_sylow_constraints_for_simple_lt_60 (by omega) (by omega) hcard hsimp hnotpp 5 (by norm_num) (by decide)
  obtain ⟨hk3_1, hk3_mod, hk3_dvd, hk3_fac, _⟩ :=
    card_sylow_constraints_for_simple_lt_60 (by omega) (by omega) hcard hsimp hnotpp 3 (by norm_num) (by decide)
  have hk5_eq : Nat.card (Sylow 5 Q) = 6 := by
    have hle := Nat.le_of_dvd (by omega) hk5_dvd
    omega
  have hk3_eq : Nat.card (Sylow 3 Q) = 10 := by
    have hle := Nat.le_of_dvd (by omega) hk3_dvd
    have hd : Nat.card (Sylow 3 Q) = 4 ∨ Nat.card (Sylow 3 Q) = 7 ∨ Nat.card (Sylow 3 Q) = 10 := by omega
    rcases hd with h4 | h7 | h10
    · rw [h4] at hk3_fac
      exact absurd hk3_fac (by decide)
    · rw [h7] at hk3_dvd
      exact absurd hk3_dvd (by decide)
    · exact h10
  obtain ⟨S5, hS5_card, hS5_ord⟩ := distinct_sylow_prime_order_elements (Q := Q) 5
    (by norm_num) (by rw [hcard]; decide) (by rw [hcard]; decide)
  obtain ⟨S3, hS3_card, hS3_ord⟩ := distinct_sylow_prime_order_elements (Q := Q) 3
    (by norm_num) (by rw [hcard]; decide) (by rw [hcard]; decide)
  have hdisj : Disjoint S5 S3 := by
    rw [Finset.disjoint_left]
    intro x hx5 hx3
    have h5 := hS5_ord x hx5
    have h3 := hS3_ord x hx3
    omega
  have hsum : (S5 ∪ S3).card = 44 := by
    rw [Finset.card_union_of_disjoint hdisj, hS5_card, hk5_eq, hS3_card, hk3_eq]
  have hle : (S5 ∪ S3).card ≤ Nat.card Q := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  omega

private lemma simple_not_card_56 {Q : Type*} [Group Q] [Finite Q]
    (hcard : Nat.card Q = 56) (hsimp : IsSimpleGroup Q)
    (hnotpp : ¬ ∃ p k, p.Prime ∧ 0 < k ∧ p ^ k = 56) : False := by
  classical
  let _ : Fintype Q := Fintype.ofFinite _
  obtain ⟨hk7_1, hk7_mod, hk7_dvd, _, _⟩ :=
    card_sylow_constraints_for_simple_lt_60 (by omega) (by omega) hcard hsimp hnotpp 7 (by norm_num) (by decide)
  obtain ⟨hk2_1, _, _, _, _⟩ :=
    card_sylow_constraints_for_simple_lt_60 (by omega) (by omega) hcard hsimp hnotpp 2 (by norm_num) (by decide)
  have hk7_eq : Nat.card (Sylow 7 Q) = 8 := by
    have hle := Nat.le_of_dvd (by omega) hk7_dvd
    omega
  obtain ⟨S7, hS7_card, hS7_ord⟩ := distinct_sylow_prime_order_elements (Q := Q) 7
    (by norm_num) (by rw [hcard]; decide) (by rw [hcard]; decide)
  have hS7_48 : S7.card = 48 := by rw [hS7_card, hk7_eq]
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Q)
  let _ : Fintype (Sylow 2 Q) := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 Q) := Fintype.one_lt_card_iff_nontrivial.1 (by rwa [← Nat.card_eq_fintype_card])
  obtain ⟨P₂, hP₂⟩ := exists_ne P
  have hP₂_not_le : ¬ ((P₂ : Subgroup Q) ≤ (P : Subgroup Q)) := fun hle =>
    hP₂ (Sylow.ext (P₂.maximal_isPGroup.eq_of_ge P.isPGroup hle).symm)
  have hex : ∃ y, y ∈ (P₂ : Subgroup Q) ∧ y ∉ (P : Subgroup Q) := by
    by_contra h
    push Not at h
    exact hP₂_not_le h
  obtain ⟨y, hy2, hy1⟩ := hex
  have hfac2 : (Nat.card Q).factorization 2 = 3 := by
    have hdvd8 : 2 ^ 3 ∣ Nat.card Q := by rw [hcard]; decide
    have hndvd16 : ¬ 2 ^ 4 ∣ Nat.card Q := by rw [hcard]; decide
    have h2p : Nat.Prime 2 := by norm_num
    have hle3 : 3 ≤ (Nat.card Q).factorization 2 := by
      have hf := (Nat.factorization_le_iff_dvd (by decide) (by omega)).2 hdvd8 2
      rwa [Nat.Prime.factorization_pow h2p, Finsupp.single_eq_same] at hf
    have hlt4 : ¬ 4 ≤ (Nat.card Q).factorization 2 := fun h4 =>
      hndvd16 ((Nat.pow_dvd_pow 2 h4).trans (Nat.ordProj_dvd (Nat.card Q) 2))
    omega
  have hP_card : Nat.card (P : Subgroup Q) = 8 := by
    rw [Sylow.card_eq_multiplicity P, hfac2]
    decide
  let S2 : Finset Q := insert y (P : Set Q).toFinset
  have hy1' : y ∉ (P : Set Q).toFinset := fun hm => hy1 (Set.mem_toFinset.1 hm)
  have hP_to : (P : Set Q).toFinset.card = Nat.card (P : Subgroup Q) := by
    rw [← Nat.card_eq_card_toFinset]; rfl
  have hS2_card : S2.card = 9 := by
    rw [Finset.card_insert_of_notMem hy1', hP_to, hP_card]
  have hdisj : Disjoint S7 S2 := by
    rw [Finset.disjoint_left]
    intro x hx7 hx2
    have hord7 := hS7_ord x hx7
    have hpow2 : ∀ (R : Sylow 2 Q), x ∈ (R : Subgroup Q) → False := by
      intro R hxR
      let HR : Subgroup Q := R
      have hdvd : orderOf x ∣ Nat.card HR := by
        let _ : Fintype HR := Fintype.ofFinite HR
        change orderOf (↑(⟨x, hxR⟩ : HR) : Q) ∣ Nat.card HR
        rw [Subgroup.orderOf_coe, Nat.card_eq_fintype_card]
        exact orderOf_dvd_card
      have hRc : Nat.card HR = 2 ^ (Nat.card Q).factorization 2 := Sylow.card_eq_multiplicity R
      rw [hord7, hRc, hfac2] at hdvd
      exact absurd hdvd (by decide)
    rcases Finset.mem_insert.1 hx2 with rfl | hxP
    · exact hpow2 P₂ hy2
    · exact hpow2 P (Set.mem_toFinset.1 hxP)
  have hsum : (S7 ∪ S2).card = 57 := by
    rw [Finset.card_union_of_disjoint hdisj, hS7_48, hS2_card]
  have hle : (S7 ∪ S2).card ≤ Nat.card Q := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  omega

/-- Every finite group of order `< 60` is solvable (elementary Sylow proof, zero CFSG). -/
theorem isSolvable_of_card_lt_60 :
    ∀ n : ℕ, n < 60 → ∀ {Q : Type*} [Group Q] [Finite Q], Nat.card Q = n → Group.IsSolvable Q := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn Q _ _ hcard
    by_cases hn1 : n ≤ 1
    · have htop : (⊤ : Subgroup Q) = ⊥ :=
        Subgroup.card_eq_one.1 (by rw [Subgroup.card_top, hcard]; have := Nat.card_pos (α := Q); omega)
      exact Group.isSolvable_of_top_eq_bot Q htop
    · by_cases hns : ∃ N : Subgroup Q, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤
      · obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hns
        have := hNnorm
        have hN_gt1 : 1 < Nat.card N := by
          have := Nat.card_pos (α := N)
          by_contra hle
          exact hNbot (Subgroup.card_eq_one.1 (by omega))
        have hidx_gt1 : 1 < N.index := by
          have := N.index_ne_zero
          by_contra hle
          exact hNtop (Subgroup.index_eq_one.1 (by omega))
        have hmul : Nat.card N * N.index = n := by
          rw [← hcard]; exact Subgroup.card_mul_index N
        have hN_lt : Nat.card N < n := by nlinarith
        have hQ_lt : Nat.card (Q ⧸ N) < n := by
          have hqcard := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          rw [hcard] at hqcard
          nlinarith
        have : Group.IsSolvable N := ih (Nat.card N) hN_lt (by omega) rfl
        have : Group.IsSolvable (Q ⧸ N) := ih (Nat.card (Q ⧸ N)) hQ_lt (by omega) rfl
        exact Group.isSolvable_of_subgroup_quotient N
      · let _ : Fintype Q := Fintype.ofFinite Q
        have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by rw [← Nat.card_eq_fintype_card, hcard]; omega)
        have hsimp : IsSimpleGroup Q := by
          refine ⟨fun N hN => ?_⟩
          by_contra hboth
          rw [not_or] at hboth
          exact hns ⟨N, hN, hboth.1, hboth.2⟩
        by_cases hpp : ∃ p k, p.Prime ∧ 0 < k ∧ p ^ k = n
        · obtain ⟨p, k, hp, _, hpk⟩ := hpp
          have : Fact p.Prime := ⟨hp⟩
          have hP : IsPGroup p Q := IsPGroup.of_card (hcard.trans hpk.symm)
          have hne_bot : Subgroup.center Q ≠ ⊥ := (IsPGroup.bot_lt_center hP).ne'
          have hctop : Subgroup.center Q = ⊤ :=
            (hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center Q)).resolve_left hne_bot
          have : IsMulCommutative Q := Subgroup.center_eq_top_iff.mp hctop
          infer_instance
        · have hcon := card_sylow_constraints_for_simple_lt_60 hn (by omega) hcard hsimp hpp
          have h3056 := order_30_or_56_of_sylow n (List.mem_range.2 hn) (by omega)
            (fun p hp_mem e _ he1 heq => hpp ⟨p, e, primesLt60_prime p hp_mem, by omega, heq⟩)
            (fun p hp_mem hp_dvd => by
              have hp_prime : p.Prime := primesLt60_prime p hp_mem
              have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hp_dvd
              have hk := hcon p hp_prime hpdvd
              refine ⟨Nat.card (Sylow p Q), List.mem_range.2 ?_, hk.1, hk.2.1, hk.2.2.1,
                fun _ => hk.2.2.2.1, fun e _ he => hk.2.2.2.2 e he⟩
              have hle := Nat.le_of_dvd (by omega) hk.2.2.1
              have : 2 ≤ p := hp_prime.two_le
              nlinarith)
          rcases h3056 with rfl | rfl
          · exact False.elim (simple_not_card_30 hcard hsimp hpp)
          · exact False.elim (simple_not_card_56 hcard hsimp hpp)

/-- Any finite nontrivial simple perfect group has cardinality at least `60`. -/
theorem sixty_le_card_of_simple_perfect {Q : Type*} [Group Q] [Finite Q]
    (hnt : (⊤ : Subgroup Q) ≠ ⊥)
    (_hsimp : ∀ N : Subgroup Q, N.Normal → N = ⊥ ∨ N = ⊤)
    (hperf : (⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ : Subgroup Q) = ⊤) :
    60 ≤ Nat.card Q := by
  by_contra hlt
  have : Group.IsSolvable Q := isSolvable_of_card_lt_60 (Nat.card Q) (by omega) rfl
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable Q)
  have htop : ∀ m : ℕ, Subgroup.derivedSeries Q m = ⊤ := by
    intro m
    induction m with
    | zero => exact Subgroup.derivedSeries_zero Q
    | succ m ihm => rw [Subgroup.derivedSeries_succ, ihm, hperf]
  exact hnt ((htop n).symm.trans hn)

end SmallSimpleGroups

end GaloisGroups.E2E.Primitive.SimpleQuotients

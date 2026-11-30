import Mathlib

/-!
# Proposition 1.2, E.10: reading the top action off a product-form permutation

The roots of `f` are labelled by `m < 5^k`, read as `w = (w_0, …, w_{k-1}) ∈ [5]^k` through the
base-5 digits `w_l = ⌊m / 5^l⌋ mod 5` (`finFunctionFinEquiv`). A permutation `π` of the labels in
product form, `π(w)_{τ l} = s_l(w_l)`, has top action `τ`: the labels `0` and `5^i` differ only in
coordinate `i`, so their images differ only in coordinate `τ i`. `readFun` finds that coordinate,
and `readoff` assembles `τ` into a permutation, checking it against the same computation for `π⁻¹`.

* `readFun`, `readoff` (computable);
* `actOf τ s w`: the product action `(actOf τ s w)_l = s_{τ⁻¹ l}(w_{τ⁻¹ l})`;
* **`readFun_eq`**, **`readoff_eq`**: on product-form permutations `readoff π = τ`.

Uncharged local steps of `readoff`: `O(k)` digit extractions and comparisons for each of the `k`
coordinates, for `π` and `π⁻¹`, plus the `O(k^2)` check of the two inverse identities.
-/

namespace GaloisGroups.E2E.NumberTheoryProg

open Equiv

/-- The `l`-th base-5 digit. -/
def digitOf (m l : ℕ) : ℕ := m / 5 ^ l % 5

/-- The coordinate where `π 0` and `π (5^i)` differ (default `i`). -/
def readFun (k n : ℕ) (π : Perm (Fin n)) (i : Fin k) : Fin k :=
  let base : ℕ := if h : 0 < n then (π ⟨0, h⟩ : ℕ) else 0
  let ei : ℕ := if h : 5 ^ (i : ℕ) < n then (π ⟨5 ^ (i : ℕ), h⟩ : ℕ) else 0
  ((List.finRange k).find? (fun l : Fin k => digitOf base (l : ℕ) != digitOf ei (l : ℕ))).getD i

/-- The top action read off `π`, or `1` if the reading is not a permutation. -/
def readoff (k n : ℕ) (π : Perm (Fin n)) : Perm (Fin k) :=
  if h : (∀ i, readFun k n π⁻¹ (readFun k n π i) = i) ∧ (∀ i, readFun k n π (readFun k n π⁻¹ i) = i)
  then ⟨readFun k n π, readFun k n π⁻¹, h.1, h.2⟩ else 1

/-- The product action on `[5]^k`. -/
def actOf {k : ℕ} (τ : Perm (Fin k)) (s : Fin k → Perm (Fin 5)) (w : Fin k → Fin 5) :
    Fin k → Fin 5 := fun l => s (τ⁻¹ l) (w (τ⁻¹ l))

/-- The digits of a label `m < 5^k`. -/
def decode {k n : ℕ} (hn : n = 5 ^ k) (m : Fin n) : Fin k → Fin 5 :=
  finFunctionFinEquiv.symm (Fin.cast hn m)

theorem decode_val {k n : ℕ} (hn : n = 5 ^ k) (m : Fin n) (l : Fin k) :
    ((decode hn m l : Fin 5) : ℕ) = digitOf m l := by
  simp [decode, finFunctionFinEquiv_symm_apply_val, digitOf]

theorem digit_pow (i l : ℕ) : digitOf (5 ^ i) l = if l = i then 1 else 0 := by
  unfold digitOf
  rcases lt_trichotomy l i with h | rfl | h
  · rw [if_neg h.ne]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show l + d + 1 = l + (d + 1) by ring, pow_add, Nat.mul_div_cancel_left _ (by positivity),
      pow_succ]
    simp
  · simp
  · rw [if_neg h.ne', Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]

theorem digit_zero (l : ℕ) : digitOf 0 l = 0 := by simp [digitOf]

theorem find?_eq_of_unique {α : Type*} (p : α → Bool) (l : List α) (x : α) (hx : x ∈ l)
    (hp : ∀ y, p y = true ↔ y = x) : l.find? p = some x := by
  cases h : l.find? p with
  | none =>
    exfalso
    have := List.find?_eq_none.1 h x hx
    rw [(hp x).2 rfl] at this
    exact absurd this (by simp)
  | some y =>
    have := List.find?_some h
    rw [(hp y).1 this]

/-- **The top action of a product-form permutation.** -/
theorem readFun_eq {k n : ℕ} (hn : n = 5 ^ k) (π : Perm (Fin n)) (τ : Perm (Fin k))
    (s : Fin k → Perm (Fin 5)) (hπ : ∀ m : Fin n, decode hn (π m) = actOf τ s (decode hn m)) :
    readFun k n π = τ := by
  funext i
  have hpos : 0 < n := by rw [hn]; positivity
  have hlt : 5 ^ (i : ℕ) < n := by rw [hn]; exact Nat.pow_lt_pow_right (by norm_num) i.2
  -- the digits of the two images
  have hd : ∀ (m : Fin n) (l : Fin k), digitOf (π m) l = ((actOf τ s (decode hn m) l : Fin 5) : ℕ) := by
    intro m l
    rw [← decode_val hn, hπ]
  have h0 : ∀ l : Fin k, ((decode hn ⟨0, hpos⟩ l : Fin 5) : ℕ) = 0 := fun l => by
    rw [decode_val]; exact digit_zero _
  have he : ∀ l : Fin k, ((decode hn ⟨5 ^ (i : ℕ), hlt⟩ l : Fin 5) : ℕ) = if l = i then 1 else 0 :=
    fun l => by
      rw [decode_val, digit_pow]
      simp [Fin.ext_iff]
  simp only [readFun, dif_pos hpos, dif_pos hlt]
  rw [find?_eq_of_unique _ _ (τ i) (List.mem_finRange _)]
  · rfl
  · intro l
    rw [bne_iff_ne, Ne, hd, hd]
    simp only [actOf]
    constructor
    · intro hne
      by_contra hl
      apply hne
      congr 2
      apply Fin.ext
      rw [h0, he, if_neg]
      intro hli
      exact hl (by rw [← hli]; simp)
    · rintro rfl
      intro heq
      have := (s (τ⁻¹ (τ i))).injective (Fin.ext heq)
      have h1 := congrArg (fun x : Fin 5 => (x : ℕ)) this
      rw [show τ⁻¹ (τ i) = i by simp] at h1
      rw [h0, he, if_pos rfl] at h1
      exact absurd h1 (by norm_num)

/-- **`readoff` on product-form permutations.** If `π` and `π⁻¹` are in product form with top
actions `τ` and `τ⁻¹`, then `readoff π = τ`. -/
theorem readoff_eq {k n : ℕ} (hn : n = 5 ^ k) (π : Perm (Fin n)) (τ : Perm (Fin k))
    (s s' : Fin k → Perm (Fin 5))
    (hπ : ∀ m : Fin n, decode hn (π m) = actOf τ s (decode hn m))
    (hπ' : ∀ m : Fin n, decode hn (π⁻¹ m) = actOf τ⁻¹ s' (decode hn m)) :
    readoff k n π = τ := by
  have h1 := readFun_eq hn π τ s hπ
  have h2 := readFun_eq hn π⁻¹ τ⁻¹ s' hπ'
  have hc : (∀ i, readFun k n π⁻¹ (readFun k n π i) = i) ∧
      (∀ i, readFun k n π (readFun k n π⁻¹ i) = i) := by
    rw [h1, h2]; exact ⟨fun i => by simp, fun i => by simp⟩
  unfold readoff
  rw [dif_pos hc]
  ext i
  simp [h1]

end GaloisGroups.E2E.NumberTheoryProg

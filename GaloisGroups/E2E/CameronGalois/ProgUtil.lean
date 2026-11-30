import Mathlib
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.CameronGalois.TopGalois

/-!
# Program utilities for Algorithm 3.7

* `firstSomeM g l`: run `g` on the items of `l` in order and return the first `some`; `run_firstSomeM`
  (its result is `List.findSome?`), `firstSomeM_eq_some` and `firstSomeM_isSome`, and the cost bound
  `cost_firstSomeM_le` (at most `|l|` times the largest body cost).
* `injInv`, `permOfInj`: an injective map `Fin r → Fin r` as a permutation, inverse by search.
* `signPerm`, `liftSign`: a lift `C₂ ≀ S_r → S_m ≀ S_r` defined on permutations of the `2r` symbols,
  without reference to `G`; `signHom_liftSign`: on the image of `symHom`, it is a section of
  `signHom` (for `m ≥ 2`).
* `exists_lambda_le`: the integer `λ` of Lemma 3.6 can be taken in `[0, (2r)^2]`.
-/

namespace GaloisGroups

open Equiv

namespace E2E

/-- Run `g` on the items of `l` in order; return the first `some`. -/
def firstSomeM {α β : Type} (g : α → GProg (Option β)) : List α → GProg (Option β)
  | [] => pure none
  | x :: l => do
      let o ← g x
      match o with
      | some b => pure (some b)
      | none => firstSomeM g l

theorem run_firstSomeM {α β : Type} (O : GOracle) (g : α → GProg (Option β)) (l : List α) :
    (firstSomeM g l).run O = l.findSome? fun x => (g x).run O := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [firstSomeM, Prog.run_bind, List.findSome?_cons]
    cases h : (g x).run O with
    | some b => rfl
    | none => exact ih

theorem findSome?_eq_some_mem {α β : Type} {f : α → Option β} {l : List α} {b : β}
    (h : l.findSome? f = some b) : ∃ x ∈ l, f x = some b := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [List.findSome?_cons] at h
    cases hx : f x with
    | some b' =>
      rw [hx] at h
      exact ⟨x, List.mem_cons_self, hx.trans h⟩
    | none =>
      rw [hx] at h
      obtain ⟨y, hy, hfy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

theorem findSome?_isSome_of_mem {α β : Type} {f : α → Option β} {l : List α} {x : α}
    (hx : x ∈ l) {b : β} (hb : f x = some b) : ∃ b', l.findSome? f = some b' := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.findSome?_cons]
    cases hy : f y with
    | some b' => exact ⟨b', rfl⟩
    | none =>
      rcases List.mem_cons.1 hx with rfl | hx'
      · rw [hb] at hy
        exact absurd hy (by simp)
      · exact ih hx'

theorem firstSomeM_eq_some {α β : Type} {O : GOracle} {g : α → GProg (Option β)} {l : List α}
    {b : β} (h : (firstSomeM g l).run O = some b) : ∃ x ∈ l, (g x).run O = some b :=
  findSome?_eq_some_mem ((run_firstSomeM O g l).symm.trans h)

theorem firstSomeM_isSome {α β : Type} {O : GOracle} {g : α → GProg (Option β)} {l : List α}
    {x : α} (hx : x ∈ l) {b : β} (hb : (g x).run O = some b) :
    ∃ b', (firstSomeM g l).run O = some b' := by
  rw [run_firstSomeM]
  exact findSome?_isSome_of_mem hx hb

/-- **Cost of the loop**: at most `|l|` times the largest body cost. -/
theorem cost_firstSomeM_le {α β : Type} (O : GOracle) (g : α → GProg (Option β)) (l : List α)
    {c : ℕ} (hc : ∀ x ∈ l, (g x).cost O ≤ c) : (firstSomeM g l).cost O ≤ l.length * c := by
  induction l with
  | nil => simp [firstSomeM]
  | cons x l ih =>
    simp only [firstSomeM, Prog.cost_bind, List.length_cons, Nat.succ_mul]
    have h1 := hc x List.mem_cons_self
    have h2 := ih fun y hy => hc y (List.mem_cons_of_mem x hy)
    cases h : (g x).run O with
    | some b => simp; omega
    | none => simp only; omega

end E2E

/-! ### A section of `signHom` -/

/-- The permutation `1` for the sign `+1` and a transposition for `-1` (`m ≥ 2`). -/
def signPerm (m : ℕ) (ε : ℤˣ) : Perm (Fin m) :=
  if h : 2 ≤ m ∧ ε ≠ 1 then swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1

theorem sign_signPerm {m : ℕ} (hm : 2 ≤ m) (ε : ℤˣ) : Perm.sign (signPerm m ε) = ε := by
  unfold signPerm
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [dif_pos ⟨hm, by decide⟩, Perm.sign_swap (by simp [Fin.ext_iff])]

/-- The preimage of `d` under an injective map `Fin r → Fin r`, by a search. -/
def injInv {r : ℕ} (g : Fin r → Fin r) (h : ∀ a b, g a = g b → a = b) (d : Fin r) : Fin r :=
  ((List.finRange r).find? fun c => decide (g c = d)).get (by
    rw [List.find?_isSome]
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 fun a b => h a b) d
    exact ⟨c, List.mem_finRange c, by simpa using hc⟩)

theorem apply_injInv {r : ℕ} (g : Fin r → Fin r) (h : ∀ a b, g a = g b → a = b) (d : Fin r) :
    g (injInv g h d) = d := by
  unfold injInv
  have hs : ((List.finRange r).find? fun c => decide (g c = d)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.1 fun a b => h a b) d
    exact ⟨c, List.mem_finRange c, by simpa using hc⟩
  have := List.find?_some (Option.eq_some_of_isSome hs)
  simpa using this

/-- An injective map `Fin r → Fin r` as a permutation, with the inverse found by search. -/
def permOfInj {r : ℕ} (g : Fin r → Fin r) (h : ∀ a b, g a = g b → a = b) : Perm (Fin r) where
  toFun := g
  invFun := injInv g h
  left_inv c := h _ _ (apply_injInv g h (g c))
  right_inv d := apply_injInv g h d

theorem permOfInj_apply {r : ℕ} (g : Fin r → Fin r) (h : ∀ a b, g a = g b → a = b) (c : Fin r) :
    permOfInj g h c = g c := rfl

/-- A lift to `S_m ≀ S_r` of a permutation of the `2r` symbols. -/
def liftSign (m : ℕ) {r : ℕ} (π : Perm (Fin r × ℤˣ)) : Wr m r :=
  if h : ∀ a b, (π (a, 1)).1 = (π (b, 1)).1 → a = b then
    ⟨fun d => signPerm m (π ((permOfInj _ h).symm d, 1)).2, permOfInj _ h⟩
  else 1

/-- **`liftSign` is a section of `signHom`** on the image of `C₂ ≀ S_r`. -/
theorem signHom_liftSign {m r : ℕ} (hm : 2 ≤ m) (s : SWr r) :
    Wr.signHom m r (liftSign m (SWr.symHom r s)) = s := by
  have hb : ∀ a b, (SWr.symHom r s (a, 1)).1 = (SWr.symHom r s (b, 1)).1 → a = b :=
    fun a b hab => s.right.injective hab
  have hτ : permOfInj _ hb = s.right := Equiv.ext fun _ => rfl
  unfold liftSign
  rw [dif_pos hb]
  refine SemidirectProduct.ext (funext fun d => ?_) ?_
  · rw [Wr.signHom_left, hτ]
    change Perm.sign (signPerm m (s.left (s.right (s.right.symm d)) * 1)) = s.left d
    rw [Equiv.apply_symm_apply, mul_one, sign_signPerm hm]
  · rw [Wr.signHom_right]
    exact hτ

/-! ### A bounded choice of `λ` -/

/-- **The choice of `λ`** (Lemma 3.6), with a bound: some `0 ≤ λ ≤ (2r)^2` makes the `2r` numbers
`η_c ± λ d_c` distinct. -/
theorem exists_lambda_le {K : Type*} [Field K] [CharZero K] {r : ℕ} (η : Fin r → K)
    (hη : Function.Injective η) (d : Fin r → K) (hd : ∀ c, d c ≠ 0) :
    ∃ l : ℕ, l ≤ (2 * r) ^ 2 ∧
      Function.Injective fun p : Fin r × ℤˣ => η p.1 + ((p.2 : ℤ) : K) * ((l : ℤ) : K) * d p.1 := by
  classical
  set bad : Finset K := (Finset.univ : Finset ((Fin r × ℤˣ) × (Fin r × ℤˣ))).image fun pq =>
    (η pq.2.1 - η pq.1.1) / (((pq.1.2 : ℤ) : K) * d pq.1.1 - ((pq.2.2 : ℤ) : K) * d pq.2.1)
  have hcard : bad.card ≤ (2 * r) ^ 2 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_units_int]
    ring_nf
    exact le_rfl
  have hgood : ∀ l : ℕ, (l : K) ∉ bad →
      Function.Injective fun p : Fin r × ℤˣ => η p.1 + ((p.2 : ℤ) : K) * ((l : ℤ) : K) * d p.1 := by
    intro l hl p q hpq
    by_contra hne
    simp only [Int.cast_natCast] at hpq
    have hlin : (l : K) * (((p.2 : ℤ) : K) * d p.1 - ((q.2 : ℤ) : K) * d q.1) = η q.1 - η p.1 := by
      linear_combination hpq
    by_cases h0 : ((p.2 : ℤ) : K) * d p.1 - ((q.2 : ℤ) : K) * d q.1 = 0
    · rw [h0, mul_zero] at hlin
      have h1 : p.1 = q.1 := hη (sub_eq_zero.1 hlin.symm).symm
      have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      rw [h1, ← sub_mul] at h0
      rcases mul_eq_zero.1 h0 with h3 | h3
      · rw [sub_eq_zero, Int.cast_inj] at h3
        exact h2 (Units.val_injective h3)
      · exact hd _ h3
    · apply hl
      refine Finset.mem_image.2 ⟨(p, q), Finset.mem_univ _, ?_⟩
      simp only
      rw [div_eq_iff h0, ← hlin, mul_comm]
  obtain ⟨_, hmem, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := bad) (t := (Finset.range (bad.card + 1)).image fun l : ℕ => (l : K))
    (by rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega)
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hmem
  refine ⟨l, ?_, hgood l hnot⟩
  have := Finset.mem_range.1 hl
  omega

end GaloisGroups

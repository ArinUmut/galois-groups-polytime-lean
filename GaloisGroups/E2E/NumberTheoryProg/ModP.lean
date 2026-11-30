import GaloisGroups.E2E.NumberTheoryProg.PolyZ

/-!
# Computable polynomial arithmetic modulo a prime `p` (leading coefficient first)

For the modular algorithms a polynomial over `𝔽_p` is a list of integers with the **leading
coefficient first** (`tpBE p l = Σ l_i X^{|l|-1-i}`), so that division with remainder and the
Euclidean algorithm recurse structurally. `normBE p l` reduces modulo `p` and drops leading zeros.

* `tpBE_append`, `tpBE_zipSub`: the semantics of the building blocks;
* `remAux_spec`: `a = b Q + (a mod b)`, and `|a mod b| ≤ |b| - 1`;
* `coprimeBE_iff`: `coprimeBE p a b = true ↔ IsCoprime (tpBE p a) (tpBE p b)`.

Uncharged local steps of the programs using these functions: all arithmetic on lists of integers
below `p`; the number of arithmetic operations is `O(|a| |b|)` for a division and
`O((|a| + |b|)^2)` for the Euclidean algorithm.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

variable (p : ℕ)

/-- Big-endian semantics of a coefficient list over `ZMod p`. -/
noncomputable def tpBE : List ℤ → (ZMod p)[X]
  | [] => 0
  | a :: l => C (a : ZMod p) * X ^ l.length + tpBE l

variable {p}

@[simp] theorem tpBE_nil : tpBE p [] = 0 := rfl
@[simp] theorem tpBE_cons (a : ℤ) (l : List ℤ) :
    tpBE p (a :: l) = C (a : ZMod p) * X ^ l.length + tpBE p l := rfl

theorem tpBE_append (u v : List ℤ) :
    tpBE p (u ++ v) = tpBE p u * X ^ v.length + tpBE p v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, tpBE_cons, ih, List.length_append, pow_add]
    ring

theorem tpBE_zero_cons (l : List ℤ) : tpBE p (0 :: l) = tpBE p l := by simp

/-- Drop leading zeros. -/
def dropLead (l : List ℤ) : List ℤ := l.dropWhile (fun a => a == 0)

theorem tpBE_dropLead (l : List ℤ) : tpBE p (dropLead l) = tpBE p l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a = 0
    · subst ha
      simp [dropLead, List.dropWhile_cons] at ih ⊢
      exact ih
    · simp [dropLead, List.dropWhile_cons, ha]

theorem tpBE_map_emod (l : List ℤ) : tpBE p (l.map fun a => a % (p : ℤ)) = tpBE p l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, ZMod.intCast_mod]

/-- Reduce modulo `p` and drop leading zeros. -/
def normBE (p : ℕ) (l : List ℤ) : List ℤ := dropLead (l.map fun a => a % (p : ℤ))

theorem tpBE_normBE (l : List ℤ) : tpBE p (normBE p l) = tpBE p l := by
  rw [normBE, tpBE_dropLead, tpBE_map_emod]

theorem dropLead_cons_spec : ∀ (l : List ℤ) (a : ℤ) (t : List ℤ),
    dropLead l = a :: t → a ≠ 0 ∧ a ∈ l
  | [], a, t, h => by simp [dropLead] at h
  | b :: l, a, t, h => by
    by_cases hb : b = 0
    · subst hb
      have h' : dropLead l = a :: t := by simpa [dropLead] using h
      obtain ⟨h1, h2⟩ := dropLead_cons_spec l a t h'
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · have : dropLead (b :: l) = b :: l := by simp [dropLead, hb]
      rw [this] at h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨hb, List.mem_cons_self⟩

/-- The first entry of a normalized nonempty list is nonzero modulo `p`. -/
theorem head_ne_zero_normBE (hp : 0 < p) {l : List ℤ} {a : ℤ} {t : List ℤ}
    (h : normBE p l = a :: t) : (a : ZMod p) ≠ 0 := by
  obtain ⟨h1, h2⟩ := dropLead_cons_spec _ a t h
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h2
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h0 := Int.emod_nonneg x hp'.ne'
  have h3 := Int.emod_lt_of_pos x hp'
  intro hz
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have := Int.le_of_dvd (lt_of_le_of_ne h0 (Ne.symm h1)) hz
  omega

/-- Fermat inverse. -/
def invP (p : ℕ) (x : ℤ) : ℤ := (List.range (p - 2)).foldl (fun acc _ => acc * x % (p : ℤ)) 1

theorem foldl_invP (x : ℤ) (n : ℕ) :
    (((List.range n).foldl (fun acc _ => acc * x % (p : ℤ)) 1 : ℤ) : ZMod p) = (x : ZMod p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, pow_succ, ZMod.intCast_mod]

theorem mul_invP [Fact p.Prime] {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    (x : ZMod p) * (invP p x : ZMod p) = 1 := by
  rw [invP, foldl_invP]
  have h2 := (Fact.out : p.Prime).two_le
  have : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  exact this

/-- Subtract `q ·` the shorter list from the longer one, entrywise from the leading end. -/
def zipSub (p : ℕ) (q : ℤ) : List ℤ → List ℤ → List ℤ
  | xs, [] => xs
  | [], _ :: _ => []
  | x :: xs, y :: ys => ((x - q * y) % (p : ℤ)) :: zipSub p q xs ys

theorem length_zipSub (q : ℤ) : ∀ (bs xs : List ℤ), bs.length ≤ xs.length →
    (zipSub p q xs bs).length = xs.length
  | [], xs, _ => by simp [zipSub]
  | y :: ys, [], h => by simp at h
  | y :: ys, x :: xs, h => by
    simp only [zipSub, List.length_cons]
    rw [length_zipSub q ys xs (by simpa using h)]

theorem tpBE_zipSub (q : ℤ) : ∀ (bs xs : List ℤ), bs.length ≤ xs.length →
    tpBE p (zipSub p q xs bs) =
      tpBE p xs - C (q : ZMod p) * X ^ (xs.length - bs.length) * tpBE p bs
  | [], xs, _ => by simp [zipSub]
  | y :: ys, [], h => by simp at h
  | y :: ys, x :: xs, h => by
    have hle : ys.length ≤ xs.length := by simpa using h
    have ih := tpBE_zipSub q ys xs hle
    have hx : (X : (ZMod p)[X]) ^ xs.length =
        X ^ (xs.length - ys.length) * X ^ ys.length := by
      rw [← pow_add]; congr 1; omega
    rw [zipSub, tpBE_cons, length_zipSub q ys xs hle, ih, tpBE_cons, tpBE_cons,
      List.length_cons, List.length_cons, ZMod.intCast_mod, Nat.add_sub_add_right, hx]
    push_cast
    simp only [C_sub, C_mul]
    ring

theorem length_dropLead_le (l : List ℤ) : (dropLead l).length ≤ l.length := by
  unfold dropLead; exact List.length_dropWhile_le _ _

/-- Remainder of `a` modulo `b` (leading coefficient of `b` invertible), with fuel `n ≥ |a|`. -/
def remBE (p : ℕ) (b : List ℤ) : ℕ → List ℤ → List ℤ
  | 0, a => a
  | n + 1, a =>
    if a.length < b.length then a
    else remBE p b n
      (dropLead ((zipSub p (a.headD 0 * invP p (b.headD 0)) a b).tail))

theorem remBE_spec [Fact p.Prime] (y : ℤ) (ys : List ℤ) (hy : (y : ZMod p) ≠ 0) :
    ∀ (n : ℕ) (a : List ℤ), a.length ≤ n →
      ∃ Q : (ZMod p)[X], tpBE p a = tpBE p (y :: ys) * Q + tpBE p (remBE p (y :: ys) n a) ∧
        (remBE p (y :: ys) n a).length < (y :: ys).length
  | 0, a, h => by
    have : a = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨0, by simp [remBE]⟩
  | n + 1, a, h => by
    by_cases hlt : a.length < (y :: ys).length
    · exact ⟨0, by simp only [remBE, if_pos hlt]; simp, by simp only [remBE, if_pos hlt]; exact hlt⟩
    · have hge : (y :: ys).length ≤ a.length := not_lt.1 hlt
      obtain ⟨x, xs, rfl⟩ : ∃ x xs, a = x :: xs :=
        List.exists_cons_of_length_pos (by simp at hge ⊢; omega)
      have hle : ys.length ≤ xs.length := by simpa using hge
      set q : ℤ := x * invP p y with hq
      have hz := length_zipSub (p := p) q (y :: ys) (x :: xs) hge
      obtain ⟨z0, r, hzr⟩ : ∃ z0 r, zipSub p q (x :: xs) (y :: ys) = z0 :: r :=
        List.exists_cons_of_length_pos (by rw [hz]; simp)
      have hsp := tpBE_zipSub (p := p) q (y :: ys) (x :: xs) hge
      rw [hzr] at hsp hz
      have hz0 : (z0 : ZMod p) = 0 := by
        have : zipSub p q (x :: xs) (y :: ys) = ((x - q * y) % (p : ℤ)) :: zipSub p q xs ys := rfl
        rw [hzr] at this
        have h1 := (List.cons.inj this).1
        rw [h1, ZMod.intCast_mod]
        push_cast [hq]
        have := mul_invP (p := p) hy
        calc (x : ZMod p) - x * (invP p y : ZMod p) * y = x * (1 - y * (invP p y : ZMod p)) := by ring
          _ = 0 := by rw [this]; ring
      have hrl : r.length ≤ n := by simp at hz h; omega
      have hrem : remBE p (y :: ys) (n + 1) (x :: xs) =
          remBE p (y :: ys) n (dropLead r) := by
        have e : zipSub p ((x :: xs).headD 0 * invP p ((y :: ys).headD 0)) (x :: xs) (y :: ys) =
            z0 :: r := hzr
        simp only [remBE, ite_eq_right_iff, not_lt.2 hge, e, List.tail_cons]
        simp [hlt]
      obtain ⟨Q', hQ', hlen⟩ := remBE_spec y ys hy n (dropLead r)
        ((length_dropLead_le r).trans hrl)
      refine ⟨C (q : ZMod p) * X ^ ((x :: xs).length - (y :: ys).length) + Q', ?_, ?_⟩
      · rw [hrem]
        have h1 : tpBE p (z0 :: r) = tpBE p r := by simp [hz0]
        rw [h1] at hsp
        have h2 := tpBE_dropLead (p := p) r
        rw [h2] at hQ'
        calc tpBE p (x :: xs) = tpBE p r + C (q : ZMod p) * X ^ ((x :: xs).length - (y :: ys).length) *
              tpBE p (y :: ys) := by rw [hsp]; ring
          _ = _ := by rw [hQ']; ring
      · rw [hrem]; exact hlen

theorem length_normBE_le (l : List ℤ) : (normBE p l).length ≤ l.length := by
  unfold normBE
  refine (length_dropLead_le _).trans ?_
  simp

/-- Euclidean algorithm with fuel `n > |b|`; the result is a gcd of `a` and `b` up to a unit. -/
def euclidBE (p : ℕ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, a, _ => a
  | n + 1, a, b =>
    match normBE p b with
    | [] => a
    | y :: ys => euclidBE p n (y :: ys) (normBE p (remBE p (y :: ys) a.length a))

theorem euclidBE_spec [Fact p.Prime] : ∀ (n : ℕ) (a b : List ℤ), (normBE p b).length < n →
    (IsCoprime (tpBE p a) (tpBE p b) ↔ IsUnit (tpBE p (euclidBE p n a b)))
  | 0, a, b, h => by omega
  | n + 1, a, b, h => by
    rw [euclidBE]
    cases hb : normBE p b with
    | nil =>
      have h0 : tpBE p b = 0 := by rw [← tpBE_normBE, hb]; rfl
      rw [h0]
      simp only [isCoprime_zero_right]
    | cons y ys =>
      have hy : (y : ZMod p) ≠ 0 := head_ne_zero_normBE (Fact.out : p.Prime).pos hb
      rw [hb] at h
      obtain ⟨Q, hQ, hlen⟩ := remBE_spec y ys hy a.length a le_rfl
      have hbb : tpBE p b = tpBE p (y :: ys) := by rw [← tpBE_normBE (p := p) b, hb]
      have hrl : (normBE p (remBE p (y :: ys) a.length a)).length < n := by
        have h1 : (normBE p (remBE p (y :: ys) a.length a)).length ≤
            (remBE p (y :: ys) a.length a).length := by
          unfold normBE
          refine (length_dropLead_le _).trans ?_
          simp
        simp only [List.length_cons] at hlen h
        omega
      have ih := euclidBE_spec n (y :: ys) (normBE p (remBE p (y :: ys) a.length a))
        (lt_of_le_of_lt (length_normBE_le _) hrl)
      rw [← ih, tpBE_normBE, hbb, hQ, add_comm, IsCoprime.add_mul_left_left_iff, isCoprime_comm]

theorem degree_tpBE_lt : ∀ l : List ℤ, (tpBE p l).degree < (l.length : WithBot ℕ)
  | [] => by simp
  | a :: l => by
    have ih := degree_tpBE_lt l
    simp only [tpBE_cons, List.length_cons]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast Nat.lt_succ_self _)
    · exact ih.trans (by exact_mod_cast Nat.lt_succ_self _)

theorem degree_tpBE_cons (a : ℤ) (t : List ℤ) (ha : (a : ZMod p) ≠ 0) :
    (tpBE p (a :: t)).degree = t.length := by
  simp only [tpBE_cons]
  rw [degree_add_eq_left_of_degree_lt, degree_C_mul_X_pow _ ha]
  rw [degree_C_mul_X_pow _ ha]
  exact degree_tpBE_lt t

/-- Coprimality test: the normalized gcd has length one. -/
def coprimeBE (p : ℕ) (a b : List ℤ) : Bool :=
  (normBE p (euclidBE p ((normBE p b).length + 1) a b)).length == 1

theorem coprimeBE_iff [Fact p.Prime] (a b : List ℤ) :
    coprimeBE p a b = true ↔ IsCoprime (tpBE p a) (tpBE p b) := by
  rw [euclidBE_spec ((normBE p b).length + 1) a b (Nat.lt_succ_self _), coprimeBE,
    beq_iff_eq, ← tpBE_normBE (p := p) (euclidBE p _ a b)]
  generalize hg : normBE p (euclidBE p ((normBE p b).length + 1) a b) = g
  have hne : ∀ {c : ℤ} {t : List ℤ}, g = c :: t → (c : ZMod p) ≠ 0 := fun h =>
    head_ne_zero_normBE (Fact.out : p.Prime).pos (hg.trans h)
  rcases g with _ | ⟨c, _ | ⟨d, t⟩⟩
  · simp
  · have hc := hne rfl
    simp only [List.length_cons, List.length_nil, tpBE_cons, zero_add, pow_zero, mul_one, tpBE_nil,
      add_zero]
    exact ⟨fun _ => isUnit_C.2 hc.isUnit, fun _ => trivial⟩
  · have hc := hne rfl
    have hdeg := degree_tpBE_cons (p := p) c (d :: t) hc
    constructor
    · intro h; simp at h
    · intro hu
      have := degree_eq_zero_of_isUnit hu
      rw [hdeg] at this
      have h0 : (d :: t).length = 0 := by exact_mod_cast this
      simp at h0

end GaloisGroups.E2E.NumberTheoryProg
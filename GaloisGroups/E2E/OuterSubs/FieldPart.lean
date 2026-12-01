import GaloisGroups.E2E.OuterSubs.Model

/-!
# The field part: specification of the search of `Model.lean`

`firstTrue p n` is the least `j ≤ n` with `p j = true`; hence `psiFun` is the least `j ∈ [0,e)` with
`x z^{-j} ∈ A₁` (`psiFun_val_le`), and its value is the exponent of `x` in the coset union.

Contents: `firstTrue` spec; `psiIdx`/`psiFun` specifications (membership by `memGenP`, the
Schreier–Sims test of `PolyClosure.lean`); `pow_memGenP_iff` (the powers of `z` in `A₁` are the
multiples of `e`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

/-! ### The least-index search -/

theorem firstTrue_spec : ∀ (p : ℕ → Bool) {n j : ℕ},
    firstTrue p n = some j → j ≤ n ∧ p j = true := by
  intro p n
  induction n generalizing p with
  | zero =>
    intro j h
    dsimp only [firstTrue] at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact ⟨Nat.zero_le _, hp⟩
    · exact absurd h (by simp)
  | succ n ih =>
    intro j h
    dsimp only [firstTrue] at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      exact ⟨Nat.zero_le _, hp⟩
    · obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hle, hspec⟩ := ih (fun k => p (k + 1)) hj'
      exact ⟨by omega, hspec⟩

theorem firstTrue_least : ∀ (p : ℕ → Bool) {n j : ℕ},
    firstTrue p n = some j → ∀ k : ℕ, k < j → p k = false := by
  intro p n
  induction n generalizing p with
  | zero =>
    intro j h k hk
    dsimp only [firstTrue] at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      omega
    · exact absurd h (by simp)
  | succ n ih =>
    intro j h k hk
    dsimp only [firstTrue] at h
    split at h
    · rename_i hp
      obtain rfl := Option.some.inj h
      omega
    · rename_i hp
      obtain ⟨j', hj', rfl⟩ := Option.map_eq_some_iff.1 h
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · cases hb : p 0 with
        | false => rfl
        | true => exact absurd hb hp
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        exact ih (fun k => p (k + 1)) hj' k' (by omega)

theorem firstTrue_isSome : ∀ (p : ℕ → Bool) {n : ℕ},
    (∃ j ≤ n, p j = true) → (firstTrue p n).isSome := by
  intro p n
  induction n generalizing p with
  | zero =>
    intro h
    obtain ⟨j, hj, hp⟩ := h
    have h0 : j = 0 := by omega
    subst h0
    dsimp only [firstTrue]
    rw [if_pos hp]
    rfl
  | succ n ih =>
    intro h
    dsimp only [firstTrue]
    split
    · rfl
    · rename_i hp0
      obtain ⟨j, hj, hpj⟩ := h
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact absurd hpj hp0
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [Option.isSome_map]
        exact ih (fun k => p (k + 1)) ⟨j', by omega, hpj⟩

/-! ### The index of `ψ` -/

theorem psiIdx_spec {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e j : ℕ}
    (he : 0 < e) (h : psiIdx A1 z e x = some j) :
    j < e ∧ memGenP A1 (x * (z ^ j)⁻¹) = true := by
  obtain ⟨hle, hp⟩ := firstTrue_spec _ h
  exact ⟨by omega, hp⟩

theorem psiIdx_least {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e j k : ℕ}
    (h : psiIdx A1 z e x = some j) (hk : k < j) :
    memGenP A1 (x * (z ^ k)⁻¹) = false :=
  firstTrue_least _ h k hk

theorem psiIdx_isSome {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (h : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true) : (psiIdx A1 z e x).isSome := by
  obtain ⟨j, hj, hm⟩ := h
  exact firstTrue_isSome _ ⟨j, by omega, hm⟩

theorem psiFun_val_eq {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e j : ℕ}
    (he : 0 < e) (h : psiIdx A1 z e x = some j) : (psiFun A1 z e x).val = j := by
  rw [psiFun, h]
  simp [Nat.mod_eq_of_lt (psiIdx_spec he h).1]

theorem psiFun_val_mem {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (h : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true) :
    memGenP A1 (x * (z ^ (psiFun A1 z e x).val)⁻¹) = true := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (psiIdx_isSome he h)
  rw [psiFun_val_eq he hj]
  exact (psiIdx_spec he hj).2

theorem psiFun_val_lt {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (h : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true) :
    (psiFun A1 z e x).val < e := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (psiIdx_isSome he h)
  rw [psiFun_val_eq he hj]
  exact (psiIdx_spec he hj).1

/-- `ψ` is the least admissible exponent. -/
theorem psiFun_val_le {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e j : ℕ}
    (he : 0 < e) (h : ∃ j' < e, memGenP A1 (x * (z ^ j')⁻¹) = true) (hj : j < e)
    (hm : memGenP A1 (x * (z ^ j)⁻¹) = true) :
    (psiFun A1 z e x).val ≤ j := by
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 (psiIdx_isSome he h)
  rw [psiFun_val_eq he hj']
  by_contra hlt
  push_neg at hlt
  have := psiIdx_least hj' hlt
  rw [this] at hm
  exact Bool.false_ne_true hm

theorem psiFun_val_cast {A1 : List (Equiv.Perm (Fin n))} {z x : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (h : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true) :
    ((psiFun A1 z e x).val : ZMod e) = psiFun A1 z e x := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (psiIdx_isSome he h)
  have hspec := psiIdx_spec he hj
  rw [psiFun_val_eq he hj, psiFun, hj]
  simp [hspec.1]

/-- The powers of `z` in `A₁` are the multiples of `e`. -/
theorem pow_memGenP_iff {A1 : List (Equiv.Perm (Fin n))} {z : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (hpow : memGenP A1 (z ^ e) = true)
    (hlt : ∀ j : ℕ, 0 < j → j < e → memGenP A1 (z ^ j) = false) (t : ℕ) :
    memGenP A1 (z ^ t) = true ↔ e ∣ t := by
  constructor
  · intro ht
    have h1 : z ^ t = z ^ (t % e) * (z ^ e) ^ (t / e) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have := Nat.div_add_mod t e
      omega
    have h2 : memGenP A1 (z ^ (t % e)) = true := by
      have h3 : z ^ (t % e) = z ^ t * ((z ^ e) ^ (t / e))⁻¹ := by
        rw [h1]; group
      rw [h3]
      exact memGenP_mul ht (memGenP_inv (memGenP_pow hpow _))
    rcases Nat.eq_zero_or_pos (t % e) with h | h
    · exact Nat.dvd_of_mod_eq_zero h
    · rw [hlt _ h (Nat.mod_lt _ he)] at h2
      exact absurd h2 (by simp)
  · rintro ⟨k, rfl⟩
    rw [pow_mul]
    exact memGenP_pow hpow k

/-- **`ψ` is additive on the group generated by `Ag`**: if `A₁` is normalised by `Ag`, `z ∈ ⟨Ag⟩`,
and `x`, `y` lie in cosets of `A₁` by powers of `z` with exponents `< e`, then
`ψ (x * y) = ψ x + ψ y`. -/
theorem psiFun_add {Ag A1 : List (Equiv.Perm (Fin n))} {z x y : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) (hpow : memGenP A1 (z ^ e) = true)
    (hlt : ∀ j : ℕ, 0 < j → j < e → memGenP A1 (z ^ j) = false)
    (hzA : memGenP Ag z = true)
    (hconj : ∀ g, memGenP A1 g = true → ∀ a, memGenP Ag a = true →
      memGenP A1 (a * g * a⁻¹) = true)
    (hx : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true)
    (hy : ∃ j < e, memGenP A1 (y * (z ^ j)⁻¹) = true) :
    psiFun A1 z e (x * y) = psiFun A1 z e x + psiFun A1 z e y := by
  set j := (psiFun A1 z e x).val with hjdef
  set k := (psiFun A1 z e y).val with hkdef
  have hxj : memGenP A1 (x * (z ^ j)⁻¹) = true := psiFun_val_mem he hx
  have hyk : memGenP A1 (y * (z ^ k)⁻¹) = true := psiFun_val_mem he hy
  have hzj : memGenP Ag (z ^ j) = true := memGenP_pow hzA j
  have hconj1 : memGenP A1 (z ^ j * (y * (z ^ k)⁻¹) * (z ^ j)⁻¹) = true :=
    hconj _ hyk _ hzj
  -- `x y z^{-(j+k)} ∈ A₁`
  have hjk : memGenP A1 (x * y * (z ^ (j + k))⁻¹) = true := by
    have e1 : x * y * (z ^ (j + k))⁻¹ =
        (x * (z ^ j)⁻¹) * (z ^ j * (y * (z ^ k)⁻¹) * (z ^ j)⁻¹) := by
      rw [pow_add, mul_inv_rev]; group
    rw [e1]
    exact memGenP_mul hxj hconj1
  -- reduce the exponent modulo `e`
  set m := (j + k) % e with hmdef
  have hm_lt : m < e := Nat.mod_lt _ he
  have hdiv : e * ((j + k) / e) + m = j + k := Nat.div_add_mod (j + k) e
  have hm : memGenP A1 (x * y * (z ^ m)⁻¹) = true := by
    have e2 : x * y * (z ^ m)⁻¹ = (x * y * (z ^ (j + k))⁻¹) * (z ^ e) ^ ((j + k) / e) := by
      have h1 : j + k = (j + k) / e * e + m := by
        rw [mul_comm e ((j + k) / e)] at hdiv
        exact hdiv.symm
      have hzjk : z ^ (j + k) = (z ^ e) ^ ((j + k) / e) * z ^ m := by
        have h2 : z ^ (j + k) = z ^ ((j + k) / e * e + m) := congrArg (fun t => z ^ t) h1
        rw [h2, pow_add, mul_comm ((j + k) / e) e, ← pow_mul]
      have hzk : (z ^ (j + k))⁻¹ = (z ^ m)⁻¹ * ((z ^ e) ^ ((j + k) / e))⁻¹ := by
        rw [hzjk, mul_inv_rev]
      rw [hzk]; group
    rw [e2]
    exact memGenP_mul hjk (memGenP_pow hpow _)
  have hψlt : (psiFun A1 z e (x * y)).val < e := psiFun_val_lt he ⟨m, hm_lt, hm⟩
  have hψle : (psiFun A1 z e (x * y)).val ≤ m := psiFun_val_le he ⟨m, hm_lt, hm⟩ hm_lt hm
  have hψmem : memGenP A1 (x * y * (z ^ (psiFun A1 z e (x * y)).val)⁻¹) = true :=
    psiFun_val_mem he ⟨m, hm_lt, hm⟩
  have heq : (psiFun A1 z e (x * y)).val = m := by
    have hd : memGenP A1 (z ^ (m - (psiFun A1 z e (x * y)).val)) = true := by
      have e0 : (x * y * (z ^ (psiFun A1 z e (x * y)).val)⁻¹)⁻¹ * (x * y * (z ^ m)⁻¹) =
          z ^ (psiFun A1 z e (x * y)).val * (z ^ m)⁻¹ := by group
      have e1 : z ^ (psiFun A1 z e (x * y)).val * (z ^ m)⁻¹ =
          (z ^ (m - (psiFun A1 z e (x * y)).val))⁻¹ := by
        have h2 : z ^ m = z ^ (psiFun A1 z e (x * y)).val *
            z ^ (m - (psiFun A1 z e (x * y)).val) := by
          have h3 : z ^ m = z ^ ((psiFun A1 z e (x * y)).val +
              (m - (psiFun A1 z e (x * y)).val)) :=
            congrArg (fun t => z ^ t) (by omega : m = (psiFun A1 z e (x * y)).val +
              (m - (psiFun A1 z e (x * y)).val))
          rw [h3, pow_add]
        rw [h2]; group
      have hd' : memGenP A1 (z ^ (m - (psiFun A1 z e (x * y)).val))⁻¹ = true := by
        rw [← e1, ← e0]
        exact memGenP_mul (memGenP_inv hψmem) hm
      simpa using memGenP_inv hd'
    have hdvd := (pow_memGenP_iff he hpow hlt _).1 hd
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : m - (psiFun A1 z e (x * y)).val < e)
    omega
  have hcast : psiFun A1 z e (x * y) = ((m : ℕ) : ZMod e) := by
    rw [← psiFun_val_cast he ⟨m, hm_lt, hm⟩, heq]
  have hmod : ((m : ℕ) : ZMod e) = (((j + k : ℕ)) : ZMod e) := by
    rw [hmdef]; exact ZMod.natCast_mod (j + k) e
  have hxcast : ((j : ℕ) : ZMod e) = psiFun A1 z e x := by
    rw [hjdef]; exact psiFun_val_cast he hx
  have hycast : ((k : ℕ) : ZMod e) = psiFun A1 z e y := by
    rw [hkdef]; exact psiFun_val_cast he hy
  rw [hcast, hmod, Nat.cast_add, hxcast, hycast]

/-- `ψ` vanishes on `A₁`. -/
theorem psiFun_eq_zero_of_mem {A1 : List (Equiv.Perm (Fin n))} {z : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) {s : Equiv.Perm (Fin n)} (hs : memGenP A1 s = true) :
    psiFun A1 z e s = 0 := by
  have h : ∃ j < e, memGenP A1 (s * (z ^ j)⁻¹) = true := by
    refine ⟨0, he, ?_⟩
    simpa using hs
  have hle : (psiFun A1 z e s).val ≤ 0 := psiFun_val_le he h he (by simpa using hs)
  have hz : (psiFun A1 z e s).val = 0 := Nat.le_zero.1 hle
  rw [← psiFun_val_cast he h, hz]
  simp

/-- If `ψ x = 0` then `x ∈ A₁`. -/
theorem memGenP_of_psiFun_eq_zero {A1 : List (Equiv.Perm (Fin n))} {z : Equiv.Perm (Fin n)} {e : ℕ}
    (he : 0 < e) {x : Equiv.Perm (Fin n)} (h : ∃ j < e, memGenP A1 (x * (z ^ j)⁻¹) = true)
    (hx : psiFun A1 z e x = 0) : memGenP A1 x = true := by
  have hm := psiFun_val_mem he h
  have hz : (psiFun A1 z e x).val = 0 := by
    rw [hx]
    simp
  rw [hz] at hm
  simpa using hm

end GaloisGroups.E2E.OuterSubs

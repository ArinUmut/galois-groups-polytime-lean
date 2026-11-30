import GaloisGroups.E2E.Geometry.CompP3

/-!
# The generator lists for family (P) (computable layer, step 9)

* `transvList`: `permV (opElem i j a)` for `i ≠ j` and `a` in the base line (at most `d² q` entries);
* `diagList`: `permV (opDiag i₀ a)` for `a ≠ 0` in the base line (`q - 1` entries);
* `frobList`: `permV (opPow charT)`, the coordinatewise Frobenius.

`charT_eq`: the computed characteristic is `p`. In the model of `PG(d - 1, K)` (`PData`):
`genGroup transvList = ι⁻¹ PSL_d(K) ι` and
`genGroup (transvList ++ diagList ++ frobList) = ι⁻¹ PΓL_d(K) ι`
(`genGroup_transvList`, `genGroup_gensA`).

Uncharged local work: each list is a flat map over `Fin (k + 3)²` and `baseList`; each entry costs
`n` calls of `labelOf` (`permV`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) {k : ℕ} (F : FrameC n k)

/-- Label permutations of the elementary transvections. -/
def transvList : List (Perm (Fin n)) :=
  (List.finRange (k + 3)).flatMap fun i => (List.finRange (k + 3)).flatMap fun j =>
    if i = j then [] else (baseList Lb F).map fun a => permV Lb F (opElem Lb F i j a)

/-- Label permutations of the diagonal maps `diag(a, 1, …, 1)`. -/
def diagList : List (Perm (Fin n)) :=
  ((baseList Lb F).filter fun a => decide (a ≠ zeroP F)).map fun a =>
    permV Lb F (opDiag Lb F (i0 k) a)

/-- The label permutation of the coordinatewise Frobenius. -/
def frobList : List (Perm (Fin n)) := [permV Lb F (opPow Lb F (charT Lb F))]

/-- The generators of `A`. -/
def gensA : List (Perm (Fin n)) := transvList Lb F ++ diagList Lb F ++ frobList Lb F

variable {Lb} {F}

section Model

variable {K : Type} [Field K] [Finite K] {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}

theorem natP_spec (D : PData Lb F σ ι) (m : ℕ) :
    OnBase (LR Lb) (F.e) (natP Lb F m) ∧ σ (natP Lb F m) = m := by
  induction m with
  | zero => exact ⟨D.zeroB, by simpa [natP] using D.zero⟩
  | succ m ih =>
    refine ⟨(D.closed _ _ ih.1 D.oneB).1, ?_⟩
    show σ (addP Lb F (natP Lb F m) (oneP F)) = _
    rw [D.add _ _ ih.1 D.oneB, ih.2, D.one, Nat.cast_succ]

theorem card_le_n (D : PData Lb F σ ι) : Nat.card K ≤ n := by
  choose s hs using D.surj
  have hinj : Function.Injective fun c : K => (s c : Fin n) := fun a b h => by
    have := congrArg σ h
    rw [(hs a).2, (hs b).2] at this
    exact this
  simpa using Nat.card_le_card_of_injective _ hinj

theorem find_range_eq (P : ℕ → Bool) (N p : ℕ) (hp : p < N) (hP : P p = true)
    (hlt : ∀ m < p, P m = false) : (List.range N).find? P = some p := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨hP, p, by simpa using hp, by simp, fun j hj => ?_⟩
  simp [hlt j (by simpa using hj)]

/-- **The computed characteristic is the characteristic.** -/
theorem charT_eq (D : PData Lb F σ ι) (p : ℕ) [Fact p.Prime] [CharP K p] : charT Lb F = p := by
  have hp : p.Prime := Fact.out
  have hle : p ≤ n := by
    have : Fintype K := Fintype.ofFinite K
    obtain ⟨m, -, hm⟩ := FiniteField.card K p
    have h1 : p ≤ Fintype.card K := by
      rw [hm]; exact Nat.le_self_pow m.ne_zero p
    rw [← Nat.card_eq_fintype_card] at h1
    exact h1.trans (card_le_n D)
  have hiff : ∀ m, natP Lb F m = zeroP F ↔ p ∣ m := fun m => by
    rw [← CharP.cast_eq_zero_iff K p m]
    constructor
    · intro h
      have := congrArg σ h
      rw [(natP_spec D m).2, D.zero] at this
      exact this
    · intro h
      apply D.inj _ _ (natP_spec D m).1 D.zeroB
      rw [(natP_spec D m).2, D.zero]
      exact h
  unfold charT
  rw [find_range_eq _ (n + 1) p (by omega)]
  · rfl
  · simp [hp.pos, (hiff p).2 dvd_rfl]
  · intro m hm
    simp only [decide_eq_false_iff_not, not_and]
    intro hm0 h
    have := Nat.le_of_dvd hm0 ((hiff m).1 h)
    omega

end Model

end GaloisGroups.E2E.Geometry

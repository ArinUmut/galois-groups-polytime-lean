import Mathlib

/-!
# The single-prime certificate in prime degree (Theorem C2)

* A non-identity affine permutation `x ↦ a x + b` of `ZMod p` fixes at most one point.
* The fixed-point count is a conjugacy invariant.
* **Certificate (non-solvability).** Assume Galois' theorem as a hypothesis (`GaloisPrimeDegree`:
  every transitive solvable subgroup of `Perm (ZMod p)` is conjugate into `AGL₁(p)`). If a transitive
  `G` contains an element with between `2` and `p - 1` fixed points, then `G` is not solvable.
* **Certificate (`A_p ≤ G`).** If moreover the CFSG list for prime degree is supplied as the hypothesis
  `PrimeDegreeDichotomy` (transitive ⇒ solvable or `alternatingGroup ≤ G`, valid for non-projective
  primes `p ∉ {11, 23}`), the same element proves `alternatingGroup (ZMod p) ≤ G`.
* The moment test function `φ(c) = c (c - 1) (p - c)` is `≥ 0` on `0 ≤ c ≤ p` and positive exactly
  on the certificate range `2 ≤ c ≤ p - 1`.

Deep external theorems enter only as explicit hypotheses (Props), never as axioms.
-/

namespace GaloisGroups

variable {p : ℕ} [hp : Fact p.Prime]

/-- `σ` is an affine permutation `x ↦ a * x + b` with `a ≠ 0`. -/
def IsAffine (σ : Equiv.Perm (ZMod p)) : Prop :=
  ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, σ x = a * x + b

/-- Number of fixed points. -/
noncomputable def fixCount (σ : Equiv.Perm (ZMod p)) : ℕ :=
  Fintype.card {x : ZMod p // σ x = x}

theorem affine_fixed_unique {a b : ZMod p} (h : ¬ (a = 1 ∧ b = 0)) {x y : ZMod p}
    (hx : a * x + b = x) (hy : a * y + b = y) : x = y := by
  by_cases ha : a = 1
  · subst ha
    have hb : b = 0 := by linear_combination hx
    exact absurd ⟨rfl, hb⟩ h
  · have h1 : (a - 1) * (x - y) = 0 := by linear_combination hx - hy
    have h2 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h2)

/-- A non-identity element of `AGL₁(p)` fixes at most one point. -/
theorem IsAffine.fixCount_le_one {σ : Equiv.Perm (ZMod p)} (hσ : IsAffine σ) (hne : σ ≠ 1) :
    fixCount σ ≤ 1 := by
  classical
  obtain ⟨a, b, _, hab⟩ := hσ
  have hnot : ¬ (a = 1 ∧ b = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hne
    ext x
    simp [hab]
  unfold fixCount
  rw [Fintype.card_le_one_iff]
  intro u v
  apply Subtype.ext
  have hu := u.2
  have hv := v.2
  rw [hab] at hu hv
  exact affine_fixed_unique hnot hu hv

/-- The fixed-point count is invariant under conjugation. -/
theorem fixCount_conj (τ σ : Equiv.Perm (ZMod p)) : fixCount (τ * σ * τ⁻¹) = fixCount σ := by
  classical
  unfold fixCount
  apply Fintype.card_congr
  refine
    { toFun := fun x => ⟨τ⁻¹ x.1, ?_⟩
      invFun := fun y => ⟨τ y.1, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hx := x.2
    simp only [Equiv.Perm.mul_apply] at hx
    calc σ (τ⁻¹ x.1) = τ⁻¹ (τ (σ (τ⁻¹ x.1))) := by simp
      _ = τ⁻¹ x.1 := by rw [hx]
  · have hy := y.2
    simp [Equiv.Perm.mul_apply, hy]
  · intro x; apply Subtype.ext; simp
  · intro y; apply Subtype.ext; simp

theorem fixCount_one : fixCount (1 : Equiv.Perm (ZMod p)) = p := by
  classical
  unfold fixCount
  calc Fintype.card {x : ZMod p // (1 : Equiv.Perm (ZMod p)) x = x}
      = Fintype.card (ZMod p) := Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => rfl))
    _ = p := ZMod.card p

/-- Galois' theorem on solvable groups of prime degree, as a hypothesis. -/
def GaloisPrimeDegree (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ G : Subgroup (Equiv.Perm (ZMod p)), Group.IsSolvable G → (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
    ∃ τ : Equiv.Perm (ZMod p), ∀ g ∈ G, IsAffine (τ * g * τ⁻¹)

/-- CFSG list for prime degree (non-projective `p`, `p ∉ {11, 23}`), as a hypothesis. -/
def PrimeDegreeDichotomy (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ G : Subgroup (Equiv.Perm (ZMod p)), (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
    Group.IsSolvable G ∨ alternatingGroup (ZMod p) ≤ G

/-- **Certificate of non-solvability.** -/
theorem certificate_not_solvable (hGal : GaloisPrimeDegree p) (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) {g : Equiv.Perm (ZMod p)} (hg : g ∈ G)
    (h2 : 2 ≤ fixCount g) (hle : fixCount g ≤ p - 1) : ¬ Group.IsSolvable G := by
  intro hsol
  obtain ⟨τ, hτ⟩ := hGal G hsol htrans
  have hne : τ * g * τ⁻¹ ≠ 1 := by
    intro h1
    have hg1 : g = 1 := by
      have : g = τ⁻¹ * (τ * g * τ⁻¹) * τ := by group
      rw [this, h1]; group
    rw [hg1, fixCount_one] at hle
    have := hp.out.two_le
    omega
  have := (hτ g hg).fixCount_le_one hne
  rw [fixCount_conj] at this
  omega

/-- **Certificate of `A_p ≤ G`.** -/
theorem certificate_alternating (hGal : GaloisPrimeDegree p) (hCFSG : PrimeDegreeDichotomy p)
    (G : Subgroup (Equiv.Perm (ZMod p))) (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y)
    {g : Equiv.Perm (ZMod p)} (hg : g ∈ G) (h2 : 2 ≤ fixCount g) (hle : fixCount g ≤ p - 1) :
    alternatingGroup (ZMod p) ≤ G :=
  (hCFSG G htrans).resolve_left (certificate_not_solvable hGal G htrans hg h2 hle)

/-- The moment test function `φ(c) = c (c - 1) (p - c)` of Theorem C2. -/
theorem phi_nonneg_and_pos_iff (c q : ℤ) (h0 : 0 ≤ c) (hq : c ≤ q) :
    0 ≤ c * (c - 1) * (q - c) ∧ (0 < c * (c - 1) * (q - c) ↔ 2 ≤ c ∧ c ≤ q - 1) := by
  have hqc : 0 ≤ q - c := by linarith
  have hcc : 0 ≤ c * (c - 1) := by
    rcases (show c = 0 ∨ 1 ≤ c by omega) with h | h
    · subst h; simp
    · exact mul_nonneg h0 (by linarith)
  refine ⟨mul_nonneg hcc hqc, ?_, ?_⟩
  · intro hpos
    by_contra hnot
    rcases (show c ≤ 1 ∨ q - 1 < c by omega) with h | h
    · rcases (show c = 0 ∨ c = 1 by omega) with h' | h' <;> subst h' <;> simp at hpos
    · have : q - c = 0 := by omega
      rw [this, mul_zero] at hpos
      exact lt_irrefl _ hpos
  · rintro ⟨h2, h3⟩
    have : 0 < c * (c - 1) := mul_pos (by omega) (by omega)
    exact mul_pos this (by omega)

end GaloisGroups

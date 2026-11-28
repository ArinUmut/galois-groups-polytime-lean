import Mathlib

/-!
# The single-prime certificate in prime degree (Theorem C2)

* A non-identity affine permutation `x ↦ a x + b` of `ZMod p` fixes at most one point.
* The fixed-point count is a conjugacy invariant.
* **Galois' theorem** (`galoisPrimeDegree`): every transitive solvable subgroup of
  `Perm (ZMod p)` is conjugate into `AGL₁(p)`. The proof uses the last nontrivial term of the derived
  series, which is abelian, normal and (by primitivity in prime degree) regular of order `p`.
* **Certificate (non-solvability).** If a transitive `G` contains an element with between `2` and
  `p - 1` fixed points, then `G` is not solvable (`certificate_not_solvable'`).
* **Certificate (`A_p ≤ G`).** If moreover the CFSG list for prime degree is supplied as the hypothesis
  `PrimeDegreeDichotomy` (transitive ⇒ solvable or `alternatingGroup ≤ G`, valid for non-projective
  primes `p ∉ {11, 23}`), the same element proves `alternatingGroup (ZMod p) ≤ G`
  (`certificate_alternating'`).
* The moment test function `φ(c) = c (c - 1) (p - c)` is `≥ 0` on `0 ≤ c ≤ p` and positive exactly
  on the certificate range `2 ≤ c ≤ p - 1`.

Deep external theorems enter only as explicit hypotheses (Props), never as axioms.
-/

open MulAction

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

/-- Galois' theorem on solvable groups of prime degree, as a statement. It is proved below as
`galoisPrimeDegree`. -/
def GaloisPrimeDegree (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ G : Subgroup (Equiv.Perm (ZMod p)), Group.IsSolvable G → (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
    ∃ τ : Equiv.Perm (ZMod p), ∀ g ∈ G, IsAffine (τ * g * τ⁻¹)

/-- CFSG list for prime degree (non-projective `p`, `p ∉ {11, 23}`), as a hypothesis. -/
def PrimeDegreeDichotomy (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ G : Subgroup (Equiv.Perm (ZMod p)), (∀ x y : ZMod p, ∃ g ∈ G, g x = y) →
    Group.IsSolvable G ∨ alternatingGroup (ZMod p) ≤ G

/-- A nontrivial solvable group has a nontrivial abelian normal subgroup: the last nontrivial term
of its derived series. -/
theorem exists_normal_comm_ne_bot (H : Type*) [Group H] [Group.IsSolvable H] [Nontrivial H] :
    ∃ A : Subgroup H, A.Normal ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have hex : ∃ n, Subgroup.derivedSeries H n = ⊥ := Group.IsSolvable.solvable
  obtain ⟨n, hn, hmin⟩ : ∃ n, Subgroup.derivedSeries H n = ⊥ ∧
      ∀ m < n, Subgroup.derivedSeries H m ≠ ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  cases n with
  | zero =>
    exfalso
    obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hmem : x ∈ Subgroup.derivedSeries H 0 := by
      rw [Subgroup.derivedSeries_zero]; exact Subgroup.mem_top x
    rw [hn, Subgroup.mem_bot] at hmem
    exact hx hmem
  | succ m =>
    refine ⟨Subgroup.derivedSeries H m, Subgroup.derivedSeries_normal H m,
      hmin m (Nat.lt_succ_self m), fun a ha b hb => ?_⟩
    have h := Subgroup.commutator_mem_commutator ha hb
    rw [← Subgroup.derivedSeries_succ, hn, Subgroup.mem_bot] at h
    exact commutatorElement_eq_one_iff_mul_comm.mp h

/-- A map `h` of `ZMod p` with `h (x + 1) = h x + c` is `x ↦ c * x + h 0`. -/
theorem eq_mul_add_of_add_one {h : ZMod p → ZMod p} {c : ZMod p}
    (hc : ∀ x, h (x + 1) = h x + c) (x : ZMod p) : h x = c * x + h 0 := by
  have hn : ∀ n : ℕ, h n = c * n + h 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hc, ih]; ring
  rw [← ZMod.natCast_zmod_val x]
  exact hn x.val

/-- **Galois' theorem, action form.** A faithful transitive action of a solvable group on `ZMod p`
is conjugate to an action by affine maps. -/
theorem exists_conj_isAffine (H : Type*) [Group H] [MulAction H (ZMod p)]
    [FaithfulSMul H (ZMod p)] [IsPretransitive H (ZMod p)] [Group.IsSolvable H] :
    ∃ τ : Equiv.Perm (ZMod p), ∀ g : H, IsAffine (τ * MulAction.toPerm g * τ⁻¹) := by
  classical
  -- `H` is nontrivial, since it moves `0` to `1`.
  have : Nontrivial H := by
    obtain ⟨g, hg⟩ := exists_smul_eq H (0 : ZMod p) 1
    refine ⟨⟨g, 1, fun h => ?_⟩⟩
    rw [h, one_smul] at hg
    exact zero_ne_one hg
  obtain ⟨A, hAn, hA, hAc⟩ := exists_normal_comm_ne_bot H
  -- `A` is transitive: the action of `H` is primitive, as `p` is prime.
  have : IsPreprimitive H (ZMod p) :=
    IsPreprimitive.of_prime_card (by rw [Nat.card_zmod]; exact hp.out)
  have hAtr : IsPretransitive A (ZMod p) := by
    apply IsQuasiPreprimitive.isPretransitive_of_normal
    intro hfix
    apply hA
    rw [eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    apply eq_of_smul_eq_smul (α := ZMod p)
    intro x
    have hx : x ∈ fixedPoints A (ZMod p) := by rw [hfix]; trivial
    have h1 := mem_fixedPoints.mp hx ⟨a, ha⟩
    rw [Subgroup.mk_smul] at h1
    rw [h1, one_smul]
  -- `A` acts freely, being abelian and transitive.
  have hfree : ∀ a ∈ A, ∀ x : ZMod p, a • x = x → a = 1 := by
    intro a ha x hax
    apply eq_of_smul_eq_smul (α := ZMod p)
    intro y
    obtain ⟨b, hb⟩ := exists_smul_eq A x y
    rw [Subgroup.smul_def] at hb
    rw [one_smul, ← hb, smul_smul, hAc a ha b b.2, mul_smul, hax]
  -- Hence `|A| = p`.
  have hcardA : Nat.card A = p := by
    have hbij : Function.Bijective (fun a : A => a • (0 : ZMod p)) := by
      refine ⟨fun a b hab => ?_, fun y => exists_smul_eq A 0 y⟩
      simp only [Subgroup.smul_def] at hab
      have h1 : ((b : H)⁻¹ * a) • (0 : ZMod p) = 0 := by
        rw [mul_smul, hab, inv_smul_smul]
      have h2 := hfree _ (A.mul_mem (A.inv_mem b.2) a.2) 0 h1
      apply Subtype.ext
      rw [inv_mul_eq_one] at h2
      exact h2.symm
    rw [Nat.card_eq_of_bijective _ hbij, Nat.card_zmod]
  -- Choose `σ ∈ A`, `σ ≠ 1`; it has order `p`.
  obtain ⟨σ, hσ⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hA
  set s : H := (σ : H) with hs
  have hsA : s ∈ A := σ.2
  have hords : orderOf s = p := by
    rw [hs, Subgroup.orderOf_coe]
    have hdvd : orderOf σ ∣ p := hcardA ▸ orderOf_dvd_natCard σ
    rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | h1
    · exact absurd (orderOf_eq_one_iff.mp h1) hσ
    · exact h1
  -- The map `φ k = s ^ k • 0` identifies `ZMod p` with the points.
  set φ : ZMod p → ZMod p := fun k => s ^ k.val • (0 : ZMod p) with hφ
  have hφ_succ : ∀ k, φ (k + 1) = s • φ k := by
    intro k
    simp only [hφ, smul_smul]
    rw [← pow_succ', ZMod.val_add, ZMod.val_one, ← pow_mod_orderOf s (k.val + 1), hords]
  have hpow_fix : ∀ d : ℕ, d < p → s ^ d • (0 : ZMod p) = 0 → d = 0 := by
    intro d hd h0
    have h1 : s ^ d = 1 := hfree _ (A.pow_mem hsA d) 0 h0
    have h2 : p ∣ d := hords ▸ orderOf_dvd_of_pow_eq_one h1
    exact Nat.eq_zero_of_dvd_of_lt h2 hd
  have hφ_inj : Function.Injective φ := by
    have key : ∀ i j : ZMod p, i.val ≤ j.val → φ i = φ j → i = j := by
      intro i j hij hφij
      simp only [hφ] at hφij
      obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
      rw [hd, pow_add, mul_smul] at hφij
      have h0 : s ^ d • (0 : ZMod p) = 0 := (smul_left_cancel _ hφij).symm
      have hdlt : d < p := by have := ZMod.val_lt j; omega
      have hd0 := hpow_fix d hdlt h0
      apply ZMod.val_injective
      omega
    intro i j hij
    rcases le_total i.val j.val with h | h
    · exact key i j h hij
    · exact (key j i h hij.symm).symm
  have hφ_bij : Function.Bijective φ := hφ_inj.bijective_of_finite
  set e : ZMod p ≃ ZMod p := Equiv.ofBijective φ hφ_bij with he
  have he_apply : ∀ x, e x = φ x := fun x => rfl
  have he_symm_φ : ∀ x, e.symm (φ x) = x := fun x => e.symm_apply_apply x
  have hφ_e_symm : ∀ y, φ (e.symm y) = y := fun y => e.apply_symm_apply y
  -- After conjugation by `e`, the elements of `A` are translations.
  have htrans : ∀ b ∈ A, ∀ x, e.symm (b • φ (x + 1)) = e.symm (b • φ x) + 1 := by
    intro b hb x
    have h1 := hφ_succ (e.symm (b • φ x))
    rw [hφ_e_symm] at h1
    rw [hφ_succ, smul_smul, hAc b hb s hsA, mul_smul, ← h1, he_symm_φ]
  refine ⟨e.symm, fun g => ?_⟩
  have happ : ∀ x, (e.symm * MulAction.toPerm g * e.symm⁻¹ : Equiv.Perm (ZMod p)) x =
      e.symm (g • φ x) := by
    intro x
    rw [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      MulAction.toPerm_apply, he_apply]
  -- `b = g s g⁻¹ ∈ A` gives `g (x + 1) = g x + c` after conjugation.
  set b : H := g * s * g⁻¹ with hb
  have hbA : b ∈ A := hAn.conj_mem s hsA g
  set c : ZMod p := e.symm (b • φ 0) with hc
  have hT : ∀ y, e.symm (b • φ y) = y + c := by
    intro y
    have := eq_mul_add_of_add_one (h := fun y => e.symm (b • φ y)) (c := 1)
      (fun y => htrans b hbA y) y
    simp only [one_mul] at this
    rw [this]
  have hstep : ∀ x, e.symm (g • φ (x + 1)) = e.symm (g • φ x) + c := by
    intro x
    have hgs : g * s = b * g := by rw [hb]; group
    have h1 := hT (e.symm (g • φ x))
    rw [hφ_e_symm] at h1
    rw [hφ_succ, smul_smul, hgs, mul_smul, h1]
  have haff := eq_mul_add_of_add_one (h := fun x => e.symm (g • φ x)) hstep
  refine ⟨c, e.symm (g • φ 0), ?_, fun x => by rw [happ]; exact haff x⟩
  intro hc0
  have h01 := hstep 0
  rw [hc0, add_zero, zero_add] at h01
  have h1 := hφ_inj (smul_left_cancel g (e.symm.injective h01))
  exact one_ne_zero h1

/-- **Galois' theorem.** Every transitive solvable subgroup of `Perm (ZMod p)` is conjugate into
`AGL₁(p)`. -/
theorem galoisPrimeDegree (p : ℕ) [Fact p.Prime] : GaloisPrimeDegree p := by
  intro G hsol htrans
  have := hsol
  have : IsPretransitive G (ZMod p) :=
    ⟨fun x y => by obtain ⟨g, hg, hgxy⟩ := htrans x y; exact ⟨⟨g, hg⟩, hgxy⟩⟩
  obtain ⟨τ, hτ⟩ := exists_conj_isAffine (p := p) G
  exact ⟨τ, fun g hg => hτ ⟨g, hg⟩⟩

/-- **Certificate of non-solvability**, with Galois' theorem as an argument. -/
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

/-- **Certificate of `A_p ≤ G`**, with Galois' theorem as an argument. -/
theorem certificate_alternating (hGal : GaloisPrimeDegree p) (hCFSG : PrimeDegreeDichotomy p)
    (G : Subgroup (Equiv.Perm (ZMod p))) (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y)
    {g : Equiv.Perm (ZMod p)} (hg : g ∈ G) (h2 : 2 ≤ fixCount g) (hle : fixCount g ≤ p - 1) :
    alternatingGroup (ZMod p) ≤ G :=
  (hCFSG G htrans).resolve_left (certificate_not_solvable hGal G htrans hg h2 hle)

/-- **Certificate of non-solvability.** A transitive subgroup of `Perm (ZMod p)` containing an
element with between `2` and `p - 1` fixed points is not solvable. -/
theorem certificate_not_solvable' (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) {g : Equiv.Perm (ZMod p)} (hg : g ∈ G)
    (h2 : 2 ≤ fixCount g) (hle : fixCount g ≤ p - 1) : ¬ Group.IsSolvable G :=
  certificate_not_solvable (galoisPrimeDegree p) G htrans hg h2 hle

/-- **Certificate of `A_p ≤ G`**, with the CFSG list for prime degree as the only hypothesis. -/
theorem certificate_alternating' (hCFSG : PrimeDegreeDichotomy p)
    (G : Subgroup (Equiv.Perm (ZMod p))) (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y)
    {g : Equiv.Perm (ZMod p)} (hg : g ∈ G) (h2 : 2 ≤ fixCount g) (hle : fixCount g ≤ p - 1) :
    alternatingGroup (ZMod p) ≤ G :=
  certificate_alternating (galoisPrimeDegree p) hCFSG G htrans hg h2 hle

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

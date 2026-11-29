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

/-- A faithful transitive action on `ZMod p` with a nontrivial abelian normal subgroup is conjugate
to an action by affine maps. -/
theorem exists_conj_isAffine_of_normal_comm (H : Type*) [Group H] [MulAction H (ZMod p)]
    [FaithfulSMul H (ZMod p)] [IsPretransitive H (ZMod p)] (A : Subgroup H) [hAn : A.Normal]
    (hA : A ≠ ⊥) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ∃ τ : Equiv.Perm (ZMod p), ∀ g : H, IsAffine (τ * MulAction.toPerm g * τ⁻¹) := by
  classical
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

/-- **Galois' theorem, action form.** A faithful transitive action of a solvable group on `ZMod p`
is conjugate to an action by affine maps. -/
theorem exists_conj_isAffine (H : Type*) [Group H] [MulAction H (ZMod p)]
    [FaithfulSMul H (ZMod p)] [IsPretransitive H (ZMod p)] [Group.IsSolvable H] :
    ∃ τ : Equiv.Perm (ZMod p), ∀ g : H, IsAffine (τ * MulAction.toPerm g * τ⁻¹) := by
  -- `H` is nontrivial, since it moves `0` to `1`.
  have : Nontrivial H := by
    obtain ⟨g, hg⟩ := exists_smul_eq H (0 : ZMod p) 1
    refine ⟨⟨g, 1, fun h => ?_⟩⟩
    rw [h, one_smul] at hg
    exact zero_ne_one hg
  obtain ⟨A, hAn, hA, hAc⟩ := exists_normal_comm_ne_bot H
  exact exists_conj_isAffine_of_normal_comm H A hA hAc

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

/-! ### Solvability and fixed points in prime degree, without Burnside or CFSG -/

theorem IsAffine.apply_sub {h : Equiv.Perm (ZMod p)} (hh : IsAffine h) (x y : ZMod p) :
    h x - h y = (h 1 - h 0) * (x - y) := by
  obtain ⟨a, b, _, hab⟩ := hh
  rw [hab, hab, hab, hab]
  ring

theorem IsAffine.slope_ne_zero {h : Equiv.Perm (ZMod p)} (hh : IsAffine h) : h 1 - h 0 ≠ 0 := by
  obtain ⟨a, b, ha, hab⟩ := hh
  rw [hab, hab]
  simpa using ha

/-- **Converse of Galois' theorem.** A subgroup of `Perm (ZMod p)` that is conjugate into
`AGL₁(p)` is solvable: the slope is a homomorphism to `(ZMod p)ˣ` whose kernel consists of
translations. -/
theorem isSolvable_of_conj_isAffine (G : Subgroup (Equiv.Perm (ZMod p)))
    (τ : Equiv.Perm (ZMod p)) (hG : ∀ g ∈ G, IsAffine (τ * g * τ⁻¹)) : Group.IsSolvable G := by
  classical
  obtain ⟨c, hc_def⟩ : ∃ c : G → Equiv.Perm (ZMod p), ∀ g, c g = τ * (g : Equiv.Perm (ZMod p)) * τ⁻¹ :=
    ⟨_, fun _ => rfl⟩
  have hc : ∀ g : G, IsAffine (c g) := fun g => hc_def g ▸ hG g g.2
  have hcmul : ∀ g g' : G, c (g * g') = c g * c g' := by
    intro g g'
    rw [hc_def, hc_def, hc_def, Subgroup.coe_mul]
    group
  have hslope : ∀ g g' : G, c (g * g') 1 - c (g * g') 0 = (c g 1 - c g 0) * (c g' 1 - c g' 0) := by
    intro g g'
    rw [hcmul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, (hc g).apply_sub]
  let slope : G →* (ZMod p)ˣ :=
    MonoidHom.mk' (fun g => Units.mk0 (c g 1 - c g 0) (hc g).slope_ne_zero) (by
      intro g g'
      ext
      simp only [Units.val_mul, Units.val_mk0]
      exact hslope g g')
  have hker : ∀ g ∈ slope.ker, ∀ x, c g x = x + c g 0 := by
    intro g hg x
    have h1 : c g 1 - c g 0 = 1 := by
      have := congrArg Units.val (MonoidHom.mem_ker.mp hg)
      simpa [slope] using this
    have := (hc g).apply_sub x 0
    rw [h1, one_mul, sub_zero] at this
    linear_combination this
  have hinj : ∀ g g' : G, c g = c g' → g = g' := by
    intro g g' h
    apply Subtype.ext
    rw [hc_def, hc_def] at h
    have h' := congrArg (fun k => τ⁻¹ * k * τ) h
    simpa [mul_assoc] using h'
  have hcomm : ∀ a b : slope.ker, a * b = b * a := by
    intro a b
    apply Subtype.ext
    apply hinj
    show c ((a : G) * b) = c ((b : G) * a)
    rw [hcmul, hcmul]
    ext x
    simp only [Equiv.Perm.mul_apply]
    have ha := hker _ a.2
    have hb := hker _ b.2
    rw [ha (c b x), hb x, hb (c a x), ha x]
    ring
  have : Group.IsSolvable slope.ker := Group.isSolvable_of_comm hcomm
  exact Group.isSolvable_of_ker_le_range slope.ker.subtype slope (by rw [Subgroup.range_subtype])

/-- **Galois' theorem, iff form.** A transitive subgroup of `Perm (ZMod p)` is solvable iff it is
conjugate into `AGL₁(p)`. -/
theorem isSolvable_iff_exists_conj_isAffine (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) :
    Group.IsSolvable G ↔ ∃ τ : Equiv.Perm (ZMod p), ∀ g ∈ G, IsAffine (τ * g * τ⁻¹) :=
  ⟨fun hsol => galoisPrimeDegree p G hsol htrans,
    fun ⟨τ, hτ⟩ => isSolvable_of_conj_isAffine G τ hτ⟩

theorem fixCount_le (g : Equiv.Perm (ZMod p)) : fixCount g ≤ p := by
  classical
  unfold fixCount
  calc Fintype.card {x : ZMod p // g x = x} ≤ Fintype.card (ZMod p) := Fintype.card_subtype_le _
    _ = p := ZMod.card p

theorem eq_one_of_fixCount_eq {g : Equiv.Perm (ZMod p)} (hg : fixCount g = p) : g = 1 := by
  classical
  ext x
  by_contra hx
  simp only [Equiv.Perm.one_apply] at hx
  have : fixCount g < p := by
    unfold fixCount
    calc Fintype.card {x : ZMod p // g x = x} < Fintype.card (ZMod p) := Fintype.card_subtype_lt hx
      _ = p := ZMod.card p
  omega

open scoped Classical in
/-- **Burnside's lemma** for a transitive subgroup of `Perm (ZMod p)`: `∑ g, fixCount g = |G|`. -/
theorem sum_fixCount_eq_card (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) :
    ∑ g : G, fixCount (g : Equiv.Perm (ZMod p)) = Fintype.card G := by
  classical
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (ZMod p)
  have h1 : Fintype.card (Quotient (orbitRel G (ZMod p))) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨Quotient.mk _ 0, fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      obtain ⟨g, hg, hgx⟩ := htrans 0 x
      exact ⟨⟨g, hg⟩, hgx⟩
  rw [h1, one_mul] at hB
  rw [← hB]
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold fixCount
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)

/-- **Certificates exist in non-solvable groups** (no Burnside theorem, no CFSG). If every
non-identity element of a transitive `G ≤ Perm (ZMod p)` fixes at most one point, then Burnside's
lemma shows that `G` has exactly `p - 1` fixed-point-free elements; with an element `σ` of order `p`
(Cauchy) these are the powers `σ ^ k`, so `⟨σ⟩` is normal and `G` is conjugate into `AGL₁(p)`.
Hence a non-solvable transitive `G` contains an element with between `2` and `p - 1` fixed
points. -/
theorem exists_mem_two_le_fixCount_of_not_isSolvable (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) (hns : ¬ Group.IsSolvable G) :
    ∃ g ∈ G, 2 ≤ fixCount g ∧ fixCount g ≤ p - 1 := by
  classical
  by_contra hcon
  push Not at hcon
  apply hns
  have hp2 := hp.out.two_le
  -- every non-identity element fixes at most one point
  have hfix1 : ∀ g ∈ G, g ≠ 1 → fixCount g ≤ 1 := by
    intro g hg hg1
    by_contra h
    have h2 := hcon g hg (by omega)
    exact hg1 (eq_one_of_fixCount_eq (le_antisymm (fixCount_le g) (by omega)))
  -- an element of order dividing `p` other than `1` is fixed-point-free
  have hfpf : ∀ g ∈ G, g ≠ 1 → g ^ p = 1 → fixCount g = 0 := by
    intro g hg hg1 hgp
    have hmod := Equiv.Perm.card_fixedPoints_modEq (f := ⇑g) (p := p) (n := 1)
      (by rw [pow_one, Equiv.Perm.iterate_eq_pow, hgp, Equiv.Perm.coe_one])
    have hcard : Fintype.card (Function.fixedPoints ⇑g) = fixCount g :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)
    rw [ZMod.card, hcard] at hmod
    have h1 := hfix1 g hg hg1
    have hm : fixCount g % p = p % p := hmod.symm
    rw [Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hm
    exact hm
  -- Burnside's lemma: exactly `p - 1` elements are fixed-point-free
  set F0 := (Finset.univ : Finset G).filter (fun g : G => fixCount (g : Equiv.Perm (ZMod p)) = 0)
    with hF0
  have hterm : ∀ g : G, fixCount (g : Equiv.Perm (ZMod p)) +
      (if fixCount (g : Equiv.Perm (ZMod p)) = 0 then 1 else 0) =
      1 + (if g = 1 then p - 1 else 0) := by
    intro g
    by_cases hg1 : g = 1
    · subst hg1
      simp only [OneMemClass.coe_one, fixCount_one]
      simp only [hp.out.ne_zero, ↓reduceIte]
      omega
    · have h1 := hfix1 g g.2 (fun h => hg1 (Subtype.ext h))
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h <;> simp [h, hg1]
  have hcount : Fintype.card G + F0.card = Fintype.card G + (p - 1) := by
    have e1 := Finset.sum_congr (rfl : (Finset.univ : Finset G) = _) (fun g _ => hterm g)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_fixCount_eq_card G htrans,
      ← Finset.card_filter, Finset.sum_ite_eq' Finset.univ (1 : G) (fun _ => p - 1)] at e1
    simpa using e1
  have hF0card : F0.card = p - 1 := by omega
  -- an element `σ` of order `p` (Cauchy)
  have hdvd : p ∣ Nat.card G := by
    have : IsPretransitive G (ZMod p) :=
      ⟨fun x y => by obtain ⟨g, hg, hgxy⟩ := htrans x y; exact ⟨⟨g, hg⟩, hgxy⟩⟩
    have h1 := (stabilizer G (0 : ZMod p)).index_dvd_card
    rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_zmod] at h1
    exact h1
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hσp : σ ^ p = 1 := by
    have h := pow_orderOf_eq_one σ
    rwa [hσ] at h
  -- the powers `σ ^ k`, `0 < k < p`, are exactly the fixed-point-free elements
  set S := (Finset.Ioo 0 p).image (fun k => σ ^ k) with hS
  have hSF : S ⊆ F0 := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    rw [Finset.mem_Ioo] at hk
    rw [hF0, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hne : σ ^ k ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    refine hfpf _ (σ ^ k).2 (fun h => hne (Subtype.ext h)) ?_
    rw [← Subgroup.coe_pow, ← pow_mul, mul_comm, pow_mul, hσp, one_pow, OneMemClass.coe_one]
  have hScard : S.card = p - 1 := by
    rw [hS, Finset.card_image_of_injOn, Nat.card_Ioo]
    · omega
    · intro i hi j hj hij
      apply pow_injOn_Iio_orderOf (x := σ) _ _ hij
      · simp only [Finset.coe_Ioo, Set.mem_Ioo] at hi
        rw [Set.mem_Iio, hσ]; exact hi.2
      · simp only [Finset.coe_Ioo, Set.mem_Ioo] at hj
        rw [Set.mem_Iio, hσ]; exact hj.2
  have hSeq : S = F0 := Finset.eq_of_subset_of_card_le hSF (by omega)
  -- so `⟨σ⟩` is normal
  have hconj : ∀ g : G, g * σ * g⁻¹ ∈ Subgroup.zpowers σ := by
    intro g
    have hmem : g * σ * g⁻¹ ∈ F0 := by
      rw [hF0, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have : ((g * σ * g⁻¹ : G) : Equiv.Perm (ZMod p)) =
          (g : Equiv.Perm (ZMod p)) * σ * (g : Equiv.Perm (ZMod p))⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [this, fixCount_conj]
      exact Finset.mem_filter.mp (hSF (Finset.mem_image.mpr ⟨1, by
        rw [Finset.mem_Ioo]; omega, pow_one σ⟩)) |>.2
    rw [← hSeq] at hmem
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    rw [← hk]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) k
  have hAn : (Subgroup.zpowers σ).Normal := by
    refine ⟨fun n hn g => ?_⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    rw [← conj_zpow]
    exact Subgroup.zpow_mem _ (hconj g) m
  have hA : Subgroup.zpowers σ ≠ ⊥ := by
    intro h
    have : σ ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_zpowers σ
    rw [Subgroup.mem_bot] at this
    rw [this, orderOf_one] at hσ
    omega
  have hAc : ∀ a ∈ Subgroup.zpowers σ, ∀ b ∈ Subgroup.zpowers σ, a * b = b * a := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact zpow_mul_comm σ i j
  have : IsPretransitive G (ZMod p) :=
    ⟨fun x y => by obtain ⟨g, hg, hgxy⟩ := htrans x y; exact ⟨⟨g, hg⟩, hgxy⟩⟩
  obtain ⟨τ, hτ⟩ := exists_conj_isAffine_of_normal_comm (p := p) G (Subgroup.zpowers σ) hA hAc
  exact isSolvable_of_conj_isAffine G τ (fun g hg => hτ ⟨g, hg⟩)

/-! ### Theorem C2(3): the average of the moment function -/

open scoped Classical in
/-- The fixed `k`-tuples of distinct points of `g` are the `k`-tuples of distinct fixed points. -/
theorem card_fixedBy_embedding (G : Subgroup (Equiv.Perm (ZMod p))) (g : G) (k : ℕ) :
    Fintype.card (fixedBy (Fin k ↪ ZMod p) g) =
      (fixCount (g : Equiv.Perm (ZMod p))).descFactorial k := by
  have hfix : ∀ e : Fin k ↪ ZMod p, e ∈ fixedBy (Fin k ↪ ZMod p) g ↔
      ∀ i, (g : Equiv.Perm (ZMod p)) (e i) = e i := by
    intro e
    rw [mem_fixedBy]
    constructor
    · intro h i
      exact congrArg (fun f : Fin k ↪ ZMod p => f i) h
    · intro h
      ext i
      exact h i
  let e : fixedBy (Fin k ↪ ZMod p) g ≃ (Fin k ↪ {x : ZMod p // (g : Equiv.Perm (ZMod p)) x = x}) :=
    { toFun := fun f => ⟨fun i => ⟨f.1 i, (hfix f.1).mp f.2 i⟩,
        fun i j hij => f.1.injective (congrArg Subtype.val hij)⟩
      invFun := fun f => ⟨f.trans (Function.Embedding.subtype _),
        (hfix _).mpr fun i => (f i).2⟩
      left_inv := fun f => by ext; rfl
      right_inv := fun f => by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]
  rfl

theorem phi_eq_descFactorial (c n : ℕ) :
    (c : ℤ) * (c - 1) * (n - c) = (n - 2) * (c.descFactorial 2 : ℤ) - (c.descFactorial 3 : ℤ) := by
  rcases c with _ | _ | _ | c
  · simp
  · simp
  · simp [Nat.descFactorial]
    ring
  · simp only [Nat.descFactorial, Nat.cast_mul, Nat.cast_one, Nat.cast_add]
    push_cast
    ring

open scoped Classical in
/-- **The moment identity** behind Theorem C2(3): `∑_{g ∈ G} φ(fix g) = |G| ((p - 2) o₂ - o₃)`,
with `φ(c) = c (c - 1) (p - c)` and `o_k` the number of orbits on `k`-tuples of distinct points. -/
theorem sum_phi_fixCount (G : Subgroup (Equiv.Perm (ZMod p))) :
    ∑ g : G, ((fixCount (g : Equiv.Perm (ZMod p)) : ℤ) * (fixCount (g : Equiv.Perm (ZMod p)) - 1) *
        (p - fixCount (g : Equiv.Perm (ZMod p)))) =
      Fintype.card G * ((p - 2) * Fintype.card (Quotient (orbitRel G (Fin 2 ↪ ZMod p))) -
        Fintype.card (Quotient (orbitRel G (Fin 3 ↪ ZMod p)))) := by
  have h2 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin 2 ↪ ZMod p)
  have h3 := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin 3 ↪ ZMod p)
  have h2' : ∑ g : G, ((fixCount (g : Equiv.Perm (ZMod p))).descFactorial 2 : ℤ) =
      (Fintype.card (Quotient (orbitRel G (Fin 2 ↪ ZMod p))) * Fintype.card G : ℕ) := by
    rw [← h2]
    push_cast
    exact Finset.sum_congr rfl fun g _ => by rw [card_fixedBy_embedding]
  have h3' : ∑ g : G, ((fixCount (g : Equiv.Perm (ZMod p))).descFactorial 3 : ℤ) =
      (Fintype.card (Quotient (orbitRel G (Fin 3 ↪ ZMod p))) * Fintype.card G : ℕ) := by
    rw [← h3]
    push_cast
    exact Finset.sum_congr rfl fun g _ => by rw [card_fixedBy_embedding]
  rw [Finset.sum_congr rfl fun g _ => phi_eq_descFactorial _ p, Finset.sum_sub_distrib,
    ← Finset.mul_sum, h2', h3']
  push_cast
  ring

open scoped Classical in
/-- **Theorem C2(3), group-theoretic part** (no Burnside theorem, no CFSG). For a non-solvable
transitive `G ≤ Perm (ZMod p)`, the average of `φ(c) = c (c - 1) (p - c)` over `G`, which is
`(p - 2) o₂ - o₃`, is at least `1`. -/
theorem one_le_moment_of_not_isSolvable (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) (hns : ¬ Group.IsSolvable G) :
    1 ≤ (p - 2 : ℤ) * Fintype.card (Quotient (orbitRel G (Fin 2 ↪ ZMod p))) -
      Fintype.card (Quotient (orbitRel G (Fin 3 ↪ ZMod p))) := by
  obtain ⟨g₀, hg₀, h2, hle⟩ := exists_mem_two_le_fixCount_of_not_isSolvable G htrans hns
  have hnonneg : ∀ g : G, 0 ≤ ((fixCount (g : Equiv.Perm (ZMod p)) : ℤ) *
      (fixCount (g : Equiv.Perm (ZMod p)) - 1) * (p - fixCount (g : Equiv.Perm (ZMod p)))) :=
    fun g => (phi_nonneg_and_pos_iff _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast fixCount_le (g : Equiv.Perm (ZMod p)))).1
  have hpos : 0 < ((fixCount g₀ : ℤ) * (fixCount g₀ - 1) * (p - fixCount g₀)) := by
    have hp1 := hp.out.one_lt
    refine ((phi_nonneg_and_pos_iff _ _ (Nat.cast_nonneg _)
      (by exact_mod_cast fixCount_le g₀)).2).2 ⟨by exact_mod_cast h2, ?_⟩
    have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by push_cast [Nat.cast_sub hp1.le]; ring
    rw [← this]
    exact_mod_cast hle
  have hsum := sum_phi_fixCount G
  have hle' := Finset.single_le_sum (fun g _ => hnonneg g) (Finset.mem_univ (⟨g₀, hg₀⟩ : G))
  have hcardpos : (0 : ℤ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hprod : 0 < (Fintype.card G : ℤ) *
      ((p - 2) * Fintype.card (Quotient (orbitRel G (Fin 2 ↪ ZMod p))) -
        Fintype.card (Quotient (orbitRel G (Fin 3 ↪ ZMod p)))) := by
    rw [← hsum]
    exact lt_of_lt_of_le hpos hle'
  have := pos_of_mul_pos_right hprod hcardpos.le
  omega

/-! ### CFSG-free certificates of `G = S_p` and `A_p ≤ G` (Jordan) -/

/-- A transitive subgroup of `Perm (ZMod p)` is primitive. -/
theorem isPreprimitive_of_transitive (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) : IsPreprimitive G (ZMod p) := by
  have : IsPretransitive G (ZMod p) :=
    ⟨fun x y => by obtain ⟨g, hg, hgxy⟩ := htrans x y; exact ⟨⟨g, hg⟩, hgxy⟩⟩
  exact IsPreprimitive.of_prime_card (by rw [Nat.card_zmod]; exact hp.out)

/-- **Certificate of `G = S_p`** (Jordan, no CFSG): a power of an element of `G` is a
transposition. For a Frobenius element this holds when `f mod q` has exactly one irreducible factor
of even degree, and that degree is `2`. -/
theorem eq_top_of_pow_isSwap (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) {g : Equiv.Perm (ZMod p)} (hg : g ∈ G) {m : ℕ}
    (hm : (g ^ m).IsSwap) : G = ⊤ :=
  Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem (isPreprimitive_of_transitive G htrans)
    _ hm (G.pow_mem hg m)

/-- **Certificate of `A_p ≤ G`** (Jordan, no CFSG): a power of an element of `G` is a 3-cycle.
For a Frobenius element this holds when `f mod q` has exactly one irreducible factor of degree
divisible by `3`, and that degree is `3`. -/
theorem alternatingGroup_le_of_pow_isThreeCycle (G : Subgroup (Equiv.Perm (ZMod p)))
    (htrans : ∀ x y : ZMod p, ∃ g ∈ G, g x = y) {g : Equiv.Perm (ZMod p)} (hg : g ∈ G) {m : ℕ}
    (hm : (g ^ m).IsThreeCycle) : alternatingGroup (ZMod p) ≤ G :=
  Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_transitive G htrans) hm (G.pow_mem hg m)

end GaloisGroups
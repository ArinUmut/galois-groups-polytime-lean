import Mathlib.Tactic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.OrderOfElement

/-!
# Labelled Galois groups, label transfer and element-order bounds

This file formalizes the pure-mathematical core of `sec_prelim.tex`
(`def:galab`, `lem:galab-indep`, `lem:fp-labels`) and of `app_transfer.tex`
(`eq:transport`, `lem:order-bounds`) of the primitive Galois group paper.

## Labelled Galois groups

For a finite set `Ω`, a group `G ≤ Equiv.Perm Ω` and a labelling
`l : Ω ≃ Fin n`, the *labelled Galois group* is the subgroup

`galLab G l = l G l⁻¹ ≤ Equiv.Perm (Fin n)`

(`def:galab`). It is a genuine subgroup of `Equiv.Perm (Fin n)`, not a
conjugacy class. Two labellings that differ by an element of `G` give the same
subgroup (`lem:galab-indep`), and any two labellings `lC`, `lp` are related by

`galLab G lp = ρ (galLab G lC) ρ⁻¹`, `ρ = lp ∘ lC⁻¹`

(`eq:transport`). The associated `ρ` obeys `ρ_{ι∘σ} = ρ_ι ∘ σ̄` for `σ ∈ G`,
where `σ̄` is `σ` in the `lC` labels. Transport also preserves stabilizers and
semi-invariant functions verbatim, with the character conjugated back to `G`.

## Element-order bounds

`lem:order-bounds` (a) is the elementary estimate `l ^ 3 ≤ 3 ^ l`, from which
`g(k) ^ 3 ≤ 3 ^ k` for Landau's function `g(k) = max_{π ∈ S_k} ord π`; this is
the exact integer form of `g(k) ≤ 3^{k/3}`. The same estimate gives the
arithmetic heart of (b): a cycle of length `L` contributes at most
`L * m ^ β ≤ m ^ (β * L)` to the order of an element of `H ≀ S_l` when every
element of `H` has order at most `m ^ β`, so the whole product is at most
`m ^ (β * l)`. For affine groups (c) we record the numerical inequality
`(p * (p ^ d - 1)) ^ 2 ≤ (p ^ d) ^ 3` (`d ≥ 2`) behind the bound `n^{3/2}`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

/-! ## 1. Conjugating permutations by a bijection -/

section ConjPerm

/-- Conjugation of permutations by a bijection `e : α ≃ β`:
`conjPerm e σ = e σ e⁻¹`. It is a multiplicative equivalence. -/
def conjPerm {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toFun σ := e.symm.trans (σ.trans e)
  invFun τ := e.trans (τ.trans e.symm)
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ τ := by ext x; simp [Equiv.Perm.mul_apply]

theorem conjPerm_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) :
    conjPerm e σ = e.symm.trans (σ.trans e) := rfl

/-- Pointwise form `conjPerm e σ (e x) = e (σ x)`. -/
theorem conjPerm_apply_apply {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    conjPerm e σ (e x) = e (σ x) := by
  simp [conjPerm_apply, Equiv.trans_apply]

/-- `conjPerm` turns conjugation by an element of `G` into conjugation inside `G`. -/
theorem conjPerm_trans {α β : Type*} (l : α ≃ β) (σ τ : Equiv.Perm α) :
    conjPerm (σ.trans l) τ = conjPerm l (σ * τ * σ⁻¹) := by
  ext x
  simp [conjPerm_apply, Equiv.trans_apply, Equiv.Perm.mul_apply]

/-- `conjPerm` composes: `conjPerm (e.trans f) = conjPerm f ∘ conjPerm e`. -/
theorem conjPerm_trans_apply {α β γ : Type*} (e : α ≃ β) (f : β ≃ γ)
    (σ : Equiv.Perm α) :
    conjPerm (e.trans f) σ = conjPerm f (conjPerm e σ) := by
  ext x
  simp [conjPerm_apply, Equiv.trans_apply]

theorem conjPerm_refl {α : Type*} (σ : Equiv.Perm α) :
    conjPerm (Equiv.refl α) σ = σ := by
  ext x; simp [conjPerm_apply]

theorem conjPerm_symm_apply_conjPerm {α β : Type*} (l : α ≃ β) (σ : Equiv.Perm α) :
    conjPerm l.symm (conjPerm l σ) = σ := by
  ext x
  simp [conjPerm_apply, Equiv.trans_apply]

theorem conjPerm_apply_symm_apply {α β : Type*} (l : α ≃ β) (τ : Equiv.Perm β) :
    conjPerm l (conjPerm l.symm τ) = τ := by
  ext x
  simp [conjPerm_apply, Equiv.trans_apply]

end ConjPerm

/-! ## 2. The labelled Galois group -/

section Labelled

variable {Ω : Type*} {n : ℕ}

/-- The labelled Galois group `GalLab(G, l) = l G l⁻¹ ≤ Equiv.Perm (Fin n)`
(`def:galab`): the subgroup of the symmetric group on the labels obtained by
conjugating `G` by the labelling. -/
def galLab (G : Subgroup (Equiv.Perm Ω)) (l : Ω ≃ Fin n) :
    Subgroup (Equiv.Perm (Fin n)) :=
  G.map (conjPerm l).toMonoidHom

theorem mem_galLab {G : Subgroup (Equiv.Perm Ω)} {l : Ω ≃ Fin n}
    {τ : Equiv.Perm (Fin n)} :
    τ ∈ galLab G l ↔ ∃ σ ∈ G, conjPerm l σ = τ := by
  simp [galLab, Subgroup.mem_map]

/-- Literal form of `def:galab`: the labelled group is a subgroup of
`Equiv.Perm (Fin n)`, acting on the label set `Fin n`. -/
theorem galLab_le_perm (G : Subgroup (Equiv.Perm Ω)) (l : Ω ≃ Fin n) :
    galLab G l ≤ (⊤ : Subgroup (Equiv.Perm (Fin n))) :=
  le_top

/-- An element of the labelled group acts on labels by
`τ i = l (σ (l⁻¹ i))` for some `σ ∈ G`. -/
theorem galLab_apply {G : Subgroup (Equiv.Perm Ω)} {l : Ω ≃ Fin n}
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ galLab G l) (i : Fin n) :
    ∃ σ ∈ G, τ i = l (σ (l.symm i)) := by
  obtain ⟨σ, hσ, rfl⟩ := mem_galLab.1 hτ
  exact ⟨σ, hσ, by simp [conjPerm_apply, Equiv.trans_apply]⟩

/-- `lem:galab-indep`: the labelled Galois group depends on the labelling only
through `G`. If `l' = σ ∘ l` with `σ ∈ G` then `l' G l'⁻¹ = l G l⁻¹`. -/
theorem galLab_indep {G : Subgroup (Equiv.Perm Ω)} {l : Ω ≃ Fin n}
    {σ : Equiv.Perm Ω} (hσ : σ ∈ G) :
    galLab G (σ.trans l) = galLab G l := by
  apply Subgroup.ext
  intro τ
  rw [mem_galLab, mem_galLab]
  constructor
  · rintro ⟨σ₀, h₀, h⟩
    rw [conjPerm_trans] at h
    exact ⟨σ * σ₀ * σ⁻¹, G.mul_mem (G.mul_mem hσ h₀) (G.inv_mem hσ), h⟩
  · rintro ⟨σ₁, h₁, h⟩
    refine ⟨σ⁻¹ * σ₁ * σ, G.mul_mem (G.mul_mem (G.inv_mem hσ) h₁) hσ, ?_⟩
    rw [conjPerm_trans]
    have : σ * (σ⁻¹ * σ₁ * σ) * σ⁻¹ = σ₁ := by group
    rw [this, h]

/-- The multiplicative equivalence `GalLab(G, l) ≃* G` realising the labelled
group as a literal copy of `G`. -/
def galLabEquiv (G : Subgroup (Equiv.Perm Ω)) (l : Ω ≃ Fin n) :
    galLab G l ≃* G where
  toFun τ :=
    ⟨conjPerm l.symm (τ : Equiv.Perm (Fin n)), by
      obtain ⟨σ, hσ, h⟩ := mem_galLab.1 τ.2
      have h' : conjPerm l.symm (τ : Equiv.Perm (Fin n)) = σ := by
        rw [← h, conjPerm_symm_apply_conjPerm]
      rwa [h']⟩
  invFun σ :=
    ⟨conjPerm l (σ : Equiv.Perm Ω), mem_galLab.2 ⟨σ, σ.2, rfl⟩⟩
  left_inv τ := by
    apply Subtype.ext
    exact conjPerm_apply_symm_apply l (τ : Equiv.Perm (Fin n))
  right_inv σ := by
    apply Subtype.ext
    exact conjPerm_symm_apply_conjPerm l (σ : Equiv.Perm Ω)
  map_mul' τ υ := by
    apply Subtype.ext
    exact map_mul (conjPerm l.symm) (τ : Equiv.Perm (Fin n)) (υ : Equiv.Perm (Fin n))

@[simp]
theorem galLabEquiv_apply (G : Subgroup (Equiv.Perm Ω)) (l : Ω ≃ Fin n)
    (τ : galLab G l) :
    ((galLabEquiv G l τ : G) : Equiv.Perm Ω) = conjPerm l.symm (τ : Equiv.Perm (Fin n)) :=
  rfl

/-- `eq:transport` (first identity): for any two labellings `lC`, `lp`,
`GalLab(G, lp) = ρ GalLab(G, lC) ρ⁻¹` with `ρ = lp ∘ lC⁻¹`. This is an exact
equality of subgroups of `Equiv.Perm (Fin n)`, not merely conjugacy. -/
theorem galLab_transport (G : Subgroup (Equiv.Perm Ω)) (lC lp : Ω ≃ Fin n) :
    galLab G lp = (galLab G lC).map (conjPerm (lC.symm.trans lp)).toMonoidHom := by
  have hlp : lp = lC.trans (lC.symm.trans lp) := by
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  conv_lhs => rw [hlp]
  apply Subgroup.ext
  intro τ
  rw [mem_galLab, Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, h⟩
    refine ⟨conjPerm lC σ, mem_galLab.2 ⟨σ, hσ, rfl⟩, ?_⟩
    exact (conjPerm_trans_apply lC (lC.symm.trans lp) σ).symm.trans h
  · rintro ⟨τ₀, ⟨σ, hσ, rfl⟩, h⟩
    refine ⟨σ, hσ, ?_⟩
    exact (conjPerm_trans_apply lC (lC.symm.trans lp) σ).trans h

/-- `eq:transport` (second identity): the transport permutation changes by
`ρ_{ι∘σ} = ρ_ι ∘ σ̄` when the embedding is precomposed with `σ ∈ G`, where
`σ̄ = lC σ lC⁻¹` is `σ` in the complex labels. -/
theorem rho_transport (lC lp : Ω ≃ Fin n) (σ : Equiv.Perm Ω) :
    lC.symm.trans (σ.trans lp) = (lC.symm.trans lp) * conjPerm lC σ := by
  ext x
  simp [Equiv.trans_apply, Equiv.Perm.mul_apply, conjPerm_apply]

/-- Stabilizer transfer: the stabilizer of the label `l x` in `GalLab(G, l)`
corresponds to the stabilizer of `x` in `G` under the labelling equivalence. -/
theorem mem_stabilizer_galLab {G : Subgroup (Equiv.Perm Ω)} {l : Ω ≃ Fin n} {x : Ω}
    {τ : galLab G l} :
    τ ∈ MulAction.stabilizer (galLab G l) (l x) ↔
      (galLabEquiv G l τ : G) ∈ MulAction.stabilizer G x := by
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
  change τ.val (l x) = l x ↔
    ((galLabEquiv G l τ : G) : Equiv.Perm Ω) x = x
  rw [galLabEquiv_apply]
  have h3 : conjPerm l.symm (τ : Equiv.Perm (Fin n)) x = l.symm (τ.val (l x)) := by
    have := conjPerm_apply_apply l.symm (τ : Equiv.Perm (Fin n)) (l x)
    simpa using this
  rw [h3]
  constructor
  · intro hx
    rw [hx]
    simp
  · intro hx
    have := congrArg l hx
    simpa using this

end Labelled

/-! ## 3. Semi-invariant transfer -/

section SemiInvariant

variable {Ω : Type*} {n : ℕ} {M : Type*} [Monoid M]

/-- `F : Ω → M` is semi-invariant for `G` with character `θ` if
`F (σ x) = θ σ • F x` for all `σ ∈ G`. This is the transformation law
`(u · F_θ)(X) = θ(det u) F_θ(X)` of the Mellin section, in the form used for
label transport. -/
def IsSemiInvariant (G : Subgroup (Equiv.Perm Ω)) (θ : G →* Mˣ) (F : Ω → M) : Prop :=
  ∀ (σ : G) (x : Ω), F (((σ : G) : Equiv.Perm Ω) x) = ((θ σ : Mˣ) : M) * F x

/-- The character of `GalLab(G, l)` obtained by conjugating `θ` back to `G`.
It is literally `θ ∘ (l⁻¹ · l)`. -/
def transferChar {G : Subgroup (Equiv.Perm Ω)} (θ : G →* Mˣ) (l : Ω ≃ Fin n) :
    galLab G l →* Mˣ :=
  θ.comp (galLabEquiv G l).toMonoidHom

/-- Verbatim semi-invariant transfer: a semi-invariant on `Ω` with character
`θ` becomes a semi-invariant on the labels `Fin n` with the transported
character, under `F' y = F (l⁻¹ y)`. -/
theorem isSemiInvariant_transfer {G : Subgroup (Equiv.Perm Ω)} {θ : G →* Mˣ}
    {F : Ω → M} (hF : IsSemiInvariant G θ F) (l : Ω ≃ Fin n) :
    IsSemiInvariant (galLab G l) (transferChar θ l) (fun y : Fin n => F (l.symm y)) := by
  intro τ y
  have h := hF (galLabEquiv G l τ) (l.symm y)
  have hx : ((galLabEquiv G l τ : G) : Equiv.Perm Ω) (l.symm y) = l.symm (τ.val y) := by
    rw [galLabEquiv_apply]
    have := conjPerm_apply_apply l.symm (τ : Equiv.Perm (Fin n)) y
    simpa using this
  rw [hx] at h
  simpa [transferChar] using h

end SemiInvariant

/-! ## 4. Element-order bounds -/

section OrderBounds

/-- `lem:order-bounds` (a), first estimate: `l ^ 3 ≤ 3 ^ l`. -/
theorem pow_three_le (l : ℕ) : l ^ 3 ≤ 3 ^ l := by
  rcases lt_or_ge l 3 with hl | hl
  · interval_cases l <;> norm_num
  · induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : (k + 1) ^ 3 ≤ 3 * k ^ 3 := by
        have hk' : (3 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        have hfac : 3 * (k : ℤ) ^ 3 - ((k : ℤ) + 1) ^ 3 =
            ((k : ℤ) - 3) * (2 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 6) + 17 := by ring
        have hnonneg : 0 ≤ ((k : ℤ) - 3) * (2 * (k : ℤ) ^ 2 + 3 * (k : ℤ) + 6) :=
          mul_nonneg (by linarith) (by positivity)
        have : ((k : ℤ) + 1) ^ 3 ≤ 3 * (k : ℤ) ^ 3 := by linarith
        exact_mod_cast this
      have h2 : 3 * k ^ 3 ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
      calc (k + 1) ^ 3 ≤ 3 * k ^ 3 := h1
        _ ≤ 3 * 3 ^ k := h2
        _ = 3 ^ (k + 1) := by ring

/-- For `l ≥ 1`, `l ≤ 3 ^ (l - 1)`. This is the form in which the length of a
cycle enters the order of a wreath-product element (`lem:order-bounds` (b)). -/
theorem le_three_pow_sub_one (l : ℕ) (hl : 1 ≤ l) : l ≤ 3 ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k + 1 ≤ 3 * k := by omega
    have h2 : 3 * k ≤ 3 * 3 ^ (k - 1) := Nat.mul_le_mul_left 3 ih
    calc k + 1 ≤ 3 * k := h1
      _ ≤ 3 * 3 ^ (k - 1) := h2
      _ = 3 ^ ((k + 1) - 1) := by
          rw [Nat.succ_sub_one]
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring

/-- If every entry of a multiset of positive naturals satisfies
`a ^ 3 ≤ 3 ^ a`, then the cube of its lcm is at most `3 ^ (sum)`. This is the
crux of Landau's bound `g(k) ≤ 3^{k/3}`. -/
theorem lcm_cubed_le_three_sum (s : Multiset ℕ) (hpos : ∀ a ∈ s, 0 < a) :
    s.lcm ^ 3 ≤ 3 ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, 0 < b := fun b hb => hpos b (Multiset.mem_cons_of_mem hb)
    have ihs := ih hs
    have hlcm : 0 < s.lcm := by
      rw [Nat.pos_iff_ne_zero, Multiset.lcm_ne_zero_iff]
      intro h0
      exact (Nat.lt_irrefl 0) (hs 0 h0)
    have hdiv : (a ::ₘ s).lcm ∣ a * s.lcm := by
      refine Multiset.lcm_dvd.2 ?_
      intro b hb
      rw [Multiset.mem_cons] at hb
      obtain hb | hb := hb
      · rw [hb]; exact dvd_mul_right a s.lcm
      · exact (Multiset.dvd_lcm hb).trans (dvd_mul_left s.lcm a)
    have hle : (a ::ₘ s).lcm ≤ a * s.lcm :=
      Nat.le_of_dvd (Nat.mul_pos ha hlcm) hdiv
    calc (a ::ₘ s).lcm ^ 3 ≤ (a * s.lcm) ^ 3 := Nat.pow_le_pow_left hle 3
      _ = a ^ 3 * s.lcm ^ 3 := by ring
      _ ≤ 3 ^ a * 3 ^ s.sum := Nat.mul_le_mul (pow_three_le a) ihs
      _ = 3 ^ (a + s.sum) := (Nat.pow_add 3 a s.sum).symm
      _ = 3 ^ (a ::ₘ s).sum := by rw [Multiset.sum_cons]

/-- `lem:order-bounds` (a), second estimate, exact integer form: the cube of
the order of a permutation of `Fin k` is at most `3 ^ k`. Equivalently every
element order is at most `3 ^ (k / 3)`. -/
theorem orderOf_perm_cubed_le {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    orderOf σ ^ 3 ≤ 3 ^ k := by
  rw [← Equiv.Perm.lcm_cycleType]
  have hpos : ∀ a ∈ σ.cycleType, 0 < a :=
    fun a ha => (Equiv.Perm.one_lt_of_mem_cycleType ha).pos
  have hsum : σ.cycleType.sum ≤ k := by
    calc σ.cycleType.sum = σ.support.card := Equiv.Perm.sum_cycleType σ
      _ ≤ Fintype.card (Fin k) := σ.support.card_le_univ
      _ = k := Fintype.card_fin k
  exact (lcm_cubed_le_three_sum σ.cycleType hpos).trans
    (Nat.pow_le_pow_right (by norm_num) hsum)

/-- Landau's function `g(k) = max {ord π : π ∈ S_k}`. -/
noncomputable def landau (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).sup' ⟨1, Finset.mem_univ 1⟩ orderOf

/-- `lem:order-bounds` (a): `g(k) ^ 3 ≤ 3 ^ k`, the exact integer form of
`g(k) ≤ 3^{k/3}`. -/
theorem landau_cubed_le (k : ℕ) : landau k ^ 3 ≤ 3 ^ k := by
  let H : (Finset.univ : Finset (Equiv.Perm (Fin k))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  have hcomp : (Finset.univ : Finset (Equiv.Perm (Fin k))).sup' H orderOf ^ 3 =
      (Finset.univ : Finset (Equiv.Perm (Fin k))).sup' H (fun σ => orderOf σ ^ 3) :=
    Finset.apply_sup'_eq_sup'_comp H (f := orderOf) (g := fun x : ℕ => x ^ 3)
      (fun x y => by
        rcases le_total x y with h | h
        · rw [sup_eq_right.mpr h, sup_eq_right.mpr (Nat.pow_le_pow_left h 3)]
        · rw [sup_eq_left.mpr h, sup_eq_left.mpr (Nat.pow_le_pow_left h 3)])
  calc landau k ^ 3
      = (Finset.univ : Finset (Equiv.Perm (Fin k))).sup' H (fun σ => orderOf σ ^ 3) := by
        rw [landau]; exact hcomp
    _ ≤ 3 ^ k := (Finset.sup'_le_iff H _).2 (fun σ _ => orderOf_perm_cubed_le σ)

/-- `lem:order-bounds` (b), arithmetic heart. If `L j` are the cycle lengths of
the image in `S_l` (so `∑ L j ≤ l`) and every element of the base group has
order at most `m ^ β`, then the order of the wreath product element, which
divides `∏ j, L j * m ^ β`, is at most `m ^ (β * l)`. -/
theorem prod_cycle_mul_le {ι : Type*} (s : Finset ι) (L : ι → ℕ) {m β l : ℕ}
    (hm : 3 ≤ m) (hβ : 1 ≤ β) (hL : ∀ j ∈ s, 1 ≤ L j)
    (hsum : ∑ j ∈ s, L j ≤ l) :
    ∏ j ∈ s, (L j * m ^ β) ≤ m ^ (β * l) := by
  have hmβ : 3 ≤ m ^ β := by
    have h1 : m ^ 1 ≤ m ^ β := Nat.pow_le_pow_right (by omega) hβ
    have h2 : m ≤ m ^ 1 := by simp
    omega
  calc ∏ j ∈ s, (L j * m ^ β)
      ≤ ∏ j ∈ s, m ^ (β * L j) := by
        apply Finset.prod_le_prod
        intro j hj
        have hLj := hL j hj
        have h1 : L j ≤ 3 ^ (L j - 1) := le_three_pow_sub_one (L j) hLj
        have h2 : 3 ^ (L j - 1) ≤ m ^ (β * (L j - 1)) := by
          have h := Nat.pow_le_pow_left hmβ (L j - 1)
          rwa [← pow_mul] at h
        have h3 : m ^ (β * (L j - 1)) * m ^ β = m ^ (β * L j) := by
          rw [← Nat.pow_add]
          have h1 : β * (L j - 1) = β * L j - β := by rw [Nat.mul_sub, mul_one]
          have h2 : β ≤ β * L j := by
            calc β = β * 1 := (mul_one β).symm
              _ ≤ β * L j := Nat.mul_le_mul_left β hLj
          rw [h1, Nat.sub_add_cancel h2]
        calc L j * m ^ β ≤ 3 ^ (L j - 1) * m ^ β := Nat.mul_le_mul_right _ h1
          _ ≤ m ^ (β * (L j - 1)) * m ^ β := Nat.mul_le_mul_right _ h2
          _ = m ^ (β * L j) := h3
    _ = m ^ (β * ∑ j ∈ s, L j) := by
        rw [Finset.prod_pow_eq_pow_sum]
        congr 1
        rw [Finset.mul_sum]
    _ ≤ m ^ (β * l) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left β hsum)

/-- `lem:order-bounds` (c), affine case, numerical inequality: an element
`(v, A)` of `AGL_d(p)` has order at most `p * (p ^ d - 1)`, and for `d ≥ 2`
this is at most `n ^ (3/2)` with `n = p ^ d`, i.e.
`(p * (p ^ d - 1)) ^ 2 ≤ (p ^ d) ^ 3`. -/
theorem affine_order_sq_le {p d : ℕ} (hp : 1 ≤ p) (hd : 2 ≤ d) :
    (p * (p ^ d - 1)) ^ 2 ≤ (p ^ d) ^ 3 := by
  have h1 : p * (p ^ d - 1) ≤ p ^ (d + 1) := by
    calc p * (p ^ d - 1) ≤ p * p ^ d := Nat.mul_le_mul_left p (Nat.sub_le _ _)
      _ = p ^ (d + 1) := by rw [pow_succ, mul_comm]
  have h2 : (p ^ (d + 1)) ^ 2 ≤ (p ^ d) ^ 3 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  exact (Nat.pow_le_pow_left h1 2).trans h2

/-- `lem:order-bounds` (d), arithmetic core: if the order `dP` of the image in
`S_l` satisfies `dP ^ 3 ≤ 3 ^ l` and `n ≥ 5 ^ l`, then `dP ^ 4 ≤ n`, i.e.
`dP < n^{1/4}`. -/
theorem order_bound_PA {dP l n : ℕ} (hd : dP ^ 3 ≤ 3 ^ l) (hn : 5 ^ l ≤ n) :
    dP ^ 4 ≤ n := by
  have h12 : dP ^ 12 ≤ n ^ 3 := by
    have h1 : dP ^ 12 = (dP ^ 3) ^ 4 := by ring
    have h2 : (dP ^ 3) ^ 4 ≤ (3 ^ l) ^ 4 := Nat.pow_le_pow_left hd 4
    have h3 : (3 ^ l) ^ 4 = 81 ^ l := by
      rw [← pow_mul, mul_comm l 4, pow_mul]
      norm_num
    have h4 : 81 ^ l ≤ 125 ^ l := Nat.pow_le_pow_left (by norm_num) l
    have h5 : 125 ^ l = (5 ^ l) ^ 3 := by
      rw [← pow_mul, mul_comm l 3, pow_mul]
      norm_num
    have h6 : (5 ^ l) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    calc dP ^ 12 = (dP ^ 3) ^ 4 := h1
      _ ≤ (3 ^ l) ^ 4 := h2
      _ = 81 ^ l := h3
      _ ≤ 125 ^ l := h4
      _ = (5 ^ l) ^ 3 := h5
      _ ≤ n ^ 3 := h6
  have h4 : (dP ^ 4) ^ 3 = dP ^ 12 := by ring
  rw [← h4] at h12
  exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).1 h12

end OrderBounds

end GaloisGroups.E2E.Primitive.PaperCore.PadicTransfer

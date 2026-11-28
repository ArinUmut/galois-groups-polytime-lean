import Mathlib

/-!
# Lemma S: nonzero invariant subspaces contain the all-ones vector

Let a finite `2`-group `G` act transitively on a finite set `Ω`, and let `M` be a nonzero
`G`-invariant `𝔽₂`-subspace of the permutation module `Ω → ZMod 2`. Then `M` contains the
all-ones vector.

This is the module-theoretic core of Lemma S of the paper (the square test for maximality of
quadratic towers): a nonzero module of Kummer relations always contains the norm relation `1`.
-/

open MulAction

namespace GaloisGroups

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- The permutation action on functions, `(g • v) x = v (g⁻¹ • x)`. -/
def permAct (g : G) (v : Ω → ZMod 2) : Ω → ZMod 2 := fun x => v (g⁻¹ • x)

theorem permAct_one (v : Ω → ZMod 2) : permAct (1 : G) v = v := by
  funext x; simp [permAct]

theorem permAct_mul (g h : G) (v : Ω → ZMod 2) :
    permAct (g * h) v = permAct g (permAct h v) := by
  funext x; simp [permAct, mul_inv_rev, mul_smul]

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- **Lemma S.** -/
theorem lemmaS [Finite G] [Finite Ω] [IsPretransitive G Ω] (hG : IsPGroup 2 G)
    (M : Submodule (ZMod 2) (Ω → ZMod 2))
    (hM : ∀ g : G, ∀ v ∈ M, permAct g v ∈ M) (hne : M ≠ ⊥) :
    (fun _ => (1 : ZMod 2)) ∈ M := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction G M :=
    { smul := fun g v => ⟨permAct g v.1, hM g v.1 v.2⟩
      one_smul := fun v => Subtype.ext (permAct_one v.1)
      mul_smul := fun g h v => Subtype.ext (permAct_mul g h v.1) }
  have hsmul : ∀ (g : G) (v : M), ((g • v : M) : Ω → ZMod 2) = permAct g v.1 := fun _ _ => rfl
  have hcong := hG.card_modEq_card_fixedPoints M
  -- `|M| = 2 ^ dim M` with `dim M ≥ 1`, so `|M|` is even
  have hcard : Nat.card M = 2 ^ Module.finrank (ZMod 2) M := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hnt : Nontrivial M := (Submodule.nontrivial_iff_ne_bot).2 hne
  have hpos : 0 < Module.finrank (ZMod 2) M := Module.finrank_pos
  have heven : Nat.card M % 2 = 0 := by
    rw [hcard]
    obtain ⟨k, hk⟩ : ∃ k, Module.finrank (ZMod 2) M = k + 1 :=
      ⟨Module.finrank (ZMod 2) M - 1, by omega⟩
    rw [hk, pow_succ]; simp
  have hfixeven : Nat.card (fixedPoints G M) % 2 = 0 := by
    have := hcong.symm
    unfold Nat.ModEq at this
    omega
  -- `0` is a fixed point
  have h0 : (0 : M) ∈ fixedPoints G M := by
    intro g
    apply Subtype.ext
    rw [hsmul]
    funext x; simp [permAct]
  have : Finite (fixedPoints G M) := inferInstance
  have hge1 : 1 ≤ Nat.card (fixedPoints G M) :=
    Nat.one_le_iff_ne_zero.2 (Nat.card_ne_zero.2 ⟨⟨⟨0, h0⟩⟩, inferInstance⟩)
  have hgt1 : 1 < Nat.card (fixedPoints G M) := by omega
  have : Nontrivial (fixedPoints G M) := Finite.one_lt_card_iff_nontrivial.1 hgt1
  obtain ⟨w, hw⟩ := exists_ne (⟨0, h0⟩ : fixedPoints G M)
  -- the fixed vector `v := w` is `G`-invariant, hence constant by transitivity
  set v : Ω → ZMod 2 := (w.1 : Ω → ZMod 2) with hv
  have hinv : ∀ (g : G) (x : Ω), v (g⁻¹ • x) = v x := by
    intro g x
    have := congrArg (fun u : M => (u : Ω → ZMod 2) x) (w.2 g)
    simpa [hsmul, permAct, hv] using this
  have hconst : ∀ x y : Ω, v x = v y := by
    intro x y
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    have := hinv g y
    rw [← hg, inv_smul_smul] at this
    rw [← hg]
    exact this
  have hvne : v ≠ 0 := by
    intro h0'
    apply hw
    apply Subtype.ext
    apply Subtype.ext
    simpa [hv] using h0'
  obtain ⟨x0, hx0⟩ : ∃ x0, v x0 ≠ 0 := by
    by_contra hall
    apply hvne
    funext x
    by_contra hx
    exact hall ⟨x, hx⟩
  have hv1 : v = fun _ => 1 := by
    funext x
    rw [hconst x x0]
    exact zmod2_eq_one_of_ne_zero hx0
  have hmem : v ∈ M := w.1.2
  rwa [hv1] at hmem

end GaloisGroups

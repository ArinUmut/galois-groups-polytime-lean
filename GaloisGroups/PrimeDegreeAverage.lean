import Mathlib

/-!
# The average of the prime-degree statistic (Theorem C2 (3))

Let a finite group `G` act on a finite set `Ω` with `n` points, and let `c(g)` be the number of
fixed points of `g`. Put `φ(g) = c(g) (c(g) - 1) (n - c(g))`; it is positive exactly when
`2 ≤ c(g) ≤ n - 1`, i.e. on certificates.

* `card_fixed_embeddings`: `g` fixes exactly `c(g) (c(g) - 1) ⋯ (c(g) - k + 1)` injective
  `k`-tuples, so the permutation character on injective `k`-tuples is `π_k(g) = c(g)^{(k)}`.
* `sum_phi`: `∑_g φ(g) = |G| ((n - 2) o₂ - o₃)`, where `o_k` is the number of orbits of `G` on
  injective `k`-tuples. This combines `φ = (n - 2) π₂ - π₃` with Burnside's lemma.
* `orbits_two_eq_one`: if `G` is 2-transitive and `n ≥ 2`, then `o₂ = 1`.
* `orbits_three_le`: if `G` is 2-transitive and some element fixes two points and moves a third
  (so `G` is not sharply 2-transitive), then `o₃ ≤ n - 3`.
* `sum_phi_ge`: under these hypotheses `∑_g φ(g) ≥ |G|`, so the average of `φ` over `G` is at
  least `1`.
-/

namespace GaloisGroups

open MulAction

variable {G Ω : Type*} [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω]

variable (Ω) in
/-- The number of fixed points of `g`. -/
def numFixedPoints (g : G) : ℕ := (Finset.univ.filter fun x : Ω => g • x = x).card

/-- The injective `k`-tuples fixed by `g` are the injective `k`-tuples of fixed points. -/
theorem card_fixed_embeddings (g : G) (k : ℕ) :
    Nat.card {f : Fin k ↪ Ω // g • f = f} = (numFixedPoints Ω g).descFactorial k := by
  classical
  let F := {x : Ω // g • x = x}
  have e : {f : Fin k ↪ Ω // g • f = f} ≃ (Fin k ↪ F) :=
    { toFun := fun f => ⟨fun i => ⟨f.1 i, congrArg (fun f : Fin k ↪ Ω => f i) f.2⟩,
        fun i j h => f.1.injective (congrArg Subtype.val h)⟩
      invFun := fun f' => ⟨f'.trans (Function.Embedding.subtype _), by
        ext i
        exact (f' i).2⟩
      left_inv := fun f => by
        apply Subtype.ext
        ext i
        rfl
      right_inv := fun f' => by
        ext i
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    numFixedPoints, Fintype.card_subtype]

/-- **Burnside's lemma** for injective `k`-tuples. -/
theorem sum_card_fixed_embeddings [Fintype G] (k : ℕ) :
    ∑ g : G, Nat.card {f : Fin k ↪ Ω // g • f = f} =
      Nat.card (Quotient (orbitRel G (Fin k ↪ Ω))) * Nat.card G := by
  classical
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Fin k ↪ Ω)
  rw [Nat.card_eq_fintype_card (α := Quotient (orbitRel G (Fin k ↪ Ω))),
    Nat.card_eq_fintype_card (α := G), ← h]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.refl _)

theorem descFactorial_two_cast (c : ℕ) : ((c.descFactorial 2 : ℕ) : ℤ) = c * (c - 1) := by
  rcases c with _ | c
  · simp
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

theorem descFactorial_three_cast (c : ℕ) :
    ((c.descFactorial 3 : ℕ) : ℤ) = c * (c - 1) * (c - 2) := by
  rcases c with _ | _ | c
  · simp
  · simp [Nat.descFactorial_succ]
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]
    push_cast
    ring

/-- **The sum of `φ`.** `∑_g c(g) (c(g) - 1) (n - c(g)) = |G| ((n - 2) o₂ - o₃)`. -/
theorem sum_phi [Fintype G] :
    ∑ g : G, ((numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1) * (Fintype.card Ω - numFixedPoints Ω g)) =
      Nat.card G * ((Fintype.card Ω - 2) * Nat.card (Quotient (orbitRel G (Fin 2 ↪ Ω))) -
        Nat.card (Quotient (orbitRel G (Fin 3 ↪ Ω)))) := by
  have h2 := sum_card_fixed_embeddings (G := G) (Ω := Ω) 2
  have h3 := sum_card_fixed_embeddings (G := G) (Ω := Ω) 3
  simp only [card_fixed_embeddings] at h2 h3
  have h2' : ∑ g : G, ((numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1)) =
      Nat.card (Quotient (orbitRel G (Fin 2 ↪ Ω))) * Nat.card G := by
    simp_rw [← descFactorial_two_cast]
    exact_mod_cast h2
  have h3' : ∑ g : G, ((numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1) * (numFixedPoints Ω g - 2)) =
      Nat.card (Quotient (orbitRel G (Fin 3 ↪ Ω))) * Nat.card G := by
    simp_rw [← descFactorial_three_cast]
    exact_mod_cast h3
  have key : ∀ g : G, (numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1) * (Fintype.card Ω - numFixedPoints Ω g) =
      (Fintype.card Ω - 2) * ((numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1)) -
        (numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1) * (numFixedPoints Ω g - 2) := fun g => by ring
  simp_rw [key]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2', h3']
  ring

omit [DecidableEq Ω] in
/-- A 2-transitive action on at least two points has one orbit on injective pairs. -/
theorem orbits_two_eq_one [IsMultiplyPretransitive G Ω 2] (h2 : 2 ≤ Fintype.card Ω) :
    Nat.card (Quotient (orbitRel G (Fin 2 ↪ Ω))) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q₁ q₂ => ?_⟩, ?_⟩
  · induction q₁ using Quotient.inductionOn with
    | h e₁ =>
      induction q₂ using Quotient.inductionOn with
      | h e₂ =>
        apply Quotient.sound
        change _ ∈ orbit G _
        rw [mem_orbit_iff]
        exact exists_smul_eq G e₂ e₁
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h2 :
      Fintype.card (Fin 2) ≤ Fintype.card Ω)
    exact ⟨Quotient.mk _ e⟩

/-- **Orbits on injective triples.** If `G` is 2-transitive and some `g` fixes `a ≠ b` and moves
`c`, then `G` has at most `n - 3` orbits on injective triples. -/
theorem orbits_three_le [IsMultiplyPretransitive G Ω 2] {a b c : Ω} {g : G} (hab : a ≠ b)
    (hga : g • a = a) (hgb : g • b = b) (hgc : g • c ≠ c) :
    Nat.card (Quotient (orbitRel G (Fin 3 ↪ Ω))) + 3 ≤ Fintype.card Ω := by
  classical
  -- the injective triples `(a, b, z)`
  let Y := {z : Ω // z ≠ a ∧ z ≠ b}
  have hcardY : Fintype.card Y + 2 = Fintype.card Ω := by
    have e : (Finset.univ.filter fun z : Ω => z ≠ a ∧ z ≠ b) = Finset.univ \ {a, b} := by
      ext z
      simp
    rw [Fintype.card_subtype, e, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_pair hab, Finset.card_univ]
    have : 2 ≤ Fintype.card Ω := by
      have := Finset.card_le_univ ({a, b} : Finset Ω)
      rwa [Finset.card_pair hab] at this
    omega
  let emb : Y → (Fin 3 ↪ Ω) := fun z => ⟨![a, b, z.1], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [z.2.1, z.2.2, Ne.symm z.2.1, Ne.symm z.2.2]⟩
  let F : Y → Quotient (orbitRel G (Fin 3 ↪ Ω)) := fun z => Quotient.mk _ (emb z)
  have hsurj : Function.Surjective F := by
    intro q
    induction q using Quotient.inductionOn with
    | h e =>
      let e₂ : Fin 2 ↪ Ω := (Fin.castLEEmb (by decide : 2 ≤ 3)).trans e
      let p₂ : Fin 2 ↪ Ω := ⟨![a, b], by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab]⟩
      obtain ⟨h, hh⟩ := exists_smul_eq G e₂ p₂
      have h0 : h • e 0 = a := congrArg (fun f : Fin 2 ↪ Ω => f 0) hh
      have h1 : h • e 1 = b := congrArg (fun f : Fin 2 ↪ Ω => f 1) hh
      have hza : h • e 2 ≠ a := by
        rw [← h0]
        intro h'
        exact absurd (e.injective (smul_left_cancel h h')) (by decide)
      have hzb : h • e 2 ≠ b := by
        rw [← h1]
        intro h'
        exact absurd (e.injective (smul_left_cancel h h')) (by decide)
      refine ⟨⟨h • e 2, hza, hzb⟩, ?_⟩
      apply Quotient.sound
      change _ ∈ orbit G _
      rw [mem_orbit_iff]
      refine ⟨h, ?_⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · rfl
  have hc_a : c ≠ a := fun h => hgc (by rw [h, hga])
  have hc_b : c ≠ b := fun h => hgc (by rw [h, hgb])
  have hgc_a : g • c ≠ a := fun h => hc_a (smul_left_cancel g (h.trans hga.symm))
  have hgc_b : g • c ≠ b := fun h => hc_b (smul_left_cancel g (h.trans hgb.symm))
  have hninj : ¬ Function.Injective F := by
    intro hinj
    have hF : F ⟨c, hc_a, hc_b⟩ = F ⟨g • c, hgc_a, hgc_b⟩ := by
      apply Quotient.sound
      change _ ∈ orbit G _
      rw [mem_orbit_iff]
      refine ⟨g⁻¹, ?_⟩
      ext i
      fin_cases i
      · show g⁻¹ • a = a
        rw [inv_smul_eq_iff, hga]
      · show g⁻¹ • b = b
        rw [inv_smul_eq_iff, hgb]
      · show g⁻¹ • g • c = c
        rw [inv_smul_smul]
    exact hgc (congrArg Subtype.val (hinj hF)).symm
  have hlt := Fintype.card_lt_of_surjective_not_injective F hsurj hninj
  rw [Nat.card_eq_fintype_card]
  omega

/-- **Theorem C2 (3), group-theoretic core.** If `G` acts 2-transitively on `Ω` and some element
fixes two points and moves a third, then `∑_g c(g) (c(g) - 1) (n - c(g)) ≥ |G|`. -/
theorem sum_phi_ge [Fintype G] [IsMultiplyPretransitive G Ω 2] {a b c : Ω} {g₀ : G}
    (hab : a ≠ b) (hga : g₀ • a = a) (hgb : g₀ • b = b) (hgc : g₀ • c ≠ c) :
    (Nat.card G : ℤ) ≤
      ∑ g : G, ((numFixedPoints Ω g : ℤ) * (numFixedPoints Ω g - 1) * (Fintype.card Ω - numFixedPoints Ω g)) := by
  have h2 : 2 ≤ Fintype.card Ω := by
    have := Finset.card_le_univ ({a, b} : Finset Ω)
    rwa [Finset.card_pair hab] at this
  have ho2 := orbits_two_eq_one (G := G) h2
  have ho3 := orbits_three_le hab hga hgb hgc
  rw [sum_phi, ho2, Nat.cast_one, mul_one]
  have hG : (0 : ℤ) ≤ Nat.card G := Nat.cast_nonneg _
  have h3 : (Nat.card (Quotient (orbitRel G (Fin 3 ↪ Ω))) : ℤ) + 3 ≤ Fintype.card Ω := by
    exact_mod_cast ho3
  have h4 : (1 : ℤ) ≤ (Fintype.card Ω : ℤ) - 2 - Nat.card (Quotient (orbitRel G (Fin 3 ↪ Ω))) := by
    linarith
  calc (Nat.card G : ℤ) = Nat.card G * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hG

end GaloisGroups

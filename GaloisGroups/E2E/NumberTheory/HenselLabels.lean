import GaloisGroups.E2E.NumberTheory.Reduction

/-!
# `p`-adic labels by Hensel lifting

Paper reference: §2.1, "`p`-adic labels": for `p ∤ disc f` the roots of `f` are computed modulo
`p^P` by finding them in `F_{p^κ}` and lifting by Hensel's lemma (B.4, B.5).

Let `S` be a domain in which the monic `f` has all its roots, `Q` a maximal ideal of `S` modulo
which the roots stay distinct (for example `S = 𝓞 L`, `Q = 𝔓 ∣ p`, `p ∤ disc f`).

* `sub_mem_pow_of_aeval_mem` (uniqueness of lifts): an approximate root `γ` with
  `f(γ) ≡ 0 (mod Q^N)` and `γ ≡ α (mod Q)` for a root `α` satisfies `γ ≡ α (mod Q^N)`. So any
  root of `f` modulo `Q^N` is the reduction of a true root, and the labels at every precision are
  determined by the labels modulo `Q`.
* `newton_step`: one Hensel step `a ↦ a - v f(a)` raises the precision from `Q^k` to `Q^(k+1)`.
* `henselLift`, `henselLift_spec`, `henselLift_eq_root`: iterating the step from a residue root
  computes the true root modulo `Q^N`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section Primary

variable {S : Type*} [CommRing S]

/-- Powers of a maximal ideal are primary. -/
theorem isPrimary_pow_of_isMaximal (Q : Ideal S) [hQ : Q.IsMaximal] {N : ℕ} (hN : N ≠ 0) :
    (Q ^ N).IsPrimary :=
  Ideal.isPrimary_of_isMaximal_radical (by
    rw [Ideal.radical_pow Q hN, hQ.isPrime.radical]; exact hQ)

/-- `x ≡ y (mod I)` gives `p(x) ≡ p(y) (mod I)`. -/
theorem eval_sub_eval_mem (I : Ideal S) (p : S[X]) {x y : S} (h : x - y ∈ I) :
    p.eval x - p.eval y ∈ I := by
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub x y p
  rw [hc]
  exact I.mul_mem_right c h

end Primary

section Lift

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- **Uniqueness of Hensel lifts.** Let all roots of the monic `f` lie in `S` and stay distinct
modulo the maximal ideal `Q`. If `f(γ) ∈ Q^N` and `γ ≡ α (mod Q)` for a root `α`, then
`γ ≡ α (mod Q^N)`. -/
theorem sub_mem_pow_of_aeval_mem (Q : Ideal S) [Q.IsMaximal] {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {α : S} (hα : α ∈ f.aroots S) {γ : S} (hγ : γ - α ∈ Q) {N : ℕ} (hN : N ≠ 0)
    (hfγ : aeval γ f ∈ Q ^ N) : γ - α ∈ Q ^ N := by
  have hprod : f.map (algebraMap R S) = ((f.aroots S).map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (by rw [hf.natDegree_map]; exact hsplit)).symm
  obtain ⟨s', hs'⟩ := Multiset.exists_cons_of_mem hα
  have heval : aeval γ f = (γ - α) * (s'.map fun a => γ - a).prod := by
    rw [aeval_def, eval₂_eq_eval_map, hprod, eval_multiset_prod, Multiset.map_map, hs',
      Multiset.map_cons, Multiset.prod_cons]
    congr 1
    · simp
    · congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp
  have hu : (s'.map fun a => γ - a).prod ∉ Q := by
    intro hmem
    obtain ⟨b, hb, hbQ⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem
      (Ideal.IsMaximal.isPrime inferInstance) _).1 hmem
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
    have hαa : α - a ∈ Q := by
      have := Q.sub_mem hbQ hγ
      rwa [show γ - a - (γ - α) = α - a by ring] at this
    rw [hs', Multiset.map_cons, Multiset.nodup_cons] at hnodup
    apply hnodup.1
    rw [Multiset.mem_map]
    exact ⟨a, ha, (Ideal.Quotient.eq.2 hαa).symm⟩
  rw [heval] at hfγ
  rcases (Ideal.isPrimary_iff.1 (isPrimary_pow_of_isMaximal Q hN)).2 hfγ with h | h
  · exact h
  · rw [Ideal.radical_pow Q hN, (Ideal.IsMaximal.isPrime inferInstance).radical] at h
    exact absurd h hu

end Lift

section Newton

variable {S : Type*} [CommRing S]

/-- **One Hensel (Newton) step.** If `g(a) ∈ I^k` with `k ≥ 1` and `v` inverts `g'(a)` modulo `I`,
then `a' = a - v g(a)` satisfies `g(a') ∈ I^(k+1)` and `a' ≡ a (mod I^k)`. -/
theorem newton_step (I : Ideal S) (g : S[X]) {a v : S} {k : ℕ} (hk : 1 ≤ k)
    (ha : g.eval a ∈ I ^ k) (hv : g.derivative.eval a * v - 1 ∈ I) :
    g.eval (a - v * g.eval a) ∈ I ^ (k + 1) ∧ (a - v * g.eval a) - a ∈ I ^ k := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := binomExpansion g a (-(v * g.eval a))
    rw [sub_eq_add_neg, hc]
    have h1 : g.eval a + g.derivative.eval a * -(v * g.eval a) =
        -(g.eval a * (g.derivative.eval a * v - 1)) := by ring
    rw [h1]
    apply Ideal.add_mem
    · apply Ideal.neg_mem_iff _ |>.2
      rw [pow_succ]
      exact Ideal.mul_mem_mul ha hv
    · apply Ideal.mul_mem_left
      have h2 : (-(v * g.eval a)) ^ 2 = v ^ 2 * (g.eval a) ^ 2 := by ring
      rw [h2]
      apply Ideal.mul_mem_left
      have h3 : g.eval a ^ 2 ∈ I ^ (k * 2) := by
        rw [pow_mul]; exact Ideal.pow_mem_pow ha 2
      exact Ideal.pow_le_pow_right (by omega) h3
  · rw [show a - v * g.eval a - a = -(v * g.eval a) by ring]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ v ha)

/-- Hensel lifting from `a₀` with a fixed inverse `v` of `g'(a₀)` modulo `I`. -/
def henselLift (g : S[X]) (v a₀ : S) : ℕ → S
  | 0 => a₀
  | n + 1 => henselLift g v a₀ n - v * g.eval (henselLift g v a₀ n)

/-- After `n` steps the lift is a root modulo `I^(n+1)`, congruent to `a₀` modulo `I`. -/
theorem henselLift_spec (I : Ideal S) (g : S[X]) {v a₀ : S} (h0 : g.eval a₀ ∈ I)
    (hv : g.derivative.eval a₀ * v - 1 ∈ I) (n : ℕ) :
    g.eval (henselLift g v a₀ n) ∈ I ^ (n + 1) ∧ henselLift g v a₀ n - a₀ ∈ I := by
  induction n with
  | zero => simpa [henselLift] using h0
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hv' : g.derivative.eval (henselLift g v a₀ n) * v - 1 ∈ I := by
      have hd := eval_sub_eval_mem I g.derivative ih2
      have := I.add_mem (I.mul_mem_right v hd) hv
      rwa [show (g.derivative.eval (henselLift g v a₀ n) - g.derivative.eval a₀) * v +
          (g.derivative.eval a₀ * v - 1) =
          g.derivative.eval (henselLift g v a₀ n) * v - 1 by ring] at this
    obtain ⟨hs1, hs2⟩ := newton_step I g (by omega) ih1 hv'
    refine ⟨hs1, ?_⟩
    have hle : I ^ (n + 1) ≤ I := Ideal.pow_le_self (by omega)
    have := I.add_mem (hle hs2) ih2
    rwa [show henselLift g v a₀ n - v * g.eval (henselLift g v a₀ n) - henselLift g v a₀ n +
        (henselLift g v a₀ n - a₀) = henselLift g v a₀ (n + 1) - a₀ by
      simp only [henselLift]; ring] at this

end Newton

section Labels

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- **`p`-adic labels by Hensel lifting (B.5).** Let all roots of the monic `f` lie in `S` and stay
distinct modulo the maximal ideal `Q`. Start Hensel lifting at any `a₀` congruent modulo `Q` to a
root `α`, with `v` inverting `f'(a₀)` modulo `Q`. After `N - 1` steps the lift agrees with `α`
modulo `Q^N`. So Hensel lifting the roots of `f mod Q` computes the true roots modulo `Q^N`. -/
theorem henselLift_eq_root (Q : Ideal S) [Q.IsMaximal] {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {α : S} (hα : α ∈ f.aroots S) {a₀ v : S} (ha₀ : a₀ - α ∈ Q)
    (hv : (f.map (algebraMap R S)).derivative.eval a₀ * v - 1 ∈ Q) (N : ℕ) :
    henselLift (f.map (algebraMap R S)) v a₀ N - α ∈ Q ^ (N + 1) := by
  have hroot : (f.map (algebraMap R S)).eval α = 0 := by
    rw [← eval₂_eq_eval_map, ← aeval_def]; exact (mem_aroots'.1 hα).2
  have h0 : (f.map (algebraMap R S)).eval a₀ ∈ Q := by
    have := eval_sub_eval_mem Q (f.map (algebraMap R S)) ha₀
    rwa [hroot, sub_zero] at this
  obtain ⟨h1, h2⟩ := henselLift_spec Q (f.map (algebraMap R S)) h0 hv N
  have hγ : henselLift (f.map (algebraMap R S)) v a₀ N - α ∈ Q := by
    have := Q.add_mem h2 ha₀
    rwa [show henselLift (f.map (algebraMap R S)) v a₀ N - a₀ + (a₀ - α) =
      henselLift (f.map (algebraMap R S)) v a₀ N - α by ring] at this
  apply sub_mem_pow_of_aeval_mem Q hf hsplit hnodup hα hγ (by omega)
  rwa [aeval_def, eval₂_eq_eval_map]

end Labels

end GaloisGroups.E2E.NumberTheory
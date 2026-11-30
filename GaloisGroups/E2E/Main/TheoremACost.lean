import Mathlib
import GaloisGroups.E2E.Main.TheoremAProg

/-!
# Theorem A: running times

* `cost_stepA5_le`, `cost_stepA4_le`, `cost_stepA3_le`, `cost_coreA_le`: the cost of each step is at
  most the costs of its calls along the path taken.
* `coreA_cost`: on every input, `cost ≤ C (Y + 2)^{C (⌊log₂ n⌋ + 1)}` with `Y = inSize g a`.
* `algAWith_cost`: the cost clause of `TheoremAFor (algAWith ord)`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv

variable {O : GOracle}

/-! ### The costs along the paths -/

theorem cost_stepA6 (g : ℤ[X]) (a : List (ℚ × ℚ)) :
    (stepA6 g a).cost O = (Core.landauLabP g a (g.natDegree ^ (1 + Nat.log 2 g.natDegree))).cost O := by
  simp [stepA6]

theorem cost_stepA5_le {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)} {B₁ B₂ B₃ : ℕ}
    (h1 : (cameronProg Core.tupleOrbP Core.labResP capLandau g a).cost O ≤ B₁)
    (h2 : ∀ gens, (cameronProg Core.tupleOrbP Core.labResP capLandau g a).run O = some gens →
      (ord g.natDegree gens).cost O ≤ B₂)
    (h3 : (stepA6 g a).cost O ≤ B₃) : (stepA5 ord g a).cost O ≤ B₁ + B₂ + B₃ := by
  simp only [stepA5, Prog.cost_bind]
  cases hoc : (cameronProg Core.tupleOrbP Core.labResP capLandau g a).run O with
  | some gens =>
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have := h2 gens hoc
    omega
  | none =>
    simp only
    omega

theorem cost_stepA4_le {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)} {B₁ B₂ B₃ : ℕ}
    (h1 : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).cost O ≤ B₁)
    (h2 : (Core.landauLabP g a (g.natDegree ^ 4)).cost O ≤ B₂)
    (h3 : (stepA5 ord g a).cost O ≤ B₃) : (stepA4 ord g a).cost O ≤ B₁ + B₂ + B₃ := by
  simp only [stepA4, Prog.cost_bind]
  cases (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).run O with
  | some gens =>
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    omega
  | none =>
    simp only
    omega

theorem cost_stepA3_le {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)} {B₁ B₂ : ℕ}
    (h1 : (Core.giantP g a).cost O ≤ B₁) (h2 : (stepA4 ord g a).cost O ≤ B₂) :
    (stepA3 ord g a).cost O ≤ B₁ + B₂ := by
  simp only [stepA3, Prog.cost_bind]
  split_ifs <;> (try simp only [Prog.cost_pure', add_zero]) <;> omega

theorem cost_coreA_le {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)} {B₀ B₁ B₂ : ℕ}
    (h0 : (Core.primTest g).cost O ≤ B₀)
    (h1 : g.natDegree ≤ 24 → (Core.landauLabP g a g.natDegree.factorial).cost O ≤ B₁)
    (h2 : (Core.primTest g).run O = true → 24 < g.natDegree → (stepA3 ord g a).cost O ≤ B₂) :
    (coreA ord g a).cost O ≤ B₀ + B₁ + B₂ := by
  simp only [coreA, Prog.cost_bind]
  split_ifs with hp hn
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have := h1 hn
    omega
  · have := h2 hp (by omega)
    omega
  · simp only [Prog.cost_pure', add_zero]
    omega

/-! ### The bound on every input -/

/-- A term `K (c B)^K` with `B = (Y + 2)^{L+4}` is at most `C (Y + 2)^{C (L + 1)}`. -/
theorem term_le {Y L K c : ℕ} (C : ℕ) (hC1 : K * c ^ K ≤ C) (hC2 : 4 * K ≤ C) :
    K * (c * (Y + 2) ^ (L + 4)) ^ K ≤ C * (Y + 2) ^ (C * (L + 1)) := by
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  refine Nat.mul_le_mul hC1 (Nat.pow_le_pow_right (by omega) ?_)
  have : (L + 4) * K ≤ 4 * K * (L + 1) := by nlinarith
  calc (L + 4) * K ≤ 4 * K * (L + 1) := this
    _ ≤ C * (L + 1) := Nat.mul_le_mul_right _ hC2

theorem le_B {Y L : ℕ} : Y + 2 ≤ (Y + 2) ^ (L + 4) := Nat.le_self_pow (by omega) _

theorem pow_le_B {Y L e : ℕ} (he : e ≤ L + 4) : (Y + 2) ^ e ≤ (Y + 2) ^ (L + 4) :=
  Nat.pow_le_pow_right (by omega) he

/-- **Cost of the core**, on every input: `C (Y + 2)^{C (⌊log₂ n⌋ + 1)}`, `Y = inSize g a`. -/
theorem coreA_cost {ord : OrderProg} (hord : IsOrderAlg ord) (hO : Level0Spec O)
    (hA : AnsSizeBound O) : ∃ C : ℕ, ∀ g a, (coreA ord g a).cost O ≤
      C * (inSize g a + 2) ^ (C * (Nat.log 2 g.natDegree + 1)) := by
  obtain ⟨KP, hKP⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨KL, -, hKL⟩ := (Core.landauLabP_isLandauLabSepAlg O hO).2 hA
  obtain ⟨KG, hKG⟩ := (Core.giantP_isGiantTestAlg O hO).2 hA
  obtain ⟨KA, hKA⟩ := algA3_cost O ((Core.stabOrbP_isStabOrbitsAlg O hO).2 hA)
    ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).2 hA) ((Core.giantP_isGiantTestAlg O hO).2 hA)
    ((Core.landauLabP_isLandauLabAlg O hO).2 hA)
  obtain ⟨KC, -, hKC⟩ := ((_root_.GaloisGroups.isCameronBranchAlg_cameronProg
    Core.tupleOrbP_isResolventTupleOrbitsAlg Core.labResP_isLabelledResolventAlg
    capLandau_isLandauLabSepAlg) O hO).2 hA
  obtain ⟨KO, hKO⟩ := hord.2 O hO
  set c24 := Nat.factorial 24 + 1
  set C := KP + KL * c24 ^ KL + KG * 2 ^ KG + KA + KL * 2 ^ KL + KC + KO * 4 ^ KO + KL * 2 ^ KL +
    4 * (KP + KL + KG + KA + KO) + 1
  refine ⟨8 * C, fun g a => ?_⟩
  set n := g.natDegree
  set Y := inSize g a
  set L := Nat.log 2 n
  set B := (Y + 2) ^ (L + 4)
  set T := C * (Y + 2) ^ (C * (L + 1))
  have hnY : n ≤ Y := (Core.natDegree_le_polySize g).trans (by unfold Y inSize; omega)
  have hpY : polySize g ≤ Y := by unfold Y inSize; omega
  have hB := le_B (Y := Y) (L := L)
  have hB4 : (Y + 2) ^ 4 ≤ B := pow_le_B (by omega)
  have hn4 : n ^ 4 ≤ (Y + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hnL : n ^ (1 + L) ≤ B := (Nat.pow_le_pow_left (show n ≤ Y + 2 by omega) _).trans
    (pow_le_B (by omega))
  have hll : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
  -- the terms
  have tP : (Core.primTest g).cost O ≤ T := by
    refine (hKP g).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KP) (c := 1) C (by simp; omega) (by omega)
    have : KP * (polySize g + 2) ^ KP ≤ KP * (1 * B) ^ KP :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact this.trans h
  have tL24 : n ≤ 24 → (Core.landauLabP g a n.factorial).cost O ≤ T := by
    intro h24
    refine (hKL g a _).trans ?_
    have hf : n.factorial ≤ Nat.factorial 24 := Nat.factorial_le h24
    have h := term_le (Y := Y) (L := L) (K := KL) (c := c24) C (by omega) (by omega)
    have : n.factorial + Y + 2 ≤ c24 * B := by
      have : c24 * (Y + 2) ≤ c24 * B := Nat.mul_le_mul_left _ hB
      unfold c24 at this ⊢; nlinarith
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)).trans h
  have tG : (Core.giantP g a).cost O ≤ T := by
    refine (hKG g a).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KG) (c := 2) C (by omega) (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h
  have tA3 : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).cost O ≤ T := by
    refine (hKA g a).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KA) (c := 1) C (by simp; omega) (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h
  have tL4 : (Core.landauLabP g a (n ^ 4)).cost O ≤ T := by
    refine (hKL g a _).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KL) (c := 2) C (by omega) (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h
  have tC : (cameronProg Core.tupleOrbP Core.labResP capLandau g a).cost O ≤ T := by
    refine (hKC g a).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) ?_))
    exact Nat.mul_le_mul (show KC ≤ C by omega) (Nat.add_le_add_right hll 1)
  have tO : ∀ gens, (cameronProg Core.tupleOrbP Core.labResP capLandau g a).run O = some gens →
      (ord n gens).cost O ≤ T := by
    intro gens hgens
    have hlen : gens.length ≤ n ^ (Nat.log 2 L + 2) + n ^ 4 := length_cameronProg_le hgens
    have hp : n ^ (Nat.log 2 L + 2) ≤ B :=
      (Nat.pow_le_pow_left (show n ≤ Y + 2 by omega) _).trans (pow_le_B (by omega))
    refine (hKO n gens).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KO) (c := 4) C (by omega) (by omega)
    have hlen' : gens.length ≤ 2 * B := by
      have := hn4.trans hB4
      omega
    have hsum : n + gens.length + 2 ≤ 4 * B := by
      have : n + 2 ≤ B := le_trans (by omega) hB
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum _)).trans h
  have tL6 : (stepA6 g a).cost O ≤ T := by
    rw [cost_stepA6]
    change (Core.landauLabP g a (n ^ (1 + L))).cost O ≤ T
    refine (hKL g a _).trans ?_
    have h := term_le (Y := Y) (L := L) (K := KL) (c := 2) C (by omega) (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans h
  -- the assembly
  have h5 := cost_stepA5_le tC tO tL6
  have h4 := cost_stepA4_le tA3 tL4 h5
  have h3 := cost_stepA3_le tG h4
  have hc := cost_coreA_le tP tL24 (fun _ _ => h3)
  have hT : 8 * T ≤ 8 * C * (Y + 2) ^ (8 * C * (L + 1)) := by
    have : (Y + 2) ^ (C * (L + 1)) ≤ (Y + 2) ^ (8 * C * (L + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
    unfold T
    nlinarith
  omega

/-- **Theorem A, running time**: the cost clause of `TheoremAFor (algAWith ord)`. -/
theorem algAWith_cost {ord : OrderProg} (hord : IsOrderAlg ord) (hO : Level0Spec O)
    (hA : AnsSizeBound O) : ∃ K : ℕ, ∀ f, (algAWith ord f).cost O ≤
      K * (polySize f + 2) ^ (K * (Nat.log 2 f.natDegree + 1)) := by
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨C, hC⟩ := coreA_cost hord hO hA
  refine ⟨K₁ + C + (2 * K₁ + 2) * C, fun f => ?_⟩
  obtain ⟨hc, hs⟩ := hK₁ f
  set X := polySize f
  set L := Nat.log 2 f.natDegree
  have hX1 : 1 ≤ X + 2 := by omega
  have hcost : (algAWith ord f).cost O ≤ K₁ * (X + 2) ^ K₁ +
      C * (X + 2) ^ ((2 * K₁ + 2) * (C * (L + 1))) := by
    simp only [algAWith, Prog.cost_bind]
    split_ifs with hdeg
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have h1 := hC ((prepP f).run O).1 ((prepP f).run O).2.1
      have hL : Nat.log 2 ((prepP f).run O).1.natDegree = L := by rw [hdeg]
      rw [hL] at h1
      have h2 := Nat.mul_le_mul_left C (pow_comp_le (C * (L + 1)) hs)
      omega
    · simp only [Prog.cost_pure', add_zero]
      omega
  have hsum := poly_add_le X K₁ C K₁ ((2 * K₁ + 2) * (C * (L + 1)))
  refine hcost.trans (hsum.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 ?_)))
  have h1 : K₁ ≤ K₁ * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (2 * K₁ + 2) * (C * (L + 1)) = (2 * K₁ + 2) * C * (L + 1) := by ring
  have h3 : (K₁ + C + (2 * K₁ + 2) * C) * (L + 1) =
      K₁ * (L + 1) + C * (L + 1) + (2 * K₁ + 2) * C * (L + 1) := by ring
  rw [h2, h3]
  omega

end GaloisGroups.E2E

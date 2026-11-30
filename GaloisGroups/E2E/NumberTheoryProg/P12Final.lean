import GaloisGroups.E2E.NumberTheoryProg.P12Correct5

/-!
# Proposition 1.2: correctness of `red12`

* `galLab_eq_bot_of_le_one`: for `k ≤ 1` the labelled Galois group is trivial.
* **`red12_correct`**: if every monic irreducible `h` of degree `k ≥ 2` has three distinct primes
  `ℓ ≤ bound12 c h`, `ℓ ∤ 30 disc h`, at which `h` has a root (`PrimesBelow c`), then
  `genGroup ((red12 c primAlg h a).run O) = GalLab h ℓ` for `GoodInput h a ℓ`.
* **`primesBelow_of_e3`**: under `QRH δ` and `AnalyticLiterature`, `PrimesBelow c` holds for some `c`
  (`e3_primes`).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory

variable {O : GOracle}

theorem galLab_eq_bot_of_le_one {h : ℤ[X]} (ℓ : Labelling h) (hk : h.natDegree ≤ 1) :
    GalLab h ℓ = ⊥ := by
  haveI : Subsingleton (Fin h.natDegree) := ⟨fun a b => Fin.ext (by omega)⟩
  haveI : Subsingleton (Perm (Fin h.natDegree)) :=
    ⟨fun σ τ => Equiv.ext fun x => Subsingleton.elim _ _⟩
  exact Subsingleton.elim _ _

theorem genGroup_nil {n : ℕ} : genGroup ([] : List (Perm (Fin n))) = ⊥ := by
  unfold genGroup; simp

/-- Three good primes below the bound of `red12 c`. -/
def PrimesBelow (c : ℕ) : Prop :=
  ∀ h : ℤ[X], h.Monic → Irreducible h → 2 ≤ h.natDegree →
    ∃ l₁ l₂ l₃ : ℕ, l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ ∧
      ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l.Prime ∧ ¬ l ∣ 30 * h.discr.natAbs ∧ l ≤ bound12 c h ∧
        ∃ _ : Fact l.Prime, 0 < rootCountMod h l

set_option maxHeartbeats 1600000 in
/-- **Correctness of the program of Proposition 1.2.** -/
theorem red12_correct (hO : Level0Spec O) {primAlg : PrimProg}
    (hprim : PrimitiveAlgorithmSized primAlg) {c : ℕ} (hc : PrimesBelow c) {h : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h a ℓ) :
    genGroup ((red12 c primAlg h a).run O) = GalLab h ℓ := by
  classical
  unfold red12
  simp only [Prog.run_bind]
  by_cases hk : h.natDegree ≤ 1
  · rw [if_pos hk]
    rw [Prog.run_pure']
    rw [genGroup_nil, galLab_eq_bot_of_le_one ℓ hk]
  rw [if_neg hk]
  have hk2 : 2 ≤ h.natDegree := by omega
  obtain ⟨hh, hirr, hlab⟩ := hg
  have hpos : 0 < h.natDegree := by omega
  obtain ⟨l₁, l₂, l₃, h12, h13, h23, hl⟩ := hc h hh hirr hk2
  have hgood : ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l ≤ bound12 c h ∧ (goodPrime (coeffs h) l).isSome := by
    intro l hlm
    obtain ⟨hp, hn, hB, hr⟩ := hl l hlm
    exact ⟨hB, goodPrime_isSome hh hpos hp hn hr⟩
  have hlen := primeList_length h12 h13 h23 hgood
  obtain ⟨p₁, p₂, p₃, hpl⟩ := List.length_eq_three.1 hlen
  obtain ⟨m₁, r₁⟩ := p₁
  obtain ⟨m₂, r₂⟩ := p₂
  obtain ⟨m₃, r₃⟩ := p₃
  have hmem : ∀ p ∈ primeList (coeffs h) (bound12 c h), p.1 ≤ bound12 c h ∧
      goodPrime (coeffs h) p.1 = some p.2 := fun p hp => mem_primeList hp
  have hpw := primeList_pairwise (coeffs h) (bound12 c h)
  rw [hpl] at hmem hpw
  have g₁ : goodPrime (coeffs h) m₁ = some r₁ := (hmem _ List.mem_cons_self).2
  have g₂ : goodPrime (coeffs h) m₂ = some r₂ :=
    (hmem _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have g₃ : goodPrime (coeffs h) m₃ = some r₃ :=
    (hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2
  have h12' : m₁ < m₂ := (List.pairwise_cons.1 hpw).1 _ List.mem_cons_self
  have h13' : m₁ < m₃ :=
    (List.pairwise_cons.1 hpw).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h23' : m₂ < m₃ :=
    (List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 _ List.mem_cons_self
  obtain ⟨hp₁, -, hn₁, hr₁, -⟩ := goodPrime_spec hh hpos g₁
  obtain ⟨hp₂, -, hn₂, hr₂, -⟩ := goodPrime_spec hh hpos g₂
  obtain ⟨hp₃, -, hn₃, hr₃, -⟩ := goodPrime_spec hh hpos g₃
  rw [hpl]
  simp only [Prog.run_bind]
  set q2 := O.ans (Query.finiteField m₂ 5)
  set u := O.ans (Query.finiteField m₃ 2)
  have hq2 := hO.shoup m₂ 5 hp₂ (by norm_num)
  have hu := hO.shoup m₃ 2 hp₃ (by norm_num)
  obtain ⟨Q, hQA, hQy, -, -, -, -, -, -⟩ := quinticData_spec (h := h) hp₁ hp₂ hp₃ h12'.ne
    h13'.ne h23'.ne hn₁ hn₂ hn₃ hr₁ hr₂ hr₃ q2 u hq2 hu
  exact red12Tail_correct hO hprim ⟨hh, hirr, hlab⟩ hk2 Q hQA rfl hQy

/-- **The prime search succeeds under QRH** (`e3_primes`). -/
theorem primesBelow_of_e3 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) (hQRH : QRH δ)
    (hlit : AnalyticLiterature) : ∃ c, PrimesBelow c := by
  obtain ⟨K, hK⟩ := e3_primes hδ0 hδ hQRH hlit
  refine ⟨K + ⌈(K : ℝ) / δ⌉₊, fun h hh hirr hk => ?_⟩
  obtain ⟨l₁, l₂, l₃, h12, h13, h23, hl⟩ := hK h hh hirr hk
  refine ⟨l₁, l₂, l₃, h12, h13, h23, fun l hlm => ?_⟩
  obtain ⟨hp, hn, hle, hr⟩ := hl l hlm
  refine ⟨hp, hn, ?_, hr⟩
  unfold bound12
  set T : ℕ := h.natDegree + polySize h + 2
  set c := K + ⌈(K : ℝ) / δ⌉₊
  have hT1 : (1 : ℝ) ≤ T := by simp only [T]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ h.natDegree), (Nat.cast_nonneg _ : (0:ℝ) ≤ polySize h)]
  have hexp : (K : ℝ) / δ ≤ c := by
    simp only [c]; push_cast
    have := Nat.le_ceil ((K : ℝ) / δ)
    linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
  have h1 : (T : ℝ) ^ ((K : ℝ) / δ) ≤ (T : ℝ) ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hexp
  rw [Real.rpow_natCast] at h1
  have hKc : (K : ℝ) ≤ c := by simp only [c]; push_cast; linarith [(Nat.cast_nonneg ⌈(K : ℝ) / δ⌉₊ : (0:ℝ) ≤ _)]
  have h2 : (l : ℝ) ≤ c * (T : ℝ) ^ c := by
    calc (l : ℝ) ≤ K * (T : ℝ) ^ ((K : ℝ) / δ) := hle
      _ ≤ c * (T : ℝ) ^ c := by
        apply mul_le_mul hKc h1 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)
  exact_mod_cast h2

end GaloisGroups.E2E.NumberTheoryProg

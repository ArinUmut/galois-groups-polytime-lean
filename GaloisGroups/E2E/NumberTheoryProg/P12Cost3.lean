import GaloisGroups.E2E.NumberTheoryProg.P12Cost2
import GaloisGroups.E2E.NumberTheoryProg.P12Final

/-!
# Proposition 1.2: cost of `red12` and the contract `IsProp12Alg`

* `red12_cost`: under `Level0Spec` and `AnsSizeBound`, for every `c` there is `K` with
  `cost (red12 c primAlg h a) ≤ 2^{K(k+1)} (inSize h a + 2)^K`;
* **`isProp12Alg_red12`**: `IsProp12Alg red12` (Proposition 1.2).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

variable {O : GOracle}

theorem goodPrime_ge {hc : List ℤ} {ℓ r : ℕ} (h : goodPrime hc ℓ = some r) : 7 ≤ ℓ := by
  unfold goodPrime at h
  split_ifs at h with hcond
  exact hcond.1

theorem primeList_bounds {hc : List ℤ} {B ℓ r : ℕ} (h : (ℓ, r) ∈ primeList hc B) :
    1 ≤ ℓ ∧ ℓ ≤ B := by
  obtain ⟨hB, hg⟩ := mem_primeList h
  exact ⟨by have := goodPrime_ge hg; omega, hB⟩

/-- From `cost ≤ 2^{e(k+1)} K_t (V+2)^{K_t}` and `V + 2 ≤ K_v (I+2)^{K_v}`. -/
theorem conv_bound {cost e k Kt Kv V I : ℕ} (hc : cost ≤ 2 ^ (e * (k + 1)) * (Kt * (V + 2) ^ Kt))
    (hV : V + 2 ≤ Kv * (I + 2) ^ Kv) :
    cost ≤ 2 ^ ((e + Kt + 2 * Kv * Kt) * (k + 1)) * (I + 2) ^ ((e + Kt + 2 * Kv * Kt)) := by
  have hKt : Kt ≤ 2 ^ Kt := Nat.lt_two_pow_self.le
  have hKv : Kv ≤ 2 ^ Kv := Nat.lt_two_pow_self.le
  have hI : 1 ≤ I + 2 := by omega
  have h1 : Kt * (V + 2) ^ Kt ≤ 2 ^ Kt * (2 ^ (Kv * Kt) * (I + 2) ^ (Kv * Kt)) := by
    calc Kt * (V + 2) ^ Kt ≤ 2 ^ Kt * (Kv * (I + 2) ^ Kv) ^ Kt :=
          Nat.mul_le_mul hKt (Nat.pow_le_pow_left hV _)
      _ ≤ 2 ^ Kt * (2 ^ Kv * (I + 2) ^ Kv) ^ Kt :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hKv) _)
      _ = 2 ^ Kt * (2 ^ (Kv * Kt) * (I + 2) ^ (Kv * Kt)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have h2 : (I + 2) ^ (Kv * Kt) ≤ (I + 2) ^ (e + Kt + 2 * Kv * Kt) :=
    Nat.pow_le_pow_right hI (by nlinarith [Nat.zero_le (Kv * Kt)])
  have h3 : 2 ^ (e * (k + 1)) * 2 ^ Kt * 2 ^ (Kv * Kt) ≤
      2 ^ ((e + Kt + 2 * Kv * Kt) * (k + 1)) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by
      nlinarith [Nat.zero_le (Kv * Kt * k), Nat.zero_le (Kt * k), Nat.zero_le (Kv * Kt)])
  calc cost ≤ 2 ^ (e * (k + 1)) * (Kt * (V + 2) ^ Kt) := hc
    _ ≤ 2 ^ (e * (k + 1)) * (2 ^ Kt * (2 ^ (Kv * Kt) * (I + 2) ^ (Kv * Kt))) :=
        Nat.mul_le_mul_left _ h1
    _ = 2 ^ (e * (k + 1)) * 2 ^ Kt * 2 ^ (Kv * Kt) * (I + 2) ^ (Kv * Kt) := by ring
    _ ≤ 2 ^ ((e + Kt + 2 * Kv * Kt) * (k + 1)) * (I + 2) ^ (e + Kt + 2 * Kv * Kt) :=
        Nat.mul_le_mul h3 h2

/-- The bound of the prime search in terms of the input size. -/
theorem bound12_le (c : ℕ) (h : ℤ[X]) (a : List (ℚ × ℚ)) :
    bound12 c h ≤ c * 2 ^ c * (inSize h a + 2) ^ c := by
  unfold bound12
  have hk := natDegree_lt_polySize h
  have hs := inSize_ge_polySize h a
  calc c * (h.natDegree + polySize h + 2) ^ c ≤ c * (2 * (inSize h a + 2)) ^ c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = c * 2 ^ c * (inSize h a + 2) ^ c := by rw [mul_pow]; ring

/-- **Cost of `red12`.** -/
theorem red12_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {primAlg : PrimProg}
    (hprim : PrimitiveAlgorithmSized primAlg) (c : ℕ) :
    ∃ K : ℕ, ∀ h a, (red12 c primAlg h a).cost O ≤
      2 ^ (K * (h.natDegree + 1)) * (inSize h a + 2) ^ K := by
  classical
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨e, Kc, hcore⟩ := red12Core_cost hO hA hprim
  let SN : ℕ → ℕ := fun V => (8 * V + 9) * (2 * V + (V + 1) * (4 * V + 3) + 2) + 2
  let CP : ℕ → ℕ := fun V => (SN V + 1) * SN V ^ 2 + 10 + 6 * V ^ 4 + 7 * (SN V + 1) +
    2 * SN V * SN V + (V + 1) * V ^ 2
  let PR : ℕ → ℕ := fun V => SN V + CP V + V
  let Gt : ℕ → ℕ := fun V => (V + 1) * (K₀ * 3 ^ K₀) + 2 * (K₀ * (V + 7) ^ K₀) +
    Kc * (PR V + 2) ^ Kc
  have hSN : PolyB SN := polyB_add (polyB_mul (polyB_add (polyB_mul (polyB_const 8) polyB_id)
    (polyB_const 9)) (polyB_add (polyB_add (polyB_mul (polyB_const 2) polyB_id) (polyB_mul
      (polyB_add polyB_id (polyB_const 1)) (polyB_add (polyB_mul (polyB_const 4) polyB_id)
        (polyB_const 3)))) (polyB_const 2))) (polyB_const 2)
  have hCP : PolyB CP := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_mul
    (polyB_add hSN (polyB_const 1)) (polyB_pow hSN 2)) (polyB_const 10)) (polyB_mul
      (polyB_const 6) (polyB_pow polyB_id 4))) (polyB_mul (polyB_const 7) (polyB_add hSN
        (polyB_const 1)))) (polyB_mul (polyB_mul (polyB_const 2) hSN) hSN)) (polyB_mul
          (polyB_add polyB_id (polyB_const 1)) (polyB_pow polyB_id 2))
  have hPR : PolyB PR := polyB_add (polyB_add hSN hCP) polyB_id
  have hGt : PolyB Gt := polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
    (polyB_const _)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_const K₀) (polyB_pow
      (polyB_add polyB_id (polyB_const 7)) K₀)))) (polyB_mul (polyB_const Kc) (polyB_pow
        (polyB_add hPR (polyB_const 2)) Kc))
  obtain ⟨Kt, hKt⟩ := hGt
  let Kv := 2 + c * 2 ^ c + c + 1
  refine ⟨e + Kt + 2 * Kv * Kt, fun h a => ?_⟩
  set V := inSize h a + bound12 c h + 2 with hVdef
  have hV : V + 2 ≤ Kv * (inSize h a + 2) ^ Kv := by
    have hB := bound12_le c h a
    have hI1 : 1 ≤ inSize h a + 2 := by omega
    have p1 : (inSize h a + 2) ^ c ≤ (inSize h a + 2) ^ Kv := Nat.pow_le_pow_right hI1 (by omega)
    have p2 : (inSize h a + 2) ≤ (inSize h a + 2) ^ Kv :=
      (Nat.pow_one _).symm.le.trans (Nat.pow_le_pow_right hI1 (by omega))
    have p3 : c * 2 ^ c * (inSize h a + 2) ^ c ≤ c * 2 ^ c * (inSize h a + 2) ^ Kv :=
      Nat.mul_le_mul_left _ p1
    have e1 : Kv * (inSize h a + 2) ^ Kv = 2 * (inSize h a + 2) ^ Kv +
        c * 2 ^ c * (inSize h a + 2) ^ Kv + (c + 1) * (inSize h a + 2) ^ Kv := by ring
    omega
  refine conv_bound (V := V) ?_ hV
  refine le_trans ?_ (Nat.mul_le_mul_left _ (hKt V))
  have hsV : polySize h ≤ V := by have := inSize_ge_polySize h a; omega
  have hkV : h.natDegree ≤ V := (natDegree_lt_polySize h).le.trans hsV
  have hIV : inSize h a ≤ V := by omega
  have hBV : bound12 c h ≤ V := by omega
  have hsteps : (stepsP (bound12 c h + 1)).cost O ≤ (V + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
  have h2e : ∀ x : ℕ, x ≤ 2 ^ (e * (h.natDegree + 1)) * x := fun x =>
    Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow)
  have eG : 2 ^ (e * (h.natDegree + 1)) * Gt V =
      2 ^ (e * (h.natDegree + 1)) * ((V + 1) * (K₀ * 3 ^ K₀)) +
      2 ^ (e * (h.natDegree + 1)) * (2 * (K₀ * (V + 7) ^ K₀)) +
      2 ^ (e * (h.natDegree + 1)) * (Kc * (PR V + 2) ^ Kc) := by simp only [Gt]; ring
  rw [eG]
  have i1 := h2e ((V + 1) * (K₀ * 3 ^ K₀))
  have i2 := h2e (2 * (K₀ * (V + 7) ^ K₀))
  unfold red12
  rw [Prog.cost_bind]
  split
  · rw [Prog.cost_pure']; omega
  · split
    · next l₁ r₁ l₂ x₂ l₃ x₃ hpl =>
      have m1 := primeList_bounds (show (l₁, r₁) ∈ primeList (coeffs h) (bound12 c h) by rw [hpl]; simp)
      have m2 := primeList_bounds (show (l₂, x₂) ∈ primeList (coeffs h) (bound12 c h) by rw [hpl]; simp)
      have m3 := primeList_bounds (show (l₃, x₃) ∈ primeList (coeffs h) (bound12 c h) by rw [hpl]; simp)
      rw [Prog.cost_bind, Prog.cost_bind]
      have q1 : (ask (Query.finiteField l₂ 5)).cost O ≤ K₀ * (V + 7) ^ K₀ :=
        (Prog.cost_ask O _).le.trans ((hK₀ _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by change l₂ + 5 + 2 ≤ V + 7; omega) _)))
      have q2 : (ask (Query.finiteField l₃ 2)).cost O ≤ K₀ * (V + 7) ^ K₀ :=
        (Prog.cost_ask O _).le.trans ((hK₀ _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by change l₃ + 2 + 2 ≤ V + 7; omega) _)))
      -- the core
      unfold red12Tail
      set q2a := (ask (Query.finiteField l₂ 5)).run O
      set ua := (ask (Query.finiteField l₃ 2)).run O
      have hB1 : 1 ≤ bound12 c h := m1.1.trans m1.2
      have hAl := quinticA_natAbs_le m1.1 m2.1 m3.1 m1.2 m2.2 m3.2 r₁ q2a ua
      have hy := quinticY_natAbs_le m1.1 m2.1 m3.1 m1.2 m2.2 m3.2
      have hsN := polySize_N_le h hB1 hAl (length_quinticA _ _ _ _ _ _) hy
      set N := intPoly (normPoly (coeffs h) (quinticA l₁ l₂ l₃ r₁ q2a ua) (quinticY l₁ l₂ l₃))
      have hsN' : polySize N ≤ SN V := by
        refine hsN.trans ?_
        simp only [SN, expN]
        gcongr
      have hnN : N.natDegree ≤ SN V := (natDegree_lt_polySize N).le.trans hsN'
      have hl1 : Nat.size (l1 (quinticA l₁ l₂ l₃ r₁ q2a ua)) ≤ 6 * V ^ 4 := by
        refine (natSize_le_self _).trans ((l1_le_of_natAbs_le hAl).trans ?_)
        exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hBV 4)
      have p1 : (polySize N + 1) * N.natDegree ^ 2 ≤ (SN V + 1) * SN V ^ 2 := by gcongr
      have p3 : 2 * N.natDegree * polySize N ≤ 2 * SN V * SN V := by gcongr
      have p4 : (polySize h + 1) * h.natDegree ^ 2 ≤ (V + 1) * V ^ 2 := by gcongr
      have hcp : coordPrec N h (quinticA l₁ l₂ l₃ r₁ q2a ua) ≤ CP V := by
        unfold coordPrec gammaExp
        simp only [CP]
        omega
      have hR : polySize N + coordPrec N h (quinticA l₁ l₂ l₃ r₁ q2a ua) + inSize h a + 2 ≤
          PR V + 2 := by simp only [PR]; omega
      have hc := (hcore h a (quinticA l₁ l₂ l₃ r₁ q2a ua) (quinticY l₁ l₂ l₃) N).trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)))
      omega
    · rw [Prog.cost_pure']; omega

/-- **Proposition 1.2** (`IsProp12Alg`): under `QRH δ`, the analytic literature and the
literature, for every algorithm `primAlg` for primitive Galois groups with polynomial cost, some
cutoff `c` of the prime search makes `red12 c primAlg` compute every Galois group in time
`2^{O(k)} poly(size)`. -/
theorem isProp12Alg_red12 : IsProp12Alg red12 := by
  intro δ hδ hδ' hQ hAL _ primAlg hprim
  obtain ⟨c, hc⟩ := primesBelow_of_e3 hδ hδ' hQ hAL
  exact ⟨c, fun O hO => ⟨fun h a ℓ hg => red12_correct hO hprim hc hg,
    fun hA => red12_cost hO hA hprim c⟩⟩

end GaloisGroups.E2E.NumberTheoryProg

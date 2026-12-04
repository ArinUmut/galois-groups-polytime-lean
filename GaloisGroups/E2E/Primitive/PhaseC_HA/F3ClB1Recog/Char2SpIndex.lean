import GaloisGroups.E2E.Primitive.ClassicalCert

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

noncomputable section

/-! ### 3. Characteristic-2 symplectic-orthogonal index (`[Sp : GOV] ∤ q^{2m}`) -/

theorem char2_sp_gov_index_not_dvd_pow2 {e m : ℕ} (he : 1 ≤ e) (hm : 2 ≤ m)
    (Q : QuadraticForm (GaloisField 2 e) (Fin (2 * m) → GaloisField 2 e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate) :
    ¬ ((GOV (GaloisField 2 e) (Fin (2 * m) → GaloisField 2 e) Q).subgroupOf
        (Sp (GaloisField 2 e) (Fin (2 * m) → GaloisField 2 e) (QuadraticMap.polarBilin Q))).index ∣
      (2 ^ e) ^ (2 * m) := by
  let K := GaloisField 2 e; let V := Fin (2 * m) → K
  let B := QuadraticMap.polarBilin Q
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype V := Fintype.ofFinite V
  have hcardK : Fintype.card K = 2 ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 e (by omega)]
  have h2zero : (2 : K) = 0 := CharTwo.two_eq_zero
  have hadd_self : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
  have hneg_eq : ∀ x : K, -x = x := fun x => neg_eq_iff_add_eq_zero.2 (hadd_self x)
  have hsub_eq : ∀ x y : K, x - y = x + y := fun x y => by rw [sub_eq_add_neg, hneg_eq]
  have hpow2_add : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => add_pow_char x y 2
  have hBa : B.IsAlt := fun x => by
    change QuadraticMap.polar Q x x = 0
    rw [QuadraticMap.polar_self, show (2 : ℕ) • Q x = (2 : K) * Q x by simp [nsmul_eq_mul], h2zero, zero_mul]
  have hBsym : ∀ x y : V, B x y = B y x := fun x y => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
  have hpow_card : ∀ x : K, x ^ (2 ^ e) = x := fun x => by
    rw [← hcardK]; exact FiniteField.pow_card x
  -- Square root `sqrt x = x^(2^(e-1))`.
  let sqrtK : K → K := fun x => x ^ (2 ^ (e - 1))
  have hsqrt_sq : ∀ x : K, (sqrtK x) ^ 2 = x := fun x => by
    dsimp only [sqrtK]; rw [← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega]; exact hpow_card x
  have hsqrt_mul : ∀ x y : K, sqrtK (x * y) = sqrtK x * sqrtK y := fun x y => mul_pow x y _
  have hsqrt_add : ∀ x y : K, sqrtK (x + y) = sqrtK x + sqrtK y := fun x y => add_pow_char_pow x y 2 (e - 1)
  have hsq_inj : Function.Injective (fun x : K => x ^ 2) := fun x y h => by
    dsimp only at h
    have : (x + y) ^ 2 = 0 := by rw [hpow2_add, h, hadd_self]
    have hxy : x + y = 0 := eq_zero_of_pow_eq_zero this
    have := congrArg (· + y) hxy; simpa [add_assoc, hadd_self] using this
  -- Absolute trace `Tr x = ∑_{i < e} x^(2^i)`.
  let Tr : K → K := fun x => ∑ i : Fin e, x ^ (2 ^ i.1)
  have hTr_add : ∀ x y : K, Tr (x + y) = Tr x + Tr y := fun x y => by
    simp only [Tr, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_pow_char_pow x y 2 i.1
  have hTr_zero : Tr 0 = 0 := Finset.sum_eq_zero fun i _ => zero_pow (pow_pos (by norm_num) i.1).ne'
  have hTr_sq : ∀ x : K, Tr (x ^ 2) = Tr x := fun x => by
    simp only [Tr]
    have hterm : ∀ i : Fin e, (x ^ 2) ^ (2 ^ i.1) = x ^ (2 ^ (i.1 + 1)) := fun i => by
      rw [← pow_mul, ← pow_succ']
    simp_rw [hterm]
    let shift : Fin e ≃ Fin e :=
      { toFun := fun i => ⟨(i.1 + 1) % e, Nat.mod_lt _ (by omega)⟩
        invFun := fun i => ⟨(i.1 + e - 1) % e, Nat.mod_lt _ (by omega)⟩
        left_inv := fun ⟨i, hi⟩ => Fin.ext (by
          dsimp only
          rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 hi) with h | h
          · have hmod : (i + 1) % e = 0 := by rw [h, Nat.mod_self]
            rw [hmod, zero_add, Nat.mod_eq_of_lt (by omega : e - 1 < e)]; omega
          · rw [Nat.mod_eq_of_lt h, show i + 1 + e - 1 = i + e by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi])
        right_inv := fun ⟨i, hi⟩ => Fin.ext (by
          dsimp only
          rcases eq_or_ne i 0 with rfl | h0
          · rw [zero_add, Nat.mod_eq_of_lt (by omega : e - 1 < e),
              show e - 1 + 1 = e by omega, Nat.mod_self]
          · have hlt : i + e - 1 = (i - 1) + e := by omega
            rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < e),
              show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]) }
    refine Fintype.sum_equiv shift (fun i => x ^ (2 ^ (i.1 + 1))) (fun j => x ^ (2 ^ j.1)) fun i => ?_
    rcases eq_or_lt_of_le (Nat.add_one_le_iff.2 i.2) with h | h
    · have h0 : (shift i).1 = 0 := by change (i.1 + 1) % e = 0; rw [h, Nat.mod_self]
      rw [h0, h, pow_zero, pow_one, hpow_card]
    · have hs : (shift i).1 = i.1 + 1 := Nat.mod_eq_of_lt h
      rw [hs]
  have hTr_as : ∀ z : K, Tr (z ^ 2 + z) = 0 := fun z => by
    rw [hTr_add, hTr_sq, hadd_self]
  have hTr_bool : ∀ x : K, Tr x = 0 ∨ Tr x = 1 := fun x => by
    have hsq : (Tr x) ^ 2 = Tr x := by
      have : (Tr x) ^ 2 = ∑ i : Fin e, (x ^ (2 ^ i.1)) ^ 2 := by
        dsimp only [Tr]
        have hsum_sq : ∀ (s : Finset (Fin e)) (f : Fin e → K),
            (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := fun s f => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih => rw [Finset.sum_insert ha, hpow2_add, ih, Finset.sum_insert ha]
        exact hsum_sq Finset.univ _
      rw [this]
      have : ∑ i : Fin e, (x ^ (2 ^ i.1)) ^ 2 = Tr (x ^ 2) :=
        Finset.sum_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [this, hTr_sq]
    have hfac : Tr x * (Tr x + 1) = 0 := by
      have : Tr x * Tr x + Tr x = 0 := by rw [← sq, hsq, hadd_self]
      linear_combination this
    rcases mul_eq_zero.1 hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by have := congrArg (· + 1) h1; simpa [add_assoc, hadd_self] using this)
  have hTr_ne_zero : ∃ a : K, Tr a ≠ 0 := by
    by_contra hall; push Not at hall
    let P : Polynomial K := ∑ i : Fin e, Polynomial.X ^ (2 ^ i.1)
    have hPne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun g : Polynomial K => (Polynomial.lcoeff K 1) g) h0
      rw [map_sum, map_zero] at hc
      change ∑ i : Fin e, (Polynomial.X ^ (2 ^ i.1) : Polynomial K).coeff 1 = 0 at hc
      simp only [Polynomial.coeff_X_pow] at hc
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun i _ hi => by
        have hi1 : 1 ≤ i.1 := by have : i.1 ≠ 0 := fun h => hi (Fin.ext h); omega
        have : 2 ≤ 2 ^ i.1 := calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i.1 := Nat.pow_le_pow_right (by norm_num) hi1
        rw [ite_eq_right (by omega)]) (fun h => absurd (Finset.mem_univ _) h)] at hc
      simp at hc
    have hdeg : P.natDegree ≤ 2 ^ (e - 1) :=
      (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun i _ =>
        (Polynomial.natDegree_X_pow_le _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hroots : Fintype.card K ≤ P.natDegree := by
      have hsub : Finset.univ ⊆ P.roots.toFinset := fun a _ => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        have hev : Polynomial.eval a P = Tr a := by
          change Polynomial.evalRingHom a P = Tr a
          dsimp only [P, Tr]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by simp
        rw [hev]; exact hall a
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    have hlt : 2 ^ (e - 1) < 2 ^ e := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  -- `ker Tr = {z^2 + z | z : K}` and `∑_{x : K} χ(x) = 0`.
  let χ : K → ℤ := fun x => if Tr x = 0 then 1 else -1
  have hχ_add : ∀ x y : K, χ (x + y) = χ x * χ y := fun x y => by
    dsimp only [χ]; rw [hTr_add]
    rcases hTr_bool x with hx | hx <;> rcases hTr_bool y with hy | hy
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy, hadd_self]
  have hχ_sum : ∑ x : K, χ x = 0 := by
    obtain ⟨a, ha⟩ := hTr_ne_zero
    have ha1 : Tr a = 1 := (hTr_bool a).resolve_left ha
    have hshift : ∑ x : K, χ x = ∑ x : K, χ (x + a) :=
      (Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl).symm
    have hneg : ∑ x : K, χ (x + a) = -∑ x : K, χ x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hχ_add]; simp [χ, ha1]
    linarith
  have hTr_as_surj : ∀ c : K, Tr c = 0 → ∃ u : K, u ^ 2 + u = c := by
    let φ : K →+ K :=
      { toFun := fun z => z ^ 2 + z
        map_zero' := by simp
        map_add' := fun x y => by rw [hpow2_add]; ring }
    let trHom : K →+ K :=
      { toFun := Tr, map_zero' := hTr_zero, map_add' := hTr_add }
    have hle : φ.range ≤ trHom.ker := by rintro _ ⟨z, rfl⟩; exact hTr_as z
    have hcard_kerφ : Nat.card φ.ker = 2 := by
      have hset : (φ.ker : Set K) = {0, 1} := by
        ext z
        change z ^ 2 + z = 0 ↔ z ∈ ({0, 1} : Set K)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro h
          have : z * (z + 1) = 0 := by rw [← h]; ring
          rcases mul_eq_zero.1 this with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (by have := congrArg (· + 1) h1; simpa [add_assoc, hadd_self] using this)
        · rintro (rfl | rfl)
          · simp
          · simp [hadd_self]
      change Nat.card (φ.ker : Set K) = 2
      rw [Nat.card_coe_set_eq, hset, Set.ncard_pair zero_ne_one]
    have hcard_imφ : Nat.card φ.range = 2 ^ (e - 1) := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
      have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv
      rw [h2, hcard_kerφ, Nat.card_eq_fintype_card, hcardK] at h1
      have hpow : 2 ^ e = 2 ^ (e - 1) * 2 := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      omega
    have hcard_imTr : Nat.card trHom.range = 2 := by
      obtain ⟨a, ha⟩ := hTr_ne_zero
      have ha1 : Tr a = 1 := (hTr_bool a).resolve_left ha
      have hset : (trHom.range : Set K) = {0, 1} := by
        ext y; constructor
        · rintro ⟨x, rfl⟩; exact hTr_bool x
        · rintro (rfl | rfl)
          · exact ⟨0, hTr_zero⟩
          · exact ⟨a, ha1⟩
      change Nat.card (trHom.range : Set K) = 2
      rw [Nat.card_coe_set_eq, hset, Set.ncard_pair zero_ne_one]
    have hcard_kerTr : Nat.card trHom.ker = 2 ^ (e - 1) := by
      have h1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup trHom.ker
      have h2 := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange trHom).toEquiv
      rw [h2, hcard_imTr, Nat.card_eq_fintype_card, hcardK] at h1
      have hpow : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
      omega
    have heq : φ.range = trHom.ker := by
      let _ : Fintype φ.range := Fintype.ofFinite _
      let _ : Fintype trHom.ker := Fintype.ofFinite _
      have hsub : (φ.range : Set K) ⊆ (trHom.ker : Set K) := hle
      have hnc : (trHom.ker : Set K).ncard ≤ (φ.range : Set K).ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        change Nat.card trHom.ker ≤ Nat.card φ.range
        rw [hcard_kerTr, hcard_imφ]
      have heqS : (φ.range : Set K) = (trHom.ker : Set K) :=
        Set.eq_of_subset_of_ncard_le hsub hnc
      ext x; exact Set.ext_iff.1 heqS x
    intro c hc
    have hmem : c ∈ φ.range := by rw [heq]; exact hc
    exact hmem
  -- Shifted quadratic forms `Q_r(x) = Q(x) + (B x r)^2` and bijection with `{r | Tr (Q r) = 0}`.
  let QShift : V → QuadraticForm K V := fun r =>
    { toFun := fun x => Q x + (B x r) ^ 2
      toFun_smul := fun a x => by
        rw [QuadraticMap.map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, mul_pow]; ring
      exists_companion' := ⟨B, fun x y => by
        dsimp only [B]
        rw [QuadraticMap.map_add Q, map_add, LinearMap.add_apply, hpow2_add]
        simp only [QuadraticMap.polarBilin_apply_apply]; ring⟩ }
  have hQShift_inj : Function.Injective QShift := fun r₁ r₂ h => by
    have h0 : ∀ x, B x (r₁ - r₂) = 0 := fun x => by
      have hx : Q x + (B x r₁) ^ 2 = Q x + (B x r₂) ^ 2 := congrArg (fun q : QuadraticForm K V => q x) h
      have hsq : (B x r₁) ^ 2 = (B x r₂) ^ 2 := add_left_cancel hx
      have hB : B x r₁ = B x r₂ := hsq_inj hsq
      rw [map_sub, hB, sub_self]
    exact sub_eq_zero.1 (hQnd.2 _ h0)
  -- Action of `Sp` on `QForms` preserves `{Q_r | Tr (Q r) = 0}` and acts transitively on it!
  let actQ : Sp K V B → QuadraticForm K V → QuadraticForm K V := fun g Q' =>
    Q'.comp (Classical.choose g.2).symm.toLinearMap
  have hact_transv : ∀ (v : V) (c : K) (g : Sp K V B), (∀ x, g.1 x = x + (c * B v x) • v) →
      ∀ r : V, ∃ r' : V, actQ g (QShift r) = QShift r' ∧ Tr (Q r') = Tr (Q r) := by
    intro v c g hg r
    have hLg := Classical.choose_spec g.2
    have hginv : ∀ x, (Classical.choose g.2).symm x = x + (c * B v x) • v := fun x => by
      have h1 : g.1 (x + (c * B v x) • v) = x := by
        rw [hg, map_add, map_smul, smul_eq_mul, hBa v, mul_zero, add_zero, add_assoc, ← add_smul,
          hadd_self, zero_smul, add_zero]
      have hLapp : ∀ y, (Classical.choose g.2) y = g.1 y := fun y =>
        congrArg (fun e : Perm V => e y) hLg.2
      apply (Classical.choose g.2).injective
      rw [(Classical.choose g.2).apply_symm_apply, hLapp]; exact h1.symm
    let lam : K := c * sqrtK (Q v) + sqrtK c + c * B v r
    refine ⟨r + lam • v, ?_, ?_⟩
    · ext x
      change Q ((Classical.choose g.2).symm x) + (B ((Classical.choose g.2).symm x) r) ^ 2 =
        Q x + (B x (r + lam • v)) ^ 2
      rw [hginv, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, ← QuadraticMap.polarBilin_apply_apply,
        map_smul, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hpow2_add,
        map_add, map_smul, hpow2_add, hBsym x v]
      simp only [smul_eq_mul, mul_pow]
      have hlam_sq : lam ^ 2 = c ^ 2 * Q v + c + c ^ 2 * (B v r) ^ 2 := by
        dsimp only [lam]; rw [hpow2_add, hpow2_add, mul_pow, mul_pow, hsqrt_sq, hsqrt_sq]
      rw [hlam_sq]; ring
    · let z : K := c * Q v + c * sqrtK (Q v) * B v r + sqrtK c * B v r
      have hdiff : Q (r + lam • v) + Q r = z ^ 2 + z := by
        rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, ← QuadraticMap.polarBilin_apply_apply,
          map_smul, hBsym r v]
        simp only [smul_eq_mul]
        have hlam_sq : lam ^ 2 = c ^ 2 * Q v + c + c ^ 2 * (B v r) ^ 2 := by
          dsimp only [lam]; rw [hpow2_add, hpow2_add, mul_pow, mul_pow, hsqrt_sq, hsqrt_sq]
        have hz_sq : z ^ 2 = c ^ 2 * (Q v) ^ 2 + c ^ 2 * Q v * (B v r) ^ 2 + c * (B v r) ^ 2 := by
          dsimp only [z]; rw [hpow2_add, hpow2_add, mul_pow, mul_pow, mul_pow, mul_pow, hsqrt_sq, hsqrt_sq]
        have hQr0 : Q r + Q r = 0 := hadd_self (Q r)
        have h1 : Q r + lam * lam * Q v + lam * B v r + Q r = lam ^ 2 * Q v + lam * B v r := by
          linear_combination hQr0
        rw [h1, hlam_sq, hz_sq]; dsimp only [lam, z]; ring
      have htr0 : Tr (Q (r + lam • v)) + Tr (Q r) = 0 := by
        rw [← hTr_add, hdiff]; exact hTr_as z
      have := congrArg (· + Tr (Q r)) htr0
      simpa [add_assoc, hadd_self] using this
  have hact_all : ∀ g : Sp K V B, ∃ r : V, actQ g Q = QShift r ∧ Tr (Q r) = 0 := by
    intro g
    have hBoth : ∀ g ∈ Sp K V B,
        (∀ r : V, ∃ r' : V, (∀ x, QShift r (g x) = QShift r' x) ∧ Tr (Q r') = Tr (Q r)) ∧
        (∀ r : V, ∃ r' : V, (∀ x, QShift r (g⁻¹ x) = QShift r' x) ∧ Tr (Q r') = Tr (Q r)) := by
      intro g hg
      rw [Sp_eq_closure_symplecticTransvections_proved B hBa hQnd] at hg
      induction hg using Subgroup.closure_induction with
      | mem t ht =>
        obtain ⟨v, c, ht_eq⟩ := ht
        have ht_sp : t ∈ Sp K V B := by
          rw [Sp_eq_closure_symplecticTransvections_proved B hBa hQnd]
          exact Subgroup.subset_closure ⟨v, c, ht_eq⟩
        have ht_inv : t⁻¹ = t := Equiv.ext fun x => t.injective (by
          rw [perm_apply_inv_self, ht_eq, ht_eq, map_add, map_smul, smul_eq_mul, hBa v,
            mul_zero, add_zero, add_assoc, ← add_smul, hadd_self, zero_smul, add_zero])
        have h1 : ∀ r : V, ∃ r' : V, (∀ x, QShift r (t⁻¹ x) = QShift r' x) ∧ Tr (Q r') = Tr (Q r) := fun r => by
          obtain ⟨r', hr', htr'⟩ := hact_transv v c ⟨t, ht_sp⟩ ht_eq r
          refine ⟨r', fun x => ?_, htr'⟩
          have h := congrArg (fun q : QuadraticForm K V => q x) hr'
          have hinv : (Classical.choose ht_sp).symm x = t⁻¹ x := t.injective (by
            have hLapp : ∀ y, (Classical.choose ht_sp) y = t y := fun y =>
              congrArg (fun e : Perm V => e y) (Classical.choose_spec ht_sp).2
            rw [perm_apply_inv_self, ← hLapp]; exact (Classical.choose ht_sp).apply_symm_apply x)
          simpa [actQ, hinv] using h
        exact ⟨fun r => by simpa [ht_inv] using h1 r, h1⟩
      | one => exact ⟨fun r => ⟨r, fun _ => rfl, rfl⟩, fun r => ⟨r, fun _ => rfl, rfl⟩⟩
      | mul a b _ _ iha ihb =>
        refine ⟨fun r => ?_, fun r => ?_⟩
        · obtain ⟨r₁, hr₁, htr₁⟩ := iha.1 r
          obtain ⟨r₂, hr₂, htr₂⟩ := ihb.1 r₁
          exact ⟨r₂, fun x => (hr₁ (b x)).trans (hr₂ x), htr₂.trans htr₁⟩
        · obtain ⟨r₁, hr₁, htr₁⟩ := ihb.2 r
          obtain ⟨r₂, hr₂, htr₂⟩ := iha.2 r₁
          exact ⟨r₂, fun x => (hr₁ (a⁻¹ x)).trans (hr₂ x), htr₂.trans htr₁⟩
      | inv a _ iha =>
        exact ⟨iha.2, fun r => by simpa using iha.1 r⟩
    obtain ⟨r, hr, htr⟩ := (hBoth g.1 g.2).2 0
    have hQ0 : QShift 0 = Q := by ext x; simp [QShift]
    have htr0 : Tr (Q 0) = 0 := by rw [map_zero]; exact hTr_zero
    rw [htr0] at htr
    refine ⟨r, ?_, htr⟩
    ext x
    have hinv : (Classical.choose g.2).symm x = g.1⁻¹ x := g.1.injective (by
      have hLapp : ∀ y, (Classical.choose g.2) y = g.1 y := fun y =>
        congrArg (fun e : Perm V => e y) (Classical.choose_spec g.2).2
      rw [perm_apply_inv_self, ← hLapp]; exact (Classical.choose g.2).apply_symm_apply x)
    have h1 := hr x; rw [hQ0] at h1
    simpa [actQ, hinv] using h1
  -- Conversely, every `r` with `Tr (Q r) = 0` is hit by a SINGLE transvection `t_{r, c}`.
  have hhit_all : ∀ r : V, Tr (Q r) = 0 → ∃ g : Sp K V B, actQ g Q = QShift r := by
    intro r hr
    by_cases hQr : Q r = 0
    · let t : Perm V :=
        { toFun := fun x => x + (1 * B r x) • r
          invFun := fun x => x + (1 * B r x) • r
          left_inv := fun x => by
            simp only [map_add, map_smul, smul_eq_mul, hBa r, mul_zero, add_zero, add_assoc,
              ← add_smul, hadd_self, zero_smul, add_zero]
          right_inv := fun x => by
            simp only [map_add, map_smul, smul_eq_mul, hBa r, mul_zero, add_zero, add_assoc,
              ← add_smul, hadd_self, zero_smul, add_zero] }
      have ht_sp : t ∈ Sp K V B := by
        rw [Sp_eq_closure_symplecticTransvections_proved B hBa hQnd]
        exact Subgroup.subset_closure ⟨r, 1, fun _ => rfl⟩
      refine ⟨⟨t, ht_sp⟩, ?_⟩
      ext x
      have hinv : (Classical.choose ht_sp).symm x = x + (1 * B r x) • r := by
        have h1 : t (x + (1 * B r x) • r) = x := t.left_inv x
        have hLapp : ∀ y, (Classical.choose ht_sp) y = t y := fun y =>
          congrArg (fun e : Perm V => e y) (Classical.choose_spec ht_sp).2
        apply (Classical.choose ht_sp).injective
        rw [(Classical.choose ht_sp).apply_symm_apply, hLapp]; exact h1.symm
      change Q ((Classical.choose ht_sp).symm x) = Q x + (B x r) ^ 2
      rw [hinv, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQr, smul_zero, add_zero,
        ← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul, one_mul, hBsym x r]; ring
    · obtain ⟨u, hu⟩ := hTr_as_surj (Q r) hr
      let c : K := u / Q r
      let t : Perm V :=
        { toFun := fun x => x + (c * B r x) • r
          invFun := fun x => x + (c * B r x) • r
          left_inv := fun x => by
            simp only [map_add, map_smul, smul_eq_mul, hBa r, mul_zero, add_zero, add_assoc,
              ← add_smul, hadd_self, zero_smul, add_zero]
          right_inv := fun x => by
            simp only [map_add, map_smul, smul_eq_mul, hBa r, mul_zero, add_zero, add_assoc,
              ← add_smul, hadd_self, zero_smul, add_zero] }
      have ht_sp : t ∈ Sp K V B := by
        rw [Sp_eq_closure_symplecticTransvections_proved B hBa hQnd]
        exact Subgroup.subset_closure ⟨r, c, fun _ => rfl⟩
      refine ⟨⟨t, ht_sp⟩, ?_⟩
      ext x
      have hinv : (Classical.choose ht_sp).symm x = x + (c * B r x) • r := by
        have h1 : t (x + (c * B r x) • r) = x := t.left_inv x
        have hLapp : ∀ y, (Classical.choose ht_sp) y = t y := fun y =>
          congrArg (fun e : Perm V => e y) (Classical.choose_spec ht_sp).2
        apply (Classical.choose ht_sp).injective
        rw [(Classical.choose ht_sp).apply_symm_apply, hLapp]; exact h1.symm
      change Q ((Classical.choose ht_sp).symm x) = Q x + (B x r) ^ 2
      rw [hinv, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, ← QuadraticMap.polarBilin_apply_apply,
        map_smul, hBsym x r]
      simp only [smul_eq_mul]
      have hc_id : c ^ 2 * Q r + c = 1 := by
        calc c ^ 2 * Q r + c = (u ^ 2 + u) / Q r := by dsimp only [c]; field_simp [hQr]
          _ = Q r / Q r := by rw [hu]
          _ = 1 := div_self hQr
      calc Q x + c * B r x * (c * B r x) * Q r + c * B r x * B r x
          = Q x + (c ^ 2 * Q r + c) * (B r x) ^ 2 := by ring
        _ = Q x + (B r x) ^ 2 := by rw [hc_id, one_mul]
  -- Bijection `Sp / GOV ≃ {r : V // Tr (Q r) = 0}`.
  have hGOV_le_Sp : GOV K V Q ≤ Sp K V B := by
    rintro g ⟨L, rfl, hQL⟩
    refine ⟨L, fun x y => ?_, rfl⟩
    simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← map_add, hQL]
  have hidx_eq : ((GOV K V Q).subgroupOf (Sp K V B)).index = Nat.card {r : V // Tr (Q r) = 0} := by
    change Nat.card (Sp K V B ⧸ (GOV K V Q).subgroupOf (Sp K V B)) = _
    let f : Sp K V B → {r : V // Tr (Q r) = 0} := fun g =>
      ⟨Classical.choose (hact_all g), (Classical.choose_spec (hact_all g)).2⟩
    have hf_eq : ∀ g : Sp K V B, actQ g Q = QShift (f g).1 := fun g => (Classical.choose_spec (hact_all g)).1
    have hf_fib : ∀ g₁ g₂ : Sp K V B, f g₁ = f g₂ ↔ (g₁⁻¹ * g₂ : Sp K V B) ∈ (GOV K V Q).subgroupOf (Sp K V B) := by
      intro g₁ g₂
      have hact_eq : f g₁ = f g₂ ↔ actQ g₁ Q = actQ g₂ Q :=
        ⟨fun h => by rw [hf_eq, hf_eq, h], fun h => Subtype.ext (hQShift_inj (by rw [← hf_eq, ← hf_eq, h]))⟩
      rw [hact_eq]
      constructor
      · intro h
        let L₁ := Classical.choose g₁.2; let L₂ := Classical.choose g₂.2
        have hL1 : ∀ y, L₁ y = g₁.1 y := fun y => congrArg (fun e : Perm V => e y) (Classical.choose_spec g₁.2).2
        have hL2 : ∀ y, L₂ y = g₂.1 y := fun y => congrArg (fun e : Perm V => e y) (Classical.choose_spec g₂.2).2
        refine ⟨L₂.trans L₁.symm, ?_, fun x => ?_⟩
        · apply Equiv.ext; intro v; change (g₁.1)⁻¹ (g₂.1 v) = L₁.symm (L₂ v)
          exact g₁.1.injective (by rw [perm_apply_inv_self, ← hL1, L₁.apply_symm_apply, hL2])
        · have hx := congrArg (fun q : QuadraticForm K V => q (L₂ x)) h
          simpa [actQ, L₁, L₂] using hx
      · rintro ⟨L, hL, hQL⟩
        ext x
        have h1 : L ((Classical.choose g₂.2).symm x) = (Classical.choose g₁.2).symm x := by
          apply g₁.1.injective
          have hL1 : ∀ y, (Classical.choose g₁.2) y = g₁.1 y := fun y =>
            congrArg (fun e : Perm V => e y) (Classical.choose_spec g₁.2).2
          have hL2 : ∀ y, (Classical.choose g₂.2) y = g₂.1 y := fun y =>
            congrArg (fun e : Perm V => e y) (Classical.choose_spec g₂.2).2
          have hLapp : ∀ v, L v = (g₁.1)⁻¹ (g₂.1 v) := fun v => congrArg (fun π : Perm V => π v) hL.symm
          rw [hLapp, perm_apply_inv_self, ← hL2, ← hL1, (Classical.choose g₂.2).apply_symm_apply,
            (Classical.choose g₁.2).apply_symm_apply]
        change Q ((Classical.choose g₁.2).symm x) = Q ((Classical.choose g₂.2).symm x)
        rw [← h1, hQL]
    have hsurj : Function.Surjective f := fun ⟨r, hr⟩ => by
      obtain ⟨g, hg⟩ := hhit_all r hr
      exact ⟨g, Subtype.ext (hQShift_inj ((hf_eq g).symm.trans hg))⟩
    let qf : Sp K V B ⧸ (GOV K V Q).subgroupOf (Sp K V B) → {r : V // Tr (Q r) = 0} :=
      Quotient.lift f fun a b hab => (hf_fib a b).2 (QuotientGroup.leftRel_apply.1 hab)
    refine Nat.card_congr (Equiv.ofBijective qf ⟨fun q₁ q₂ h => ?_, fun y => by
      obtain ⟨g, rfl⟩ := hsurj y; exact ⟨g, rfl⟩⟩)
    induction q₁ using Quotient.inductionOn with
    | h a =>
      induction q₂ using Quotient.inductionOn with
      | h b => exact QuotientGroup.eq.2 ((hf_fib a b).1 h)
  -- Compute `∑_{r : V} χ(Q r) = ± q^m` by induction on `m` (peeling off any 2D nondeg plane `B e f = 1`).
  have hchar_sum : ∀ (k : ℕ) (W : Type) [AddCommGroup W] [Module K W] [Fintype W]
      (QW : QuadraticForm K W), (QuadraticMap.polarBilin QW).Nondegenerate →
      Module.finrank K W = 2 * k →
      ∑ r : W, χ (QW r) = (2 ^ e : ℤ) ^ k ∨ ∑ r : W, χ (QW r) = -((2 ^ e : ℤ) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro W _ _ _ QW _ hdim
      have hsub : Subsingleton W := Module.finrank_zero_iff.1 (by simpa using hdim)
      have huniv : (Finset.univ : Finset W) = {0} := by
        ext x; simp [Subsingleton.elim x 0]
      rw [huniv, Finset.sum_singleton, map_zero, pow_zero]
      exact Or.inl (by simp [χ, hTr_zero])
    | succ k ih =>
      intro W _ _ _ QW hQWnd hdim
      have hBW_alt : (QuadraticMap.polarBilin QW).IsAlt := fun x => by
        change QuadraticMap.polar QW x x = 0
        rw [QuadraticMap.polar_self, show (2 : ℕ) • QW x = (2 : K) * QW x by simp [nsmul_eq_mul], h2zero, zero_mul]
      have hnt : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by omega)
      obtain ⟨e₀, he₀⟩ := exists_ne (0 : W)
      obtain ⟨w₀, hw₀⟩ : ∃ w, QuadraticMap.polarBilin QW e₀ w ≠ 0 := by
        by_contra hall; push Not at hall; exact he₀ (hQWnd.1 e₀ hall)
      let f₀ : W := (QuadraticMap.polarBilin QW e₀ w₀)⁻¹ • w₀
      have hef : QuadraticMap.polarBilin QW e₀ f₀ = 1 := by
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
      have hfe : QuadraticMap.polarBilin QW f₀ e₀ = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef
      have he00 : QuadraticMap.polarBilin QW e₀ e₀ = 0 := hBW_alt e₀
      have hf00 : QuadraticMap.polarBilin QW f₀ f₀ = 0 := hBW_alt f₀
      let H : Submodule K W := K ∙ e₀ ⊔ K ∙ f₀
      let U : Submodule K W :=
        LinearMap.ker (QuadraticMap.polarBilin QW e₀) ⊓ LinearMap.ker (QuadraticMap.polarBilin QW f₀)
      have hW_add_self : ∀ v : W, v + v = 0 := fun v => by
        rw [← two_smul ℕ, ← Nat.cast_smul_eq_nsmul K, Nat.cast_ofNat, h2zero, zero_smul]
      have hmemU : ∀ v : W, v + ((QuadraticMap.polarBilin QW f₀ v) • e₀ + (QuadraticMap.polarBilin QW e₀ v) • f₀) ∈ U := fun v => by
        refine ⟨?_, ?_⟩ <;> change QuadraticMap.polarBilin QW _ _ = 0 <;>
          simp only [map_add, map_smul, smul_eq_mul, he00, hf00, hef, hfe, mul_zero, mul_one,
            zero_add, add_zero, hadd_self]
      have hdisj : Disjoint H U := by
        rw [Submodule.disjoint_def]; intro x hxH hxU
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have h1 : QuadraticMap.polarBilin QW e₀ (c₁ • e₀ + c₂ • f₀) = 0 := hxU.1
        have h2 : QuadraticMap.polarBilin QW f₀ (c₁ • e₀ + c₂ • f₀) = 0 := hxU.2
        simp only [map_add, map_smul, smul_eq_mul, he00, hf00, hef, hfe, mul_zero, mul_one,
          zero_add, add_zero] at h1 h2
        rw [h1, h2]; simp
      have hsup : H ⊔ U = ⊤ := by
        rw [eq_top_iff]; intro v _
        let c₁ := QuadraticMap.polarBilin QW f₀ v
        let c₂ := QuadraticMap.polarBilin QW e₀ v
        have hv_eq : v = (c₁ • e₀ + c₂ • f₀) + (v + (c₁ • e₀ + c₂ • f₀)) := by
          calc v = v + 0 := (add_zero v).symm
            _ = v + ((c₁ • e₀ + c₂ • f₀) + (c₁ • e₀ + c₂ • f₀)) := by rw [hW_add_self]
            _ = (c₁ • e₀ + c₂ • f₀) + (v + (c₁ • e₀ + c₂ • f₀)) := by abel
        rw [hv_eq]
        exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          (Submodule.smul_mem _ _ (Submodule.subset_span rfl))) (hmemU v)
      have hUdim : Module.finrank K U = 2 * k := by
        have hHdim : Module.finrank K H = 2 := by
          have hli : LinearIndependent K ![e₀, f₀] := LinearIndependent.pair_iff.2 fun s t hst => by
            have h1 := congrArg (QuadraticMap.polarBilin QW e₀) hst
            have h2 := congrArg (QuadraticMap.polarBilin QW f₀) hst
            simp only [map_add, map_smul, map_zero, smul_eq_mul, he00, hf00, hef, hfe,
              mul_zero, mul_one, zero_add, add_zero] at h1 h2
            exact ⟨h2, h1⟩
          have hr : Set.range ![e₀, f₀] = {e₀, f₀} := by
            ext x
            simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
              Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
          have hsp : Submodule.span K (Set.range ![e₀, f₀]) = H := by
            rw [hr, Submodule.span_insert]
          rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
        rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdim, hHdim] at h1; omega
      have hQU_sepL : ∀ u : U, (∀ v : U, QuadraticMap.polarBilin (QW.comp U.subtype) u v = 0) → u = 0 := by
        intro u hu
        refine Subtype.ext (hQWnd.1 u.1 fun w => ?_)
        obtain ⟨h, hh, u', hu', rfl⟩ := Submodule.mem_sup.1 (show w ∈ H ⊔ U by rw [hsup]; trivial)
        rw [map_add]
        have h1 : QuadraticMap.polarBilin QW u.1 h = 0 := by
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hh
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
          have hu_e : QuadraticMap.polarBilin QW u.1 e₀ = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.1
          have hu_f : QuadraticMap.polarBilin QW u.1 f₀ = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact u.2.2
          rw [map_add, map_smul, map_smul, hu_e, hu_f]; simp
        have h2 : QuadraticMap.polarBilin QW u.1 u' = 0 := by
          have := hu ⟨u', hu'⟩; simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using this
        rw [h1, h2, add_zero]
      have hQUnd : (QuadraticMap.polarBilin (QW.comp U.subtype)).Nondegenerate :=
        ⟨hQU_sepL, fun v hv => hQU_sepL v fun u => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]
          exact hv u⟩
      let _ : Fintype U := Fintype.ofFinite U
      have hIHU := ih U (QW.comp U.subtype) hQUnd hUdim
      -- Product equivalence `W ≃ (K × K) × U`.
      let eW : (K × K) × U ≃ W :=
        { toFun := fun p => p.1.1 • e₀ + p.1.2 • f₀ + p.2.1
          invFun := fun v => ((QuadraticMap.polarBilin QW f₀ v, QuadraticMap.polarBilin QW e₀ v),
            ⟨v + ((QuadraticMap.polarBilin QW f₀ v) • e₀ + (QuadraticMap.polarBilin QW e₀ v) • f₀), hmemU v⟩)
          left_inv := fun ⟨⟨x, y⟩, u⟩ => by
            have heu : QuadraticMap.polarBilin QW e₀ u.1 = 0 := u.2.1
            have hfu : QuadraticMap.polarBilin QW f₀ u.1 = 0 := u.2.2
            have hbf : QuadraticMap.polarBilin QW f₀ (x • e₀ + y • f₀ + u.1) = x := by
              simp only [map_add, map_smul, smul_eq_mul, hf00, hfe, hfu, mul_zero, mul_one, add_zero]
            have hbe : QuadraticMap.polarBilin QW e₀ (x • e₀ + y • f₀ + u.1) = y := by
              simp only [map_add, map_smul, smul_eq_mul, he00, hef, heu, mul_zero, mul_one, zero_add, add_zero]
            ext
            · exact hbf
            · exact hbe
            · dsimp only; rw [hbf, hbe]
              calc x • e₀ + y • f₀ + u.1 + (x • e₀ + y • f₀)
                  = ((x • e₀ + y • f₀) + (x • e₀ + y • f₀)) + u.1 := by abel
                _ = u.1 := by rw [hW_add_self, zero_add]
          right_inv := fun v => by
            dsimp only
            let c₁ := QuadraticMap.polarBilin QW f₀ v; let c₂ := QuadraticMap.polarBilin QW e₀ v
            calc c₁ • e₀ + c₂ • f₀ + (v + (c₁ • e₀ + c₂ • f₀))
                = ((c₁ • e₀ + c₂ • f₀) + (c₁ • e₀ + c₂ • f₀)) + v := by abel
              _ = v := by rw [hW_add_self, zero_add] }
      have hQsplit : ∀ (x y : K) (u : U),
          QW (x • e₀ + y • f₀ + u.1) = QW e₀ * x ^ 2 + x * y + QW f₀ * y ^ 2 + QW u.1 := fun x y u => by
        have heu : QuadraticMap.polarBilin QW e₀ u.1 = 0 := u.2.1
        have hfu : QuadraticMap.polarBilin QW f₀ u.1 = 0 := u.2.2
        rw [QuadraticMap.map_add QW, QuadraticMap.map_add QW, QuadraticMap.map_smul QW, QuadraticMap.map_smul QW,
          ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hef, heu, hfu, mul_zero, add_zero]; ring
      -- 2D plane character sum: `∑_{x, y} χ(a x^2 + x y + b y^2) = q * χ(a * b)`.
      have h2D : ∑ p : K × K, χ (QW e₀ * p.1 ^ 2 + p.1 * p.2 + QW f₀ * p.2 ^ 2) =
          (2 ^ e : ℤ) * χ (QW e₀ * QW f₀) := by
        rw [Fintype.sum_prod_type]
        set a := QW e₀; set b := QW f₀
        have hinner : ∀ x : K, ∑ y : K, χ (a * x ^ 2 + x * y + b * y ^ 2) =
            if x = sqrtK b then (2 ^ e : ℤ) * χ (a * b) else 0 := by
          intro x
          have hterm : ∀ y : K, χ (a * x ^ 2 + x * y + b * y ^ 2) =
              χ (a * x ^ 2) * χ ((x + sqrtK b) * y) := fun y => by
            have htr_b : Tr (b * y ^ 2) = Tr (sqrtK b * y) := by
              rw [← hTr_sq (sqrtK b * y), mul_pow, hsqrt_sq]
            have htr_eq : Tr (a * x ^ 2 + x * y + b * y ^ 2) = Tr (a * x ^ 2 + (x + sqrtK b) * y) := by
              rw [hTr_add, hTr_add, hTr_add, htr_b, add_mul, hTr_add]; ring
            dsimp only [χ]; rw [htr_eq]
            exact hχ_add (a * x ^ 2) ((x + sqrtK b) * y)
          simp_rw [hterm, ← Finset.mul_sum]
          split_ifs with hx
          · subst hx
            simp_rw [hadd_self, zero_mul]
            simp only [Finset.sum_const, Finset.card_univ, hcardK, χ, hTr_zero, ↓reduceIte,
              nsmul_eq_mul, hsqrt_sq, Nat.cast_pow, Nat.cast_ofNat]
            ring
          · have hne : x + sqrtK b ≠ 0 := fun h0 => hx (by
              have := congrArg (· + sqrtK b) h0; simpa [add_assoc, hadd_self] using this)
            have hsum0 : ∑ y : K, χ ((x + sqrtK b) * y) = 0 :=
              (Fintype.sum_equiv (Equiv.mulLeft₀ (x + sqrtK b) hne)
                (fun y => χ ((x + sqrtK b) * y)) χ fun _ => rfl).trans hχ_sum
            rw [hsum0, mul_zero]
        simp_rw [hinner]
        rw [Finset.sum_ite_eq' Finset.univ (sqrtK b)]
        simp
      have hfactor : ∑ r : W, χ (QW r) =
          (∑ p : K × K, χ (QW e₀ * p.1 ^ 2 + p.1 * p.2 + QW f₀ * p.2 ^ 2)) *
            ∑ u : U, χ (QW u.1) := by
        rw [← Fintype.sum_equiv eW (fun p => χ (QW (eW p))) (fun r => χ (QW r)) fun _ => rfl,
          Fintype.sum_prod_type]
        have hstep : ∀ (p : K × K) (u : U), χ (QW (eW (p, u))) =
            χ (QW e₀ * p.1 ^ 2 + p.1 * p.2 + QW f₀ * p.2 ^ 2) * χ (QW u.1) := fun p u => by
          change χ (QW (p.1 • e₀ + p.2 • f₀ + u.1)) = _
          rw [hQsplit, hχ_add]
        simp_rw [hstep, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfactor, h2D]
      change ∑ u : U, χ (QW u.1) = (2 ^ e : ℤ) ^ k ∨ ∑ u : U, χ (QW u.1) = -((2 ^ e : ℤ) ^ k) at hIHU
      have hχab : χ (QW e₀ * QW f₀) = 1 ∨ χ (QW e₀ * QW f₀) = -1 := by
        dsimp only [χ]; split_ifs <;> simp
      rcases hχab with h1 | h1 <;> rcases hIHU with h2 | h2
      · left; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
      · right; rw [h1, h2]; ring
      · left; rw [h1, h2]; ring
  have hS := hchar_sum m V Q hQnd (by rw [Module.finrank_fin_fun])
  -- Relate `Nat.card {r : V // Tr (Q r) = 0}` to `∑ r : V, χ (Q r)`.
  have h2card : (2 : ℤ) * (Nat.card {r : V // Tr (Q r) = 0} : ℤ) =
      (2 ^ e : ℤ) ^ (2 * m) + ∑ r : V, χ (Q r) := by
    have hVcard : (Fintype.card V : ℤ) = (2 ^ e : ℤ) ^ (2 * m) := by
      have hnat : Fintype.card V = (2 ^ e) ^ (2 * m) := by
        rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin (2 * m)),
          Fintype.card_fin, Nat.card_eq_fintype_card, hcardK]
      rw [hnat]; push_cast; rfl
    have hsum_split : ∑ r : V, χ (Q r) =
        (Nat.card {r : V // Tr (Q r) = 0} : ℤ) - (Nat.card {r : V // Tr (Q r) ≠ 0} : ℤ) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have h1 : ∑ r : V, χ (Q r) = ∑ r ∈ Finset.univ.filter (fun r : V => Tr (Q r) = 0), (1 : ℤ) +
          ∑ r ∈ Finset.univ.filter (fun r : V => ¬ Tr (Q r) = 0), (-1 : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : V => Tr (Q r) = 0)]
        congr 1
        · exact Finset.sum_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; simp [χ, hr.2]
        · exact Finset.sum_congr rfl fun r hr => by simp only [Finset.mem_filter] at hr; simp [χ, hr.2]
      rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
        ← Fintype.card_subtype, ← Fintype.card_subtype]; ring
    have htot : (Nat.card {r : V // Tr (Q r) = 0} : ℤ) + (Nat.card {r : V // Tr (Q r) ≠ 0} : ℤ) =
        (Fintype.card V : ℤ) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hnat : Fintype.card {r : V // Tr (Q r) = 0} + Fintype.card {r : V // Tr (Q r) ≠ 0} =
          Fintype.card V := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        exact Finset.card_filter_add_card_filter_not (fun r : V => Tr (Q r) = 0)
      exact_mod_cast hnat
    linarith
  -- Now deduce `[Sp : GOV] ∤ (2^e)^(2*m)`: otherwise an odd factor `q^m ± 1 > 1` divides `2^(2me + 1)`.
  intro hdvd
  rw [hidx_eq] at hdvd
  set N := Nat.card {r : V // Tr (Q r) = 0}
  have h2N : 2 * N = (2 ^ e) ^ m * ((2 ^ e) ^ m + 1) ∨ 2 * N = (2 ^ e) ^ m * ((2 ^ e) ^ m - 1) := by
    have hpow2 : ((2 ^ e : ℤ) ^ m) * ((2 ^ e : ℤ) ^ m) = (2 ^ e : ℤ) ^ (2 * m) := by
      rw [← pow_add, show m + m = 2 * m by omega]
    rcases hS with hS | hS
    · left
      have hz : ((2 * N : ℕ) : ℤ) = (((2 ^ e) ^ m * ((2 ^ e) ^ m + 1) : ℕ) : ℤ) := by
        push_cast; linarith
      exact_mod_cast hz
    · right
      have hqm1 : 1 ≤ (2 ^ e) ^ m := Nat.one_le_pow m (2 ^ e) (pow_pos (by norm_num) e)
      have hz : ((2 * N : ℕ) : ℤ) = (((2 ^ e) ^ m * ((2 ^ e) ^ m - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hqm1]; push_cast; linarith
      exact_mod_cast hz
  have hqm4 : 4 ≤ (2 ^ e) ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (e * m) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ = (2 ^ e) ^ m := pow_mul 2 e m
  have hdvd2 : 2 * N ∣ 2 ^ (2 * m * e + 1) := by
    have h1 : 2 * N ∣ 2 * (2 ^ e) ^ (2 * m) := Nat.mul_dvd_mul_left 2 hdvd
    rwa [← pow_mul, mul_comm e (2 * m), ← pow_succ'] at h1
  have hodd_not_dvd : ∀ k : ℕ, Odd k → 1 < k → ¬ k ∣ 2 ^ (2 * m * e + 1) := fun k hodd hgt hd => by
    have hcop : Nat.Coprime k (2 ^ (2 * m * e + 1)) := (Nat.coprime_two_right.2 hodd).pow_right _
    have h1 := Nat.dvd_gcd dvd_rfl hd
    rw [hcop.gcd_eq_one, Nat.dvd_one] at h1; omega
  have hqm_even : Even ((2 ^ e) ^ m) := by
    have : (2 ^ e) ^ m = 2 ^ (e * m) := (pow_mul 2 e m).symm
    rw [this]; exact even_iff_two_dvd.2 (dvd_pow_self 2 (by nlinarith))
  rcases h2N with h | h
  · have hodd : Odd ((2 ^ e) ^ m + 1) := hqm_even.add_one
    exact hodd_not_dvd _ hodd (by omega) ((dvd_mul_left _ _).trans (h ▸ hdvd2))
  · have hodd : Odd ((2 ^ e) ^ m - 1) := by
      obtain ⟨r, hr⟩ := hqm_even
      exact ⟨r - 1, by omega⟩
    exact hodd_not_dvd _ hodd (by omega) ((dvd_mul_left _ _).trans (h ▸ hdvd2))


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

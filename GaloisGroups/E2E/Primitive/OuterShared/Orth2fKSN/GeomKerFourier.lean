import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomHypLift

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Pairing-Fourier on `V'` and `V_S`
(`OuterShared.Orth2fKSN.GeomKerFourier`)

Establishes the additive pairing-Fourier transform `chiV'` on `V' = ⟨e₁, f₁⟩^⊥`, exact
Fourier eigenvalues of `cQ0Mat` (`C_{Q'=0}`), and the two `V_S` support lemmas:
- `thm32_VS_cap_SOut_eq_zero_geom`: `V_S ∩ ℂ^{S_out} = {0}`,
- `thm32_VS_vanish_SOut_eq_liftVS`: `{z ∈ V_S : z|_{S_out} = 0} = range liftVS`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section PairingFourier

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
  {instF : Field (F2qCarrier inp.ops)} {hF : instF = F2qOps.toField inp.ops hv.hops}
  [CharP (F2qCarrier inp.ops) 2]

private lemma qs_Q_zero {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) : qs.Q 0 = 0 := by
  simpa using qs.Q_smul 0 0

private lemma qs_B_zero_left {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) (v : V) : qs.B 0 v = 0 := by
  simpa using qs.B_smul_left 0 0 v

private lemma qs'_B_nondeg (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) (h : ∀ v, d.qs'.B a v = 0) : a = 0 := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have h0 := hv'.hB_nondeg a fun v => congrArg F2qCarrier.val ((h v).trans hz)
  funext k
  rw [congrFun h0 k]
  exact hz.symm

/-- Additive pairing character `v ↦ (-1)^{Tr(B'(a, v))}` on `V' = Fin (2*(m₀-1)) → F`. -/
noncomputable def chiV' (d : HypSplitData inp hv hF)
    (a v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : ℂ :=
  ((charTwoSign (asTrace (F2qCarrier inp.ops)) (d.qs'.B a v) : ℤ) : ℂ)

theorem chiV'_zero_left (d : HypSplitData inp hv hF)
    (v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    chiV' d 0 v = 1 := by
  simp [chiV', qs_B_zero_left]

theorem chiV'_add_right (d : HypSplitData inp hv hF)
    (a v₁ v₂ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    chiV' d a (v₁ + v₂) = chiV' d a v₁ * chiV' d a v₂ := by
  simp only [chiV', d.qs'.B_add_right, charTwoSign_add, Int.cast_mul]

theorem chiV'_add_left (d : HypSplitData inp hv hF)
    (a₁ a₂ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    chiV' d (a₁ + a₂) v = chiV' d a₁ v * chiV' d a₂ v := by
  simp only [chiV', d.qs'.B_add_left, charTwoSign_add, Int.cast_mul]

theorem chiV'_real (d : HypSplitData inp hv hF)
    (a v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    star (chiV' d a v) = chiV' d a v := by
  simp [chiV']

theorem chiV'_sum_eq_zero (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (ha : a ≠ 0) :
    ∑ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, chiV' d a v = 0 := by
  have hnot0 : ¬ ∀ v, d.qs'.B a v = 0 := fun h => ha (qs'_B_nondeg d hm3 a h)
  push Not at hnot0
  obtain ⟨u, huB⟩ := hnot0
  let v₀ := (d.qs'.B a u)⁻¹ • u
  have hBv₀ : d.qs'.B a v₀ = 1 := by rw [d.qs'.B_smul_right, inv_mul_cancel₀ huB]
  have hS : ∀ c : F2qCarrier inp.ops,
      (∑ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, chiV' d a v) =
        ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) *
          ∑ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, chiV' d a v := fun c => by
    rw [Finset.mul_sum]
    have heq := Fintype.sum_equiv (Equiv.addRight (c • v₀))
      (fun v => chiV' d a v)
      (fun v => ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) * chiV' d a v)
      (fun v => by
        rw [show (Equiv.addRight (c • v₀)) v = v + c • v₀ from rfl, chiV'_add_right]
        have hc_sq : ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) *
            ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) = 1 := by
          by_cases h : asTrace (F2qCarrier inp.ops) c = 0 <;> simp [charTwoSign, h]
        have hBcv : chiV' d a (c • v₀) = ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) := by
          simp [chiV', d.qs'.B_smul_right, hBv₀]
        rw [hBcv, mul_comm (chiV' d a v), ← mul_assoc, hc_sq, one_mul])
    exact heq
  obtain ⟨c, hc⟩ := asTrace_surjective (F := F2qCarrier inp.ops) 1
  have hc_ne : asTrace (F2qCarrier inp.ops) c ≠ 0 := by rw [hc]; exact one_ne_zero
  have hneg : ((charTwoSign (asTrace (F2qCarrier inp.ops)) c : ℤ) : ℂ) = -1 := by
    simp [charTwoSign, hc_ne]
  have h2sum := hS c
  rw [hneg, neg_one_mul] at h2sum
  have h2 : (2 : ℂ) * (∑ v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops, chiV' d a v) = 0 := by
    linear_combination h2sum
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

theorem chiV'_orthog (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (a b : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    chiV' d a ⬝ᵥ chiV' d b =
      if a = b then (inp.q : ℂ) ^ (2 * (inp.m₀ - 1)) else 0 := by
  have hprod : ∀ v, chiV' d a v * chiV' d b v = chiV' d (a + b) v := fun v =>
    (chiV'_add_left d a b v).symm
  simp_rw [dotProduct, hprod]
  by_cases hab : a = b
  · subst hab
    have h0 : a + a = 0 := by funext k; dsimp [Pi.add_apply]; exact CharTwo.add_self_eq_zero _
    simp_rw [h0, chiV'_zero_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, f2qCarrier_card, nsmul_eq_mul, mul_one]
    simp
  · have hne : a + b ≠ 0 := fun h => hab (by
      funext k
      have hk := congrFun h k
      change a k + b k = 0 at hk
      calc a k = (a k + b k) + b k := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + b k := by rw [hk]
        _ = b k := zero_add _)
    rw [chiV'_sum_eq_zero d hm3 hne, if_neg hab]

theorem chiV'_linIndep (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    LinearIndependent ℂ (chiV' d) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have hdot := congrArg (fun w => chiV' d a ⬝ᵥ w) hg
  have hsum : chiV' d a ⬝ᵥ (∑ b, g b • chiV' d b) =
      ∑ b, g b * (chiV' d a ⬝ᵥ chiV' d b) := by
    simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => by ring
  rw [hsum, dotProduct_zero] at hdot
  simp_rw [chiV'_orthog d hm3 a, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hdot
  have hq0 : (inp.q : ℂ) ^ (2 * (inp.m₀ - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
  exact (mul_eq_zero.1 hdot).resolve_right hq0

theorem fourier_eq_zero_of_all (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ}
    (hf : ∀ a, chiV' d a ⬝ᵥ f = 0) : f = 0 := by
  ext v
  have hsum0 : (∑ a, chiV' d a v * (chiV' d a ⬝ᵥ f)) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hf a, mul_zero]
  have hswap : (∑ a, chiV' d a v * (chiV' d a ⬝ᵥ f)) =
      ∑ u, f u * (chiV' d v ⬝ᵥ chiV' d u) := by
    simp_rw [dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    have hsym : chiV' d a v = chiV' d v a := by simp [chiV', d.qs'.B_symm a v]
    have hsym2 : chiV' d a u = chiV' d u a := by simp [chiV', d.qs'.B_symm a u]
    rw [hsym, hsym2]; ring
  rw [hswap] at hsum0
  simp_rw [chiV'_orthog d hm3 v, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at hsum0
  have hq0 : (inp.q : ℂ) ^ (2 * (inp.m₀ - 1)) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega))
  exact (mul_eq_zero.1 hsum0).resolve_right hq0

/-- Isotropic-difference adjacency matrix `C_{Q'=0}` on `V'`: `(u, v) ↦ 1` iff `Q'(u + v) = 0`. -/
noncomputable def cQ0Mat (d : HypSplitData inp hv hF) :
    Matrix (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ℂ :=
  fun u v => if d.qs'.Q (u + v) = 0 then 1 else 0

theorem cQ0Mat_symm (d : HypSplitData inp hv hF) : (cQ0Mat d)ᵀ = cQ0Mat d := by
  ext u v; simp [cQ0Mat, add_comm]

/-- Eigenvalue of `cQ0Mat d` at character `a ∈ V'`. -/
noncomputable def cQ0Eig (d : HypSplitData inp hv hF)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : ℂ :=
  if a = 0 then
    (inp.q : ℂ) ^ (2 * inp.m₀ - 3) +
      (inp.ε : ℂ) * ((inp.q : ℂ) - 1) * (inp.q : ℂ) ^ (inp.m₀ - 2)
  else if d.qs'.Q a = 0 then
    (inp.ε : ℂ) * ((inp.q : ℂ) - 1) * (inp.q : ℂ) ^ (inp.m₀ - 2)
  else
    -(inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)

private theorem cQ0_mulVec_chiV'_step (d : HypSplitData inp hv hF)
    (a u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (cQ0Mat d *ᵥ chiV' d a) u =
      (∑ v : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0},
        chiV' d a v.1) * chiV' d a u := by
  simp only [Matrix.mulVec, dotProduct, cQ0Mat]
  rw [Fintype.sum_equiv (Equiv.addLeft u)
    (fun v => (if d.qs'.Q (u + v) = 0 then (1 : ℂ) else 0) * chiV' d a v)
    (fun w => (if d.qs'.Q w = 0 then (1 : ℂ) else 0) * chiV' d a (u + w))
    (fun v => by
      have hinv : u + (u + v) = v := by
        funext k; dsimp; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [show (Equiv.addLeft u) v = u + v from rfl, hinv])]
  have hterm : ∀ x, (if d.qs'.Q x = 0 then (1 : ℂ) else 0) * chiV' d a (u + x) =
      (if d.qs'.Q x = 0 then chiV' d a x else 0) * chiV' d a u := fun x => by
    by_cases h : d.qs'.Q x = 0 <;> simp [h, chiV'_add_right, mul_comm]
  have hsum_q : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        if d.qs'.Q x = 0 then chiV' d a x else 0) =
      ∑ v : {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0}, chiV' d a v.1 := by
    rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun v => d.qs'.Q v = 0)]
    exact (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp)
      (fun w : {w // d.qs'.Q w = 0} => chiV' d a w.1)
      (fun w : ↥(Finset.univ.filter fun v => d.qs'.Q v = 0) => chiV' d a w.1)
      fun _ => rfl).symm
  simp_rw [hterm, ← Finset.sum_mul, hsum_q]

theorem cQ0Mat_mulVec_chiV' (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    cQ0Mat d *ᵥ chiV' d a = cQ0Eig d a • chiV' d a := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hQ0_V' : (Nat.card {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0} : ℤ) =
      (inp.q : ℤ) ^ (2 * (inp.m₀ - 1) - 1) +
        inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ ((inp.m₀ - 1) - 1) := by
    have h0 := valid_Q0_card hv' hF
    change (Nat.card {v : Fin (2 * d.inp'.m₀) → F2qCarrier d.inp'.ops // _} : ℤ) =
      (Fintype.card (F2qCarrier d.inp'.ops) : ℤ) ^ (2 * d.inp'.m₀ - 1) + _ at h0
    rw [f2qCarrier_card] at h0
    exact h0
  have hdimV' : Module.finrank (F2qCarrier inp.ops)
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = 2 * (inp.m₀ - 1) := by simp
  ext u
  rw [cQ0_mulVec_chiV'_step, Pi.smul_apply, smul_eq_mul]
  congr 1
  by_cases ha0 : a = 0
  · subst ha0
    simp only [cQ0Eig, ite_true]
    simp_rw [chiV'_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card]
    have hpow1 : 2 * (inp.m₀ - 1) - 1 = 2 * inp.m₀ - 3 := by omega
    have hpow2 : (inp.m₀ - 1) - 1 = inp.m₀ - 2 := by omega
    rw [hpow1, hpow2] at hQ0_V'
    exact_mod_cast hQ0_V'
  · have hnot0 : ¬ ∀ v, d.qs'.B a v = 0 := fun h => ha0 (qs'_B_nondeg d hm3 a h)
    push Not at hnot0
    obtain ⟨w₀, hw₀⟩ := hnot0
    let tr := asTrace (F2qCarrier inp.ops)
    have hsum_t_nz : ∀ c : F2qCarrier inp.ops, c ≠ 0 →
        (∑ t : {t : F2qCarrier inp.ops // t ≠ 0},
          ((charTwoSign tr (c * t.1) : ℤ) : ℂ)) = -1 := fun c hc => by
      let hbij : {t : F2qCarrier inp.ops // t ≠ 0} ≃ {x : F2qCarrier inp.ops // x ≠ 0} :=
        { toFun := fun ⟨t, ht⟩ => ⟨c * t, mul_ne_zero hc ht⟩
          invFun := fun ⟨x, hx⟩ => ⟨c⁻¹ * x, mul_ne_zero (inv_ne_zero hc) hx⟩
          left_inv := fun ⟨t, _⟩ => Subtype.ext (by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]) }
      rw [Fintype.sum_equiv hbij
        (fun t => ((charTwoSign tr (c * t.1) : ℤ) : ℂ))
        (fun x => ((charTwoSign tr x.1 : ℤ) : ℂ)) fun ⟨_, _⟩ => rfl]
      have hfullZ : (∑ x : F2qCarrier inp.ops, charTwoSign tr x) = 0 :=
        sum_charTwoSign_eq_zero tr (asTrace_surjective (F := F2qCarrier inp.ops))
      have hfull : (∑ x : F2qCarrier inp.ops, ((charTwoSign tr x : ℤ) : ℂ)) = 0 := by
        exact_mod_cast hfullZ
      have hsplit : (∑ x : F2qCarrier inp.ops, ((charTwoSign tr x : ℤ) : ℂ)) =
          ((charTwoSign tr 0 : ℤ) : ℂ) +
            ∑ x : {x : F2qCarrier inp.ops // x ≠ 0}, ((charTwoSign tr x.1 : ℤ) : ℂ) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
        congr 1
        rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F2qCarrier inp.ops))]
        refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x : F2qCarrier inp.ops => by simp)
          _ _ fun _ => rfl
      rw [hsplit, charTwoSign_zero, Int.cast_one] at hfull
      exact eq_neg_of_add_eq_zero_right hfull
    by_cases haQ : d.qs'.Q a = 0
    · simp only [cQ0Eig, if_neg ha0, if_pos haQ]
      let f0 := (d.qs'.B a w₀)⁻¹ • w₀
      have hBf0 : d.qs'.B a f0 = 1 := by rw [d.qs'.B_smul_right, inv_mul_cancel₀ hw₀]
      let f1 := f0 + d.qs'.Q f0 • a
      have hf1B : d.qs'.B a f1 = 1 := by
        dsimp only [f1]; rw [d.qs'.B_add_right, hBf0, d.qs'.B_smul_right, d.qs'.B_self, mul_zero, add_zero]
      have hf1Q : d.qs'.Q f1 = 0 := by
        have hQsm : d.qs'.Q (d.qs'.Q f0 • a) = 0 := by rw [d.qs'.Q_smul, haQ, mul_zero]
        have hBsm : d.qs'.B f0 (d.qs'.Q f0 • a) = d.qs'.Q f0 := by
          rw [d.qs'.B_smul_right, d.qs'.B_symm f0, hBf0, mul_one]
        dsimp only [f1]; rw [d.qs'.polar, hQsm, add_zero, hBsm, CharTwo.add_self_eq_zero]
      let V'' := perpSubmodule d.qs' a f1
      let qs'' := restrictQuadSpace d.qs' V''
      let _instFV'' : Fintype V'' := Fintype.ofFinite V''
      let hsplit := hyperbolicSplitEquiv d.qs' a f1 haQ hf1Q hf1B
      have hcard'' := hyperbolicPerp_Q0_card_exact d.qs' (by omega : 2 ≤ inp.m₀ - 1)
        hdimV' hv.hε (by simpa [f2qCarrier_card] using hQ0_V') a f1 haQ hf1Q hf1B
      have hV''_card : (Fintype.card V'' : ℂ) = (inp.q : ℂ) ^ (2 * inp.m₀ - 4) := by
        rw [Module.card_eq_pow_finrank (K := F2qCarrier inp.ops) (V := V''), hcard''.1,
          f2qCarrier_card, Nat.cast_pow]
        congr 1; omega
      have hB_coord : ∀ s t : F2qCarrier inp.ops, ∀ w : V'',
          d.qs'.B a (s • a + t • f1 + w.1) = t := fun s t w => by
        rw [d.qs'.B_add_right, d.qs'.B_add_right, d.qs'.B_smul_right, d.qs'.B_smul_right,
          d.qs'.B_self, mul_zero, hf1B, mul_one, zero_add, w.2.1, add_zero]
      have hQ_coord : ∀ s t : F2qCarrier inp.ops, ∀ w : V'',
          d.qs'.Q (s • a + t • f1 + w.1) = s * t + qs''.Q w := fun s t w => by
        rw [hyperbolicSplitEquiv_Q d.qs' a f1 haQ hf1Q hf1B s t w]; rfl
      let S_zero := F2qCarrier inp.ops × {w : V'' // qs''.Q w = 0}
      let S_nz := {t : F2qCarrier inp.ops // t ≠ 0} × V''
      let hpartQ : S_zero ⊕ S_nz ≃
          {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0} :=
        { invFun := fun ⟨v, hvQ⟩ =>
            let p := hsplit v
            have hv_eq : v = p.1.1 • a + p.1.2 • f1 + p.2.1 := (hsplit.symm_apply_apply v).symm
            have hQ_eq : p.1.1 * p.1.2 + qs''.Q p.2 = 0 := by rw [← hQ_coord, ← hv_eq, hvQ]
            if ht : p.1.2 = 0 then
              .inl (p.1.1, ⟨p.2, by rw [ht, mul_zero, zero_add] at hQ_eq; exact hQ_eq⟩)
            else
              .inr (⟨p.1.2, ht⟩, p.2)
          toFun := fun x => match x with
            | .inl (s, w) => ⟨s • a + (0 : F2qCarrier inp.ops) • f1 + w.1.1, by
                rw [hQ_coord, mul_zero, zero_add]; exact w.2⟩
            | .inr (t, w) => ⟨(t.1⁻¹ * qs''.Q w) • a + t.1 • f1 + w.1, by
                rw [hQ_coord, mul_assoc, mul_comm (qs''.Q w) t.1, ← mul_assoc,
                  inv_mul_cancel₀ t.2, one_mul, CharTwo.add_self_eq_zero]⟩
          right_inv := fun ⟨v, hvQ⟩ => Subtype.ext (by
            let p := hsplit v
            have hv_eq : v = p.1.1 • a + p.1.2 • f1 + p.2.1 := (hsplit.symm_apply_apply v).symm
            have hQ_eq : p.1.1 * p.1.2 + qs''.Q p.2 = 0 := by rw [← hQ_coord, ← hv_eq, hvQ]
            by_cases ht : p.1.2 = 0
            · simp only [p, ht, ↓reduceDIte]
              conv_rhs => rw [hv_eq, ht]
            · simp only [p, ht, ↓reduceDIte]
              have hs_eq : p.1.1 = p.1.2⁻¹ * qs''.Q p.2 := by
                have hmul : p.1.1 * p.1.2 = qs''.Q p.2 := by
                  calc p.1.1 * p.1.2 = (p.1.1 * p.1.2 + qs''.Q p.2) + qs''.Q p.2 := by
                        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                    _ = 0 + qs''.Q p.2 := by rw [hQ_eq]
                    _ = qs''.Q p.2 := zero_add _
                calc p.1.1 = p.1.2⁻¹ * (p.1.1 * p.1.2) := by
                      rw [mul_comm p.1.1 p.1.2, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
                  _ = p.1.2⁻¹ * qs''.Q p.2 := by rw [hmul]
              have hfin : (p.1.2⁻¹ * qs''.Q p.2) • a + p.1.2 • f1 + p.2.1 = v := by
                rw [← hs_eq, ← hv_eq]
              exact hfin)
          left_inv := fun x => by
            rcases x with ⟨s, ⟨w, hwQ⟩⟩ | ⟨⟨t, ht⟩, w⟩
            · dsimp only
              have hsp : hsplit (s • a + (0 : F2qCarrier inp.ops) • f1 + w.1) = ((s, 0), w) :=
                hsplit.apply_symm_apply ((s, 0), w)
              split_ifs with h
              · exact congrArg Sum.inl (Prod.ext (congrArg (·.1.1) hsp)
                  (Subtype.ext (congrArg (·.2) hsp)))
              · exact absurd (congrArg (·.1.2) hsp) h
            · dsimp only
              have hsp : hsplit ((t⁻¹ * qs''.Q w) • a + t • f1 + w.1) = ((t⁻¹ * qs''.Q w, t), w) :=
                hsplit.apply_symm_apply ((t⁻¹ * qs''.Q w, t), w)
              split_ifs with h
              · exact absurd ((congrArg (·.1.2) hsp).symm.trans h) ht
              · exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg (·.1.2) hsp))
                  (congrArg (·.2) hsp)) }
      rw [← Fintype.sum_equiv hpartQ
        (fun x => match x with
          | .inl _ => (1 : ℂ)
          | .inr (t, _) => ((charTwoSign tr t.1 : ℤ) : ℂ))
        (fun v => chiV' d a v.1)
        (fun x => by
          rcases x with ⟨s, w⟩ | ⟨t, w⟩
          · change (1 : ℂ) = chiV' d a (s • a + (0 : F2qCarrier inp.ops) • f1 + w.1.1)
            rw [chiV', hB_coord s 0 w.1]; simp [charTwoSign_zero]
          · change ((charTwoSign tr t.1 : ℤ) : ℂ) =
              chiV' d a ((t.1⁻¹ * qs''.Q w) • a + t.1 • f1 + w.1)
            rw [chiV', hB_coord (t.1⁻¹ * qs''.Q w) t.1 w])]
      rw [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        f2qCarrier_card, nsmul_eq_mul, mul_one, Fintype.sum_prod_type, Finset.sum_comm]
      have hnz_sum : (∑ _w : V'', ∑ t : {t : F2qCarrier inp.ops // t ≠ 0},
            ((charTwoSign tr t.1 : ℤ) : ℂ)) =
          -((inp.q : ℂ) ^ (2 * inp.m₀ - 4)) := by
        have h1 : (∑ t : {t : F2qCarrier inp.ops // t ≠ 0},
            ((charTwoSign tr t.1 : ℤ) : ℂ)) = -1 := by
          have hs := hsum_t_nz 1 one_ne_zero
          simpa using hs
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one, hV''_card]
      have hQ0_V'' : ((Fintype.card {w : V'' // qs''.Q w = 0} : ℕ) : ℂ) =
          (inp.q : ℂ) ^ (2 * inp.m₀ - 5) +
            (inp.ε : ℂ) * ((inp.q : ℂ) - 1) * (inp.q : ℂ) ^ (inp.m₀ - 3) := by
        rw [← Nat.card_eq_fintype_card]
        change ((Nat.card {v' : V'' // d.qs'.Q v'.1 = 0} : ℕ) : ℂ) = _
        have h1 := hcard''.2.1
        rw [f2qCarrier_card] at h1
        have he1 : 2 * (inp.m₀ - 1 - 1) - 1 = 2 * inp.m₀ - 5 := by omega
        have he2 : inp.m₀ - 1 - 2 = inp.m₀ - 3 := by omega
        rw [he1, he2] at h1
        exact_mod_cast h1
      rw [Nat.cast_mul, hQ0_V'', hnz_sum]
      have hpowA : (inp.q : ℂ) ^ (2 * inp.m₀ - 4) =
          (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 5) := by
        rw [← pow_succ']; congr 1; omega
      have hpowB : (inp.q : ℂ) ^ (inp.m₀ - 2) =
          (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 3) := by
        rw [← pow_succ']; congr 1; omega
      rw [hpowA, hpowB]; ring
    · simp only [cQ0Eig, if_neg ha0, if_neg haQ]
      obtain ⟨c, hc⟩ := (sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (d.qs'.Q a)
      dsimp only at hc
      have hc0 : c ≠ 0 := fun h0 => haQ (by rw [← hc, h0, zero_pow (by decide)])
      let e := c⁻¹ • a
      have heQ : d.qs'.Q e = 1 := by
        dsimp only [e]; rw [d.qs'.Q_smul, inv_pow, hc, inv_mul_cancel₀ haQ]
      have he_not0 : ¬ ∀ v, d.qs'.B e v = 0 := fun h => hw₀ (by
        have ha_eq : a = c • e := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
        rw [ha_eq, d.qs'.B_smul_left, h w₀, mul_zero])
      push Not at he_not0
      obtain ⟨u₀, hu₀⟩ := he_not0
      let f := (d.qs'.B e u₀)⁻¹ • u₀
      have hef : d.qs'.B e f = 1 := by rw [d.qs'.B_smul_right, inv_mul_cancel₀ hu₀]
      let V'' := perpSubmodule d.qs' e f
      let qs'' := restrictQuadSpace d.qs' V''
      let _instFV'' : Fintype V'' := Fintype.ofFinite V''
      obtain ⟨hsplit, hsplit_symm⟩ :
          ∃ hs : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
              (F2qCarrier inp.ops × F2qCarrier inp.ops) × V'',
            ∀ p, hs.symm p = p.1.1 • e + p.1.2 • f + p.2.1 :=
        ⟨anisoSplitEquiv d.qs' e f hef, fun _ => rfl⟩
      have hdimV'' : (Fintype.card V'' : ℂ) = (inp.q : ℂ) ^ (2 * inp.m₀ - 4) := by
        obtain ⟨hd, _⟩ := aniso_perp_Q0_card d.qs' (by omega : 1 ≤ inp.m₀ - 1)
          hdimV' (by simpa [f2qCarrier_card] using hQ0_V') e f heQ hef
        rw [Module.card_eq_pow_finrank (K := F2qCarrier inp.ops) (V := V''), hd,
          f2qCarrier_card, Nat.cast_pow]
        congr 1; omega
      have hB_coord : ∀ s t : F2qCarrier inp.ops, ∀ w : V'',
          d.qs'.B a (s • e + t • f + w.1) = c * t := fun s t w => by
        have ha_eq : a = c • e := by rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
        rw [ha_eq, d.qs'.B_smul_left, d.qs'.B_add_right, d.qs'.B_add_right,
          d.qs'.B_smul_right, d.qs'.B_self, mul_zero, zero_add, d.qs'.B_smul_right,
          hef, mul_one, w.2.1, add_zero]
      have hQ_coord : ∀ s t : F2qCarrier inp.ops, ∀ w : V'',
          d.qs'.Q (s • e + t • f + w.1) =
            s ^ 2 + s * t + t ^ 2 * d.qs'.Q f + qs''.Q w := fun s t w => by
        rw [anisoSplitEquiv_Q d.qs' e f heQ hef s t w]
        dsimp only [qs'', restrictQuadSpace]; ring
      let T_nz := Σ p : {t : F2qCarrier inp.ops // t ≠ 0} × V'',
        {u : F2qCarrier inp.ops // u ^ 2 + u = d.qs'.Q f + (p.1.1⁻¹) ^ 2 * qs''.Q p.2}
      let hpartQ : V'' ⊕ T_nz ≃
          {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 0} :=
        { invFun := fun ⟨v, hvQ⟩ =>
            let p := hsplit v
            have hv_eq : v = p.1.1 • e + p.1.2 • f + p.2.1 := by
              rw [← hsplit_symm p, hsplit.symm_apply_apply]
            have hQ_eq : p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 * d.qs'.Q f + qs''.Q p.2 = 0 := by
              rw [← hQ_coord, ← hv_eq, hvQ]
            if ht : p.1.2 = 0 then .inl p.2
            else .inr ⟨(⟨p.1.2, ht⟩, p.2), ⟨p.1.2⁻¹ * p.1.1, by
              have hdiv : (p.1.2⁻¹) ^ 2 * (p.1.1 ^ 2 + p.1.1 * p.1.2 +
                  p.1.2 ^ 2 * d.qs'.Q f + qs''.Q p.2) = 0 := by rw [hQ_eq, mul_zero]
              have hleft : (p.1.2⁻¹) ^ 2 * (p.1.1 ^ 2 + p.1.1 * p.1.2 +
                  p.1.2 ^ 2 * d.qs'.Q f + qs''.Q p.2) =
                  (p.1.2⁻¹ * p.1.1) ^ 2 + (p.1.2⁻¹ * p.1.1) +
                    (d.qs'.Q f + (p.1.2⁻¹) ^ 2 * qs''.Q p.2) := by
                field_simp [ht]; ring
              rw [hleft] at hdiv
              calc (p.1.2⁻¹ * p.1.1) ^ 2 + (p.1.2⁻¹ * p.1.1)
                  = ((p.1.2⁻¹ * p.1.1) ^ 2 + (p.1.2⁻¹ * p.1.1) +
                      (d.qs'.Q f + (p.1.2⁻¹) ^ 2 * qs''.Q p.2)) +
                      (d.qs'.Q f + (p.1.2⁻¹) ^ 2 * qs''.Q p.2) := by
                        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                _ = 0 + (d.qs'.Q f + (p.1.2⁻¹) ^ 2 * qs''.Q p.2) := by rw [hdiv]
                _ = d.qs'.Q f + (p.1.2⁻¹) ^ 2 * qs''.Q p.2 := zero_add _⟩⟩
          toFun := fun x => match x with
            | .inl w =>
                let s := Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs''.Q w))
                ⟨s • e + (0 : F2qCarrier inp.ops) • f + w.1, by
                  have hs : s ^ 2 = qs''.Q w :=
                    Classical.choose_spec ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs''.Q w))
                  rw [hQ_coord, mul_zero, zero_pow (by decide), zero_mul, add_zero, add_zero,
                    hs, CharTwo.add_self_eq_zero]⟩
            | .inr ⟨⟨⟨t, ht⟩, w⟩, ⟨u, hu⟩⟩ =>
                ⟨(t * u) • e + t • f + w.1, by
                  rw [hQ_coord]
                  calc (t * u) ^ 2 + (t * u) * t + t ^ 2 * d.qs'.Q f + qs''.Q w
                      = t ^ 2 * (u ^ 2 + u + d.qs'.Q f + (t⁻¹) ^ 2 * qs''.Q w) := by
                          field_simp [ht] <;> ring
                    _ = t ^ 2 * ((d.qs'.Q f + (t⁻¹) ^ 2 * qs''.Q w) +
                          (d.qs'.Q f + (t⁻¹) ^ 2 * qs''.Q w)) := by rw [hu]; ring_nf
                    _ = t ^ 2 * 0 := by rw [CharTwo.add_self_eq_zero]
                    _ = 0 := mul_zero _⟩
          right_inv := fun ⟨v, hvQ⟩ => Subtype.ext (by
            let p := hsplit v
            have hv_eq : v = p.1.1 • e + p.1.2 • f + p.2.1 := by
              rw [← hsplit_symm p, hsplit.symm_apply_apply]
            have hQ_eq : p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 * d.qs'.Q f + qs''.Q p.2 = 0 := by
              rw [← hQ_coord, ← hv_eq, hvQ]
            by_cases ht : p.1.2 = 0
            · simp only [p, ht, ↓reduceDIte]
              have hs : (Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2
                  (qs''.Q p.2))) ^ 2 = qs''.Q p.2 :=
                Classical.choose_spec ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs''.Q p.2))
              have hp1sq : p.1.1 ^ 2 = qs''.Q p.2 := by
                rw [ht, mul_zero, zero_pow (by decide), zero_mul, add_zero, add_zero] at hQ_eq
                calc p.1.1 ^ 2 = (p.1.1 ^ 2 + qs''.Q p.2) + qs''.Q p.2 := by
                      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                  _ = 0 + qs''.Q p.2 := by rw [hQ_eq]
                  _ = qs''.Q p.2 := zero_add _
              have hs_eq : Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs''.Q p.2)) = p.1.1 :=
                (sq_bijective_char2 (F := F2qCarrier inp.ops)).1 (hs.trans hp1sq.symm)
              rw [hs_eq, ← ht, ← hv_eq]
            · simp only [p, ht, ↓reduceDIte]
              have hmul : p.1.2 * (p.1.2⁻¹ * p.1.1) = p.1.1 := by
                rw [← mul_assoc, mul_inv_cancel₀ ht, one_mul]
              have hfin : (p.1.2 * (p.1.2⁻¹ * p.1.1)) • e + p.1.2 • f + p.2.1 = v := by
                rw [hmul, ← hv_eq]
              exact hfin)
          left_inv := fun x => by
            have hT_eq : ∀ {a₁ b₁ : {t : F2qCarrier inp.ops // t ≠ 0} × V''}
                {u₁ : {u : F2qCarrier inp.ops // u ^ 2 + u = d.qs'.Q f + (a₁.1.1⁻¹) ^ 2 * qs''.Q a₁.2}}
                {u₂ : {u : F2qCarrier inp.ops // u ^ 2 + u = d.qs'.Q f + (b₁.1.1⁻¹) ^ 2 * qs''.Q b₁.2}},
                a₁ = b₁ → u₁.1 = u₂.1 → (⟨a₁, u₁⟩ : T_nz) = ⟨b₁, u₂⟩ := by
              rintro a₁ _ ⟨u₁, _⟩ ⟨u₂, _⟩ rfl hu; subst hu; rfl
            rcases x with w | ⟨⟨⟨t, ht⟩, w⟩, ⟨u, hu⟩⟩
            · dsimp only
              let s := Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs''.Q w))
              have hsp : hsplit (s • e + (0 : F2qCarrier inp.ops) • f + w.1) = ((s, 0), w) := by
                rw [← hsplit_symm ((s, 0), w), hsplit.apply_symm_apply]
              split_ifs with h
              · exact congrArg Sum.inl (congrArg (·.2) hsp)
              · exact absurd (congrArg (·.1.2) hsp) h
            · dsimp only
              have hsp : hsplit ((t * u) • e + t • f + w.1) = ((t * u, t), w) := by
                rw [← hsplit_symm ((t * u, t), w), hsplit.apply_symm_apply]
              have h12 : (hsplit ((t * u) • e + t • f + w.1)).1.2 = t := congrArg (·.1.2) hsp
              have h11 : (hsplit ((t * u) • e + t • f + w.1)).1.1 = t * u := congrArg (·.1.1) hsp
              have h2 : (hsplit ((t * u) • e + t • f + w.1)).2 = w := congrArg (·.2) hsp
              split_ifs with h
              · exact absurd (h12.symm.trans h) ht
              · apply congrArg Sum.inr
                refine hT_eq (Prod.ext (Subtype.ext h12) h2) ?_
                change (hsplit ((t * u) • e + t • f + w.1)).1.2⁻¹ *
                    (hsplit ((t * u) • e + t • f + w.1)).1.1 = u
                rw [h12, h11, ← mul_assoc, inv_mul_cancel₀ ht, one_mul] }
      rw [← Fintype.sum_equiv hpartQ
        (fun x => match x with
          | .inl _ => (1 : ℂ)
          | .inr ⟨⟨t, _⟩, _⟩ => ((charTwoSign tr (c * t.1) : ℤ) : ℂ))
        (fun v => chiV' d a v.1)
        (fun x => by
          rcases x with w | ⟨⟨⟨t, ht⟩, w⟩, ⟨u, hu⟩⟩
          · change (1 : ℂ) = chiV' d a (_ • e + (0 : F2qCarrier inp.ops) • f + w.1)
            rw [chiV', hB_coord _ 0 w]; simp [charTwoSign_zero]
          · change ((charTwoSign tr (c * t) : ℤ) : ℂ) = chiV' d a ((t * u) • e + t • f + w.1)
            rw [chiV', hB_coord (t * u) t w])]
      rw [Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hdimV'', Fintype.sum_sigma, Fintype.sum_prod_type]
      have hfib_u : ∀ d₀ : F2qCarrier inp.ops,
          (∑ _u : {u : F2qCarrier inp.ops // u ^ 2 + u = d₀}, (1 : ℂ)) =
            1 + ((charTwoSign tr d₀ : ℤ) : ℂ) := fun d₀ => by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        by_cases hd0 : tr d₀ = 0
        · have hsign : charTwoSign tr d₀ = 1 := by simp [charTwoSign, hd0]
          rw [hsign, Int.cast_one]
          obtain ⟨u₀, hu₀⟩ := (asTrace_eq_zero_iff d₀).1 hd0
          have heq2 : {u : F2qCarrier inp.ops // u ^ 2 + u = d₀} ≃ Bool :=
            { toFun := fun ⟨u, _⟩ => decide (u = u₀)
              invFun := fun b => if b then ⟨u₀, hu₀⟩ else ⟨u₀ + 1, by
                have h2 : (2 : F2qCarrier inp.ops) = 0 := by
                  rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
                calc (u₀ + 1) ^ 2 + (u₀ + 1)
                    = (u₀ ^ 2 + u₀) + (1 + 1) + (2 : F2qCarrier inp.ops) * u₀ := by ring
                  _ = d₀ + 0 + 0 * u₀ := by rw [hu₀, CharTwo.add_self_eq_zero, h2]
                  _ = d₀ := by simp⟩
              left_inv := fun ⟨u, hu⟩ => Subtype.ext (by
                by_cases h : u = u₀
                · simp [h]
                · simp only [decide_eq_false_iff_not.2 h, Bool.false_eq_true, ↓reduceIte]
                  have hendo : asEndo (F2qCarrier inp.ops) (u + u₀) = 0 := by
                    change (u + u₀) ^ 2 + (u + u₀) = 0
                    have h2 : (2 : F2qCarrier inp.ops) = 0 := by
                      rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
                    calc (u + u₀) ^ 2 + (u + u₀)
                        = (u ^ 2 + u) + (u₀ ^ 2 + u₀) + (2 : F2qCarrier inp.ops) * (u * u₀) := by ring
                      _ = d₀ + d₀ + 0 * (u * u₀) := by rw [hu, hu₀, h2]
                      _ = 0 := by rw [CharTwo.add_self_eq_zero, zero_mul, add_zero]
                  rcases (asEndo_eq_zero_iff (u + u₀)).1 hendo with h0 | h1
                  · exfalso; apply h
                    calc u = (u + u₀) + u₀ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                      _ = u₀ := by rw [h0, zero_add]
                  · calc u₀ + 1 = (u + u₀) + u₀ := by rw [h1, add_comm]
                      _ = u := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
              right_inv := fun b => by
                cases b
                · simp [show u₀ + 1 ≠ u₀ from fun h => one_ne_zero (by
                    calc (1 : F2qCarrier inp.ops) = (u₀ + 1) + u₀ := by
                          rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
                      _ = u₀ + u₀ := by rw [h]
                      _ = 0 := CharTwo.add_self_eq_zero _)]
                · simp }
          rw [Fintype.card_congr heq2, Fintype.card_bool]; norm_num
        · have hsign : charTwoSign tr d₀ = -1 := by simp [charTwoSign, hd0]
          rw [hsign, Int.cast_neg, Int.cast_one]
          have hempty : IsEmpty {u : F2qCarrier inp.ops // u ^ 2 + u = d₀} :=
            ⟨fun ⟨u, hu⟩ => hd0 ((asTrace_eq_zero_iff d₀).2 ⟨u, hu⟩)⟩
          rw [Fintype.card_eq_zero]; norm_num
      have hsum_t : ∀ t : {t : F2qCarrier inp.ops // t ≠ 0},
          (∑ w : V'', ∑ _u : {u : F2qCarrier inp.ops //
              u ^ 2 + u = d.qs'.Q f + (t.1⁻¹) ^ 2 * qs''.Q w},
            ((charTwoSign tr (c * t.1) : ℤ) : ℂ)) =
          ((charTwoSign tr (c * t.1) : ℤ) : ℂ) *
            ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) + (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) :=
        fun t => by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum_w : ∀ w : V'', (Fintype.card {u : F2qCarrier inp.ops //
              u ^ 2 + u = d.qs'.Q f + (t.1⁻¹) ^ 2 * qs''.Q w} : ℂ) =
            1 + ((charTwoSign tr (d.qs'.Q f + (t.1⁻¹) ^ 2 * qs''.Q w) : ℤ) : ℂ) := fun w => by
          have h1 := hfib_u (d.qs'.Q f + (t.1⁻¹) ^ 2 * qs''.Q w)
          simpa using h1
        simp_rw [hsum_w, ← Finset.sum_mul, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hdimV'']
        have htr_split : ∀ w : V'',
            ((charTwoSign tr (d.qs'.Q f + (t.1⁻¹) ^ 2 * qs''.Q w) : ℤ) : ℂ) =
              ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
                ((charTwoSign tr ((t.1⁻¹) ^ 2 * qs''.Q w) : ℤ) : ℂ) := fun w => by
          rw [charTwoSign_add, Int.cast_mul]
        simp_rw [htr_split, ← Finset.mul_sum]
        have hsign_sum := aniso_perp_sign_sum d.qs' (by omega : 1 ≤ inp.m₀ - 1) hdimV'
          (by simpa [f2qCarrier_card] using hQ0_V') e f heQ hef (pow_ne_zero 2 (inv_ne_zero t.2))
        have hsignC : (∑ w : V'', ((charTwoSign tr ((t.1⁻¹) ^ 2 * qs''.Q w) : ℤ) : ℂ)) =
            (inp.ε : ℂ) * ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
              (inp.q : ℂ) ^ (inp.m₀ - 2) := by
          have hZ : (∑ w : V'', charTwoSign tr ((t.1⁻¹) ^ 2 * qs''.Q w)) =
              inp.ε * charTwoSign tr (d.qs'.Q f) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
            rw [f2qCarrier_card, show inp.m₀ - 1 - 1 = inp.m₀ - 2 from by omega] at hsign_sum
            exact hsign_sum
          exact_mod_cast hZ
        rw [hsignC]
        have hc2 : ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
            ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) = 1 := by
          unfold charTwoSign; split_ifs <;> ring
        calc ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) +
                ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
                  ((inp.ε : ℂ) * ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
                    (inp.q : ℂ) ^ (inp.m₀ - 2))) *
                ((charTwoSign tr (c * t.1) : ℤ) : ℂ)
            = ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) +
                (((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ) *
                  ((charTwoSign tr (d.qs'.Q f) : ℤ) : ℂ)) *
                  ((inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2))) *
                ((charTwoSign tr (c * t.1) : ℤ) : ℂ) := by ring
          _ = ((charTwoSign tr (c * t.1) : ℤ) : ℂ) *
                ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) + (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) := by
              rw [hc2, one_mul, mul_comm]
      rw [Finset.sum_congr rfl fun t _ => hsum_t t, ← Finset.sum_mul, hsum_t_nz c hc0]
      ring

theorem sOut_coset_chiV'_eq_zero (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (haQ : d.qs'.Q a ≠ 0)
    (s' : Fin d.inp'.sReps.length) (c : F2qCarrier inp.ops) :
    (∑ u : {u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.B u (d.sVecAt' s') = c},
      chiV' d a u.1) = 0 := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have hs'_nz := d.sVecAt'_ne_zero hm3 s'
  have hs'_not0 : ¬ ∀ v, d.qs'.B (d.sVecAt' s') v = 0 := fun h => hs'_nz (qs'_B_nondeg d hm3 _ h)
  push Not at hs'_not0
  obtain ⟨u₀, hu₀⟩ := hs'_not0
  let f₀ := (d.qs'.B (d.sVecAt' s') u₀)⁻¹ • u₀
  have hBf₀ : d.qs'.B (d.sVecAt' s') f₀ = 1 := by rw [d.qs'.B_smul_right, inv_mul_cancel₀ hu₀]
  have hw_ex : ∃ w, d.qs'.B (d.sVecAt' s') w = 0 ∧ d.qs'.B a w ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let lam := d.qs'.B a f₀
    have ha_eq : a = lam • d.sVecAt' s' := by
      have h0 := qs'_B_nondeg d hm3 (a + lam • d.sVecAt' s') fun v => by
        have hv_perp : d.qs'.B (d.sVecAt' s') (v + d.qs'.B (d.sVecAt' s') v • f₀) = 0 := by
          rw [d.qs'.B_add_right, d.qs'.B_smul_right, hBf₀, mul_one, CharTwo.add_self_eq_zero]
        have hav := hnone (v + d.qs'.B (d.sVecAt' s') v • f₀) hv_perp
        rw [d.qs'.B_add_right, d.qs'.B_smul_right] at hav
        simpa [d.qs'.B_add_left, d.qs'.B_smul_left, mul_comm] using hav
      funext k
      have hk := congrFun h0 k
      change a k + (lam • d.sVecAt' s') k = 0 at hk
      calc a k = (a k + (lam • d.sVecAt' s') k) + (lam • d.sVecAt' s') k := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + (lam • d.sVecAt' s') k := by rw [hk]
        _ = (lam • d.sVecAt' s') k := zero_add _
    exact haQ (by rw [ha_eq, d.qs'.Q_smul, d.sVecAt'_Q hm3 s', mul_zero])
  obtain ⟨w, hw_perp, hw_a⟩ := hw_ex
  have hshift : ∀ t : F2qCarrier inp.ops,
      (∑ u : {u : _ // d.qs'.B u (d.sVecAt' s') = c}, chiV' d a u.1) =
        ((charTwoSign (asTrace (F2qCarrier inp.ops)) (t * d.qs'.B a w) : ℤ) : ℂ) *
          ∑ u : {u : _ // d.qs'.B u (d.sVecAt' s') = c}, chiV' d a u.1 := fun t => by
    rw [Finset.mul_sum]
    let hbij : {u : _ // d.qs'.B u (d.sVecAt' s') = c} ≃
        {u : _ // d.qs'.B u (d.sVecAt' s') = c} :=
      { toFun := fun ⟨u, hu⟩ => ⟨u + t • w, by
          rw [d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_symm w, hw_perp, mul_zero, add_zero, hu]⟩
        invFun := fun ⟨u, hu⟩ => ⟨u + t • w, by
          rw [d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_symm w, hw_perp, mul_zero, add_zero, hu]⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (by
          funext k; simp [add_assoc, CharTwo.add_self_eq_zero])
        right_inv := fun ⟨u, _⟩ => Subtype.ext (by
          funext k; simp [add_assoc, CharTwo.add_self_eq_zero]) }
    exact (Fintype.sum_equiv hbij _ _ fun ⟨u, hu⟩ => by
      dsimp only [hbij]
      change ((charTwoSign (asTrace (F2qCarrier inp.ops)) (t * d.qs'.B a w) : ℤ) : ℂ) *
        chiV' d a u = chiV' d a (u + t • w)
      rw [chiV'_add_right, mul_comm (chiV' d a u)]
      congr 1
      simp [chiV', d.qs'.B_smul_right]).symm
  obtain ⟨d₀, hd₀⟩ := asTrace_surjective (F := F2qCarrier inp.ops) 1
  have hd₀_ne : asTrace (F2qCarrier inp.ops) d₀ ≠ 0 := by rw [hd₀]; exact one_ne_zero
  have h2sum := hshift (d₀ * (d.qs'.B a w)⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hw_a, mul_one,
    show ((charTwoSign (asTrace (F2qCarrier inp.ops)) d₀ : ℤ) : ℂ) = -1 by
      simp [charTwoSign, hd₀_ne], neg_one_mul] at h2sum
  have h2 : (2 : ℂ) * (∑ u : {u // d.qs'.B u (d.sVecAt' s') = c}, chiV' d a u.1) = 0 := by
    linear_combination h2sum
  exact (mul_eq_zero.1 h2).resolve_left (by norm_num)

end PairingFourier

section VSCharacterization

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
  {instF : Field (F2qCarrier inp.ops)} {hF : instF = F2qOps.toField inp.ops hv.hops}
  [CharP (F2qCarrier inp.ops) 2]

theorem fourier_adjSMat_sOut_eq (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (haQ : d.qs'.Q a ≠ 0)
    (f : Fin inp.sReps.length → ℂ) :
    chiV' d a ⬝ᵥ (fun u => (adjSMat inp *ᵥ f) (d.sOutPoint u)) =
      (cQ0Eig d a - 1) * (chiV' d a ⬝ᵥ fun u => f (d.sOutPoint u)) := by
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have hadj_out : ∀ u, (adjSMat inp *ᵥ f) (d.sOutPoint u) =
      (∑ s' : Fin d.inp'.sReps.length,
        f (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) +
      ((cQ0Mat d - 1) *ᵥ (fun x => f (d.sOutPoint x))) u := fun u => by
    have hAs0 : (adjSMat inp *ᵥ f) (d.sOutPoint u) =
        ∑ t : Fin inp.sReps.length,
          (if d.sOutPoint u ≠ t ∧ d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp t) = 0
            then (1 : ℂ) else 0) * f t := by
      simp only [Matrix.mulVec, dotProduct, adjSMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [buildAdjSInt_entry]
      have hiff : evalPolarF2q inp.ops inp.qMat inp.sReps[d.sOutPoint u] inp.sReps[t] = inp.ops.zero ↔
          d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
      split_ifs with h1 h2 h2
      · exact rfl
      · exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩)
      · exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩)
      · rfl
    rw [hAs0, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h_e1 : (∑ _u : Unit,
        (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inl (.inl ())) ∧
            d.qs.B (sVecAt inp (d.sOutPoint u))
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inl ())))) = 0
          then (1 : ℂ) else 0) * f ((d.sHypEquiv hm3).symm (.inl (.inl ())))) = 0 := by
      refine Finset.sum_eq_zero fun u₀ _ => ?_
      cases u₀
      rw [d.sHypEquiv_e1]
      have hBe1 : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp ⟨d.ie, d.hie⟩) ≠ 0 := by
        rw [d.qs.B_symm]; exact d.sOutPoint_sOutPred u
      rw [if_neg (fun h => hBe1 h.2), zero_mul]
    rcases d.sOutPoint_prop u with ⟨lam_u, hlam_u, hsu⟩
    have h_cone : (∑ c : F2qCarrier inp.ops, ∑ s' : Fin d.inp'.sReps.length,
        (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
            d.qs.B (sVecAt inp (d.sOutPoint u))
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
          then (1 : ℂ) else 0) * f ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) =
        ∑ s' : Fin d.inp'.sReps.length,
          f (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s') := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      let c_hit := d.qs'.B u (d.sVecAt' s')
      have hterm : ∀ c : F2qCarrier inp.ops,
          (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
              d.qs.B (sVecAt inp (d.sOutPoint u))
                (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
            then (1 : ℂ) else 0) * f ((d.sHypEquiv hm3).symm (.inl (.inr (c, s')))) =
            if c = c_hit then f (d.sConePoint hm3 c_hit s') else 0 := fun c => by
        rw [d.sHypEquiv_cone]
        have hne : d.sOutPoint u ≠ d.sConePoint hm3 c s' := fun h =>
          d.sConePoint_not_sOutPred hm3 c s' (h ▸ d.sOutPoint_sOutPred u)
        rcases d.sConePoint_prop hm3 c s' with ⟨lam_c, hlam_c, hsc⟩
        have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sConePoint hm3 c s')) = 0 ↔
            c = c_hit := by
          rw [hsu, hsc, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_zero, mul_one,
            zero_add]
          constructor
          · intro h
            have h0 := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hlam_u)).resolve_left hlam_c
            calc c = (c + c_hit) + c_hit := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
              _ = 0 + c_hit := by rw [h0]
              _ = c_hit := zero_add _
          · intro hc; subst hc; rw [CharTwo.add_self_eq_zero, mul_zero, mul_zero]
        by_cases hc : c = c_hit
        · subst hc; rw [if_pos ⟨hne, hB_iff.2 rfl⟩, one_mul, if_pos rfl]
        · rw [if_neg (fun h => hc (hB_iff.1 h.2)), zero_mul, if_neg hc]
      simp_rw [hterm]; simp [c_hit]
    have h_out : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inr x) ∧
            d.qs.B (sVecAt inp (d.sOutPoint u))
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inr x))) = 0
          then (1 : ℂ) else 0) * f ((d.sHypEquiv hm3).symm (.inr x))) =
        ((cQ0Mat d - 1) *ᵥ (fun x => f (d.sOutPoint x))) u := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      simp only [Matrix.mulVec, dotProduct, cQ0Mat]
      have hsplit_u : (∑ x, (if d.qs'.Q (u + x) = 0 then (1 : ℂ) else 0) * f (d.sOutPoint x)) -
          f (d.sOutPoint u) =
          ∑ x, (if u ≠ x ∧ d.qs'.Q (u + x) = 0 then (1 : ℂ) else 0) * f (d.sOutPoint x) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          show u + u = 0 from by funext k; dsimp [Pi.add_apply]; exact CharTwo.add_self_eq_zero _,
          if_pos (qs_Q_zero d.qs'), one_mul, add_sub_cancel_left]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          if_neg (fun h => h.1 rfl), zero_mul, zero_add]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : u ≠ x := (Finset.ne_of_mem_erase hx).symm
        by_cases hQ : d.qs'.Q (u + x) = 0
        · rw [if_pos hQ, if_pos ⟨hne, hQ⟩]
        · rw [if_neg hQ, if_neg (fun h => hQ h.2)]
      rw [hsplit_u]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [d.sHypEquiv_out]
      rcases d.sOutPoint_prop x with ⟨lam_x, hlam_x, hsx⟩
      have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sOutPoint x)) = 0 ↔
          d.qs'.Q (u + x) = 0 := by
        rw [hsu, hsx, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_one, mul_one,
          ← d.qs'.polar, mul_eq_zero, mul_eq_zero]
        exact ⟨fun h => (h.resolve_left hlam_u).resolve_left hlam_x, fun h => Or.inr (Or.inr h)⟩
      have hne_iff : d.sOutPoint u ≠ d.sOutPoint x ↔ u ≠ x := by
        constructor
        · intro h hux; apply h; rw [hux]
        · intro h hs; apply h
          have h1 : d.sOutEquiv ⟨d.sOutPoint u, d.sOutPoint_sOutPred u⟩ =
              d.sOutEquiv ⟨d.sOutPoint x, d.sOutPoint_sOutPred x⟩ := by
            congr 1; exact Subtype.ext hs
          have heq_pt : (d.sOutEquiv ⟨d.sOutPoint u, d.sOutPoint_sOutPred u⟩) = u :=
            (d.sOutEquiv).apply_symm_apply u
          have heq_pt2 : (d.sOutEquiv ⟨d.sOutPoint x, d.sOutPoint_sOutPred x⟩) = x :=
            (d.sOutEquiv).apply_symm_apply x
          rw [heq_pt, heq_pt2] at h1
          exact h1
      congr 1
      by_cases h1 : d.sOutPoint u ≠ d.sOutPoint x ∧
          d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sOutPoint x)) = 0
      · rw [if_pos h1, if_pos ⟨hne_iff.1 h1.1, hB_iff.1 h1.2⟩]
      · rw [if_neg h1, if_neg (fun h => h1 ⟨hne_iff.2 h.1, hB_iff.2 h.2⟩)]
    rw [h_e1, h_cone, h_out, zero_add]
  simp_rw [dotProduct, hadj_out, mul_add, Finset.sum_add_distrib]
  have hcone_zero : (∑ u, chiV' d a u * ∑ s' : Fin d.inp'.sReps.length,
      f (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s' _ => ?_
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops))
      (fun u => d.qs'.B u (d.sVecAt' s'))]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hconst : (∑ u ∈ Finset.univ.filter (fun u => d.qs'.B u (d.sVecAt' s') = c),
        chiV' d a u * f (d.sConePoint hm3 (d.qs'.B u (d.sVecAt' s')) s')) =
        (∑ u ∈ Finset.univ.filter (fun u => d.qs'.B u (d.sVecAt' s') = c), chiV' d a u) *
          f (d.sConePoint hm3 c s') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.1 hu).2]
    rw [hconst, ← Finset.sum_coe_sort (Finset.univ.filter fun u => d.qs'.B u (d.sVecAt' s') = c),
      ← Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => by simp)
        (fun u : {u // d.qs'.B u (d.sVecAt' s') = c} => chiV' d a u.1)
        (fun u : ↥(Finset.univ.filter fun u => d.qs'.B u (d.sVecAt' s') = c) => chiV' d a u.1)
        fun _ => rfl]
    rw [sOut_coset_chiV'_eq_zero d hm3 haQ s' c, zero_mul]
  rw [hcone_zero, zero_add]
  have hsymm_mat : ((cQ0Mat d - 1)ᵀ : Matrix _ _ ℂ) = cQ0Mat d - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, cQ0Mat_symm]
  have hswap : (∑ u, chiV' d a u * ((cQ0Mat d - 1) *ᵥ (fun x => f (d.sOutPoint x))) u) =
      ∑ x, ((cQ0Mat d - 1) *ᵥ chiV' d a) x * f (d.sOutPoint x) := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
    have hs := congrFun (congrFun hsymm_mat x) u
    rw [Matrix.transpose_apply] at hs
    rw [hs]; ring
  rw [hswap, Matrix.sub_mulVec, Matrix.one_mulVec, cQ0Mat_mulVec_chiV' d hm3 a]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem thm32_VS_cap_SOut_eq_zero_geom (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {z : Fin inp.sReps.length → ℂ} (hz : z ∈ vSubspace inp)
    (hvan : ∀ s, ¬ d.sOutPred s → z s = 0) : z = 0 := by
  have hz_out : ∀ a : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
      chiV' d a ⬝ᵥ (fun u => z (d.sOutPoint u)) = 0 := fun a => by
    by_cases ha0 : a = 0
    · subst ha0
      simp only [dotProduct, chiV'_zero_left, one_mul]
      have hJ := hz.1
      have hsum0 := congrFun hJ ⟨0, by
        have := hv.sReps_length_eq
        have hpos := d.hie
        omega⟩
      simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, Pi.zero_apply] at hsum0
      rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at hsum0
      have h0_e1 : (∑ u : Unit, z ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0 :=
        Finset.sum_eq_zero fun u _ => by cases u; rw [d.sHypEquiv_e1]; exact hvan _ d.e1_not_sOutPred
      have h0_cone : (∑ c, ∑ s', z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0 :=
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s' _ => by
          rw [d.sHypEquiv_cone]; exact hvan _ (d.sConePoint_not_sOutPred hm3 c s')
      rw [h0_e1, h0_cone, zero_add, zero_add] at hsum0
      simpa [d.sHypEquiv_out] using hsum0
    · by_cases haQ : d.qs'.Q a = 0
      · have hAz_out : ∀ u, (adjSMat inp *ᵥ z) (d.sOutPoint u) =
            ((cQ0Mat d - 1) *ᵥ (fun x => z (d.sOutPoint x))) u := fun u => by
          have hAs0 : (adjSMat inp *ᵥ z) (d.sOutPoint u) =
              ∑ t : Fin inp.sReps.length,
                (if d.sOutPoint u ≠ t ∧ d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp t) = 0
                  then (1 : ℂ) else 0) * z t := by
            simp only [Matrix.mulVec, dotProduct, adjSMat, Matrix.of_apply]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [buildAdjSInt_entry]
            have hiff : evalPolarF2q inp.ops inp.qMat inp.sReps[d.sOutPoint u] inp.sReps[t] =
                inp.ops.zero ↔ d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp t) = 0 :=
              (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
            split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩);
              exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩); rfl]
          rw [hAs0, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
            Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
          have h0_e1 : (∑ u₀ : Unit,
              (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inl (.inl u₀)) ∧
                  d.qs.B (sVecAt inp (d.sOutPoint u))
                    (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inl u₀)))) = 0
                then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inl u₀)))) = 0 :=
            Finset.sum_eq_zero fun u₀ _ => by
              cases u₀; rw [d.sHypEquiv_e1, hvan _ d.e1_not_sOutPred, mul_zero]
          have h0_cone : (∑ c, ∑ s',
              (if d.sOutPoint u ≠ (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
                  d.qs.B (sVecAt inp (d.sOutPoint u))
                    (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
                then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0 :=
            Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun s' _ => by
              rw [d.sHypEquiv_cone, hvan _ (d.sConePoint_not_sOutPred hm3 c s'), mul_zero]
          rw [h0_e1, h0_cone, zero_add, zero_add]
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
          have hsplit_u : (cQ0Mat d *ᵥ fun x => z (d.sOutPoint x)) u - z (d.sOutPoint u) =
              ∑ x, (if u ≠ x ∧ d.qs'.Q (u + x) = 0 then (1 : ℂ) else 0) * z (d.sOutPoint x) := by
            simp only [Matrix.mulVec, dotProduct, cQ0Mat]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              show u + u = 0 from by funext k; dsimp [Pi.add_apply]; exact CharTwo.add_self_eq_zero _,
              if_pos (qs_Q_zero d.qs'), one_mul, add_sub_cancel_left]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
              if_neg (fun h => h.1 rfl), zero_mul, zero_add]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hne : u ≠ x := (Finset.ne_of_mem_erase hx).symm
            by_cases hQ : d.qs'.Q (u + x) = 0
            · rw [if_pos hQ, if_pos ⟨hne, hQ⟩]
            · rw [if_neg hQ, if_neg (fun h => hQ h.2)]
          rw [hsplit_u]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [d.sHypEquiv_out]
          rcases d.sOutPoint_prop u with ⟨lam_u, hlam_u, hsu⟩
          rcases d.sOutPoint_prop x with ⟨lam_x, hlam_x, hsx⟩
          have hB_iff : d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sOutPoint x)) = 0 ↔
              d.qs'.Q (u + x) = 0 := by
            rw [hsu, hsx, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_one, mul_one,
              ← d.qs'.polar, mul_eq_zero, mul_eq_zero]
            exact ⟨fun h => (h.resolve_left hlam_u).resolve_left hlam_x, fun h => Or.inr (Or.inr h)⟩
          have hne_iff : d.sOutPoint u ≠ d.sOutPoint x ↔ u ≠ x := by
            constructor
            · intro h hux; apply h; rw [hux]
            · intro h hs; apply h
              have h1 : d.sOutEquiv ⟨d.sOutPoint u, d.sOutPoint_sOutPred u⟩ =
                  d.sOutEquiv ⟨d.sOutPoint x, d.sOutPoint_sOutPred x⟩ := by
                congr 1; exact Subtype.ext hs
              have heq_pt : (d.sOutEquiv ⟨d.sOutPoint u, d.sOutPoint_sOutPred u⟩) = u :=
                (d.sOutEquiv).apply_symm_apply u
              have heq_pt2 : (d.sOutEquiv ⟨d.sOutPoint x, d.sOutPoint_sOutPred x⟩) = x :=
                (d.sOutEquiv).apply_symm_apply x
              rw [heq_pt, heq_pt2] at h1
              exact h1
          congr 1
          by_cases h1 : d.sOutPoint u ≠ d.sOutPoint x ∧
              d.qs.B (sVecAt inp (d.sOutPoint u)) (sVecAt inp (d.sOutPoint x)) = 0
          · rw [if_pos h1, if_pos ⟨hne_iff.1 h1.1, hB_iff.1 h1.2⟩]
          · rw [if_neg h1, if_neg (fun h => h1 ⟨hne_iff.2 h.1, hB_iff.2 h.2⟩)]
        have hdot := congrArg (fun f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ =>
            chiV' d a ⬝ᵥ f) (funext fun u => congrFun hz.2 (d.sOutPoint u))
        have hrhs : (chiV' d a ⬝ᵥ fun u => (rSC inp • z) (d.sOutPoint u)) =
            rSC inp * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        have hlhs : (chiV' d a ⬝ᵥ fun u => (adjSMat inp *ᵥ z) (d.sOutPoint u)) =
            (cQ0Eig d a - 1) * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) := by
          simp_rw [hAz_out, dotProduct]
          have hsymm_mat : ((cQ0Mat d - 1)ᵀ : Matrix _ _ ℂ) = cQ0Mat d - 1 := by
            rw [Matrix.transpose_sub, Matrix.transpose_one, cQ0Mat_symm]
          have hswap : (∑ u, chiV' d a u * ((cQ0Mat d - 1) *ᵥ (fun x => z (d.sOutPoint x))) u) =
              ∑ x, ((cQ0Mat d - 1) *ᵥ chiV' d a) x * z (d.sOutPoint x) := by
            simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
            have hs := congrFun (congrFun hsymm_mat x) u
            rw [Matrix.transpose_apply] at hs
            rw [hs]; ring
          rw [hswap, Matrix.sub_mulVec, Matrix.one_mulVec, cQ0Mat_mulVec_chiV' d hm3 a]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
            Finset.sum_sub_distrib, ← Finset.mul_sum]
          ring
        rw [hlhs, hrhs] at hdot
        have hne_eig : cQ0Eig d a - 1 - rSC inp ≠ 0 := by
          simp only [cQ0Eig, if_neg ha0, if_pos haQ, rSC]
          have hneZ : inp.ε * ((inp.q : ℤ) - 1) * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 -
              (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) ≠ 0 := by
            have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
              rw [← pow_succ']; congr 1; omega
            have hpow_pos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by have := hv.hq_ge2; omega) _
            rw [hpow]
            rcases hv.hε with h | h <;> rw [h] <;> nlinarith
          exact_mod_cast hneZ
        have hmul0 : (cQ0Eig d a - 1 - rSC inp) * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) = 0 := by
          rw [sub_mul, sub_mul]; linear_combination hdot
        exact (mul_eq_zero.1 hmul0).resolve_left hne_eig
      · have hdot := congrArg (fun f : (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) → ℂ =>
            chiV' d a ⬝ᵥ f) (funext fun u => congrFun hz.2 (d.sOutPoint u))
        rw [fourier_adjSMat_sOut_eq d hm3 haQ z] at hdot
        have hrhs : (chiV' d a ⬝ᵥ fun u => (rSC inp • z) (d.sOutPoint u)) =
            rSC inp * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) := by
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [hrhs] at hdot
        have hne_eig : cQ0Eig d a - 1 - rSC inp ≠ 0 := by
          simp only [cQ0Eig, if_neg ha0, if_neg haQ, rSC]
          have hneZ : -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 -
              (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) ≠ 0 := by
            have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
              rw [← pow_succ']; congr 1; omega
            have hpow_pos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by have := hv.hq_ge2; omega) _
            have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
            rw [hpow]
            rcases hv.hε with h | h <;> rw [h] <;> nlinarith
          exact_mod_cast hneZ
        have hmul0 : (cQ0Eig d a - 1 - rSC inp) * (chiV' d a ⬝ᵥ fun u => z (d.sOutPoint u)) = 0 := by
          rw [sub_mul, sub_mul]; linear_combination hdot
        exact (mul_eq_zero.1 hmul0).resolve_left hne_eig
  have hz_out0 : ∀ x, z (d.sOutPoint x) = 0 := congrFun (fourier_eq_zero_of_all d hm3 hz_out)
  ext s
  by_cases hs : d.sOutPred s
  · have hpt : d.sOutPoint (d.sOutEquiv ⟨s, hs⟩) = s := by
      dsimp only [HypSplitData.sOutPoint]
      exact congrArg Subtype.val ((d.sOutEquiv).symm_apply_apply ⟨s, hs⟩)
    rw [← hpt, hz_out0]; rfl
  · exact hvan s hs

theorem thm32_VS_vanish_SOut_eq_liftVS (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {z : Fin inp.sReps.length → ℂ} (hz : z ∈ vSubspace inp)
    (hvan : ∀ x, z (d.sOutPoint x) = 0) :
    ∃ z' ∈ vSubspace d.inp', d.liftVS hm3 z' = z := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  have hAs_cone : ∀ c₀ : F2qCarrier inp.ops, ∀ s₀' : Fin d.inp'.sReps.length,
      rSC inp * z (d.sConePoint hm3 c₀ s₀') = z ⟨d.ie, d.hie⟩ +
        ∑ c : F2qCarrier inp.ops, ∑ s' : Fin d.inp'.sReps.length,
          (if d.sConePoint hm3 c₀ s₀' ≠ d.sConePoint hm3 c s' ∧
              d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
            then (1 : ℂ) else 0) * z (d.sConePoint hm3 c s') := fun c₀ s₀' => by
    have hrow := congrFun hz.2 (d.sConePoint hm3 c₀ s₀')
    rw [Pi.smul_apply, smul_eq_mul] at hrow
    rw [← hrow]
    have hAs0 : (adjSMat inp *ᵥ z) (d.sConePoint hm3 c₀ s₀') =
        ∑ t : Fin inp.sReps.length,
          (if d.sConePoint hm3 c₀ s₀' ≠ t ∧
              d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp t) = 0
            then (1 : ℂ) else 0) * z t := by
      simp only [Matrix.mulVec, dotProduct, adjSMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [buildAdjSInt_entry]
      have hiff : evalPolarF2q inp.ops inp.qMat inp.sReps[d.sConePoint hm3 c₀ s₀'] inp.sReps[t] =
          inp.ops.zero ↔ d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩);
        exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩); rfl]
    rw [hAs0, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h_e1 : (∑ u : Unit,
        (if d.sConePoint hm3 c₀ s₀' ≠ (d.sHypEquiv hm3).symm (.inl (.inl u)) ∧
            d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0
          then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = z ⟨d.ie, d.hie⟩ := by
      have hu : ∀ u : Unit, u = () := fun u => by cases u; rfl
      rw [Finset.sum_eq_single () (fun u _ h => absurd (hu u) h) (fun h => absurd (Finset.mem_univ ()) h)]
      rw [d.sHypEquiv_e1]
      have hne : d.sConePoint hm3 c₀ s₀' ≠ ⟨d.ie, d.hie⟩ := d.sConePoint_ne_e1 hm3 c₀ s₀'
      have hB0 : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp ⟨d.ie, d.hie⟩) = 0 := by
        rw [d.qs.B_symm]; exact not_not.1 (d.sConePoint_not_sOutPred hm3 c₀ s₀')
      rw [if_pos ⟨hne, hB0⟩, one_mul]
    have h_out : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        (if d.sConePoint hm3 c₀ s₀' ≠ (d.sHypEquiv hm3).symm (.inr x) ∧
            d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀'))
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inr x))) = 0
          then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inr x))) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [d.sHypEquiv_out, hvan x, mul_zero]
    rw [h_e1, h_out, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun s' _ => ?_
    have hsc := d.sHypEquiv_cone hm3 c s'
    rcases d.sConePoint_prop hm3 c₀ s₀' with ⟨lam₀, hlam₀, hsc₀⟩
    rcases d.sConePoint_prop hm3 c s' with ⟨lam, hlam, hsc1⟩
    have hB_iff : d.qs.B (sVecAt inp (d.sConePoint hm3 c₀ s₀')) (sVecAt inp (d.sConePoint hm3 c s')) = 0 ↔
        d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 := by
      rw [hsc₀, hsc1, d.qs.B_smul_left, d.qs.B_smul_right, d.hypUnsplit_B, mul_zero, mul_zero,
        add_zero, zero_add, mul_eq_zero, mul_eq_zero]
      exact ⟨fun h => (h.resolve_left hlam₀).resolve_left hlam, fun h => Or.inr (Or.inr h)⟩
    exact congrArg₂ (· * ·)
      (if_congr (by rw [hsc]; exact and_congr Iff.rfl hB_iff) rfl rfl)
      (by rw [hsc])
  have hr1_ne : rSC inp + 1 ≠ 0 := by
    simp only [rSC]
    have hneZ : (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) + 1 ≠ 0 := by
      have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) ≠ 0 := pow_ne_zero _ (by have := hv.hq_ge2; omega)
      rcases hv.hε with h | h <;> rw [h] <;> omega
    exact_mod_cast hneZ
  have hcone_indep : ∀ c₀ : F2qCarrier inp.ops, ∀ s₀' : Fin d.inp'.sReps.length,
      z (d.sConePoint hm3 c₀ s₀') = z (d.sConePoint hm3 0 s₀') := fun c₀ s₀' => by
    by_cases hc0 : c₀ = 0
    · rw [hc0]
    · have hdiff := congrArg₂ (· - ·) (hAs_cone c₀ s₀') (hAs_cone 0 s₀')
      have hsplit_s' : ∀ d₀, (∑ c : F2qCarrier inp.ops, ∑ s' : Fin d.inp'.sReps.length,
          (if d.sConePoint hm3 d₀ s₀' ≠ d.sConePoint hm3 c s' ∧
              d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
            then (1 : ℂ) else 0) * z (d.sConePoint hm3 c s')) =
          (∑ c ∈ Finset.univ.erase d₀, z (d.sConePoint hm3 c s₀')) +
            ∑ s' ∈ Finset.univ.erase s₀', ∑ c : F2qCarrier inp.ops,
              (if d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
                z (d.sConePoint hm3 c s') := fun d₀ => by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀')]
        congr 1
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d₀),
            if_neg (fun h => h.1 rfl), zero_mul, zero_add]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hne : d.sConePoint hm3 d₀ s₀' ≠ d.sConePoint hm3 c s₀' := fun h =>
            (Finset.ne_of_mem_erase hc).symm (d.sConePoint_inj hm3 h).1
          rw [if_pos ⟨hne, d.qs'.B_self _⟩, one_mul]
        · refine Finset.sum_congr rfl fun s' hs' => Finset.sum_congr rfl fun c _ => ?_
          have hne : d.sConePoint hm3 d₀ s₀' ≠ d.sConePoint hm3 c s' := fun h =>
            (Finset.ne_of_mem_erase hs').symm (d.sConePoint_inj hm3 h).2
          by_cases hB : d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
          · rw [if_pos ⟨hne, hB⟩, if_pos hB]
          · rw [if_neg (fun h => hB h.2), if_neg hB]
      rw [hsplit_s' c₀, hsplit_s' 0] at hdiff
      have h_all : (∑ c ∈ Finset.univ.erase c₀, z (d.sConePoint hm3 c s₀')) -
          (∑ c ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), z (d.sConePoint hm3 c s₀')) =
          z (d.sConePoint hm3 0 s₀') - z (d.sConePoint hm3 c₀ s₀') := by
        have h1 := Finset.add_sum_erase Finset.univ (fun c => z (d.sConePoint hm3 c s₀'))
          (Finset.mem_univ c₀)
        have h2 := Finset.add_sum_erase Finset.univ (fun c => z (d.sConePoint hm3 c s₀'))
          (Finset.mem_univ (0 : F2qCarrier inp.ops))
        linear_combination h1 - h2
      have hmul0 : (rSC inp + 1) * (z (d.sConePoint hm3 c₀ s₀') - z (d.sConePoint hm3 0 s₀')) = 0 := by
        calc (rSC inp + 1) * (z (d.sConePoint hm3 c₀ s₀') - z (d.sConePoint hm3 0 s₀'))
            = (rSC inp * z (d.sConePoint hm3 c₀ s₀') - rSC inp * z (d.sConePoint hm3 0 s₀')) -
                (z (d.sConePoint hm3 0 s₀') - z (d.sConePoint hm3 c₀ s₀')) := by ring
          _ = ((z ⟨d.ie, d.hie⟩ +
                  ((∑ c ∈ Finset.univ.erase c₀, z (d.sConePoint hm3 c s₀')) +
                    ∑ s' ∈ Finset.univ.erase s₀', ∑ c : F2qCarrier inp.ops,
                      (if d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
                        z (d.sConePoint hm3 c s'))) -
                (z ⟨d.ie, d.hie⟩ +
                  ((∑ c ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), z (d.sConePoint hm3 c s₀')) +
                    ∑ s' ∈ Finset.univ.erase s₀', ∑ c : F2qCarrier inp.ops,
                      (if d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
                        z (d.sConePoint hm3 c s')))) -
                ((∑ c ∈ Finset.univ.erase c₀, z (d.sConePoint hm3 c s₀')) -
                  (∑ c ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), z (d.sConePoint hm3 c s₀'))) := by
              rw [hdiff, h_all]
          _ = 0 := by ring
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_left hr1_ne)
  let z' : Fin d.inp'.sReps.length → ℂ := fun s' => z (d.sConePoint hm3 0 s')
  have hz_sum0 : z ⟨d.ie, d.hie⟩ + (inp.q : ℂ) * ∑ s', z' s' = 0 := by
    have h0 := congrFun hz.1 ⟨d.ie, d.hie⟩
    simp only [Matrix.mulVec, dotProduct, allOnesMat, Matrix.of_apply, one_mul, Pi.zero_apply] at h0
    rw [← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
    have he1 : (∑ u : Unit, z ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = z ⟨d.ie, d.hie⟩ := by
      have hu : ∀ u : Unit, u = () := fun u => by cases u; rfl
      rw [Finset.sum_eq_single () (fun u _ h => absurd (hu u) h) (fun h => absurd (Finset.mem_univ ()) h),
        d.sHypEquiv_e1]
    have hcone : (∑ c, ∑ s', z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) =
        (inp.q : ℂ) * ∑ s', z' s' := by
      rw [Finset.sum_comm]
      have hterm : ∀ s' c, z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s')))) = z' s' := fun s' c => by
        rw [d.sHypEquiv_cone, hcone_indep c s']
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hout : (∑ x, z ((d.sHypEquiv hm3).symm (.inr x))) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [d.sHypEquiv_out, hvan x]
    rw [he1, hcone, hout, add_zero] at h0
    exact h0
  have hz_e1 : z ⟨d.ie, d.hie⟩ = 0 := by
    have hrow := congrFun hz.2 ⟨d.ie, d.hie⟩
    rw [Pi.smul_apply, smul_eq_mul] at hrow
    have hAs0 : (adjSMat inp *ᵥ z) ⟨d.ie, d.hie⟩ =
        ∑ t : Fin inp.sReps.length,
          (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ t ∧
              d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp t) = 0
            then (1 : ℂ) else 0) * z t := by
      simp only [Matrix.mulVec, dotProduct, adjSMat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (((((buildAdjSInt inp).getD (⟨d.ie, d.hie⟩ : Fin inp.sReps.length).1 []).getD t.1 0 : ℤ) : ℂ)) * z t = _
      rw [buildAdjSInt_entry]
      have hiff : evalPolarF2q inp.ops inp.qMat (inp.sReps[d.ie]'d.hie) inp.sReps[t] = inp.ops.zero ↔
          d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩) (sVecAt inp t) = 0 :=
        (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).symm
      split_ifs with h1 h2 h2 <;> [rfl; exact absurd (hiff.1 h1.2) (fun hb => h2 ⟨h1.1, hb⟩);
        exact absurd (hiff.2 h2.2) (fun hb => h1 ⟨h2.1, hb⟩); rfl]
    rw [hAs0, ← Fintype.sum_equiv (d.sHypEquiv hm3).symm _ _ fun _ => rfl,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at hrow
    have h_e1 : (∑ u : Unit,
        (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ (d.sHypEquiv hm3).symm (.inl (.inl u)) ∧
            d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0
          then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inl u)))) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        cases u; rw [d.sHypEquiv_e1, if_neg (fun h => h.1 rfl), zero_mul]
    have h_out : (∑ x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops,
        (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ (d.sHypEquiv hm3).symm (.inr x) ∧
            d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inr x))) = 0
          then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inr x))) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [d.sHypEquiv_out, hvan x, mul_zero]
    have h_cone : (∑ c, ∑ s',
        (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
            d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
              (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
          then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) =
        (inp.q : ℂ) * ∑ s', z' s' := by
      rw [Finset.sum_comm]
      have hterm : ∀ s' c,
          (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠ (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
              d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
                (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
            then (1 : ℂ) else 0) * z ((d.sHypEquiv hm3).symm (.inl (.inr (c, s')))) =
            z' s' := fun s' c => by
        have hsc := d.sHypEquiv_cone hm3 c s'
        have hite : (if (⟨d.ie, d.hie⟩ : Fin inp.sReps.length) ≠
                (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) ∧
                d.qs.B (sVecAt inp ⟨d.ie, d.hie⟩)
                  (sVecAt inp ((d.sHypEquiv hm3).symm (.inl (.inr (c, s'))))) = 0
              then (1 : ℂ) else 0) = 1 := by
          rw [if_pos (by
            rw [hsc]
            exact ⟨Ne.symm (d.sConePoint_ne_e1 hm3 c s'),
              not_not.1 (d.sConePoint_not_sOutPred hm3 c s')⟩)]
        rw [hite, one_mul, hsc, hcone_indep c s']
      rw [Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun c _ => hterm s' c]
      simp_rw [Finset.sum_const, Finset.card_univ, f2qCarrier_card, nsmul_eq_mul, ← Finset.mul_sum]
    rw [h_e1, h_cone, h_out, zero_add, add_zero] at hrow
    have hmul0 : (rSC inp + 1) * z ⟨d.ie, d.hie⟩ = 0 := by linear_combination hz_sum0 - hrow
    exact (mul_eq_zero.1 hmul0).resolve_left hr1_ne
  have hz'_sum0 : ∑ s', z' s' = 0 := by
    rw [hz_e1, zero_add] at hz_sum0
    have hq0 : (inp.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)
    exact (mul_eq_zero.1 hz_sum0).resolve_left hq0
  have hz'_mem : z' ∈ vSubspace d.inp' := by
    refine ⟨?_, ?_⟩
    · ext i
      simp [Matrix.mulVec, dotProduct, allOnesMat, hz'_sum0]
    · ext s₀'
      have hc := hAs_cone 0 s₀'
      rw [hz_e1, zero_add] at hc
      have hsplit : (∑ c : F2qCarrier inp.ops, ∑ s' : Fin d.inp'.sReps.length,
          (if d.sConePoint hm3 0 s₀' ≠ d.sConePoint hm3 c s' ∧
              d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
            then (1 : ℂ) else 0) * z (d.sConePoint hm3 c s')) =
          ((inp.q : ℂ) - 1) * z' s₀' +
            (inp.q : ℂ) * (adjSMat d.inp' *ᵥ z') s₀' := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀')]
        congr 1
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops)),
            if_neg (fun h => h.1 rfl), zero_mul, zero_add]
          have hterm : ∀ c ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
              (if d.sConePoint hm3 0 s₀' ≠ d.sConePoint hm3 c s₀' ∧
                  d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s₀') = 0 then (1 : ℂ) else 0) *
                z (d.sConePoint hm3 c s₀') = z' s₀' := fun c hc => by
            have hne : d.sConePoint hm3 0 s₀' ≠ d.sConePoint hm3 c s₀' := fun h =>
              (Finset.ne_of_mem_erase hc).symm (d.sConePoint_inj hm3 h).1
            rw [if_pos ⟨hne, d.qs'.B_self _⟩, one_mul, hcone_indep c s₀']
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ (0 : F2qCarrier inp.ops)),
            Finset.card_univ, f2qCarrier_card, nsmul_eq_mul,
            Nat.cast_sub (by have := hv.hq_ge2; omega), Nat.cast_one]
        · have hAs' : (adjSMat d.inp' *ᵥ z') s₀' =
              ∑ s' ∈ Finset.univ.erase s₀',
                (if d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) * z' s' := by
            simp only [Matrix.mulVec, dotProduct]
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀')]
            dsimp only [adjSMat]
            simp_rw [Matrix.of_apply]
            rw [buildAdjSInt_entry,
              if_neg (fun h => h.1 rfl), Int.cast_zero, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun s' hs' => ?_
            rw [buildAdjSInt_entry]
            have hiff : evalPolarF2q d.inp'.ops d.inp'.qMat d.inp'.sReps[s₀'] d.inp'.sReps[s'] =
                d.inp'.ops.zero ↔ d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 :=
              (toChar2QuadSpace_B_eq_zero_iff hv'.hops hF _ _).symm
            have hne : s₀' ≠ s' := (Finset.ne_of_mem_erase hs').symm
            by_cases hB : d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
            · rw [if_pos ⟨hne, hiff.2 hB⟩, if_pos hB, Int.cast_one]
            · rw [if_neg (fun h => hB (hiff.1 h.2)), if_neg hB, Int.cast_zero]
          rw [hAs', Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' hs' => ?_
          have hterm : ∀ c : F2qCarrier inp.ops,
              (if d.sConePoint hm3 0 s₀' ≠ d.sConePoint hm3 c s' ∧
                  d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) *
                z (d.sConePoint hm3 c s') =
                (if d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0 then (1 : ℂ) else 0) * z' s' := fun c => by
            have hne : d.sConePoint hm3 0 s₀' ≠ d.sConePoint hm3 c s' := fun h =>
              (Finset.ne_of_mem_erase hs').symm (d.sConePoint_inj hm3 h).2
            by_cases hB : d.qs'.B (d.sVecAt' s₀') (d.sVecAt' s') = 0
            · rw [if_pos ⟨hne, hB⟩, if_pos hB, hcone_indep c s']
            · rw [if_neg (fun h => hB h.2), zero_mul, if_neg hB, zero_mul]
          rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_const, Finset.card_univ,
            f2qCarrier_card, nsmul_eq_mul]
      rw [hsplit] at hc
      have hr_rel : rSC inp = (inp.q : ℂ) * rSC d.inp' + ((inp.q : ℂ) - 1) := by
        simp only [rSC]
        have hpow : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ ((inp.m₀ - 1) - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hrZ : inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 =
            (inp.q : ℤ) * (inp.ε * (inp.q : ℤ) ^ ((inp.m₀ - 1) - 1) - 1) + ((inp.q : ℤ) - 1) := by
          rw [hpow]; ring
        exact_mod_cast hrZ
      rw [hr_rel] at hc
      have hq0 : (inp.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)
      have hmul0 : (inp.q : ℂ) * ((adjSMat d.inp' *ᵥ z') s₀' - (rSC d.inp' • z') s₀') = 0 := by
        rw [Pi.smul_apply, smul_eq_mul]
        linear_combination -hc
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul0).resolve_left hq0)
  refine ⟨z', hz'_mem, ?_⟩
  ext s
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (u | ⟨c, s'⟩) | x
  · cases u
    rw [d.sHypEquiv_e1, d.liftVS_e1, hz_e1]
  · rw [d.sHypEquiv_cone, d.liftVS_cone, hcone_indep c s']
  · rw [d.sHypEquiv_out, d.liftVS_out, hvan x]

end VSCharacterization

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

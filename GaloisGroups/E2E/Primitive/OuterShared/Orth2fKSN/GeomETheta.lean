import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomEThetaMu

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: `E_θ` Idempotent & `W_θ` Involution
(`OuterShared.Orth2fKSN.GeomETheta`)

Proves the cyclotomic Bose–Mesner projector and Dickson involution theorem on `ValidOrth2fQuad`:
1. `eThetaCMat`, `eThetaCMat_symm`, `eThetaCMat_trace`, `eThetaCMat_sq_eq`: symmetry, trace `d₀ * C_θ`,
   and idempotent equation `E_θ^2 = C_θ • E_θ` (`C_θ = q^{m₀ - 1} (q + 1)`).
2. `buildWThetaBlock_spec`, `transvN1Perm`, `wTheta_involution_det`: `d₀` independent rows spanning
   `range E_θ`, and every transvection `t_{w₀}` (`w₀ ∈ N₁`) acts on `W_θ` as an involution with `det = -1`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section EThetaIdempotent

private theorem eThetaCMat_sq_diag {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (i : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    (eThetaCMat inp α * eThetaCMat inp α) i i =
      ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) * eThetaCMat inp α i i := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  have hQ0_V := valid_Q0_card hv hF
  dsimp only at hQ0_V
  rw [f2qCarrier_card] at hQ0_V
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  let u := n1VecAt inp i
  have huQ : qs.Q u = 1 := (n1Equiv hv hF i).2
  have hentry : ∀ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
      eThetaCMat inp α i w * eThetaCMat inp α w i =
        if w = i then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) ^ 2
        else (eThetaVal inp hv α hF (qs.B u (n1VecAt inp w))) ^ 2 := fun w => by
    rw [buildEThetaInt_entry_eq hv hF hp₀ hα i w, buildEThetaInt_entry_eq hv hF hp₀ hα w i]
    by_cases hwi : w = i
    · subst hwi; simp [sq]
    · have hiw : i ≠ w := Ne.symm hwi
      dsimp only [qs, u]
      have hsymm : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp w) (n1VecAt inp i) =
          (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp i) (n1VecAt inp w) :=
        Char2QuadSpace.B_symm _ _ _
      rw [if_neg hiw, if_neg hwi, hsymm, ← sq, if_neg hwi]
  rw [Matrix.mul_apply]
  simp_rw [hentry]
  have hdiag_split : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
      if w = i then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) ^ 2
      else (eThetaVal inp hv α hF (qs.B u (n1VecAt inp w))) ^ 2) =
      ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) ^ 2 - (eThetaVal inp hv α hF 0) ^ 2 +
        ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
          (eThetaVal inp hv α hF (qs.B u (n1VecAt inp w))) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have herase : (∑ x ∈ Finset.univ.erase i,
        if x = i then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) ^ 2
        else (eThetaVal inp hv α hF (qs.B u (n1VecAt inp x))) ^ 2) =
        ∑ x ∈ Finset.univ.erase i, (eThetaVal inp hv α hF (qs.B u (n1VecAt inp x))) ^ 2 :=
      Finset.sum_congr rfl fun x hx => by simp [Finset.ne_of_mem_erase hx]
    rw [herase]
    have hsplit_all := (Finset.add_sum_erase Finset.univ
      (fun x => (eThetaVal inp hv α hF (qs.B u (n1VecAt inp x))) ^ 2) (Finset.mem_univ i)).symm
    have hii : qs.B u (n1VecAt inp i) = 0 := qs.B_self u
    rw [hii] at hsplit_all
    linear_combination -hsplit_all
  rw [hdiag_split]
  have hsum_V : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
      (eThetaVal inp hv α hF (qs.B u (n1VecAt inp w))) ^ 2) =
      ∑ w : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1},
        (eThetaVal inp hv α hF (qs.B u w.1)) ^ 2 :=
    Fintype.sum_equiv (n1Equiv hv hF) _ _ fun _ => rfl
  rw [hsum_V]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset {v : _ // qs.Q v = 1})
    (fun w => qs.B u w.1) (fun w => (eThetaVal inp hv α hF (qs.B u w.1)) ^ 2)
  have hfib' : (∑ w : {v : _ // qs.Q v = 1}, (eThetaVal inp hv α hF (qs.B u w.1)) ^ 2) =
      ∑ k : F2qCarrier inp.ops,
        ((Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1 ∧ qs.B u v = k} : ℤ) : ℂ) *
          (eThetaVal inp hv α hF k) ^ 2 := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsum_c : (∑ w ∈ Finset.univ.filter (fun w : {v : _ // qs.Q v = 1} => qs.B u w.1 = k),
        (eThetaVal inp hv α hF (qs.B u w.1)) ^ 2) =
        ((Finset.univ.filter (fun w : {v : _ // qs.Q v = 1} => qs.B u w.1 = k)).card : ℂ) *
          (eThetaVal inp hv α hF k) ^ 2 := by
      rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2], Finset.sum_const, nsmul_eq_mul]
    rw [hsum_c]
    congr 1
    have heqv : {w : {v : _ // qs.Q v = 1} // qs.B u w.1 = k} ≃
        {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1 ∧ qs.B u v = k} :=
      { toFun := fun ⟨⟨v, hvQ⟩, hvB⟩ => ⟨v, hvQ, hvB⟩
        invFun := fun ⟨v, hvQ, hvB⟩ => ⟨⟨v, hvQ⟩, hvB⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hc := Fintype.card_congr heqv
    rw [Fintype.card_subtype] at hc
    have hNat : (Finset.univ.filter (fun w : {v : _ // qs.Q v = 1} => qs.B u w.1 = k)).card =
        Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1 ∧ qs.B u v = k} := by
      rw [Nat.card_eq_fintype_card, ← hc]
    exact_mod_cast hNat
  rw [hfib']
  have hQ0_V' : (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) := by
    simpa [f2qCarrier_card] using hQ0_V
  have hfib_val : ∀ k : F2qCarrier inp.ops,
      ((Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1 ∧ qs.B u v = k} : ℤ) : ℂ) *
        (eThetaVal inp hv α hF k) ^ 2 =
        if k = 0 then (inp.q : ℂ) ^ (2 * inp.m₀ - 2) * (eThetaVal inp hv α hF 0) ^ 2
        else ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
          (eThetaVal inp hv α hF k) ^ 2 := fun k => by
    have hN1 := card_N1_B_fiber qs hB (by have := hv.hm_ge2; omega) hdimV hQ0_V' huQ k
    rw [f2qCarrier_card] at hN1
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte] at hN1 ⊢; rw [hN1]; push_cast; rfl
    · simp only [hk0, ↓reduceIte]
      by_cases hzero : eThetaVal inp hv α hF k = 0
      · simp [hzero]
      · have htr := eVal_ne_zero_imp_tr hv hF α hk0 hzero
        rw [hN1, if_neg hk0, htr]
        push_cast; ring
  simp_rw [hfib_val]
  have heVal0 : (eThetaVal inp hv α hF 0) ^ 2 = 1 := by
    unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
    rcases hv.hε with h | h <;> simp [h]
  have hsum_k : (∑ k : F2qCarrier inp.ops,
      if k = 0 then (inp.q : ℂ) ^ (2 * inp.m₀ - 2) * (eThetaVal inp hv α hF 0) ^ 2
      else ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
        (eThetaVal inp hv α hF k) ^ 2) =
      (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) +
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
          ∑ k : F2qCarrier inp.ops, (eThetaVal inp hv α hF k) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
    simp only [↓reduceIte, heVal0, mul_one]
    have herase : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
        if k = 0 then (inp.q : ℂ) ^ (2 * inp.m₀ - 2)
        else ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
          (eThetaVal inp hv α hF k) ^ 2) =
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
          ∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), (eThetaVal inp hv α hF k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    rw [herase]
    have hsplit0 := (Finset.add_sum_erase Finset.univ
      (fun k => (eThetaVal inp hv α hF k) ^ 2) (Finset.mem_univ (0 : F2qCarrier inp.ops))).symm
    rw [heVal0] at hsplit0
    linear_combination (((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1))) * (-hsplit0)
  rw [hsum_k, eVal_sq_sum hv hF hp₀ hα, heVal0, buildEThetaInt_entry_eq hv hF hp₀ hα i i, if_pos rfl]
  have hpow2 : (inp.q : ℂ) ^ (2 * inp.m₀ - 2) = ((inp.q : ℂ) ^ (inp.m₀ - 1)) ^ 2 := by
    rw [← pow_mul]; congr 1; have := hv.hm_ge2; omega
  have hε2 : (inp.ε : ℂ) ^ 2 = 1 := by rcases hv.hε with h | h <;> simp [h]
  rw [hpow2]
  linear_combination hε2

private theorem eThetaCMat_sq_zeroB_nz {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (qs : Char2QuadSpace (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (u v e f : Fin (2 * inp.m₀) → F2qCarrier inp.ops) (dθ : ℂ) (he_def : e = u + v)
    (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1) [Fintype ↥(perpSubmodule qs e f)]
    (hb0_u : (hyperbolicSplitEquiv qs e f heQ hfQ hef u).1.2 = 0)
    (hu_decomp : u = (hyperbolicSplitEquiv qs e f heQ hfQ hef u).1.1 • e +
      ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 : Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (hv_decomp : v = ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).1.1 + 1) • e +
      ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 : Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (hu'Q : (restrictQuadSpace qs (perpSubmodule qs e f)).Q (hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 = 1)
    (hB' : ∀ x : perpSubmodule qs e f, (∀ y : perpSubmodule qs e f,
      (restrictQuadSpace qs (perpSubmodule qs e f)).B x y = 0) → x = 0)
    (hdimV' : Module.finrank (F2qCarrier inp.ops) (perpSubmodule qs e f) = 2 * (inp.m₀ - 1)) :
    (∑ p : {δ : F2qCarrier inp.ops // δ ≠ 0} × ↥(perpSubmodule qs e f),
      (if (p.1.1⁻¹ * (1 + (restrictQuadSpace qs (perpSubmodule qs e f)).Q p.2)) • e + p.1.1 • f + p.2.1 = u
       then dθ else eThetaVal inp hv α hF (qs.B u ((p.1.1⁻¹ * (1 + (restrictQuadSpace qs
         (perpSubmodule qs e f)).Q p.2)) • e + p.1.1 • f + p.2.1))) *
      (if (p.1.1⁻¹ * (1 + (restrictQuadSpace qs (perpSubmodule qs e f)).Q p.2)) • e + p.1.1 • f + p.2.1 = v
       then dθ else eThetaVal inp hv α hF (qs.B ((p.1.1⁻¹ * (1 + (restrictQuadSpace qs
         (perpSubmodule qs e f)).Q p.2)) • e + p.1.1 • f + p.2.1) v))) = -((inp.q : ℂ) ^ (2 * inp.m₀ - 2)) := by
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef; let V' := perpSubmodule qs e f
  let qs' := restrictQuadSpace qs V'; let α₀ := (split u).1.1; let u' : V' := (split u).2
  have hne_uv : ∀ p : {δ : F2qCarrier inp.ops // δ ≠ 0} × V',
      (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 ≠ u ∧
      (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 ≠ v := fun ⟨⟨δ, hδ⟩, w'⟩ => by
    have hsp_eq : split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1) =
        ((δ⁻¹ * (1 + qs'.Q w'), δ), w') := split.right_inv ((δ⁻¹ * (1 + qs'.Q w'), δ), w')
    have hsp : (split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1)).1.2 = δ := by rw [hsp_eq]
    refine ⟨fun hu => hδ (by rw [hu, hb0_u] at hsp; exact hsp.symm), fun hv => hδ (by
      have hsp_v : (split v).1.2 = 0 := by
        have hv_eq : v = (α₀ + 1) • e + (0 : F2qCarrier inp.ops) • f + u'.1 := by
          rw [zero_smul, add_zero]; exact hv_decomp
        have hsp_v' : split ((α₀ + 1) • e + (0 : F2qCarrier inp.ops) • f + u'.1) =
            ((α₀ + 1, 0), u') := split.right_inv ((α₀ + 1, 0), u')
        rw [hv_eq, hsp_v']
      rw [hv, hsp_v] at hsp; exact hsp.symm)⟩
  have hB_expr : ∀ (a δ : F2qCarrier inp.ops) (w' : V'),
      qs.B u (a • e + δ • f + w'.1) = δ * qs.B u f + qs'.B u' w' ∧
      qs.B (a • e + δ • f + w'.1) v = δ * (qs.B u f + 1) + qs'.B u' w' := fun a δ w' => by
    have hBe : qs.B e (a • e + δ • f + w'.1) = δ := by
      rw [quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
        qs.B_self, hef, w'.2.1]; simp
    have hBu' : qs.B u'.1 (a • e + δ • f + w'.1) = qs'.B u' w' := by
      have h1 : qs.B u'.1 e = 0 := by rw [qs.B_symm]; exact u'.2.1
      have h2 : qs.B u'.1 f = 0 := by rw [qs.B_symm]; exact u'.2.2
      rw [quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
        h1, h2, mul_zero, mul_zero, zero_add, zero_add]; rfl
    have hBf_eq : qs.B u f = α₀ := by
      have h2 : qs.B u'.1 f = 0 := by rw [qs.B_symm]; exact u'.2.2
      rw [hu_decomp, qs.B_add_left, qs.B_smul_left, hef, h2, add_zero, mul_one]
    have hBe_w : qs.B u (a • e + δ • f + w'.1) = δ * qs.B u f + qs'.B u' w' := by
      conv_lhs => rw [hu_decomp]
      rw [qs.B_add_left, qs.B_smul_left, hBe, hBu', hBf_eq, mul_comm δ α₀]
    have hBv_w : qs.B (a • e + δ • f + w'.1) v = δ * (qs.B u f + 1) + qs'.B u' w' := by
      have hve : v = u + e := funext fun k => by
        rw [he_def]; change v k = u k + (u k + v k)
        rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [qs.B_symm, hve, qs.B_add_left, hBe_w, hBe]; ring
    exact ⟨hBe_w, hBv_w⟩
  have hnot0' : ¬ ∀ y : V', qs'.B u' y = 0 := fun h => by
    have h0 := hB' u' h
    have : qs'.Q u' = 0 := by rw [h0]; simpa using qs'.Q_smul 0 0
    rw [hu'Q] at this; exact one_ne_zero this
  push Not at hnot0'; obtain ⟨f₀', hf₀'⟩ := hnot0'
  let f' : V' := (qs'.B u' f₀')⁻¹ • f₀'
  have hef' : qs'.B u' f' = 1 := by
    change qs'.B u' ((qs'.B u' f₀')⁻¹ • f₀') = 1
    rw [qs'.B_smul_right, inv_mul_cancel₀ hf₀']
  let split' := anisoSplitEquiv qs' u' f' hef'
  let V'' := perpSubmodule qs' u' f'
  have hdimV'' : Module.finrank (F2qCarrier inp.ops) V'' = 2 * inp.m₀ - 4 := by
    haveI : Module.Free (F2qCarrier inp.ops) ↥V'' :=
      @Module.Free.of_divisionRing (F2qCarrier inp.ops) ↥V'' _ _ _
    have h1 : Module.finrank (F2qCarrier inp.ops) ((F2qCarrier inp.ops × F2qCarrier inp.ops) × V'') =
        Module.finrank (F2qCarrier inp.ops) V' := (LinearEquiv.finrank_eq split').symm
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hdimV'] at h1; omega
  have hterm_nz : ∀ p : {δ : F2qCarrier inp.ops // δ ≠ 0} × V',
      (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1))) *
      (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1) v)) =
      eThetaVal inp hv α hF (p.1.1 * qs.B u f + (split' p.2).1.2) *
      eThetaVal inp hv α hF (p.1.1 * (qs.B u f + 1) + (split' p.2).1.2) := fun ⟨δ, w'⟩ => by
    have hne := hne_uv ⟨δ, w'⟩
    rw [if_neg hne.1, if_neg hne.2]
    have hB_e := hB_expr (δ.1⁻¹ * (1 + qs'.Q w')) δ.1 w'
    have hbw' : qs'.B u' w' = (split' w').1.2 := rfl
    rw [hB_e.1, hB_e.2, hbw']
  change (∑ p : {δ : F2qCarrier inp.ops // δ ≠ 0} × V',
      (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1))) *
      (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1) v))) =
    -((inp.q : ℂ) ^ (2 * inp.m₀ - 2))
  simp_rw [hterm_nz, Fintype.sum_prod_type]
  have hsum_split : (∑ δ : {δ : F2qCarrier inp.ops // δ ≠ 0}, ∑ w' : V',
      eThetaVal inp hv α hF (δ.1 * qs.B u f + (split' w').1.2) *
      eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + (split' w').1.2)) =
      ∑ δ : {δ : F2qCarrier inp.ops // δ ≠ 0}, ∑ p : (F2qCarrier inp.ops × F2qCarrier inp.ops) × V'',
        eThetaVal inp hv α hF (δ.1 * qs.B u f + p.1.2) *
        eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + p.1.2) :=
    Finset.sum_congr rfl fun δ _ => Fintype.sum_equiv split'.toEquiv _ _ fun _ => rfl
  rw [hsum_split]
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Module.card_eq_pow_finrank (K := F2qCarrier inp.ops) (V := V''), hdimV'', nsmul_eq_mul,
    ← Finset.mul_sum]
  have hsum_pair : (∑ δ : {δ : F2qCarrier inp.ops // δ ≠ 0}, ∑ b : F2qCarrier inp.ops,
      ((Fintype.card (F2qCarrier inp.ops) : ℂ) *
        ((Fintype.card (F2qCarrier inp.ops) : ℂ) ^ (2 * inp.m₀ - 4) *
          (eThetaVal inp hv α hF (δ.1 * qs.B u f + b) *
           eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + b))))) =
      (inp.q : ℂ) ^ (2 * inp.m₀ - 3) *
        ∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
          if k₁ ≠ k₂ then eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂ else 0 := by
    have hconst : ∀ δ : {δ : F2qCarrier inp.ops // δ ≠ 0},
        (∑ b : F2qCarrier inp.ops, (Fintype.card (F2qCarrier inp.ops) : ℂ) *
          ((Fintype.card (F2qCarrier inp.ops) : ℂ) ^ (2 * inp.m₀ - 4) *
            (eThetaVal inp hv α hF (δ.1 * qs.B u f + b) *
             eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + b)))) =
        (inp.q : ℂ) ^ (2 * inp.m₀ - 3) *
          ∑ k₁ : F2qCarrier inp.ops, eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF (k₁ + δ.1) := by
      intro δ; rw [f2qCarrier_card, ← Finset.mul_sum, ← Finset.mul_sum]
      have hpow : (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 4) = (inp.q : ℂ) ^ (2 * inp.m₀ - 3) := by
        rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
      rw [← mul_assoc, hpow]; congr 1
      refine Fintype.sum_equiv (Equiv.addLeft (δ.1 * qs.B u f))
        (fun b => eThetaVal inp hv α hF (δ.1 * qs.B u f + b) *
          eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + b))
        (fun k₁ => eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF (k₁ + δ.1)) fun b => ?_
      show eThetaVal inp hv α hF (δ.1 * qs.B u f + b) * eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + b) =
        eThetaVal inp hv α hF (δ.1 * qs.B u f + b) * eThetaVal inp hv α hF ((δ.1 * qs.B u f + b) + δ.1)
      rw [show δ.1 * (qs.B u f + 1) + b = (δ.1 * qs.B u f + b) + δ.1 by ring]
    simp_rw [hconst, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun δ _ => k₁ + δ.1)
      (fun δ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => δ.2 (by
        calc δ.1 = (k₁ + δ.1) + k₁ := by rw [add_comm k₁ δ.1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = k₁ + k₁ := by rw [← h]
          _ = 0 := CharTwo.add_self_eq_zero _)⟩)
      (fun δ₁ _ δ₂ _ h => Subtype.ext (add_left_cancel h))
      (fun k₂ hk₂ => ⟨⟨k₁ + k₂, fun h0 => (Finset.mem_filter.1 hk₂).2 (by
        calc k₁ = k₁ + (k₂ + k₂) := by rw [CharTwo.add_self_eq_zero, add_zero]
          _ = (k₁ + k₂) + k₂ := (add_assoc _ _ _).symm
          _ = k₂ := by rw [h0, zero_add])⟩, Finset.mem_univ _, by
        calc k₁ + (k₁ + k₂) = (k₁ + k₁) + k₂ := by ring
          _ = 0 + k₂ := by rw [CharTwo.add_self_eq_zero]
          _ = k₂ := zero_add _⟩) (fun _ _ => rfl)
  calc _ = ∑ δ : {δ : F2qCarrier inp.ops // δ ≠ 0}, ∑ b : F2qCarrier inp.ops,
          ((Fintype.card (F2qCarrier inp.ops) : ℂ) * ((Fintype.card (F2qCarrier inp.ops) : ℂ) ^ (2 * inp.m₀ - 4) *
            (eThetaVal inp hv α hF (δ.1 * qs.B u f + b) * eThetaVal inp hv α hF (δ.1 * (qs.B u f + 1) + b)))) := by
          push_cast; simp_rw [Finset.mul_sum]
      _ = (inp.q : ℂ) ^ (2 * inp.m₀ - 3) * ∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
          if k₁ ≠ k₂ then eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂ else 0 := hsum_pair
      _ = (inp.q : ℂ) ^ (2 * inp.m₀ - 3) * ((∑ k : F2qCarrier inp.ops, eThetaVal inp hv α hF k) ^ 2 -
            ∑ k : F2qCarrier inp.ops, (eThetaVal inp hv α hF k) ^ 2) := by
          congr 1
          have hdiag : (∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
              if k₁ = k₂ then eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂ else 0) =
              ∑ k : F2qCarrier inp.ops, (eThetaVal inp hv α hF k) ^ 2 := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_eq_single k₁]
            · simp [sq]
            · intro k₂ _ hne; simp [Ne.symm hne]
            · intro h0; exact absurd (Finset.mem_univ k₁) h0
          have hall : (∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
              eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂) =
              (∑ k : F2qCarrier inp.ops, eThetaVal inp hv α hF k) ^ 2 := by rw [sq, Fintype.sum_mul_sum]
          rw [← hall, ← hdiag, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k₂ _ => by by_cases h12 : k₁ = k₂ <;> simp [h12]
      _ = -((inp.q : ℂ) ^ (2 * inp.m₀ - 2)) := by
          rw [eVal_sum_eq_zero hv hF hp₀ hα, eVal_sq_sum hv hF hp₀ hα]
          have hpow : (inp.q : ℂ) ^ (2 * inp.m₀ - 3) * (inp.q : ℂ) = (inp.q : ℂ) ^ (2 * inp.m₀ - 2) := by
            rw [← pow_succ]; congr 1; have := hv.hm_ge2; omega
          linear_combination -hpow

private theorem eThetaCMat_sq_zeroB_z {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (qs : Char2QuadSpace (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (u v e f : Fin (2 * inp.m₀) → F2qCarrier inp.ops) (dθ : ℂ) (he_def : e = u + v)
    (heQ : qs.Q e = 0) (hfQ : qs.Q f = 0) (hef : qs.B e f = 1) [Fintype ↥(perpSubmodule qs e f)]
    (hu_decomp : u = (hyperbolicSplitEquiv qs e f heQ hfQ hef u).1.1 • e +
      ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 : Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (hv_decomp : v = ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).1.1 + 1) • e +
      ((hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 : Fin (2 * inp.m₀) → F2qCarrier inp.ops))
    (hu'Q : (restrictQuadSpace qs (perpSubmodule qs e f)).Q (hyperbolicSplitEquiv qs e f heQ hfQ hef u).2 = 1)
    (hB' : ∀ x : perpSubmodule qs e f, (∀ y : perpSubmodule qs e f,
      (restrictQuadSpace qs (perpSubmodule qs e f)).B x y = 0) → x = 0)
    (hdimV' : Module.finrank (F2qCarrier inp.ops) (perpSubmodule qs e f) = 2 * (inp.m₀ - 1))
    (hQ0_V'_c : (Nat.card {w' : perpSubmodule qs e f //
      (restrictQuadSpace qs (perpSubmodule qs e f)).Q w' = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * (inp.m₀ - 1) - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) * (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1 - 1))
    (hdθ : dθ = (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) :
    (∑ p : F2qCarrier inp.ops × {w' : perpSubmodule qs e f //
        (restrictQuadSpace qs (perpSubmodule qs e f)).Q w' = 1},
      (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1))) *
      (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1) v))) =
      (inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1) := by
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef; let V' := perpSubmodule qs e f
  let qs' := restrictQuadSpace qs V'; let α₀ := (split u).1.1; let u' : V' := (split u).2
  change (∑ p : F2qCarrier inp.ops × {w' : V' // qs'.Q w' = 1},
      (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1))) *
      (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1) v))) = _
  have hBe_w : ∀ a : F2qCarrier inp.ops, ∀ w' : V',
      qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) = qs'.B u' w' ∧
      qs.B (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) v = qs'.B u' w' := fun a w' => by
    have h3 : qs.B e (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) = 0 := by
      rw [quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
        qs.B_self, hef, w'.2.1]; simp
    have h1 : qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) = qs'.B u' w' := by
      have h2 : qs.B u'.1 e = 0 := by rw [qs.B_symm]; exact u'.2.1
      have h2f : qs.B u'.1 f = 0 := by rw [qs.B_symm]; exact u'.2.2
      rw [hu_decomp, qs.B_add_left, qs.B_smul_left, h3, mul_zero, zero_add,
        quad_B_add_right qs, quad_B_add_right qs, qs.B_smul_right, qs.B_smul_right,
        h2, h2f, mul_zero, mul_zero, zero_add, zero_add]; rfl
    have h2 : qs.B (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) v = qs'.B u' w' := by
      have hve : v = u + e := funext fun k => by
        rw [he_def]; change v k = u k + (u k + v k); rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [qs.B_symm, hve, qs.B_add_left, h1, h3, add_zero]
    exact ⟨h1, h2⟩
  have heq_u : ∀ a (w' : {w' : V' // qs'.Q w' = 1}),
      (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = u) ↔ (a = α₀ ∧ w'.1 = u') := fun a w' => by
    constructor
    · intro h
      have hsp := congrArg split h
      have hs1 : split (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1) = ((a, 0), w'.1) :=
        split.right_inv ((a, 0), w'.1)
      have hs2 : split u = ((α₀, 0), u') := by
        have hu_eq : u = α₀ • e + (0 : F2qCarrier inp.ops) • f + u'.1 := by rw [zero_smul, add_zero]; exact hu_decomp
        rw [hu_eq]; exact split.right_inv ((α₀, 0), u')
      rw [hs1, hs2] at hsp; exact ⟨congrArg (fun p => p.1.1) hsp, congrArg Prod.snd hsp⟩
    · rintro ⟨rfl, h⟩; rw [zero_smul, add_zero, h]; exact hu_decomp.symm
  have heq_v : ∀ a (w' : {w' : V' // qs'.Q w' = 1}),
      (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = v) ↔ (a = α₀ + 1 ∧ w'.1 = u') := fun a w' => by
    constructor
    · intro h
      have hsp := congrArg split h
      have hs1 : split (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1) = ((a, 0), w'.1) :=
        split.right_inv ((a, 0), w'.1)
      have hs2 : split v = ((α₀ + 1, 0), u') := by
        have hv_eq : v = (α₀ + 1) • e + (0 : F2qCarrier inp.ops) • f + u'.1 := by rw [zero_smul, add_zero]; exact hv_decomp
        rw [hv_eq]; exact split.right_inv ((α₀ + 1, 0), u')
      rw [hs1, hs2] at hsp; exact ⟨congrArg (fun p => p.1.1) hsp, congrArg Prod.snd hsp⟩
    · rintro ⟨rfl, h⟩; rw [zero_smul, add_zero, h]; exact hv_decomp.symm
  let u'_sub : {w' : V' // qs'.Q w' = 1} := ⟨u', hu'Q⟩
  have hα_ne : α₀ ≠ α₀ + 1 := fun h => one_ne_zero (by
    calc (1 : F2qCarrier inp.ops) = (α₀ + 1) + α₀ := by rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = α₀ + α₀ := by rw [← h]
      _ = 0 := CharTwo.add_self_eq_zero _)
  have hu'_sum : (∑ a : F2qCarrier inp.ops,
      (if a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + u'.1))) *
      (if a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B (a • e + (0 : F2qCarrier inp.ops) • f + u'.1) v))) =
      2 * dθ * (-(inp.ε : ℂ)) + ((inp.q : ℂ) - 2) * 1 := by
    have hterm_u : ∀ a : F2qCarrier inp.ops,
        (if a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = u then dθ
         else eThetaVal inp hv α hF (qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + u'.1))) *
        (if a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = v then dθ
         else eThetaVal inp hv α hF (qs.B (a • e + (0 : F2qCarrier inp.ops) • f + u'.1) v)) =
        (if a = α₀ then dθ * (-(inp.ε : ℂ)) else if a = α₀ + 1 then (-(inp.ε : ℂ)) * dθ else 1) := fun a => by
      have h1u : (a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = u) ↔ a = α₀ := by
        simpa [u'_sub] using (heq_u a u'_sub).trans (and_iff_left rfl)
      have h1v : (a • e + (0 : F2qCarrier inp.ops) • f + u'.1 = v) ↔ a = α₀ + 1 := by
        simpa [u'_sub] using (heq_v a u'_sub).trans (and_iff_left rfl)
      simp_rw [h1u, h1v]; rw [(hBe_w a u').1, (hBe_w a u').2, qs'.B_self u']
      have hev0 : eThetaVal inp hv α hF 0 = -(inp.ε : ℂ) := by unfold eThetaVal; dsimp only; exact if_pos rfl
      have hε2 : (-(inp.ε : ℂ)) * (-(inp.ε : ℂ)) = 1 := by rcases hv.hε with h | h <;> simp [h]
      by_cases ha0 : a = α₀
      · subst ha0; simp [hα_ne, hev0]
      · by_cases ha1 : a = α₀ + 1
        · subst ha1; simp [ha0, hev0]
        · simp [ha0, ha1, hev0, hε2]
    simp_rw [hterm_u]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α₀),
      ← Finset.add_sum_erase (Finset.univ.erase α₀) _ (Finset.mem_erase.2 ⟨hα_ne.symm, Finset.mem_univ _⟩)]
    simp only [↓reduceIte, hα_ne.symm]
    have her : (∑ x ∈ (Finset.univ.erase α₀).erase (α₀ + 1),
        if x = α₀ then dθ * -↑inp.ε else if x = α₀ + 1 then -↑inp.ε * dθ else 1) = (inp.q : ℂ) - 2 := by
      have hc : ((Finset.univ.erase α₀).erase (α₀ + 1)).card = inp.q - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hα_ne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, f2qCarrier_card]; omega
      have hsum_er : (∑ x ∈ (Finset.univ.erase α₀).erase (α₀ + 1),
          if x = α₀ then dθ * -↑inp.ε else if x = α₀ + 1 then -↑inp.ε * dθ else 1) =
          ∑ x ∈ (Finset.univ.erase α₀).erase (α₀ + 1), (1 : ℂ) :=
        Finset.sum_congr rfl fun x hx => by
          have hx1 : x ≠ α₀ + 1 := (Finset.mem_erase.1 hx).1
          have hx0 : x ≠ α₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
          simp [hx0, hx1]
      rw [hsum_er, Finset.sum_const, nsmul_eq_mul, mul_one, hc, Nat.cast_sub hv.hq_ge2]; simp
    rw [her]; ring
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u'_sub), hu'_sum]
  have hrest : (∑ w' ∈ Finset.univ.erase u'_sub, ∑ a : F2qCarrier inp.ops,
      (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = u then dθ
       else eThetaVal inp hv α hF (qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1))) *
      (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = v then dθ
       else eThetaVal inp hv α hF (qs.B (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1) v))) =
      ((inp.q : ℂ) * ∑ w' : {w' : V' // qs'.Q w' = 1}, (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2) -
        (inp.q : ℂ) := by
    have hterm_w : ∀ w' ∈ Finset.univ.erase u'_sub, ∀ a : F2qCarrier inp.ops,
        (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = u then dθ
         else eThetaVal inp hv α hF (qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1))) *
        (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = v then dθ
         else eThetaVal inp hv α hF (qs.B (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1) v)) =
        (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2 := fun w' hw' a => by
      have hne : w'.1 ≠ u' := fun h => (Finset.mem_erase.1 hw').1 (Subtype.ext h)
      rw [if_neg (fun h => hne ((heq_u a w').1 h).2), if_neg (fun h => hne ((heq_v a w').1 h).2),
        (hBe_w a w'.1).1, (hBe_w a w'.1).2, sq]
    have hsum_w : (∑ w' ∈ Finset.univ.erase u'_sub, ∑ a : F2qCarrier inp.ops,
        (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = u then dθ
         else eThetaVal inp hv α hF (qs.B u (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1))) *
        (if a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1 = v then dθ
         else eThetaVal inp hv α hF (qs.B (a • e + (0 : F2qCarrier inp.ops) • f + w'.1.1) v))) =
        (inp.q : ℂ) * ∑ w' ∈ Finset.univ.erase u'_sub, (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w' hw' => ?_
      rw [Finset.sum_congr rfl fun a _ => hterm_w w' hw' a, Finset.sum_const, Finset.card_univ,
        f2qCarrier_card, nsmul_eq_mul]
    rw [hsum_w]
    have hsplit_u' := (Finset.add_sum_erase Finset.univ
      (fun w' : {w' : V' // qs'.Q w' = 1} => (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2)
      (Finset.mem_univ u'_sub)).symm
    have hev02 : (eThetaVal inp hv α hF (qs'.B u' u'_sub.1)) ^ 2 = 1 := by
      change (eThetaVal inp hv α hF (qs'.B u' u')) ^ 2 = 1; rw [qs'.B_self u']
      unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
      rcases hv.hε with h | h <;> simp [h]
    rw [hev02] at hsplit_u'; linear_combination (inp.q : ℂ) * (-hsplit_u')
  rw [hrest]
  have hV'_fib : (∑ w' : {w' : V' // qs'.Q w' = 1}, (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2) =
      (inp.q : ℂ) ^ (2 * inp.m₀ - 4) +
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) * ((inp.q : ℂ) - 1) := by
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset {w' : V' // qs'.Q w' = 1})
      (fun w' => qs'.B u' w'.1) (fun w' => (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2)
    have hfib' : (∑ w' : {w' : V' // qs'.Q w' = 1}, (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2) =
        ∑ k : F2qCarrier inp.ops, ((Nat.card {w' : V' // qs'.Q w' = 1 ∧ qs'.B u' w' = k} : ℤ) : ℂ) *
          (eThetaVal inp hv α hF k) ^ 2 := by
      rw [← hfib]; refine Finset.sum_congr rfl fun k _ => ?_
      have hs : (∑ w' ∈ Finset.univ.filter (fun w' : {w' : V' // qs'.Q w' = 1} => qs'.B u' w'.1 = k),
          (eThetaVal inp hv α hF (qs'.B u' w'.1)) ^ 2) =
          ((Finset.univ.filter (fun w' : {w' : V' // qs'.Q w' = 1} => qs'.B u' w'.1 = k)).card : ℂ) *
            (eThetaVal inp hv α hF k) ^ 2 := by
        rw [Finset.sum_congr rfl fun w' hw' => by rw [(Finset.mem_filter.1 hw').2], Finset.sum_const, nsmul_eq_mul]
      rw [hs]; congr 1
      have heqv : {w' : {w' : V' // qs'.Q w' = 1} // qs'.B u' w'.1 = k} ≃
          {w' : V' // qs'.Q w' = 1 ∧ qs'.B u' w' = k} :=
        ⟨fun ⟨⟨w', h1⟩, h2⟩ => ⟨w', h1, h2⟩, fun ⟨w', h1, h2⟩ => ⟨⟨w', h1⟩, h2⟩,
          fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
      have hc := Fintype.card_congr heqv; rw [Fintype.card_subtype] at hc
      have hNat : (Finset.univ.filter (fun w' : {w' : V' // qs'.Q w' = 1} => qs'.B u' w'.1 = k)).card =
          Nat.card {w' : V' // qs'.Q w' = 1 ∧ qs'.B u' w' = k} := by rw [Nat.card_eq_fintype_card, ← hc]
      exact_mod_cast hNat
    rw [hfib']
    have hterm_k : ∀ k : F2qCarrier inp.ops,
        ((Nat.card {w' : V' // qs'.Q w' = 1 ∧ qs'.B u' w' = k} : ℤ) : ℂ) * (eThetaVal inp hv α hF k) ^ 2 =
          if k = 0 then (inp.q : ℂ) ^ (2 * inp.m₀ - 4)
          else ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) *
            (eThetaVal inp hv α hF k) ^ 2 := fun k => by
      have hN1 := card_N1_B_fiber qs' hB' (by have := hv.hm_ge2; omega) hdimV' hQ0_V'_c hu'Q k
      rw [f2qCarrier_card, show 2 * (inp.m₀ - 1) - 2 = 2 * inp.m₀ - 4 by omega,
        show inp.m₀ - 1 - 1 = inp.m₀ - 2 by omega] at hN1
      have hev0 : (eThetaVal inp hv α hF 0) ^ 2 = 1 := by
        unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
        rcases hv.hε with h | h <;> simp [h]
      by_cases hk0 : k = 0
      · subst hk0; simp only [↓reduceIte] at hN1 ⊢; rw [hN1, hev0]; simp
      · rw [if_neg hk0]
        by_cases hzero : eThetaVal inp hv α hF k = 0
        · simp [hzero]
        · rw [hN1, if_neg hk0, eVal_ne_zero_imp_tr hv hF α hk0 hzero]; push_cast; ring
    simp_rw [hterm_k]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
    simp only [↓reduceIte]
    have her : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
        if k = 0 then (inp.q : ℂ) ^ (2 * inp.m₀ - 4)
        else ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) *
          (eThetaVal inp hv α hF k) ^ 2) =
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) *
          ∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), (eThetaVal inp hv α hF k) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    have hsq_er : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops), (eThetaVal inp hv α hF k) ^ 2) =
        (inp.q : ℂ) - 1 := by
      have htot := eVal_sq_sum hv hF hp₀ hα
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))] at htot
      have hev0 : (eThetaVal inp hv α hF 0) ^ 2 = 1 := by
        unfold eThetaVal; dsimp only; rw [ite_eq_left_iff.2 fun h => absurd rfl h]
        rcases hv.hε with h | h <;> simp [h]
      linear_combination htot - hev0
    rw [her, hsq_er]
  rw [hV'_fib, hdθ]
  have hpowA : (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 4) = (inp.q : ℂ) ^ (2 * inp.m₀ - 3) := by
    rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
  have hpowB : (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 3) = (inp.q : ℂ) ^ (2 * inp.m₀ - 2) := by
    rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
  have hpowC : (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) = (inp.q : ℂ) ^ (inp.m₀ - 1) := by
    rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
  calc 2 * ((inp.q : ℂ) ^ (inp.m₀ - 1) - ↑inp.ε) * -↑inp.ε + ((inp.q : ℂ) - 2) * 1 +
        ((inp.q : ℂ) * ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) +
          ((inp.q : ℂ) ^ (2 * inp.m₀ - 4) - ↑inp.ε * (inp.q : ℂ) ^ (inp.m₀ - 2)) * ((inp.q : ℂ) - 1)) - (inp.q : ℂ))
      = (2 * (inp.ε : ℂ) ^ 2 - 2) - 2 * (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) + (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 4) +
          ((inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 4) - (inp.ε : ℂ) * ((inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2))) * ((inp.q : ℂ) - 1) := by ring
    _ = (2 * 1 - 2) - 2 * (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) + (inp.q : ℂ) ^ (2 * inp.m₀ - 3) +
          ((inp.q : ℂ) ^ (2 * inp.m₀ - 3) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) * ((inp.q : ℂ) - 1) := by
        rw [show (inp.ε : ℂ) ^ 2 = 1 from by rcases hv.hε with h | h <;> simp [h], hpowA, hpowC]
    _ = (inp.q : ℂ) * (inp.q : ℂ) ^ (2 * inp.m₀ - 3) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1) := by ring
    _ = (inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1) := by rw [hpowB]

private theorem eThetaCMat_sq_zeroB {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (i j : Fin (enumN1Vecs inp.ops inp.qMat).length) (hij : i ≠ j)
    (hB0 : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp i) (n1VecAt inp j) = 0) :
    (eThetaCMat inp α * eThetaCMat inp α) i j =
      ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) * eThetaCMat inp α i j := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hB : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  let u := n1VecAt inp i
  let v := n1VecAt inp j
  have huQ : qs.Q u = 1 := (n1Equiv hv hF i).2
  have hvQ : qs.Q v = 1 := (n1Equiv hv hF j).2
  have huv_ne : u ≠ v := fun h => hij ((n1Equiv hv hF).injective (Subtype.ext h))
  let e : Fin (2 * inp.m₀) → F2qCarrier inp.ops := u + v
  have he_ne : e ≠ 0 := fun h0 => huv_ne (funext fun k => by
    have hk := congrFun h0 k
    change u k + v k = 0 at hk
    calc u k = u k + (v k + v k) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (u k + v k) + v k := (add_assoc _ _ _).symm
      _ = v k := by rw [hk, zero_add])
  have heQ : qs.Q e = 0 := by
    rw [qs.polar, huQ, hvQ, hB0, add_zero, CharTwo.add_self_eq_zero]
  obtain ⟨f, hfQ, hef⟩ := complete_hyperbolic_pair qs hB he_ne heQ
  let split := hyperbolicSplitEquiv qs e f heQ hfQ hef
  let V' := perpSubmodule qs e f
  have instFV' : Fintype V' := Fintype.ofFinite V'
  letI := instFV'
  let qs' := restrictQuadSpace qs V'
  have hBeu : qs.B e u = 0 := by
    change qs.B (u + v) u = 0
    rw [qs.B_add_left, qs.B_self, qs.B_symm v u, hB0, add_zero]
  have hb0_u : (split u).1.2 = 0 := by
    change qs.B u e = 0
    rw [qs.B_symm]
    exact hBeu
  let α₀ := (split u).1.1
  let u' : V' := (split u).2
  have hu_decomp : u = α₀ • e + u'.1 := by
    have h1 : (split.symm (split u)) = u := split.left_inv u
    change α₀ • e + (split u).1.2 • f + u'.1 = u at h1
    rw [hb0_u, zero_smul, add_zero] at h1
    exact h1.symm
  have hv_decomp : v = (α₀ + 1) • e + u'.1 := by
    have hve : v = u + e := funext fun k => by
      change v k = u k + (u k + v k)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    calc v = u + e := hve
      _ = (α₀ • e + u'.1) + 1 • e := by rw [hu_decomp, one_smul]
      _ = (α₀ + 1) • e + u'.1 := by rw [add_smul]; module
  have hu'Q : qs'.Q u' = 1 := by
    have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef α₀ (split u).1.2 u'
    have h1 : (split.symm (split u)) = u := split.left_inv u
    change α₀ • e + (split u).1.2 • f + u'.1 = u at h1
    rw [h1, huQ, hb0_u, mul_zero, zero_add] at hQ
    exact hQ.symm
  have hB' : ∀ x : V', (∀ y : V', qs'.B x y = 0) → x = 0 :=
    perpSubmodule_nondeg qs hB e f heQ hfQ hef
  have hQ0_V := valid_Q0_card hv hF
  dsimp only at hQ0_V
  change (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) at hQ0_V
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨hdimV', hQ0_V', _⟩ :=
    hyperbolicPerp_Q0_card_exact qs hv.hm_ge2 hdimV hv.hε hQ0_V e f heQ hfQ hef
  have hQ0_V'_c : (Nat.card {w' : V' // qs'.Q w' = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * (inp.m₀ - 1) - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1 - 1) := by
    rw [show inp.m₀ - 2 = inp.m₀ - 1 - 1 by omega] at hQ0_V'
    exact hQ0_V'
  let dθ : ℂ := (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)
  let N1V := {w : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q w = 1}
  have hprod_eq : (eThetaCMat inp α * eThetaCMat inp α) i j =
      ∑ w : N1V,
        (if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
        (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)) := by
    rw [Matrix.mul_apply, Fintype.sum_equiv (n1Equiv hv hF) _ (fun w : N1V =>
      (if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
      (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)))]
    intro w
    rw [buildEThetaInt_entry_eq hv hF hp₀ hα i w, buildEThetaInt_entry_eq hv hF hp₀ hα w j]
    have hwi : w = i ↔ (n1Equiv hv hF w).1 = u := by
      constructor
      · rintro rfl; rfl
      · intro h; exact (n1Equiv hv hF).injective (Subtype.ext h)
    have hwj : w = j ↔ (n1Equiv hv hF w).1 = v := by
      constructor
      · rintro rfl; rfl
      · intro h; exact (n1Equiv hv hF).injective (Subtype.ext h)
    dsimp only [u, v] at hwi hwj
    dsimp only [qs, u, v, dθ]
    simp only [hwi, hwj, eq_comm (a := i) (b := w), n1Equiv_apply_val]
    rfl
  rw [hprod_eq]
  -- Split `N1V` by `(split w.1).1.2 = 0` (`δ = 0`) vs `≠ 0` (`δ ≠ 0`).
  let hpart_N1 : N1V ≃ (F2qCarrier inp.ops × {w' : V' // qs'.Q w' = 1}) ⊕
      ({δ : F2qCarrier inp.ops // δ ≠ 0} × V') :=
    { toFun := fun ⟨w, hwQ⟩ =>
        let δ := (split w).1.2
        let w' := (split w).2
        have hw_eq : w = (split w).1.1 • e + δ • f + w'.1 := (split.left_inv w).symm
        have hQ := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef (split w).1.1 δ w'
        if hδ : δ = 0 then
          .inl ((split w).1.1, ⟨w', by rw [← hw_eq, hwQ, hδ, mul_zero, zero_add] at hQ; exact hQ.symm⟩)
        else
          .inr (⟨δ, hδ⟩, w')
      invFun := fun x => match x with
        | .inl (a, ⟨w', hw'Q⟩) =>
          ⟨a • e + (0 : F2qCarrier inp.ops) • f + w'.1, by
            rw [hyperbolicSplitEquiv_Q qs e f heQ hfQ hef, mul_zero, zero_add]; exact hw'Q⟩
        | .inr (⟨δ, hδ⟩, w') =>
          ⟨(δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1, by
            rw [hyperbolicSplitEquiv_Q qs e f heQ hfQ hef,
              show δ⁻¹ * (1 + qs'.Q w') * δ = (δ⁻¹ * δ) * (1 + qs'.Q w') by ring,
              inv_mul_cancel₀ hδ, one_mul, show qs.Q w'.1 = qs'.Q w' from rfl,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
      left_inv := fun ⟨w, hwQ⟩ => Subtype.ext (by
        dsimp only
        let a := (split w).1.1
        let w' := (split w).2
        have hw_eq : w = a • e + (split w).1.2 • f + w'.1 := (split.left_inv w).symm
        by_cases hδ : (split w).1.2 = 0
        · simp only [hδ, ↓reduceDIte]
          rw [← hδ]; exact hw_eq.symm
        · simp only [hδ, ↓reduceDIte]
          have hQ : a * (split w).1.2 + qs'.Q w' = 1 := by
            have := hyperbolicSplitEquiv_Q qs e f heQ hfQ hef a (split w).1.2 w'
            rw [← hw_eq, hwQ] at this; exact this.symm
          have ha : a = (split w).1.2⁻¹ * (1 + qs'.Q w') := by
            have h1 : a * (split w).1.2 = 1 + qs'.Q w' := by
              calc a * (split w).1.2 = (a * (split w).1.2 + qs'.Q w') + qs'.Q w' := by
                    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
                _ = 1 + qs'.Q w' := by rw [hQ]
            calc a = (a * (split w).1.2) * (split w).1.2⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hδ, mul_one]
              _ = (split w).1.2⁻¹ * (1 + qs'.Q w') := by rw [h1, mul_comm]
          rw [← ha]; exact hw_eq.symm)
      right_inv := fun x => by
        rcases x with ⟨a, ⟨w', hw'Q⟩⟩ | ⟨⟨δ, hδ⟩, w'⟩
        · have hsp : split (a • e + (0 : F2qCarrier inp.ops) • f + w'.1) = ((a, 0), w') :=
            split.right_inv ((a, 0), w')
          have hδ0 : (split (a • e + (0 : F2qCarrier inp.ops) • f + w'.1)).1.2 = 0 := by rw [hsp]
          dsimp only
          simp only [hδ0, ↓reduceDIte, hsp]
        · have hsp : split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1) =
              ((δ⁻¹ * (1 + qs'.Q w'), δ), w') :=
            split.right_inv ((δ⁻¹ * (1 + qs'.Q w'), δ), w')
          have hδ_eq : (split ((δ⁻¹ * (1 + qs'.Q w')) • e + δ • f + w'.1)).1.2 = δ := by rw [hsp]
          dsimp only
          simp only [hδ_eq, dite_eq_right hδ, hsp] }
  have hsplit_sum :
      (∑ w : N1V,
        (if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
        (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v))) =
      (∑ p : F2qCarrier inp.ops × {w' : V' // qs'.Q w' = 1},
        (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = u then dθ
         else eThetaVal inp hv α hF (qs.B u (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1))) *
        (if p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1 = v then dθ
         else eThetaVal inp hv α hF (qs.B (p.1 • e + (0 : F2qCarrier inp.ops) • f + p.2.1.1) v))) +
      (∑ p : {δ : F2qCarrier inp.ops // δ ≠ 0} × V',
        (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = u then dθ
         else eThetaVal inp hv α hF (qs.B u ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1))) *
        (if (p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1 = v then dθ
         else eThetaVal inp hv α hF (qs.B ((p.1.1⁻¹ * (1 + qs'.Q p.2)) • e + p.1.1 • f + p.2.1) v))) := by
    have heq := (Fintype.sum_equiv hpart_N1.symm
      (fun p =>
        (if (hpart_N1.symm p).1 = u then dθ else eThetaVal inp hv α hF (qs.B u (hpart_N1.symm p).1)) *
        (if (hpart_N1.symm p).1 = v then dθ else eThetaVal inp hv α hF (qs.B (hpart_N1.symm p).1 v)))
      (fun w =>
        (if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
        (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)))
      (fun _ => rfl)).symm
    rw [heq, Fintype.sum_sum_type]
    dsimp only [hpart_N1]
    rfl
  have hB_uf_sum_nz := eThetaCMat_sq_zeroB_nz hv hF hp₀ hα qs u v e f dθ rfl heQ hfQ hef hb0_u hu_decomp hv_decomp hu'Q hB' hdimV'
  have hB_uf_sum_z := eThetaCMat_sq_zeroB_z hv hF hp₀ hα qs u v e f dθ rfl heQ hfQ hef hu_decomp hv_decomp hu'Q hB' hdimV' hQ0_V'_c rfl
  rw [hsplit_sum]
  change _ + _ = _
  rw [hB_uf_sum_z, hB_uf_sum_nz, buildEThetaInt_entry_eq hv hF hp₀ hα i j, if_neg hij]
  have hBe0 : qs.B u v = 0 := hB0
  rw [hBe0]
  have hev0 : eThetaVal inp hv α hF 0 = -(inp.ε : ℂ) := by
    unfold eThetaVal; dsimp only; exact if_pos rfl
  rw [hev0]
  ring

private theorem eThetaCMat_sq_nzB {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (i j : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (hBnz : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp i) (n1VecAt inp j) ≠ 0) :
    (eThetaCMat inp α * eThetaCMat inp α) i j =
      ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) * eThetaCMat inp α i j := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  let u := n1VecAt inp i
  let v := n1VecAt inp j
  have hij : i ≠ j := fun h => hBnz (by subst h; exact qs.B_self u)
  let c := qs.B u v
  have hc : c ≠ 0 := hBnz
  have huQ : qs.Q u = 1 := (n1Equiv hv hF i).2
  have hvQ : qs.Q v = 1 := (n1Equiv hv hF j).2
  let f : Fin (2 * inp.m₀) → F2qCarrier inp.ops := c⁻¹ • v
  have hef : qs.B u f = 1 := by
    change qs.B u (c⁻¹ • v) = 1
    rw [qs.B_smul_right, inv_mul_cancel₀ hc]
  have hQf : qs.Q f = c⁻¹ ^ 2 := by
    change qs.Q (c⁻¹ • v) = c⁻¹ ^ 2
    rw [qs.Q_smul, hvQ, mul_one]
  let split := anisoSplitEquiv qs u f hef
  let V' := perpSubmodule qs u f
  let qs' := restrictQuadSpace qs V'
  have hQ0_V := valid_Q0_card hv hF
  dsimp only at hQ0_V
  change (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) at hQ0_V
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  obtain ⟨hdimV', hV'_Q0⟩ := aniso_perp_Q0_card qs (by have := hv.hm_ge2; omega) hdimV hQ0_V u f huQ hef
  have hm_ne1 : inp.m₀ ≠ 1 := by have := hv.hm_ge2; omega
  rw [dite_eq_right hm_ne1, f2qCarrier_card, hQf] at hV'_Q0
  let ε' : ℤ := inp.ε * charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹
  have hsign_f : charTwoSign (asTrace (F2qCarrier inp.ops)) (c⁻¹ ^ 2) =
      charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ := by
    simp only [charTwoSign, asTrace_sq]
  rw [hsign_f] at hV'_Q0
  let dθ : ℂ := (inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)
  let N1V := {w : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q w = 1}
  have hev0 : eThetaVal inp hv α hF 0 = -(inp.ε : ℂ) := by
    unfold eThetaVal; dsimp only; exact if_pos rfl
  have hprod_eq : (eThetaCMat inp α * eThetaCMat inp α) i j =
      (∑ w : N1V, eThetaVal inp hv α hF (qs.B u w.1) * eThetaVal inp hv α hF (qs.B w.1 v)) +
        2 * (inp.q : ℂ) ^ (inp.m₀ - 1) * eThetaVal inp hv α hF c := by
    rw [Matrix.mul_apply, Fintype.sum_equiv (n1Equiv hv hF) _ (fun w : N1V =>
      (if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
      (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)))]
    · let uN1 : N1V := ⟨u, huQ⟩
      let vN1 : N1V := ⟨v, hvQ⟩
      have huvN1 : uN1 ≠ vN1 := fun h => hij ((n1Equiv hv hF).injective (Subtype.ext (congrArg Subtype.val h)))
      have hdiff_u : (if uN1.1 = u then dθ else eThetaVal inp hv α hF (qs.B u uN1.1)) *
          (if uN1.1 = v then dθ else eThetaVal inp hv α hF (qs.B uN1.1 v)) -
          eThetaVal inp hv α hF (qs.B u uN1.1) * eThetaVal inp hv α hF (qs.B uN1.1 v) =
          (inp.q : ℂ) ^ (inp.m₀ - 1) * eThetaVal inp hv α hF c := by
        have hne : uN1.1 ≠ v := fun h => huvN1 (Subtype.ext h)
        simp only [uN1, ↓reduceIte, hne, qs.B_self, hev0, dθ, c]
        ring
      have hdiff_v : (if vN1.1 = u then dθ else eThetaVal inp hv α hF (qs.B u vN1.1)) *
          (if vN1.1 = v then dθ else eThetaVal inp hv α hF (qs.B vN1.1 v)) -
          eThetaVal inp hv α hF (qs.B u vN1.1) * eThetaVal inp hv α hF (qs.B vN1.1 v) =
          (inp.q : ℂ) ^ (inp.m₀ - 1) * eThetaVal inp hv α hF c := by
        have hne : vN1.1 ≠ u := fun h => huvN1 (Subtype.ext h.symm)
        simp only [vN1, ↓reduceIte, hne, qs.B_self, hev0, dθ, c]
        ring
      have hsub : (∑ w : N1V,
          ((if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
           (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)) -
           eThetaVal inp hv α hF (qs.B u w.1) * eThetaVal inp hv α hF (qs.B w.1 v))) =
          2 * (inp.q : ℂ) ^ (inp.m₀ - 1) * eThetaVal inp hv α hF c := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ uN1),
          ← Finset.add_sum_erase (Finset.univ.erase uN1) _ (Finset.mem_erase.2 ⟨huvN1.symm, Finset.mem_univ _⟩)]
        have hrest0 : (∑ w ∈ (Finset.univ.erase uN1).erase vN1,
            ((if w.1 = u then dθ else eThetaVal inp hv α hF (qs.B u w.1)) *
             (if w.1 = v then dθ else eThetaVal inp hv α hF (qs.B w.1 v)) -
             eThetaVal inp hv α hF (qs.B u w.1) * eThetaVal inp hv α hF (qs.B w.1 v))) = 0 := by
          refine Finset.sum_eq_zero fun w hw => ?_
          have h1 : w.1 ≠ v := fun h => (Finset.mem_erase.1 hw).1 (Subtype.ext h)
          have h2 : w.1 ≠ u := fun h => (Finset.mem_erase.1 (Finset.mem_erase.1 hw).2).1 (Subtype.ext h)
          simp [h1, h2]
        rw [hrest0, add_zero, hdiff_u, hdiff_v]; ring
      rw [Finset.sum_sub_distrib] at hsub
      linear_combination hsub
    · intro w
      rw [buildEThetaInt_entry_eq hv hF hp₀ hα i w, buildEThetaInt_entry_eq hv hF hp₀ hα w j]
      have hwi : w = i ↔ (n1Equiv hv hF w).1 = u :=
        ⟨fun h => by rw [h]; rfl, fun h => (n1Equiv hv hF).injective (Subtype.ext h)⟩
      have hwj : w = j ↔ (n1Equiv hv hF w).1 = v :=
        ⟨fun h => by rw [h]; rfl, fun h => (n1Equiv hv hF).injective (Subtype.ext h)⟩
      dsimp only [u, v] at hwi hwj
      dsimp only [qs, u, v, dθ]
      simp only [hwi, hwj, eq_comm (a := i) (b := w), n1Equiv_apply_val]
      rfl
  rw [hprod_eq]
  -- Parameterize `w ∈ N1V` by `(k₁, k₂) = (B u w, B w v)` and `w' ∈ V'` with `Q'(w') = 1 + c⁻²(k₁² + c k₁ k₂ + k₂²)`.
  let dFun (k₁ k₂ : F2qCarrier inp.ops) : F2qCarrier inp.ops :=
    1 + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
  let hbij_N1 : N1V ≃ Σ p : F2qCarrier inp.ops × F2qCarrier inp.ops,
      {w' : V' // qs'.Q w' = dFun p.1 p.2} :=
    { toFun := fun ⟨w, hwQ⟩ =>
        let k₁ := qs.B u w
        let k₂ := qs.B w v
        let a := (split w).1.1
        let b := (split w).1.2
        let w' := (split w).2
        have hw_eq : w = a • u + b • f + w'.1 := (split.left_inv w).symm
        have hb_eq : b = k₁ := rfl
        have ha_eq : a = c⁻¹ * k₂ := by
          change qs.B f w = c⁻¹ * qs.B w v
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w]
        have hQ := anisoSplitEquiv_Q qs u f huQ hef a b w'
        ⟨(k₁, k₂), ⟨w', by
          rw [← hw_eq, hwQ, hb_eq, ha_eq, hQf] at hQ
          have hQ1 : qs'.Q w' + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2) = 1 := by
            calc qs'.Q w' + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
                = (c⁻¹ * k₂) ^ 2 + c⁻¹ * k₂ * k₁ + c⁻¹ ^ 2 * k₁ ^ 2 + qs.Q w'.1 := by
                    calc qs'.Q w' + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
                        = (c⁻¹ * k₂) ^ 2 + c⁻¹ * k₂ * k₁ * (c * c⁻¹) + c⁻¹ ^ 2 * k₁ ^ 2 + qs.Q w'.1 := by
                            change qs.Q w'.1 + _ = _; ring
                      _ = _ := by rw [mul_inv_cancel₀ hc, mul_one]
              _ = 1 := hQ.symm
          calc qs'.Q w' = (qs'.Q w' + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)) +
                  c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2) := by
                    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = dFun k₁ k₂ := by rw [hQ1]⟩⟩
      invFun := fun ⟨⟨k₁, k₂⟩, ⟨w', hw'⟩⟩ =>
        ⟨(c⁻¹ * k₂) • u + k₁ • f + w'.1, by
          rw [anisoSplitEquiv_Q qs u f huQ hef, hQf]
          change _ + qs'.Q w' = 1
          rw [hw']
          dsimp only [dFun]
          calc (c⁻¹ * k₂) ^ 2 + c⁻¹ * k₂ * k₁ + c⁻¹ ^ 2 * k₁ ^ 2 + (1 + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2))
              = 1 + ((c⁻¹ ^ 2 * k₂ ^ 2 + c⁻¹ ^ 2 * k₂ ^ 2) + (c⁻¹ ^ 2 * k₁ ^ 2 + c⁻¹ ^ 2 * k₁ ^ 2) +
                  (c⁻¹ * k₂ * k₁ + c⁻¹ * k₂ * k₁ * (c * c⁻¹))) := by ring
            _ = 1 + (0 + 0 + (c⁻¹ * k₂ * k₁ + c⁻¹ * k₂ * k₁)) := by
                  rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, mul_inv_cancel₀ hc, mul_one]
            _ = 1 := by rw [CharTwo.add_self_eq_zero (c⁻¹ * k₂ * k₁)]; simp⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (by
        dsimp only
        have ha_eq : (split w).1.1 = c⁻¹ * qs.B w v := by
          change qs.B f w = c⁻¹ * qs.B w v
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v w]
        have hb_eq : (split w).1.2 = qs.B u w := rfl
        calc ((c⁻¹ * qs.B w v) • u + qs.B u w • f + (split w).2.1)
            = (split w).1.1 • u + (split w).1.2 • f + (split w).2.1 := by rw [ha_eq, hb_eq]
          _ = w := split.left_inv w)
      right_inv := fun ⟨⟨k₁, k₂⟩, ⟨w', _⟩⟩ => by
        have hsp : split ((c⁻¹ * k₂) • u + k₁ • f + w'.1) = ((c⁻¹ * k₂, k₁), w') :=
          split.right_inv ((c⁻¹ * k₂, k₁), w')
        have hk1 : qs.B u ((c⁻¹ * k₂) • u + k₁ • f + w'.1) = k₁ := by
          change (split _).1.2 = k₁; rw [hsp]
        have hk2 : qs.B ((c⁻¹ * k₂) • u + k₁ • f + w'.1) v = k₂ := by
          have h1 : qs.B f ((c⁻¹ * k₂) • u + k₁ • f + w'.1) = c⁻¹ * k₂ := by
            change (split _).1.1 = c⁻¹ * k₂; rw [hsp]
          rw [show f = c⁻¹ • v from rfl, qs.B_smul_left, qs.B_symm v _] at h1
          exact mul_left_cancel₀ (inv_ne_zero hc) h1
        refine Sigma.ext (Prod.ext hk1 hk2) ?_
        dsimp only
        refine (Subtype.heq_iff_coe_eq fun _ => by rw [hk1, hk2]).2 ?_
        exact congrArg Prod.snd hsp }
  have instFV' : Fintype V' := Fintype.ofFinite V'
  letI := instFV'
  have hsum_N1 : (∑ w : N1V, eThetaVal inp hv α hF (qs.B u w.1) * eThetaVal inp hv α hF (qs.B w.1 v)) =
      ∑ p : F2qCarrier inp.ops × F2qCarrier inp.ops,
        ((Nat.card {w' : V' // qs'.Q w' = dFun p.1 p.2} : ℤ) : ℂ) *
          (eThetaVal inp hv α hF p.1 * eThetaVal inp hv α hF p.2) := by
    rw [Fintype.sum_equiv hbij_N1 _ (fun x =>
      eThetaVal inp hv α hF x.1.1 * eThetaVal inp hv α hF x.1.2)]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Finset.sum_const, Nat.card_eq_fintype_card, nsmul_eq_mul]
    · intro w; rfl
  rw [hsum_N1]
  have he1 : 2 * (inp.m₀ - 1) - 1 = 2 * inp.m₀ - 3 := by have := hv.hm_ge2; omega
  have he2 : inp.m₀ - 1 - 1 = inp.m₀ - 2 := by have := hv.hm_ge2; omega
  have hpow : (inp.q : ℂ) ^ (inp.m₀ - 1) = (inp.q : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2) := by
    rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
  have hcard_d : ∀ d : F2qCarrier inp.ops,
      ((Nat.card {w' : V' // qs'.Q w' = d} : ℤ) : ℂ) =
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 3) - (ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) +
          (if d = 0 then (ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) else 0) := fun d => by
    by_cases hd0 : d = 0
    · subst hd0
      rw [if_pos rfl, hV'_Q0, he1, he2]; push_cast [ε']; rw [hpow]; ring
    · rw [if_neg hd0]
      have hc_nz := card_quad_fiber_of_Q0 qs' (n := inp.m₀ - 1) (by have := hv.hm_ge2; omega)
        (by rw [hdimV']; omega) (by rw [f2qCarrier_card]; exact hV'_Q0) hd0
      rw [f2qCarrier_card, he1, he2] at hc_nz
      rw [hc_nz]; push_cast [ε']; ring
  simp_rw [hcard_d, add_mul, Finset.sum_add_distrib]
  have hterm1_0 : (∑ p : F2qCarrier inp.ops × F2qCarrier inp.ops,
      ((inp.q : ℂ) ^ (2 * inp.m₀ - 3) - (ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 2)) *
        (eThetaVal inp hv α hF p.1 * eThetaVal inp hv α hF p.2)) = 0 := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type, ← Fintype.sum_mul_sum,
      eVal_sum_eq_zero hv hF hp₀ hα, zero_mul, mul_zero]
  have hdFun0 : ∀ k₁ k₂, dFun k₁ k₂ = 0 ↔ k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 := fun k₁ k₂ => by
    have h1 : dFun k₁ k₂ = 0 ↔ c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2) = 1 := by
      constructor <;> intro h
      · dsimp only [dFun] at h
        calc c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
            = (1 + c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)) + 1 := by
                rw [add_comm (1 : F2qCarrier inp.ops), add_assoc _ 1 1, CharTwo.add_self_eq_zero, add_zero]
          _ = 0 + 1 := by rw [h]
          _ = 1 := zero_add 1
      · dsimp only [dFun]; rw [h, CharTwo.add_self_eq_zero]
    rw [h1]
    constructor <;> intro h
    · have hm := congrArg (c ^ 2 * ·) h
      rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul] at hm
      exact hm
    · calc c⁻¹ ^ 2 * (k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2)
          = c⁻¹ ^ 2 * c ^ 2 := by rw [h]
        _ = (c⁻¹ * c) ^ 2 := (mul_pow _ _ 2).symm
        _ = 1 := by rw [inv_mul_cancel₀ hc, one_pow]
  rw [hterm1_0, zero_add]
  have hterm2 : (∑ p : F2qCarrier inp.ops × F2qCarrier inp.ops,
      (if dFun p.1 p.2 = 0 then (ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) else 0) *
        (eThetaVal inp hv α hF p.1 * eThetaVal inp hv α hF p.2)) =
      ((ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
        ∑ k₁ : F2qCarrier inp.ops, ∑ k₂ : F2qCarrier inp.ops,
          if k₁ ^ 2 + c * k₁ * k₂ + k₂ ^ 2 = c ^ 2 then
            eThetaVal inp hv α hF k₁ * eThetaVal inp hv α hF k₂
          else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [hdFun0 k₁ k₂]
    split_ifs <;> ring
  rw [hterm2, eVal_conv_sum hv hF hp₀ hα hc, buildEThetaInt_entry_eq hv hF hp₀ hα i j, if_neg hij]
  have heps_sq : (ε' : ℂ) * ((inp.ε : ℂ) * (charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ : ℂ)) = 1 := by
    dsimp only [ε']
    push_cast
    have h1 : (inp.ε : ℂ) * (inp.ε : ℂ) = 1 := by rcases hv.hε with h | h <;> simp [h]
    have h2 : (charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ : ℂ) *
        (charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ : ℂ) = 1 := by
      unfold charTwoSign; split_ifs <;> simp
    calc ((inp.ε : ℂ) * charTwoSign (asTrace _) c⁻¹) * ((inp.ε : ℂ) * charTwoSign (asTrace _) c⁻¹)
        = ((inp.ε : ℂ) * (inp.ε : ℂ)) * ((charTwoSign (asTrace _) c⁻¹ : ℂ) * charTwoSign (asTrace _) c⁻¹) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  change ((ε' : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
      ((inp.ε : ℂ) * (charTwoSign (asTrace (F2qCarrier inp.ops)) c⁻¹ : ℂ) *
        ((inp.q : ℂ) - 1) * eThetaVal inp hv α hF c) +
      2 * (inp.q : ℂ) ^ (inp.m₀ - 1) * eThetaVal inp hv α hF c =
    (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1) * eThetaVal inp hv α hF c
  linear_combination (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) - 1) * eThetaVal inp hv α hF c * heps_sq

theorem eThetaCMat_sq_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    eThetaCMat inp α * eThetaCMat inp α =
      ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) • eThetaCMat inp α := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; exact eThetaCMat_sq_diag hv rfl hp₀ hα i
  · by_cases hB0 : qs.B (n1VecAt inp i) (n1VecAt inp j) = 0
    · exact eThetaCMat_sq_zeroB hv rfl hp₀ hα i j hij hB0
    · exact eThetaCMat_sq_nzB hv rfl hp₀ hα i j hB0

end EThetaIdempotent

section WThetaAndInvolutionDet

private theorem buildEThetaEntry_length {n q : ℕ} (ops : F2qOps q) {p₀ : ℕ} (hp₀ : 1 ≤ p₀)
    (tbl : List (Fin q × Fin q)) (dθ ε : ℤ) (qMat : Fin n → Fin n → Fin q)
    (u v : Fin n → Fin q) (eqIdx : Bool) :
    (buildEThetaEntry ops p₀ tbl dθ ε qMat u v eqIdx).length = p₀ - 1 := by
  unfold buildEThetaEntry
  dsimp only
  split_ifs with h1 h2
  · simp [cycScale, cycOne_length]
  · simp [cycScale, cycOne_length]
  · cases findThetaIdx? ops tbl (evalPolarF2q ops qMat u v) with
    | none => simp [cycZero_length]
    | some m => simp [cycScale, cycAdd, cycPowVec_length]

private theorem padPoly_eq_self {r : ℕ} {p : List ℤ} (hp : p.length = r) : padPoly r p = p := by
  apply List.ext_getElem
  · simp [padPoly_length, hp]
  · intro i hi1 hi2
    simp only [padPoly, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]

/-- `buildWThetaBlock inp` returns a matrix over `ℤ[T]/(Φ_{p₀})` of exact row count `d₀` whose
specialization at any root `α` of `Φ_{p₀}` is a linearly independent basis of `range E_θ`. -/
theorem buildWThetaBlock_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
    let N₁ := (enumN1Vecs inp.ops inp.qMat).length
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    Wθ.length = d₀ ∧
      (∀ r ∈ Wθ, r.length = N₁) ∧
      LinearIndependent ℂ (fun a : Fin Wθ.length => fun u : Fin N₁ =>
        polyEvalC ((Wθ[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) ∧
      Submodule.span ℂ (Set.range fun a : Fin Wθ.length => fun u : Fin N₁ =>
        polyEvalC ((Wθ[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) =
          LinearMap.range (eThetaCMat inp α).toLin' := by
  intro Wθ N₁ d₀
  let p₀ := smallestOddPrimeDiv (inp.q + 1)
  have hp3 : 3 ≤ p₀ := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  let E_rows := (buildEThetaInt inp).get (buildEThetaInt_isSome hv)
  have hE_eq : buildEThetaInt inp = some E_rows := (Option.some_get (buildEThetaInt_isSome hv)).symm
  have hE_len : E_rows.length = N₁ := by
    have h1 : E_rows = (let n1Vecs := enumN1Vecs inp.ops inp.qMat
        let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
        let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
        let idxs := List.finRange n1Vecs.length
        idxs.map fun i' => idxs.map fun j' =>
          buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
            (n1Vecs.getD i'.1 (fun _ => inp.ops.zero))
            (n1Vecs.getD j'.1 (fun _ => inp.ops.zero)) (i' == j')) :=
      Option.some.inj (hE_eq.symm.trans (buildEThetaInt_eq_some hv))
    rw [h1]; simp [N₁]
  have hW_eq : Wθ = (selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E_rows.length E_rows).map
      (List.map (padPoly (p₀ - 1))) := by
    have h1 : buildWThetaBlock inp = some ((selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E_rows.length E_rows).map
        (List.map (padPoly (p₀ - 1)))) := by
      unfold buildWThetaBlock; rw [hE_eq]
    exact Option.some.inj ((Option.some_get (buildWThetaBlock_isSome hv)).trans h1)
  have hE_entry_len : ∀ row ∈ E_rows, ∀ p ∈ row, p.length = p₀ - 1 := by
    have h1 : E_rows = (let n1Vecs := enumN1Vecs inp.ops inp.qMat
        let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
        let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
        let idxs := List.finRange n1Vecs.length
        idxs.map fun i' => idxs.map fun j' =>
          buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
            (n1Vecs.getD i'.1 (fun _ => inp.ops.zero))
            (n1Vecs.getD j'.1 (fun _ => inp.ops.zero)) (i' == j')) :=
      Option.some.inj (hE_eq.symm.trans (buildEThetaInt_eq_some hv))
    rw [h1]
    intro row hrow p hp
    rw [List.mem_map] at hrow
    obtain ⟨i', _, rfl⟩ := hrow
    rw [List.mem_map] at hp
    obtain ⟨j', _, rfl⟩ := hp
    exact buildEThetaEntry_length inp.ops (by omega) _ _ _ _ _ _ _
  have hE_cols : ∀ row ∈ E_rows, row.length = N₁ := by
    have h1 : E_rows = (let n1Vecs := enumN1Vecs inp.ops inp.qMat
        let tbl := buildThetaTable inp.ops (muC0 hv) (muG hv) (inp.q + 1)
        let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
        let idxs := List.finRange n1Vecs.length
        idxs.map fun i' => idxs.map fun j' =>
          buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
            (n1Vecs.getD i'.1 (fun _ => inp.ops.zero))
            (n1Vecs.getD j'.1 (fun _ => inp.ops.zero)) (i' == j')) :=
      Option.some.inj (hE_eq.symm.trans (buildEThetaInt_eq_some hv))
    rw [h1]
    intro row hrow
    rw [List.mem_map] at hrow
    obtain ⟨i', _, rfl⟩ := hrow
    simp [N₁]
  have hsel_mem : ∀ row ∈ selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E_rows.length E_rows, row ∈ E_rows := by
    intro row hrow
    unfold selectIndepRowDataCyc selectIndepRowsCyc at hrow
    rw [List.mem_map] at hrow
    obtain ⟨idx, hidx, rfl⟩ := hrow
    let ψq := (cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)
    let cRows := E_rows.map (List.map (List.map fun z : ℤ => (z : ℚ)))
    have hlt := (rrefSelect_sound (cycEffOps ψq) (fun p => polyEvalC p α)
      (cycEffSound (irreducible_toPolyQ_cycPsi hp₀) ((polyEvalC_cycPsi_eq_zero_iff hp₀.one_le α).2 hα))
      E_rows.length cRows).2.1
    have hidx_lt : idx < E_rows.length := by
      simpa [cRows] using hlt idx hidx
    rw [List.getD_eq_getElem _ _ hidx_lt]
    exact List.getElem_mem hidx_lt
  have hW_eq_sel : Wθ = selectIndepRowDataCyc (cycPsi p₀ ++ [1]) N₁ E_rows := by
    rw [hW_eq, hE_len]
    conv_rhs => rw [← List.map_id (selectIndepRowDataCyc (cycPsi p₀ ++ [1]) N₁ E_rows)]
    refine List.map_congr_left fun row hrow => ?_
    have hrow_in : row ∈ E_rows := hsel_mem row (by rwa [hE_len])
    conv_rhs => rw [← List.map_id row]
    exact List.map_congr_left fun p hp => padPoly_eq_self (hE_entry_len row hrow_in p hp)
  have hW_cols : ∀ r ∈ Wθ, r.length = N₁ := fun r hr => by
    rw [hW_eq_sel] at hr
    exact hE_cols r (hsel_mem r (by rwa [hE_len]))
  have hirr := irreducible_toPolyQ_cycPsi hp₀
  have hroot := (polyEvalC_cycPsi_eq_zero_iff hp₀.one_le α).2 hα
  have hE_mat_eq : ∀ i j : Fin N₁,
      eThetaCMat inp α i j = polyEvalC (((E_rows.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) α :=
    fun i j => by simp [eThetaCMat, hE_eq]
  obtain ⟨hlen_s, hlin_s, hspan_s⟩ := selectIndepRowDataCyc_symm_spec hirr hroot N₁ E_rows hE_len
    (eThetaCMat inp α) (eThetaCMat_symm hv hp₀ hα) hE_mat_eq
  have hC_ne : ((inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)) ≠ 0 := by
    have hq0 : (inp.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)
    have hq1 : (inp.q : ℂ) + 1 ≠ 0 := by
      have hne : ((inp.q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      simpa using hne
    exact mul_ne_zero (pow_ne_zero _ hq0) hq1
  obtain ⟨_, _, hrank_E, _⟩ := eTheta_proj_spec (eThetaCMat inp α) (eThetaCMat_symm hv hp₀ hα)
    hC_ne (eThetaCMat_sq_eq hv hp₀ hα) (eThetaCMat_trace hv hp₀ hα)
  have hlen_W : Wθ.length = d₀ := by rw [hW_eq_sel, hlen_s, hrank_E]
  have htransfer : ∀ {M₁ M₂ : List (List (List ℤ))} (hM : M₁ = M₂),
      (LinearIndependent ℂ (fun a : Fin M₁.length => fun u : Fin N₁ =>
          polyEvalC ((M₁[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) →
        LinearIndependent ℂ (fun a : Fin M₂.length => fun u : Fin N₁ =>
          polyEvalC ((M₂[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α)) ∧
      (Submodule.span ℂ (Set.range fun a : Fin M₁.length => fun u : Fin N₁ =>
          polyEvalC ((M₁[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) =
        Submodule.span ℂ (Set.range fun a : Fin M₂.length => fun u : Fin N₁ =>
          polyEvalC ((M₂[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α)) := by
    intro M₁ M₂ hM; subst hM; exact ⟨id, rfl⟩
  have ht := htransfer hW_eq_sel.symm
  exact ⟨hlen_W, hW_cols, ht.1 hlin_s, ht.2 ▸ hspan_s⟩

/-- Permutation of `Fin N₁` induced by the orthogonal transvection `t_{w₀}` (`w₀ ∈ N₁`). -/
noncomputable def transvN1Perm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    Equiv.Perm (Fin (enumN1Vecs inp.ops inp.qMat).length) :=
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  let _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  let wVec := n1VecAt inp w₀
  have hw1 : qs.Q wVec = 1 := (n1Equiv hv rfl w₀).2
  let tEquiv : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1} ≃
      {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1} :=
    { toFun := fun ⟨v, hv1⟩ => ⟨qs.transv wVec hw1 v, by rw [qs.transv_preserves_Q, hv1]⟩
      invFun := fun ⟨v, hv1⟩ => ⟨qs.transv wVec hw1 v, by rw [qs.transv_preserves_Q, hv1]⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (qs.transv_involution wVec hw1 v)
      right_inv := fun ⟨v, _⟩ => Subtype.ext (qs.transv_involution wVec hw1 v) }
  (n1Equiv hv rfl).trans (tEquiv.trans (n1Equiv hv rfl).symm)

theorem transvN1Perm_inv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    transvN1Perm hv w₀ * transvN1Perm hv w₀ = 1 := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  let wVec := n1VecAt inp w₀
  have hw1 : qs.Q wVec = 1 := (n1Equiv hv rfl w₀).2
  ext i
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, transvN1Perm, Equiv.trans_apply,
    Equiv.apply_symm_apply]
  exact congrArg Fin.val (by
    change ((n1Equiv hv rfl).symm ⟨qs.transv wVec hw1 (qs.transv wVec hw1 (n1VecAt inp i)), _⟩) = i
    have hinv : qs.transv wVec hw1 (qs.transv wVec hw1 (n1VecAt inp i)) = n1VecAt inp i :=
      qs.transv_involution wVec hw1 _
    simp_rw [hinv]
    exact (n1Equiv hv rfl).symm_apply_apply i)

theorem transvN1Perm_apply_vec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (w₀ i : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    n1VecAt inp (transvN1Perm hv w₀ i) =
      qs.transv (n1VecAt inp w₀) (by rw [← n1Equiv_apply_val hv hF w₀]; exact (n1Equiv hv hF w₀).2) (n1VecAt inp i) := by
  subst hF
  letI : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  dsimp only [transvN1Perm]
  simp only [Equiv.trans_apply]
  refine (n1Equiv_apply_val hv rfl _).symm.trans ?_
  have hw0' : (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).Q (n1VecAt inp w₀) = 1 :=
    (n1Equiv hv rfl w₀).2
  have hsub := congrArg Subtype.val ((n1Equiv hv rfl).apply_symm_apply
    ⟨(toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).transv (n1VecAt inp w₀)
      hw0' ((n1Equiv hv rfl) i).1,
      ((toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).transv_preserves_Q (n1VecAt inp w₀)
        hw0' ((n1Equiv hv rfl) i).1).trans ((n1Equiv hv rfl) i).2⟩)
  dsimp only at hsub
  refine hsub.trans ?_
  rw [Char2QuadSpace.transv_apply, Char2QuadSpace.transv_apply, n1Equiv_apply_val hv rfl i]

theorem eThetaCMat_comm_transvN1Perm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₀ u v : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    eThetaCMat inp α (transvN1Perm hv w₀ u) (transvN1Perm hv w₀ v) = eThetaCMat inp α u v := by
  letI _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  rw [buildEThetaInt_entry_eq hv rfl hp₀ hα, buildEThetaInt_entry_eq hv rfl hp₀ hα]
  have hpi : (transvN1Perm hv w₀ u = transvN1Perm hv w₀ v) ↔ (u = v) :=
    (transvN1Perm hv w₀).injective.eq_iff
  have hB : (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B
        (n1VecAt inp (transvN1Perm hv w₀ u)) (n1VecAt inp (transvN1Perm hv w₀ v)) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B (n1VecAt inp u) (n1VecAt inp v) := by
    rw [transvN1Perm_apply_vec hv rfl w₀ u, transvN1Perm_apply_vec hv rfl w₀ v]
    exact qs.transv_preserves_B (n1VecAt inp w₀) _ (n1VecAt inp u) (n1VecAt inp v)
  simp only [hpi, hB]

theorem eThetaCMat_trace_transvN1Perm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    ∑ u : Fin (enumN1Vecs inp.ops inp.qMat).length, eThetaCMat inp α u (transvN1Perm hv w₀ u) =
      (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - 1) := by
  letI _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  haveI _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  let wVec := n1VecAt inp w₀
  have hw1 : qs.Q wVec = 1 := (n1Equiv hv rfl w₀).2
  have hB_nondeg : ∀ x, (∀ y, qs.B x y = 0) → x = 0 := fun x hx => by
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops rfl
    have h0 := hv.hB_nondeg x fun y => congrArg F2qCarrier.val ((hx y).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  have hQ0_V := valid_Q0_card hv rfl
  dsimp only at hQ0_V
  change (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) at hQ0_V
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) = 2 * inp.m₀ := by simp
  have hw0_ne : wVec ≠ 0 := fun h0 => by
    have : qs.Q wVec = 0 := by rw [h0]; simpa using qs.Q_smul 0 0
    rw [hw1] at this; exact one_ne_zero this
  have hterm : ∀ u : Fin (enumN1Vecs inp.ops inp.qMat).length,
      eThetaCMat inp α u (transvN1Perm hv w₀ u) =
        if qs.B wVec (n1VecAt inp u) = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
        else eThetaVal inp hv α rfl ((qs.B wVec (n1VecAt inp u)) ^ 2) := fun u => by
    rw [buildEThetaInt_entry_eq hv rfl hp₀ hα]
    have hBu : (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B (n1VecAt inp u)
        (n1VecAt inp (transvN1Perm hv w₀ u)) =
        (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B wVec (n1VecAt inp u) ^ 2 := by
      rw [transvN1Perm_apply_vec hv rfl w₀ u, Char2QuadSpace.transv_apply,
        quad_B_add_right, Char2QuadSpace.B_self, zero_add,
        Char2QuadSpace.B_smul_right, Char2QuadSpace.B_symm _ (n1VecAt inp u) (n1VecAt inp w₀), sq]
    have hpi : u = transvN1Perm hv w₀ u ↔
        (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B wVec (n1VecAt inp u) = 0 := by
      constructor
      · intro h
        have hv_eq := congrArg (n1VecAt inp) h
        rw [transvN1Perm_apply_vec hv rfl w₀ u, Char2QuadSpace.transv_apply] at hv_eq
        have hsm : qs.B (n1VecAt inp u) wVec • wVec = 0 := funext fun k => by
          have hk := congrFun hv_eq k
          change n1VecAt inp u k = n1VecAt inp u k + qs.B (n1VecAt inp u) wVec * wVec k at hk
          change qs.B (n1VecAt inp u) wVec * wVec k = 0
          calc qs.B (n1VecAt inp u) wVec * wVec k
              = (n1VecAt inp u k + n1VecAt inp u k) + qs.B (n1VecAt inp u) wVec * wVec k := by
                  rw [CharTwo.add_self_eq_zero, zero_add]
            _ = n1VecAt inp u k + (n1VecAt inp u k + qs.B (n1VecAt inp u) wVec * wVec k) := by ring
            _ = n1VecAt inp u k + n1VecAt inp u k := by rw [← hk]
            _ = 0 := CharTwo.add_self_eq_zero _
        rw [qs.B_symm]; exact (smul_eq_zero.1 hsm).resolve_right hw0_ne
      · intro h0
        apply (n1Equiv hv rfl).injective; apply Subtype.ext
        rw [n1Equiv_apply_val, n1Equiv_apply_val, transvN1Perm_apply_vec hv rfl w₀ u,
          Char2QuadSpace.transv_apply, Char2QuadSpace.B_symm _ (n1VecAt inp u) (n1VecAt inp w₀),
          show (toChar2QuadSpace inp.ops inp.qMat hv.hops rfl).B (n1VecAt inp w₀) (n1VecAt inp u) = 0 from h0,
          zero_smul, add_zero]
    dsimp only [qs]
    simp only [hpi, hBu]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (n1Equiv hv rfl) _ (fun v : {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1} =>
      if qs.B wVec v.1 = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
      else eThetaVal inp hv α rfl ((qs.B wVec v.1) ^ 2)) (fun x => by rw [n1Equiv_apply_val hv rfl x])]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset {x : _ // qs.Q x = 1})
    (fun v => qs.B wVec v.1) (fun v =>
      if qs.B wVec v.1 = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
      else eThetaVal inp hv α rfl ((qs.B wVec v.1) ^ 2))
  have hfib' : (∑ v : {x : _ // qs.Q x = 1},
      if qs.B wVec v.1 = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
      else eThetaVal inp hv α rfl ((qs.B wVec v.1) ^ 2)) =
      ∑ k : F2qCarrier inp.ops,
        ((Nat.card {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = k} : ℤ) : ℂ) *
          (if k = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else eThetaVal inp hv α rfl (k ^ 2)) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hs : (∑ v ∈ Finset.univ.filter (fun v : {x : _ // qs.Q x = 1} => qs.B wVec v.1 = k),
        if qs.B wVec v.1 = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ))
        else eThetaVal inp hv α rfl ((qs.B wVec v.1) ^ 2)) =
        ((Finset.univ.filter (fun v : {x : _ // qs.Q x = 1} => qs.B wVec v.1 = k)).card : ℂ) *
          (if k = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else eThetaVal inp hv α rfl (k ^ 2)) := by
      rw [Finset.sum_congr rfl fun v hv' => by rw [(Finset.mem_filter.1 hv').2], Finset.sum_const, nsmul_eq_mul]
    rw [hs]
    congr 1
    have heqv : {v : {x : _ // qs.Q x = 1} // qs.B wVec v.1 = k} ≃
        {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = k} :=
      { toFun := fun ⟨⟨x, h1⟩, h2⟩ => ⟨x, h1, h2⟩
        invFun := fun ⟨x, h1, h2⟩ => ⟨⟨x, h1⟩, h2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hc := Fintype.card_congr heqv
    rw [Fintype.card_subtype] at hc
    have hNat : (Finset.univ.filter (fun v : {x : _ // qs.Q x = 1} => qs.B wVec v.1 = k)).card =
        Nat.card {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = k} := by
      rw [Nat.card_eq_fintype_card, ← hc]
    exact_mod_cast hNat
  rw [hfib', ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))]
  have h0_fib := card_N1_B_fiber qs hB_nondeg (by have := hv.hm_ge2; omega) hdimV hQ0_V hw1 0
  rw [f2qCarrier_card, if_pos rfl] at h0_fib
  have h0_fibC : ((Nat.card {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = 0} : ℤ) : ℂ) =
      (inp.q : ℂ) ^ (2 * inp.m₀ - 2) := by
    rw [h0_fib]; push_cast; rfl
  simp only [↓reduceIte, h0_fibC]
  have hsq_sum : (∑ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
      ((Nat.card {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = k} : ℤ) : ℂ) *
        (if k = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else eThetaVal inp hv α rfl (k ^ 2))) =
      ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) * (inp.ε : ℂ) := by
    have hterm_k : ∀ k ∈ Finset.univ.erase (0 : F2qCarrier inp.ops),
        ((Nat.card {x : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q x = 1 ∧ qs.B wVec x = k} : ℤ) : ℂ) *
          (if k = 0 then ((inp.q : ℂ) ^ (inp.m₀ - 1) - (inp.ε : ℂ)) else eThetaVal inp hv α rfl (k ^ 2)) =
          ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
            eThetaVal inp hv α rfl (k ^ 2) := fun k hk => by
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      rw [if_neg hk0]
      have hk2_0 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
      by_cases hzero : eThetaVal inp hv α rfl (k ^ 2) = 0
      · simp [hzero]
      · have htr2 := eVal_ne_zero_imp_tr hv rfl α hk2_0 hzero
        have htr : charTwoSign (asTrace (F2qCarrier inp.ops)) k⁻¹ = -1 := by
          have h1 : charTwoSign (asTrace (F2qCarrier inp.ops)) (k ^ 2)⁻¹ =
              charTwoSign (asTrace (F2qCarrier inp.ops)) k⁻¹ := by
            rw [← inv_pow]; simp only [charTwoSign, asTrace_sq]
          exact h1.symm.trans htr2
        have hN1 := card_N1_B_fiber qs hB_nondeg (by have := hv.hm_ge2; omega) hdimV hQ0_V hw1 k
        rw [f2qCarrier_card, if_neg hk0, htr] at hN1; rw [hN1]; push_cast; ring
    rw [Finset.sum_congr rfl hterm_k, ← Finset.mul_sum]; congr 1
    let hsq_equiv : (F2qCarrier inp.ops ≃ F2qCarrier inp.ops) :=
      Equiv.ofBijective (fun x : F2qCarrier inp.ops => x ^ 2) (sq_bijective_char2)
    have htot : (∑ k : F2qCarrier inp.ops, eThetaVal inp hv α rfl (k ^ 2)) = 0 := by
      rw [Fintype.sum_equiv hsq_equiv (fun k => eThetaVal inp hv α rfl (k ^ 2))
        (fun y => eThetaVal inp hv α rfl y) (fun _ => rfl)]
      exact eVal_sum_eq_zero hv rfl hp₀ hα
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2qCarrier inp.ops))] at htot
    have h0sq : eThetaVal inp hv α rfl ((0 : F2qCarrier inp.ops) ^ 2) = -(inp.ε : ℂ) := by
      rw [zero_pow (by decide)]; unfold eThetaVal; dsimp only; exact if_pos rfl
    linear_combination htot - h0sq
  rw [hsq_sum]
  have hε2 : (inp.ε : ℂ) * (inp.ε : ℂ) = 1 := by rcases hv.hε with h | h <;> simp [h]
  calc (inp.q : ℂ) ^ (2 * inp.m₀ - 2) * ((inp.q : ℂ) ^ (inp.m₀ - 1) - ↑inp.ε) +
        ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - ↑inp.ε * (inp.q : ℂ) ^ (inp.m₀ - 1)) * ↑inp.ε
      = (inp.q : ℂ) ^ (inp.m₀ - 1) * (inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) := by ring
    _ = (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - 1) := by rw [hε2]; ring

/-- Every transvection `t_{w₀}` (`w₀ ∈ N₁`) acts on `W_θ` as an involution with determinant `-1`. -/
theorem wTheta_involution_det {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime := smallestOddPrimeDiv_prime
      (by have := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even; omega))
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (Q : Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat) (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat) ℂ)
    (hQ : ∀ (a : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
        (u : Fin (enumN1Vecs inp.ops inp.qMat).length),
      let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
      let WθMat : Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
          (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
        Matrix.of fun r c => polyEvalC (((Wθ.getD r.1 []).getD c.1 []).map fun z : ℤ => (z : ℚ)) α
      WθMat a ((transvN1Perm hv w₀)⁻¹ u) = (Q * WθMat) a u) :
    Q * Q = 1 ∧ Q.det = -1 := by
  let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
  let N₁ := (enumN1Vecs inp.ops inp.qMat).length
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let WθMat : Matrix (Fin d₀) (Fin N₁) ℂ :=
    Matrix.of fun r c => polyEvalC (((Wθ.getD r.1 []).getD c.1 []).map fun z : ℤ => (z : ℚ)) α
  obtain ⟨hW_len, _, hW_lin, hW_span⟩ := buildWThetaBlock_spec hv hp₀ hα
  have hd₀_nn : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := by
    have hD0_mul := orthD0_mul_add_one inp.m₀ inp.q inp.ε hv.hε (by have := hv.hm_ge2; omega : 1 ≤ inp.m₀)
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    have hm1 : 1 ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := one_le_pow₀ (by omega)
    have hm0 : 1 ≤ (inp.q : ℤ) ^ inp.m₀ := one_le_pow₀ (by omega)
    have hprod : 0 ≤ ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε) := by
      rcases hv.hε with hε | hε <;> simp [hε] <;> nlinarith
    nlinarith [show (0 : ℤ) < inp.q + 1 by omega]
  have hW_len_nat : Wθ.length = d₀ := hW_len
  have hW_row_eq : (fun r : Fin d₀ => WθMat r) = fun r : Fin d₀ => fun c : Fin N₁ =>
      polyEvalC ((Wθ[r.1]'(hW_len_nat.symm ▸ r.2)).getD c.1 [] |>.map fun z : ℤ => (z : ℚ)) α := by
    ext r c; have hr : r.1 < Wθ.length := hW_len_nat.symm ▸ r.2
    simp only [WθMat, Matrix.of_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  have hlin' : LinearIndependent ℂ (fun a : Fin d₀ => WθMat a) := by
    rw [hW_row_eq, Fintype.linearIndependent_iff]; intro g hg a
    have hg' : ∑ r : Fin Wθ.length, g ⟨r.1, hW_len_nat ▸ r.2⟩ • (fun c : Fin N₁ =>
        polyEvalC ((Wθ[r].getD c.1 []).map fun z : ℤ => (z : ℚ)) α) = 0 := by
      rw [← hg]; exact Finset.sum_bij (fun r _ => (⟨r.1, hW_len_nat ▸ r.2⟩ : Fin d₀))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun r _ => ⟨⟨r.1, hW_len_nat.symm ▸ r.2⟩, Finset.mem_univ _, rfl⟩) fun _ _ => rfl
    exact Fintype.linearIndependent_iff.1 hW_lin _ hg' ⟨a.1, hW_len_nat.symm ▸ a.2⟩
  have hspan' : Submodule.span ℂ (Set.range fun a : Fin d₀ => WθMat a) =
      LinearMap.range (eThetaCMat inp α).toLin' := by
    rw [← hW_span, hW_row_eq]; congr 1; ext v; constructor
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hW_len_nat.symm ▸ a.2⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hW_len_nat ▸ a.2⟩, rfl⟩
  let Cθ : ℂ := (inp.q : ℂ) ^ (inp.m₀ - 1) * ((inp.q : ℂ) + 1)
  have hC_ne : Cθ ≠ 0 := mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := hv.hq_ge2; omega)))
    (by have hne : ((inp.q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega); simpa using hne)
  obtain ⟨hQQ, htr⟩ := eTheta_tr_involution (eThetaCMat inp α) (eThetaCMat_symm hv hp₀ hα)
    hC_ne (eThetaCMat_sq_eq hv hp₀ hα) (transvN1Perm hv w₀) (transvN1Perm_inv hv w₀)
    (fun u v => eThetaCMat_comm_transvN1Perm hv hp₀ hα w₀ u v) WθMat hlin' hspan' Q hQ
  have htr_val : Q.trace = ((((inp.q : ℤ) ^ (2 * inp.m₀ - 2) - 1) / ((inp.q : ℤ) + 1) : ℤ) : ℂ) := by
    rw [htr, eThetaCMat_trace_transvN1Perm hv hp₀ hα w₀]
    have hdiv : ((inp.q : ℤ) + 1) ∣ ((inp.q : ℤ) ^ (2 * inp.m₀ - 2) - 1) := by
      have hm1 : 1 ≤ inp.m₀ - 1 := by have := hv.hm_ge2; omega
      have hpow : (inp.q : ℤ) ^ (2 * inp.m₀ - 2) = ((inp.q : ℤ) ^ 2) ^ (inp.m₀ - 1) := by
        rw [← pow_mul]; congr 1; omega
      have hgeom := sub_dvd_pow_sub_pow ((inp.q : ℤ) ^ 2) (1 : ℤ) (inp.m₀ - 1)
      rw [one_pow, ← hpow] at hgeom
      exact dvd_trans ⟨(inp.q : ℤ) - 1, by ring⟩ hgeom
    obtain ⟨k, hk⟩ := hdiv
    have hq1 : (inp.q : ℤ) + 1 ≠ 0 := by have := hv.hq_ge2; omega
    rw [show ((inp.q : ℤ) ^ (2 * inp.m₀ - 2) - 1) / ((inp.q : ℤ) + 1) = k by rw [hk, mul_comm, Int.mul_ediv_cancel _ hq1]]
    have hkC : ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - 1) = (k : ℂ) * ((inp.q : ℂ) + 1) := by
      exact_mod_cast (hk.trans (mul_comm _ _))
    rw [hkC, show (inp.q : ℂ) ^ (inp.m₀ - 1) * ((k : ℂ) * ((inp.q : ℂ) + 1)) = (k : ℂ) * Cθ by
      dsimp only [Cθ]; ring, mul_div_cancel_right₀ _ hC_ne]
  exact ⟨hQQ, involution_det_eq_neg_one_of_trace_wtheta hv.hε hv.hq_even hm hd₀_nn Q hQQ htr_val⟩

end WThetaAndInvolutionDet

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN


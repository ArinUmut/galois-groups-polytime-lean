import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.SepSpin

/-!
# `F3.cl b ≥ 2` Cocycle, Coset Separation, and `AffineOuterSpec` (`PhaseC_HA/F3ClBGe2Outer/Sep.lean`)

Provides:
* `c2ProjLines_cocycle`: `c2ProjLinesPV` determinant-scaling cocycle `χ(L) = (det L) ^ (Q ^ (a₀ - 1))`.
* `c2_findFThetaU_complete`: completeness of `findFThetaU_P` (and `extraOpt` for `.orth`) for all
  non-even-orthogonal instances (`sl`, `sp`, `su`, odd-`p` `orth`).
* `c2_affineOuterSpec`: full `AffineOuterSpec` witness for `solveAffineOuterK0P`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section SepMain

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

/-! ### Section 1: `c2ProjLinesPV` Cocycle and `fThetaCycSLPP` Helpers -/

lemma c2_projLines_props [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let Q := M.p ^ M.dQ
    let K := GaloisField M.p M.dQ
    let V := Fin M.a₀ → K
    let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
    let ofV : V → Fin f.natDegree := fun v => c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i))
    let linesPV := c2ProjLinesPV C.eT M C.ops ζ
    linesPV ≠ [] ∧
    (∀ P ∈ linesPV, P.length = Q - 1 ∧ P.Nodup) ∧
    (∃ χ : GLV K V →* Kˣ,
      (∀ (g : GLV K V), ∃ (π : Perm (Fin linesPV.length)) (k : Fin linesPV.length → ℕ),
        (∏ a : Fin linesPV.length, (Units.mk0 (C.ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin linesPV.length) (r : Fin (Q - 1))
          (h1' : r.1 < linesPV[a.1].length) (h2' : (r.1 + k a) % (Q - 1) < linesPV[(π a).1].length)
          (σ : Perm (Fin f.natDegree)), (∀ v : V, σ (ofV v) = ofV (g.1 v)) →
            σ (linesPV[a.1][r.1]'h1') = linesPV[(π a).1][(r.1 + k a) % (Q - 1)]'h2') ∧
      (3 ≤ Q → ∀ L : V ≃ₗ[K] V, χ ⟨L.toEquiv, L, rfl⟩ = (LinearEquiv.det L) ^ (Q ^ (M.a₀ - 1)))) := by
  classical
  intro Q K V w0 ofV linesPV
  haveI : Fintype K := Fintype.ofFinite K
  have hw0_nz : ∃ m, C.ρ (w0 m) ≠ 0 := ⟨⟨0, by have := M.hb; omega⟩, by simp [w0, stdBasisVecQ, C.hT.2.1]⟩
  have hofA_inj := c2_ofA_inj C hw0_nz
  have hofV_inj : Function.Injective ofV := fun v₁ v₂ h => by
    have := hofA_inj h; ext i; exact C.ρ.symm.injective (congrFun this i)
  let normReps := allNormVecsListQ C.ops (List.finRange Q) M.a₀
  have hnorm_nd : normReps.Nodup := allNormVecsListQ_nodup (List.nodup_finRange Q) C.h01 M.a₀
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hcardK : Fintype.card K = Q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
  have hordζ : (C.ρ ζ) ^ (Q - 1) = 1 := by
    rw [← hcardK]; exact FiniteField.pow_card_sub_one_eq_one _ hζ0
  have hζ_pow_inj : ∀ k₁ k₂ : ℕ, k₁ < Q - 1 → k₂ < Q - 1 → (C.ρ ζ) ^ k₁ = (C.ρ ζ) ^ k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk1 hk2 heq
    by_contra hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact this k₂ k₁ hk2 hk1 heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h1 : (C.ρ ζ) ^ (k₂ - k₁) = 1 := mul_left_cancel₀ (pow_ne_zero k₁ hζ0) (by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, heq])
    have hdvd := primGen_dvd_of_pow_eq_one C.hdQ1 rfl hζ0 hζ (by ext; simpa using h1)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
    omega
  have ha0_pos : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have ha2 : 2 ≤ M.a₀ := by have := C.hV.2.2.2.2.1; omega
  have hnorm_ne0 : ∀ v ∈ normReps, vecOf C.ρ v ≠ 0 := fun v hv => by
    obtain ⟨j₀, _, hj₀, _⟩ := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 v).1 hv
    exact fun h => (one_ne_zero : (1 : K) ≠ 0) (by have := congrFun h j₀; simp [vecOf, hj₀, C.hT.2.1] at this)
  have hnorm_uniq : ∀ v : V, v ≠ 0 → ∃! sp ∈ normReps, ∃ c : Kˣ, v = (c : K) • vecOf C.ρ sp := by
    intro v hv0
    have hexN : ∃ j : ℕ, ∃ h : j < M.a₀, v ⟨j, h⟩ ≠ 0 :=
      let ⟨j, hj⟩ := Function.ne_iff.1 hv0; ⟨j.1, j.2, hj⟩
    let j₀ : Fin M.a₀ := ⟨Nat.find hexN, (Nat.find_spec hexN).1⟩
    have hj₀_lt : ∀ j < j₀, v j = 0 := fun j hj => by_contra fun h => Nat.find_min hexN hj ⟨j.2, h⟩
    have hj₀_ne : v j₀ ≠ 0 := (Nat.find_spec hexN).2
    let c := Units.mk0 (v j₀) hj₀_ne
    let sp : Fin M.a₀ → Fin Q := fun i => C.ρ.symm ((c : K)⁻¹ * v i)
    have hsp_vec : vecOf C.ρ sp = (c : K)⁻¹ • v := funext fun i => by simp [vecOf, sp]; rfl
    have hsp_mem : sp ∈ normReps := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 sp).2
      ⟨j₀, fun j hj => C.ρ.injective (by simp [sp, hj₀_lt j hj, C.hT.1]),
        C.ρ.injective (by simp [sp, C.hT.2.1, inv_mul_cancel₀ hj₀_ne, c]), fun _ => List.mem_finRange _⟩
    refine ⟨sp, ⟨hsp_mem, c, by rw [hsp_vec, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]⟩, ?_⟩
    rintro sp' ⟨hsp', c', heq'⟩
    obtain ⟨j₁, hj₁_lt, hj₁_one, _⟩ := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 sp').1 hsp'
    have hj_eq : j₀ = j₁ := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := congrFun heq' j₀; simp only [Pi.smul_apply, smul_eq_mul] at h
        have h0 : C.ρ (sp' j₀) = 0 := by rw [hj₁_lt j₀ hlt, C.hT.1]
        change (c : K) = (c' : K) * C.ρ (sp' j₀) at h; rw [h0, mul_zero] at h; exact c.ne_zero h
      · have h := congrFun heq' j₁; simp only [Pi.smul_apply, smul_eq_mul] at h
        have h0 : v j₁ = 0 := hj₀_lt j₁ hgt
        have h1 : C.ρ (sp' j₁) = 1 := by rw [hj₁_one, C.hT.2.1]
        change v j₁ = (c' : K) * C.ρ (sp' j₁) at h; rw [h0, h1, mul_one] at h; exact c'.ne_zero h.symm
    subst hj_eq
    have hc_eq : c = c' := Units.ext (by
      have h := congrFun heq' j₀; simp only [Pi.smul_apply, smul_eq_mul] at h
      have h1 : C.ρ (sp' j₀) = 1 := by rw [hj₁_one, C.hT.2.1]
      change (c : K) = (c' : K) * C.ρ (sp' j₀) at h; rwa [h1, mul_one] at h)
    subst hc_eq
    funext i; apply C.ρ.injective
    have h := congrFun heq' i; simp only [Pi.smul_apply, smul_eq_mul] at h
    simpa [sp] using (eq_inv_mul_iff_mul_eq₀ c.ne_zero).2 (mul_comm (c : K) (C.ρ (sp' i)) ▸ h.symm)
  have hlines_ne : linesPV ≠ [] := by
    let e0 : Fin M.a₀ → Fin Q := stdBasisVecQ C.ops M.a₀ ⟨0, ha0_pos⟩
    have he0 : e0 ∈ normReps := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 e0).2
      ⟨⟨0, ha0_pos⟩, fun j hj => absurd hj (Nat.not_lt_zero j.1),
        rfl, fun _ => List.mem_finRange _⟩
    exact List.ne_nil_of_mem (List.mem_map.2 ⟨e0, he0, rfl⟩)
  have hlines_len : ∀ P ∈ linesPV, P.length = Q - 1 ∧ P.Nodup := fun P hP => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hP
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 (hnorm_ne0 v hv)
    refine ⟨by simp [Q], List.nodup_range.map_on fun k₁ hk1 k₂ hk2 heq => ?_⟩
    have h1 := congrArg C.ρ (congrFun (hofA_inj heq) j₀)
    simp only [vScale, C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1] at h1
    exact hζ_pow_inj k₁ k₂ (List.mem_range.1 hk1) (List.mem_range.1 hk2) (mul_right_cancel₀ hj₀ h1)
  refine ⟨hlines_ne, hlines_len, ?_⟩
  let sVec : Fin linesPV.length → V := fun a =>
    vecOf C.ρ (normReps[a.1]'(by simpa [linesPV, c2ProjLinesPV] using a.2))
  have hsVec0 : ∀ a, sVec a ≠ 0 := fun a => hnorm_ne0 _ (List.getElem_mem _)
  have g_smul : ∀ (g : GLV K V) (c : K) (v : V), g.1 (c • v) = c • g.1 v := fun g c v => by
    obtain ⟨L, hL⟩ := g.2
    calc g.1 (c • v) = L (c • v) := congrArg (fun p : Perm V => p (c • v)) hL.symm
      _ = c • L v := L.map_smul c v
      _ = c • g.1 v := congrArg (c • ·) (congrArg (fun p : Perm V => p v) hL)
  have hstep : ∀ (g : GLV K V) (a : Fin linesPV.length),
      ∃! b : Fin linesPV.length, ∃ c : Kˣ, g.1 (sVec a) = (c : K) • sVec b := fun g a => by
    haveI : Nonempty (Fin M.a₀) := ⟨⟨0, ha0_pos⟩⟩
    have hne : g.1 (sVec a) ≠ 0 := GammaL_apply_ne_zero (g := ⟨g.1, GLV_le_GammaL K V g.2⟩) (hsVec0 a)
    obtain ⟨sp, ⟨hsp, c, heq⟩, huniq⟩ := hnorm_uniq (g.1 (sVec a)) hne
    obtain ⟨b, hb, hsp_eq⟩ := List.getElem_of_mem hsp
    refine ⟨⟨b, by simpa [linesPV, c2ProjLinesPV] using hb⟩, ⟨c, ?_⟩, ?_⟩
    · dsimp only [sVec]; rw [hsp_eq]; exact heq
    · rintro b' ⟨c', heq'⟩
      have hsp' := huniq (normReps[b'.1]'(by simpa [linesPV, c2ProjLinesPV] using b'.2))
        ⟨List.getElem_mem _, c', heq'⟩
      exact Fin.ext (hnorm_nd.getElem_inj_iff.1 (hsp'.trans hsp_eq.symm))
  let πFun : GLV K V → Fin linesPV.length → Fin linesPV.length := fun g a => Classical.choose (hstep g a).exists
  let cFun : GLV K V → Fin linesPV.length → Kˣ := fun g a => Classical.choose (Classical.choose_spec (hstep g a).exists)
  have hact : ∀ g a, g.1 (sVec a) = (cFun g a : K) • sVec (πFun g a) := fun g a =>
    Classical.choose_spec (Classical.choose_spec (hstep g a).exists)
  have huniq_act : ∀ g a b (c : Kˣ), g.1 (sVec a) = (c : K) • sVec b → b = πFun g a ∧ c = cFun g a := by
    intro g a b c heq
    have hb : b = πFun g a := (hstep g a).unique ⟨c, heq⟩ (Classical.choose_spec (hstep g a).exists)
    subst hb; refine ⟨rfl, Units.ext ?_⟩
    have hsm : ((c : K) - (cFun g a : K)) • sVec (πFun g a) = 0 := by rw [sub_smul, ← heq, ← hact, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsm).resolve_right (hsVec0 _))
  have hπ_bij : ∀ g : GLV K V, Function.Bijective (πFun g) := fun g =>
    (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a₁ a₂ ha => by
      have h1 := hact g a₁; have h2 := hact g a₂; rw [ha] at h1
      have hinj : sVec a₁ = ((cFun g a₁ * (cFun g a₂)⁻¹ : Kˣ) : K) • sVec a₂ := by
        apply g.1.injective
        rw [g_smul g, h1, h2, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]
        congr 1; rw [mul_assoc, inv_mul_cancel₀ (cFun g a₂).ne_zero, mul_one]
      have ha_eq := (hnorm_uniq (sVec a₁) (hsVec0 a₁)).unique
        ⟨List.getElem_mem (by simpa [linesPV, c2ProjLinesPV] using a₁.2), 1, by simp [sVec]⟩
        ⟨List.getElem_mem (by simpa [linesPV, c2ProjLinesPV] using a₂.2), _, hinj⟩
      exact Fin.ext (hnorm_nd.getElem_inj_iff.1 ha_eq), rfl⟩
  let χ : GLV K V →* Kˣ :=
    { toFun := fun g => ∏ a : Fin linesPV.length, cFun g a
      map_one' := Finset.prod_eq_one fun a _ => (huniq_act 1 a a 1 (by simp)).2.symm
      map_mul' := fun g₁ g₂ => by
        have hmul_act : ∀ a, πFun (g₁ * g₂) a = πFun g₁ (πFun g₂ a) ∧
            cFun (g₁ * g₂) a = cFun g₁ (πFun g₂ a) * cFun g₂ a := fun a => by
          have heq : (g₁ * g₂).1 (sVec a) = ((cFun g₁ (πFun g₂ a) * cFun g₂ a : Kˣ) : K) •
              sVec (πFun g₁ (πFun g₂ a)) := by
            change g₁.1 (g₂.1 (sVec a)) = _
            rw [hact g₂ a, g_smul g₁, hact g₁ (πFun g₂ a), smul_smul, ← Units.val_mul, mul_comm]
          obtain ⟨hb, hc⟩ := huniq_act (g₁ * g₂) a (πFun g₁ (πFun g₂ a)) (cFun g₁ (πFun g₂ a) * cFun g₂ a) heq
          exact ⟨hb.symm, hc.symm⟩
        simp only [funext fun a => (hmul_act a).2, Finset.prod_mul_distrib]
        congr 1
        exact (Equiv.ofBijective (πFun g₂) (hπ_bij g₂)).prod_comp (cFun g₁) }
  have hlines_pt : ∀ (a : Fin linesPV.length) (r : ℕ) (hr : r < linesPV[a.1].length),
      linesPV[a.1][r]'hr = ofV ((C.ρ ζ ^ r) • sVec a) := fun a r hr => by
    have ha_len : a.1 < normReps.length := by simpa [linesPV, c2ProjLinesPV] using a.2
    have ha_eq : linesPV[a.1]'a.2 = (List.range (Q - 1)).map fun k =>
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ k) (normReps[a.1]'ha_len) i) := by
      change (normReps.map fun v => (List.range (Q - 1)).map fun k =>
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ k) v i))[a.1]'(by simpa using ha_len) = _
      rw [List.getElem_map]
    have hr_lt : r < Q - 1 := by rw [(hlines_len _ (List.getElem_mem a.2)).1] at hr; exact hr
    simp only [ha_eq, List.getElem_map, List.getElem_range]
    dsimp only [ofV, sVec]
    refine congrArg (c2FromTensorQ M C.eT) (funext₂ fun i m => congrArg (C.ops.mul (w0 m)) ?_)
    exact C.ρ.injective (by simp [vScale, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, C.hT.2.2.2.2.1, vecOf]; rfl)
  refine ⟨χ, fun g => ?_, fun hQ3 L => ?_⟩
  · let π := Equiv.ofBijective (πFun g) (hπ_bij g)
    have hk : ∀ a : Fin linesPV.length, ∃ k < Q - 1, (C.ρ ζ) ^ k = (cFun g a : K) :=
      fun a => hζ (cFun g a : K) (cFun g a).ne_zero
    let k : Fin linesPV.length → ℕ := fun a => Classical.choose (hk a)
    refine ⟨π, k, ?_, fun a r h1' h2' σ hσ => ?_⟩
    · have hpow : ∀ a, (Units.mk0 (C.ρ ζ) hζ0) ^ (k a) = cFun g a := fun a =>
        Units.ext (Classical.choose_spec (hk a)).2
      simp only [hpow]; rfl
    · rw [hlines_pt a r.1 h1', hlines_pt (π a) ((r.1 + k a) % (Q - 1)) h2', hσ]
      congr 1
      have hkc := (Classical.choose_spec (hk a)).2
      have hpow_mod : (C.ρ ζ) ^ (r.1 + k a) = (C.ρ ζ) ^ ((r.1 + k a) % (Q - 1)) := by
        conv_lhs => rw [← Nat.div_add_mod (r.1 + k a) (Q - 1), pow_add, pow_mul, hordζ, one_pow, one_mul]
      rw [g_smul g, hact g a, smul_smul, ← hkc, ← pow_add, hpow_mod]; rfl
  · have hSL_triv' : ∀ {s : Perm V} (hs : s ∈ SLV K V), χ ⟨s, SLV_le_GLV _ _ hs⟩ = 1 := by
      let hSL_sub : ∀ s : Perm V, s ∈ Subgroup.closure
          {g : Perm V | ∃ (i j : Fin M.a₀) (hij : i ≠ j) (t : K), g = elemTransv K M.a₀ hij t} →
          ∀ hs : s ∈ GLV K V, χ ⟨s, hs⟩ = 1 := by
        intro s hs
        induction hs using Subgroup.closure_induction with
        | mem x hx =>
          intro hxg
          obtain ⟨i, j, hij, t, rfl⟩ := hx
          have hu_gt : 1 < Fintype.card Kˣ := by rw [Fintype.card_units, hcardK]; omega
          obtain ⟨α, hα1⟩ : ∃ α : Kˣ, α ≠ 1 := by
            obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.1 hu_gt
            by_cases hu1 : u = 1
            · exact ⟨v, fun h => huv (hu1.trans h.symm)⟩
            · exact ⟨u, hu1⟩
          have hαsub : (α : K) - 1 ≠ 0 := sub_ne_zero.2 fun h => hα1 (Units.ext h)
          let u : K := t / ((α : K) - 1)
          let gA : GLV K V := ⟨(Geometry.dgLin i α).toEquiv, Geometry.dgLin i α, rfl⟩
          have hgT_slv : elemTransv K M.a₀ hij u ∈ SLV K V := by
            rw [SLV_eq_closure_elemTransvections ha2]; exact Subgroup.subset_closure ⟨i, j, hij, u, rfl⟩
          let gT : GLV K V := ⟨elemTransv K M.a₀ hij u, SLV_le_GLV K V hgT_slv⟩
          have hcomm : gA * gT * gA⁻¹ * gT⁻¹ = (⟨elemTransv K M.a₀ hij t, hxg⟩ : GLV K V) := by
            apply Subtype.ext; apply Equiv.ext; intro x; ext k
            change gA.1 (gT.1 (gA.1.symm (gT.1.symm x))) k = elemTransv K M.a₀ hij t x k
            have hTinv : ∀ y : V, gT.1.symm y = elemTransv K M.a₀ hij (-u) y := fun y =>
              gT.1.injective (by
                ext r; rw [Equiv.apply_symm_apply]; symm
                change elemTransv K M.a₀ hij u (elemTransv K M.a₀ hij (-u) y) r = y r
                simp only [elemTransv_apply_coord]; split_ifs with hri hji
                · exact absurd hji.symm hij
                · rw [hri]; ring
                · rfl)
            have hAinv : ∀ y : V, gA.1.symm y = (Geometry.dgLin i α⁻¹).toEquiv y := fun y =>
              gA.1.injective (by
                ext r; rw [Equiv.apply_symm_apply]; symm
                change Geometry.dgLin i α (Geometry.dgLin i α⁻¹ y) r = y r
                simp only [Geometry.dgLin_apply]; split_ifs with hri
                · rw [← mul_assoc, Units.val_inv_eq_inv_val, mul_inv_cancel₀ α.ne_zero, one_mul]
                · rfl)
            rw [hTinv, hAinv]
            change Geometry.dgLin i α (elemTransv K M.a₀ hij u (Geometry.dgLin i α⁻¹ (elemTransv K M.a₀ hij (-u) x))) k =
              elemTransv K M.a₀ hij t x k
            simp only [Geometry.dgLin_apply, elemTransv_apply_coord]
            split_ifs with hki hji
            · exact absurd hji.symm hij
            · dsimp only [u]; simp only [Units.val_inv_eq_inv_val]; field_simp [α.ne_zero, hαsub]; ring
            · rfl
          have hχ := congrArg χ hcomm
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ gA) (χ gT), mul_assoc (χ gT),
            mul_inv_cancel, mul_one, mul_inv_cancel] at hχ
          exact hχ.symm
        | one => intro _; exact map_one χ
        | mul x y hx hy ihx ihy =>
          intro hxy
          have hxG : x ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hx)
          have hyG : y ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hy)
          have hmul_eq : (⟨x * y, hxy⟩ : GLV K V) = ⟨x, hxG⟩ * ⟨y, hyG⟩ := rfl
          rw [hmul_eq, map_mul, ihx hxG, ihy hyG, mul_one]
        | inv x hx ih =>
          intro hxinv
          have hxG : x ∈ GLV K V := SLV_le_GLV K V (by rw [SLV_eq_closure_elemTransvections (K := K) ha2]; exact hx)
          have hinv_eq : (⟨x⁻¹, hxinv⟩ : GLV K V) = (⟨x, hxG⟩)⁻¹ := rfl
          rw [hinv_eq, map_inv, ih hxG, inv_one]
      intro s hs
      refine hSL_sub s ?_ (SLV_le_GLV K V hs)
      change s ∈ Subgroup.closure (elemTransvections K M.a₀)
      rw [← SLV_eq_closure_elemTransvections (K := K) ha2]; exact hs
    let i0 : Fin M.a₀ := ⟨0, ha0_pos⟩
    let c := LinearEquiv.det L
    let D := Geometry.dgLin i0 c
    let gD : GLV K V := ⟨D.toEquiv, D, rfl⟩
    let S := D⁻¹ * L
    have hS_mem : S.toEquiv ∈ SLV K V := ⟨S, by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Geometry.det_dgLin i0 c]
      exact inv_mul_cancel c, rfl⟩
    have hL_eq : (⟨L.toEquiv, L, rfl⟩ : GLV K V) = gD * ⟨S.toEquiv, SLV_le_GLV K V hS_mem⟩ :=
      Subtype.ext (Equiv.ext fun v => by simp [gD, S, D])
    rw [hL_eq, map_mul, hSL_triv' hS_mem, mul_one]
    have hnorm_i0 : ∀ a : Fin linesPV.length, sVec a i0 ≠ 0 → sVec a i0 = 1 := fun a hne => by
      have ha_mem := List.getElem_mem (show a.1 < normReps.length by simpa [linesPV, c2ProjLinesPV] using a.2)
      obtain ⟨j, hj_lt, hj1, _⟩ := (mem_allNormVecsListQ (List.mem_finRange _) (List.mem_finRange _) C.h01 _).1 ha_mem
      have hji0 : j = i0 := by
        by_contra hne_j
        have hlt : i0 < j := lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hne_j)
        exact hne (by
          change C.ρ ((normReps[a.1]'(by simpa [linesPV, c2ProjLinesPV] using a.2)) i0) = 0
          rw [hj_lt i0 hlt, C.hT.1])
      subst hji0
      change C.ρ ((normReps[a.1]'(by simpa [linesPV, c2ProjLinesPV] using a.2)) i0) = 1
      rw [hj1, C.hT.2.1]
    have hc_val : ∀ a : Fin linesPV.length, cFun gD a = if sVec a i0 = 0 then 1 else c := fun a => by
      split_ifs with h0a
      · have hfix : gD.1 (sVec a) = (1 : Kˣ).1 • sVec a := by
          ext j; change Geometry.dgLin i0 c (sVec a) j = (1 : K) * sVec a j
          rw [Geometry.dgLin_apply]; split_ifs with hji <;> simp [hji, h0a]
        exact (huniq_act gD a a 1 hfix).2.symm
      · have ha1 := hnorm_i0 a h0a
        have hact0 := congrFun (hact gD a) i0
        change Geometry.dgLin i0 c (sVec a) i0 = (cFun gD a : K) * sVec (πFun gD a) i0 at hact0
        rw [Geometry.dgLin_apply, if_pos rfl, ha1, mul_one] at hact0
        have hpi0 : sVec (πFun gD a) i0 ≠ 0 := fun hz => c.ne_zero (by rw [hact0, hz, mul_zero])
        rw [hnorm_i0 (πFun gD a) hpi0, mul_one] at hact0
        exact Units.ext hact0.symm
    have hcard_nz : (#{a : Fin linesPV.length | sVec a i0 ≠ 0}) = Q ^ (M.a₀ - 1) := by
      let tail2v : (Fin (M.a₀ - 1) → K) → V := fun w k => if hk : k = i0 then 1 else w ⟨k.1 - 1, by omega⟩
      have hbij : #{a : Fin linesPV.length | sVec a i0 ≠ 0} = Fintype.card (Fin (M.a₀ - 1) → K) := by
        refine Finset.card_bij (fun a _ => fun j : Fin (M.a₀ - 1) => sVec a ⟨j.1 + 1, by omega⟩)
          (fun _ _ => Finset.mem_univ _) (fun a₁ ha₁ a₂ ha₂ h => ?_) (fun w _ => ?_)
        · have h1 := hnorm_i0 a₁ (Finset.mem_filter.1 ha₁).2
          have h2 := hnorm_i0 a₂ (Finset.mem_filter.1 ha₂).2
          have hveq : sVec a₁ = sVec a₂ := funext fun k => by
            by_cases hk : k = i0
            · rw [hk, h1, h2]
            · have hkpos : 0 < k.1 := Nat.pos_of_ne_zero fun h0' => hk (Fin.ext h0')
              have hfin : (⟨k.1 - 1 + 1, by have := k.isLt; omega⟩ : Fin M.a₀) = k := Fin.ext (Nat.sub_add_cancel hkpos)
              simpa [hfin] using congrFun h ⟨k.1 - 1, by have := k.isLt; omega⟩
          have ha_eq := (hnorm_uniq (sVec a₁) (hsVec0 a₁)).unique
            ⟨List.getElem_mem (by simpa [linesPV, c2ProjLinesPV] using a₁.2), 1, by simp [sVec]⟩
            ⟨List.getElem_mem (by simpa [linesPV, c2ProjLinesPV] using a₂.2), 1, by simp [sVec, hveq]⟩
          exact Fin.ext (hnorm_nd.getElem_inj_iff.1 ha_eq)
        · have hne0 : tail2v w ≠ 0 := fun h => one_ne_zero (α := K) (by
            have h0' := congrFun h i0; change (if i0 = i0 then (1 : K) else _) = 0 at h0'; simpa using h0')
          obtain ⟨sp, ⟨hsp, sc, heq⟩, _⟩ := hnorm_uniq (tail2v w) hne0
          obtain ⟨a, ha, hsp_eq⟩ := List.getElem_of_mem hsp
          have ha' : a < linesPV.length := by simpa [linesPV, c2ProjLinesPV] using ha
          have hsa0 : sVec ⟨a, ha'⟩ i0 ≠ 0 := fun hz => by
            have h0' := congrFun heq i0; dsimp only [tail2v] at h0'
            simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← hsp_eq] at h0'
            change (1 : K) = (sc : K) * sVec ⟨a, ha'⟩ i0 at h0'
            rw [hz, mul_zero] at h0'; exact one_ne_zero h0'
          have hsc1 : sc = 1 := Units.ext (by
            have h0' := congrFun heq i0; dsimp only [tail2v] at h0'
            simp only [↓reduceDIte, Pi.smul_apply, smul_eq_mul, ← hsp_eq] at h0'
            change (1 : K) = (sc : K) * sVec ⟨a, ha'⟩ i0 at h0'
            rw [hnorm_i0 ⟨a, ha'⟩ hsa0, mul_one] at h0'; exact h0'.symm)
          subst hsc1; simp only [Units.val_one, one_smul] at heq
          refine ⟨⟨a, by simpa [linesPV, c2ProjLinesPV] using ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsa0⟩, funext fun j => ?_⟩
          have hj := congrFun heq ⟨j.1 + 1, by omega⟩
          have hne_i0 : (⟨j.1 + 1, by omega⟩ : Fin M.a₀) ≠ i0 := by intro h; simp [Fin.ext_iff, i0] at h
          simpa [tail2v, hne_i0, sVec, hsp_eq] using hj.symm
      rw [hbij, Fintype.card_fun, Fintype.card_fin, hcardK]
    change (∏ a : Fin linesPV.length, cFun gD a) = c ^ (Q ^ (M.a₀ - 1))
    simp only [hc_val, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    have hflt : (Finset.univ.filter fun a : Fin linesPV.length => ¬ sVec a i0 = 0) =
        Finset.univ.filter fun a : Fin linesPV.length => sVec a i0 ≠ 0 := rfl
    rw [hflt, hcard_nz]

/-! ### Section 2: `fThetaCycSLPP` Invariance, Separation, and `AffineOuterSpec` -/

lemma c2_fTheta_S0_inv [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (O : GOracle) (u : ℕ) :
    let Q := M.p ^ M.dQ
    let linesPV := c2ProjLinesPV C.eT M C.ops ζ
    ∀ P ∈ (fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O,
      ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, P.eval (x ∘ ⇑s) = P.eval x := by
  classical
  intro Q linesPV P hP s hs x
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hm : 1 ≤ Q - 1 := by omega
  obtain ⟨_, hlines_len, χ, hχ_act, hχ_det⟩ := c2_projLines_props C hζ0 hζ
  obtain ⟨fA, hfA_X, hfA_add, hfA_smul, hs_ofA⟩ := c2_S0_apply_ofA C hs
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  let L : V ≃ₗ[K] V :=
    { toFun := fA, invFun := fA.symm, left_inv := fA.left_inv, right_inv := fA.right_inv,
      map_add' := hfA_add, map_smul' := hfA_smul }
  have hdet1 : LinearEquiv.det L = 1 := by
    have hpol := C.hXpol
    have ha14 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
    cases hxt : M.polar.xType <;> rw [hxt] at hpol <;> dsimp only at hpol
    · rw [hpol] at hfA_X; obtain ⟨L', hdet', hL'⟩ := hfA_X
      have hLL' : L = L' := LinearEquiv.ext fun v => congrFun (congrArg DFunLike.coe hL'.symm) v
      rw [hLL']; exact MonoidHom.mem_ker.1 hdet'
    · obtain ⟨_, _, Bf, hAlt, hNd, _, hsp, _⟩ := hpol; rw [hsp] at hfA_X
      have hSp_le : Sp K V Bf ≤ SLV K V := by
        rw [← commutator_Sp_eq_self (by rw [Module.finrank_fin_fun]; omega) Bf hAlt hNd, Subgroup.commutator_le]
        rintro _ ⟨L₁, -, rfl⟩ _ ⟨L₂, -, rfl⟩
        refine ⟨L₁ * L₂ * L₁⁻¹ * L₂⁻¹, MonoidHom.mem_ker.2 (by
          simp only [map_mul, map_inv]
          rw [mul_assoc (LinearEquiv.det L₁), mul_comm (LinearEquiv.det L₂), ← mul_assoc (LinearEquiv.det L₁),
            mul_inv_cancel, one_mul, mul_inv_cancel]), ?_⟩
        rw [commutatorElement_def]; ext v; rfl
      obtain ⟨L', hdet', hL'⟩ := hSp_le hfA_X
      have hLL' : L = L' := LinearEquiv.ext fun v => congrFun (congrArg DFunLike.coe hL'.symm) v
      rw [hLL']; exact MonoidHom.mem_ker.1 hdet'
    · obtain ⟨_, _, _, _, _, _, _, _, _, hsu, _⟩ := hpol; rw [hsu] at hfA_X
      obtain ⟨L', hdet', hL'⟩ := hfA_X.2
      have hLL' : L = L' := LinearEquiv.ext fun v => congrFun (congrArg DFunLike.coe hL'.symm) v
      rw [hLL']; exact MonoidHom.mem_ker.1 hdet'
    · obtain ⟨_, _, Qf, _, _, hom, _⟩ := hpol; rw [hom] at hfA_X
      have hOm_le_SO : OmegaV K V Qf ≤ SOV K V Qf := by
        change Subgroup.closure _ ≤ _; rw [Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
      obtain ⟨L', hdet', hL'⟩ := (hOm_le_SO hfA_X).2
      have hLL' : L = L' := LinearEquiv.ext fun v => congrFun (congrArg DFunLike.coe hL'.symm) v
      rw [hLL']; exact MonoidHom.mem_ker.1 hdet'
  have hχ_one : χ ⟨L.toEquiv, L, rfl⟩ = 1 := by
    by_cases hQ3 : 3 ≤ Q
    · rw [hχ_det hQ3 L, hdet1, one_pow]
    · have hQ_eq2 : Q = 2 := by omega
      haveI : Fintype K := Fintype.ofFinite K
      have hcardK : Fintype.card K = Q := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
      have hcardU : Fintype.card Kˣ = 1 := by
        rw [Fintype.card_units, hcardK, hQ_eq2]
      haveI : Subsingleton Kˣ := Fintype.card_le_one_iff_subsingleton.1 hcardU.le
      exact Subsingleton.elim _ _
  let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
  let ofV : V → Fin f.natDegree := fun v => c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i))
  have hs_ofV : ∀ v : V, s (ofV v) = ofV (L.toEquiv v) := fun v => by
    dsimp only [ofV]
    have hw0_eq : ∀ m, C.ρ (w0 m) = @algebraMap _ _ _ _ C.alg
        (@Pi.single (Fin M.b) (fun _ => GaloisField M.p M.f₀) _ _ ⟨0, by have := M.hb; omega⟩ (1 : GaloisField M.p M.f₀) m) := by
      intro m; dsimp only [w0, stdBasisVecQ]
      split_ifs with hm
      · have hm' : m = ⟨0, by have := M.hb; omega⟩ := beq_iff_eq.1 hm
        subst hm'; simp [C.hT.2.1]
      · have hm' : m ≠ ⟨0, by have := M.hb; omega⟩ := fun h => hm (beq_iff_eq.2 h)
        simp [hm', C.hT.1]
    have hvec : vecOf C.ρ (fun i => C.ρ.symm (v i)) = v := funext fun i => by simp [vecOf]
    exact (hs_ofA w0 _ hw0_eq (fun i => C.ρ.symm (v i))).trans (congrArg (c2FromTensorQ M C.eT)
      (funext₂ fun i m => congrArg (C.ops.mul (w0 m)) (congrArg C.ρ.symm (by rw [hvec]; rfl))))
  obtain ⟨π, k, hprod, hact⟩ := hχ_act ⟨L.toEquiv, L, rfl⟩
  have hact' : ∀ (a : Fin linesPV.length) (r : Fin (Q - 1)),
      s (linesPV[a.1][r.1]'(by rw [(hlines_len _ (List.getElem_mem a.2)).1]; exact r.2)) =
        linesPV[(π a).1][(r.1 + k a) % (Q - 1)]'(by rw [(hlines_len _ (List.getElem_mem (π a).2)).1]; exact Nat.mod_lt _ hm) :=
    fun a r => hact a r _ _ s hs_ofV
  have hdvd : (Q - 1) ∣ ∑ a : Fin linesPV.length, k a := by
    apply primGen_dvd_of_pow_eq_one C.hdQ1 rfl hζ0 hζ
    rw [Finset.prod_pow_eq_pow_sum] at hprod; exact hprod.trans hχ_one
  let ξ := Complex.exp (2 * Real.pi * Complex.I / ((Q - 1 : ℕ) : ℂ))
  have hξ : IsPrimitiveRoot ξ (Q - 1) := Complex.isPrimitiveRoot_exp (Q - 1) (by omega)
  have hξ_pow1 : ξ ^ (∑ a : Fin linesPV.length, k a) = 1 := by
    obtain ⟨t, ht⟩ := hdvd; rw [ht, pow_mul, hξ.pow_eq_one, one_pow]
  have hlin := isPrimitiveRoot_linearIndependent_rat (by omega : 0 < Q - 1) hξ
  have hint_eq : ∀ j < (Q - 1).totient, ∀ y : Fin f.natDegree → ℤ,
      ((((fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O).getD j ⟨[]⟩).relabel ⇑s).eval y =
        (((fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O).getD j ⟨[]⟩).eval y := by
    intro j hj y
    let yC : Fin f.natDegree → ℂ := fun i => (y i : ℂ)
    have hsc := (fThetaCycSLPP_scaling_hom O hm linesPV (fun P hP => (hlines_len P hP).1) u hξ yC s π k hact').1
    rw [hξ_pow1, one_mul] at hsc
    let F := (fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O
    have hcast : ∀ (Q' : SLP f.natDegree) (z : Fin f.natDegree → ℤ), Q'.eval (fun i => (z i : ℂ)) = ((Q'.eval z : ℤ) : ℂ) :=
      fun Q' z => (SLP.eval_map (Int.castRingHom ℂ) Q' z).symm
    have hsum0 : ∑ k' : Fin (Q - 1).totient,
        ((((((F.getD k'.1 ⟨[]⟩).relabel ⇑s).eval y - (F.getD k'.1 ⟨[]⟩).eval y : ℤ) : ℚ) : ℂ)) * ξ ^ k'.1 = 0 := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hsc
      have hsub : ∑ k' : Fin (Q - 1).totient,
          (((F.getD k'.1 ⟨[]⟩).eval (yC ∘ ⇑s) - (F.getD k'.1 ⟨[]⟩).eval yC) * ξ ^ k'.1) = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 hsc
      convert hsub using 2 with k'
      rw [SLP.eval_relabel, Int.cast_sub, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast,
        ← hcast _ (y ∘ ⇑s), ← hcast _ y]
      dsimp only [yC]; rfl
    have hlin0 := Fintype.linearIndependent_iff.1 hlin (fun k' =>
      ((((F.getD k'.1 ⟨[]⟩).relabel ⇑s).eval y - (F.getD k'.1 ⟨[]⟩).eval y : ℤ) : ℚ))
      (by simpa [Algebra.smul_def, mul_comm] using hsum0) ⟨j, hj⟩
    exact sub_eq_zero.1 (Int.cast_injective (α := ℚ) hlin0)
  have hF_len : ((fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O).length = (Q - 1).totient := by
    rw [run_fThetaCycSLPP]; exact fThetaCycSLPs_length _ _ hm _ _
  obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem hP
  have hPeq : ((fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O).getD j ⟨[]⟩ = P := by
    rw [List.getD_eq_getElem _ _ hj, hPj]
  rw [← hPeq, ← SLP.eval_relabel]
  exact slp_eq_of_eval_int_eq _ _ (hint_eq j (hF_len ▸ hj)) x

lemma c2_fTheta_sep_of_chi_ne_one [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (O : GOracle)
    {χ : GLV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) →* (GaloisField M.p M.dQ)ˣ}
    (hcyc : ∀ g : GLV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ),
      ∃ (π : Perm (Fin (c2ProjLinesPV C.eT M C.ops ζ).length))
        (k : Fin (c2ProjLinesPV C.eT M C.ops ζ).length → ℕ),
        (∏ a : Fin (c2ProjLinesPV C.eT M C.ops ζ).length, (Units.mk0 (C.ρ ζ) hζ0) ^ (k a)) = χ g ∧
        ∀ (a : Fin (c2ProjLinesPV C.eT M C.ops ζ).length) (r : Fin (M.p ^ M.dQ - 1))
          (h1' : r.1 < (c2ProjLinesPV C.eT M C.ops ζ)[a.1].length)
          (h2' : (r.1 + k a) % (M.p ^ M.dQ - 1) < (c2ProjLinesPV C.eT M C.ops ζ)[(π a).1].length)
          (σ : Perm (Fin f.natDegree)),
          (∀ v : Fin M.a₀ → GaloisField M.p M.dQ,
            σ (c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (C.ρ.symm (v i))) =
              c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (C.ρ.symm (g.1 v i))) →
          σ ((c2ProjLinesPV C.eT M C.ops ζ)[a.1][r.1]'h1') =
            (c2ProjLinesPV C.eT M C.ops ζ)[(π a).1][(r.1 + k a) % (M.p ^ M.dQ - 1)]'h2')
    (hlen : ∀ P ∈ c2ProjLinesPV C.eT M C.ops ζ, P.length = M.p ^ M.dQ - 1)
    (u : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.p ^ M.dQ - 1))
    (y : Fin f.natDegree → ℂ)
    (hy : ((c2ProjLinesPV C.eT M C.ops ζ).map (lineEvalFactor y u ξ)).prod ≠ 0)
    (h : Perm (Fin f.natDegree)) (g : GLV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hact_h : ∀ v : Fin M.a₀ → GaloisField M.p M.dQ,
      h (c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (C.ρ.symm (v i))) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (C.ρ.symm (g.1 v i)))
    (hne : χ g ≠ 1) :
    ∃ P ∈ (fThetaCycSLPP f.natDegree (M.p ^ M.dQ - 1) (c2ProjLinesPV C.eT M C.ops ζ) u).run O,
      P.eval (y ∘ ⇑h) ≠ P.eval y := by
  let Q := M.p ^ M.dQ; let linesPV := c2ProjLinesPV C.eT M C.ops ζ
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hm : 1 ≤ Q - 1 := by omega
  let F := (fThetaCycSLPP f.natDegree (Q - 1) linesPV u).run O
  have hF_len : F.length = (Q - 1).totient := by
    dsimp only [F]; rw [run_fThetaCycSLPP]; exact fThetaCycSLPs_length _ _ hm _ _
  obtain ⟨π, k, hprod, hact⟩ := hcyc g
  have hact' : ∀ (a : Fin linesPV.length) (r : Fin (Q - 1)),
      h (linesPV[a.1][r.1]'(by rw [hlen _ (List.getElem_mem a.2)]; exact r.2)) =
        linesPV[(π a).1][(r.1 + k a) % (Q - 1)]'(by rw [hlen _ (List.getElem_mem (π a).2)]; exact Nat.mod_lt _ hm) :=
    fun a r => hact a r _ _ h hact_h
  have hsc := (fThetaCycSLPP_scaling_hom O hm linesPV hlen u hξ y h π k hact').1
  have hRHS_ne : ∑ j ∈ Finset.range (Q - 1).totient, (F.getD j ⟨[]⟩).eval y * ξ ^ j ≠ 0 := by
    dsimp only [F]; rw [fThetaCycSLPP_eval O hm linesPV u hξ y]; exact hy
  by_contra hall; push Not at hall
  have hsum_eq : ∑ j ∈ Finset.range (Q - 1).totient, (F.getD j ⟨[]⟩).eval (y ∘ ⇑h) * ξ ^ j =
      ∑ j ∈ Finset.range (Q - 1).totient, (F.getD j ⟨[]⟩).eval y * ξ ^ j :=
    Finset.sum_congr rfl fun j hj => by
      have hj' : j < F.length := hF_len ▸ Finset.mem_range.1 hj
      rw [List.getD_eq_getElem _ _ hj', hall _ (List.getElem_mem hj')]
  rw [hsum_eq] at hsc
  have hξ_eq : ξ ^ (∑ a : Fin linesPV.length, k a) = 1 :=
    mul_right_cancel₀ hRHS_ne (by rw [hsc, one_mul])
  have hdvd : (Q - 1) ∣ ∑ a : Fin linesPV.length, k a := hξ.dvd_of_pow_eq_one _ hξ_eq
  obtain ⟨t, ht⟩ := hdvd
  have hordζ : (Units.mk0 (C.ρ ζ) hζ0) ^ (Q - 1) = 1 := Units.ext (by
    haveI : Fintype (GaloisField M.p M.dQ) := Fintype.ofFinite _
    have hcard : Fintype.card (GaloisField M.p M.dQ) = Q := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one _ hζ0)
  apply hne; rw [← hprod, Finset.prod_pow_eq_pow_sum, ht, pow_mul, hordζ, one_pow]

lemma c2_exists_u0_all_cosets [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (cosetsA0 : List (Perm (Fin f.natDegree))) (hcos1 : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0)
    (x : Fin f.natDegree → ℂ) (hx : Function.Injective x)
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.p ^ M.dQ - 1)) :
    let linesPV := c2ProjLinesPV C.eT M C.ops ζ
    ∃ u₀ < cosetsA0.length * linesPV.length * f.natDegree + 1,
      ∀ c ∈ cosetsA0, (linesPV.map (lineEvalFactor (x ∘ ⇑c) u₀ ξ)).prod ≠ 0 := by
  intro linesPV
  obtain ⟨hlines_ne, hlines_len, _⟩ := c2_projLines_props C hζ0 hζ
  let allLines := cosetsA0.flatMap fun (c : Perm (Fin f.natDegree)) => linesPV.map fun P => P.map ⇑c
  have hall_ne : allLines ≠ [] := by
    obtain ⟨P, hP⟩ := List.exists_mem_of_ne_nil linesPV hlines_ne
    exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨1, hcos1, List.mem_map.2 ⟨P, hP, rfl⟩⟩)
  have hall_len : ∀ P ∈ allLines, P.length = M.p ^ M.dQ - 1 ∧ P.Nodup := by
    intro P hP
    obtain ⟨c, _, P', hP', rfl⟩ := by simpa [allLines] using hP
    exact ⟨(List.length_map c).trans (hlines_len P' hP').1, (hlines_len P' hP').2.map c.injective⟩
  have hQ2 : 2 ≤ M.p ^ M.dQ := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hm : 1 ≤ M.p ^ M.dQ - 1 := by omega
  obtain ⟨u₀, hu₀_le, hu₀_all⟩ := fThetaCycSLPP_exists_nonzero_prod_u hm allLines hall_ne hall_len x hx hξ
  have hlen_all : allLines.length = cosetsA0.length * linesPV.length := by
    simp [allLines, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  have hle_line : ∀ (u : ℕ) (c : Perm (Fin f.natDegree)) (P : List (Fin f.natDegree)),
      lineEvalFactor x u ξ (P.map ⇑c) = lineEvalFactor (x ∘ ⇑c) u ξ P := fun u c P => by
    dsimp only [lineEvalFactor]
    suffices ∀ off, ((P.map ⇑c).zipIdx off |>.map fun p => ξ ^ p.2 * ∑ e ∈ Finset.range f.natDegree, (u : ℂ) ^ e * (x p.1) ^ e).sum =
        (P.zipIdx off |>.map fun p => ξ ^ p.2 * ∑ e ∈ Finset.range f.natDegree, (u : ℂ) ^ e * (x (c p.1)) ^ e).sum from this 0
    induction P with | nil => intro _; simp | cons a P ih => intro off; simp [List.zipIdx_cons, ih (off + 1)]
  refine ⟨u₀, by rw [← hlen_all]; omega, fun c hc => List.prod_ne_zero fun hz => ?_⟩
  obtain ⟨P, hP, hPz⟩ := List.mem_map.1 hz
  rw [← hle_line u₀ c P] at hPz
  exact hu₀_all (List.prod_eq_zero (List.mem_map.2 ⟨P.map ⇑c,
    List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨P, hP, rfl⟩⟩, hPz⟩))

lemma c2_pow_Q_pred_inj {K : Type*} [Field K] [Fintype K] {Q a : ℕ}
    (hcard : Fintype.card K = Q) (hQ : 2 ≤ Q) (ha : 1 ≤ a) {x : Kˣ}
    (hx : x ^ (Q ^ (a - 1)) = 1) : x = 1 := by
  have hord : orderOf x ∣ Q ^ (a - 1) := orderOf_dvd_of_pow_eq_one hx
  have hord' : orderOf x ∣ Q - 1 := orderOf_dvd_of_pow_eq_one (by
    classical
    have hcard' : Fintype.card Kˣ = Q - 1 := by rw [Fintype.card_units, hcard]
    simpa [hcard'] using pow_card_eq_one (x := x))
  have hcop : Nat.Coprime (Q ^ (a - 1)) (Q - 1) := by
    refine Nat.Coprime.pow_left _ ?_
    conv_lhs => rw [show Q = 1 + (Q - 1) by omega]
    exact Nat.coprime_add_self_left.2 (Nat.coprime_one_left _)
  exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hcop hord hord')


end SepMain
end
end GaloisGroups.E2E.Primitive.PhaseC_HA

import GaloisGroups.E2E.Geometry.PGen1

/-!
# Projective-line determinant homomorphism `phiGL` and multiplicative character `chiZeta`

Provides the classical linear-algebra ingredients for the family `(L)` determinant semi-invariant:
* `elemTransv_pow_char`: elementary transvections in characteristic `p` have order dividing `p`;
* `projAction` and `scOfRep`: projective action of `GL(E)` and line-representative scaling factors;
* `phiGL` and `phiGL_eq_det`: the product of projective-line scaling factors `Φ : GL_a(K) →* Kˣ`
  equals `LinearEquiv.det` on finite fields `K` (`a ≥ 2`), proved via `SLV_eq_closure_elemTransvections`
  and `dgLin`;
* `chiZeta`: multiplicative character `Kˣ →* ℂˣ` sending a generator of `Kˣ` to a `(q - 1)`-th root `ζ`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.ComplexA4Bridge

open Equiv GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-- Elementary transvections over a field of prime characteristic `p` have `p`-th power `1`. -/
lemma elemTransv_pow_char {K : Type} [Field K] {a : ℕ} (p : ℕ) [Fact p.Prime] [CharP K p]
    {i j : Fin a} (hij : i ≠ j) (t : K) :
    elemTransv K a hij t ^ p = 1 := by
  have hpow : ∀ (r : ℕ) (v : Fin a → K),
      ((elemTransv K a hij t ^ r) v) = v + ((r : K) * t * v j) • Pi.single i 1 := by
    intro r
    induction r with
    | zero => intro v; simp
    | succ r ih =>
      intro v
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      have hj : (v + ((r : K) * t * v j) • (Pi.single i 1 : Fin a → K)) j = v j := by
        simp [hij.symm]
      ext k
      rw [elemTransv_apply_coord hij t _ k, hj]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> push_cast <;> ring
  ext v
  rw [hpow p v, CharP.cast_eq_zero, zero_mul, zero_mul, zero_smul, add_zero, Equiv.Perm.one_apply]

noncomputable section ClassicalModel

/-- Projective action induced by `L : E ≃ₗ[K] E` on `ℙ K E`. -/
def projAction {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (L : E ≃ₗ[K] E) (P : ℙ K E) : ℙ K E :=
  Projectivization.mk K (L P.rep) (by
    intro h0; exact P.rep_ne_zero (L.injective (by simpa using h0)))

lemma projAction_mk {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (L : E ≃ₗ[K] E) {v : E} (hv : v ≠ 0) :
    projAction L (Projectivization.mk K v hv) =
      Projectivization.mk K (L v) (fun h => hv (L.injective (by simpa using h))) := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
    (Projectivization.mk_rep (Projectivization.mk K v hv))
  refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, ?_⟩
  have hc' : (c : K) • v = (Projectivization.mk K v hv).rep := hc
  change (c : K) • L v = L (Projectivization.mk K v hv).rep
  rw [← map_smul, hc']

lemma projAction_mul {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (L₁ L₂ : E ≃ₗ[K] E) (P : ℙ K E) :
    projAction (L₁ * L₂) P = projAction L₁ (projAction L₂ P) := by
  have hP := (Projectivization.mk_rep P).symm
  conv_lhs => rw [hP]
  conv_rhs => rw [hP]
  rw [projAction_mk, projAction_mk, projAction_mk]
  rfl

lemma projAction_one {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (P : ℙ K E) : projAction (1 : E ≃ₗ[K] E) P = P := by
  conv_lhs => rw [← Projectivization.mk_rep P]
  rw [projAction_mk]
  exact Projectivization.mk_rep P

lemma projAction_bijective {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (L : E ≃ₗ[K] E) : Function.Bijective (projAction L) := by
  refine ⟨fun P Q h => ?_, fun P => ⟨projAction L⁻¹ P, ?_⟩⟩
  · have h1 := congrArg (projAction L⁻¹) h
    rwa [← projAction_mul, ← projAction_mul, inv_mul_cancel, projAction_one, projAction_one] at h1
  · rw [← projAction_mul, mul_inv_cancel, projAction_one]

private lemma scOfRep_exists {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (repFn : ℙ K E → E) (hrep : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P)
    (L : E ≃ₗ[K] E) (P : ℙ K E) :
    ∃ c : Kˣ, (c : K) • repFn (projAction L P) = L (repFn P) := by
  refine (Projectivization.mk_eq_mk_iff K (L (repFn P)) (repFn (projAction L P))
    (fun h => (hrep P).1 (L.injective (by simpa using h))) (hrep _).1).1 ?_
  rw [(hrep _).2]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
    ((hrep P).2.trans (Projectivization.mk_rep P).symm)
  conv_rhs => rw [← Projectivization.mk_rep P]
  rw [projAction_mk]
  refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, ?_⟩
  have hc' : (c : K) • P.rep = repFn P := hc
  change (c : K) • L P.rep = L (repFn P)
  rw [← map_smul, hc']

/-- Unique scalar `c ∈ Kˣ` satisfying `c • repFn (L · P) = L (repFn P)`. -/
def scOfRep {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (repFn : ℙ K E → E) (hrep : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P)
    (L : E ≃ₗ[K] E) (P : ℙ K E) : Kˣ :=
  Classical.choose (scOfRep_exists repFn hrep L P)

lemma scOfRep_spec {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (repFn : ℙ K E → E) (hrep : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P)
    (L : E ≃ₗ[K] E) (P : ℙ K E) :
    (scOfRep repFn hrep L P : K) • repFn (projAction L P) = L (repFn P) :=
  Classical.choose_spec (scOfRep_exists repFn hrep L P)

lemma scOfRep_unique {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (repFn : ℙ K E → E) (hrep : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P)
    (L : E ≃ₗ[K] E) (P : ℙ K E) (c : Kˣ)
    (hc : (c : K) • repFn (projAction L P) = L (repFn P)) :
    c = scOfRep repFn hrep L P := by
  apply Units.ext
  have heq : ((c : K) - (scOfRep repFn hrep L P : K)) • repFn (projAction L P) = 0 := by
    rw [sub_smul, hc, scOfRep_spec repFn hrep L P, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 heq).resolve_right (hrep (projAction L P)).1)

/-- Product of projective-line scaling factors induced by `L : E ≃ₗ[K] E`. -/
def phiGL {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] (L : E ≃ₗ[K] E) : Kˣ := by
  letI := Fintype.ofFinite (ℙ K E)
  exact ∏ P : ℙ K E, scOfRep Projectivization.rep
    (fun P => ⟨P.rep_ne_zero, Projectivization.mk_rep P⟩) L P

lemma phiGL_eq_prod_of_rep {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] [Fintype (ℙ K E)]
    (repFn : ℙ K E → E) (hrep : ∀ P, ∃ h : repFn P ≠ 0, Projectivization.mk K (repFn P) h = P)
    (L : E ≃ₗ[K] E) :
    phiGL L = ∏ P : ℙ K E, scOfRep repFn hrep L P := by
  let r0 : ℙ K E → E := Projectivization.rep
  have hr0 : ∀ P : ℙ K E, ∃ h : r0 P ≠ 0, Projectivization.mk K (r0 P) h = P :=
    fun P => ⟨P.rep_ne_zero, Projectivization.mk_rep P⟩
  let lam : ℙ K E → Kˣ := fun P =>
    Classical.choose ((Projectivization.mk_eq_mk_iff K (repFn P) (r0 P) (hrep P).1 (hr0 P).1).1
      ((hrep P).2.trans (Projectivization.mk_rep P).symm))
  have hlam : ∀ P, (lam P : K) • r0 P = repFn P := fun P =>
    Classical.choose_spec ((Projectivization.mk_eq_mk_iff K (repFn P) (r0 P) (hrep P).1 (hr0 P).1).1
      ((hrep P).2.trans (Projectivization.mk_rep P).symm))
  have hrel : ∀ P, scOfRep repFn hrep L P = lam P * (lam (projAction L P))⁻¹ * scOfRep r0 hr0 L P := by
    intro P
    refine (scOfRep_unique repFn hrep L P _ ?_).symm
    calc ((lam P * (lam (projAction L P))⁻¹ * scOfRep r0 hr0 L P : Kˣ) : K) • repFn (projAction L P)
        = (lam P : K) • (scOfRep r0 hr0 L P : K) •
            ((lam (projAction L P) : K)⁻¹ • repFn (projAction L P)) := by
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, smul_smul]
          rw [mul_assoc (lam P : K), mul_comm ((lam (projAction L P) : K)⁻¹), ← mul_assoc]
      _ = (lam P : K) • (scOfRep r0 hr0 L P : K) • r0 (projAction L P) := by
          rw [← hlam (projAction L P), inv_smul_smul₀ (Units.ne_zero _)]
      _ = (lam P : K) • L (r0 P) := by rw [scOfRep_spec r0 hr0 L P]
      _ = L ((lam P : K) • r0 P) := (map_smul L (lam P : K) (r0 P)).symm
      _ = L (repFn P) := by rw [hlam P]
  have hprod_lam : (∏ P : ℙ K E, lam (projAction L P)) = ∏ P : ℙ K E, lam P :=
    Fintype.prod_bijective (projAction L) (projAction_bijective L) _ _ (fun _ => rfl)
  calc phiGL L = ∏ P : ℙ K E, scOfRep r0 hr0 L P := by
        unfold phiGL; convert rfl
    _ = (∏ P : ℙ K E, lam P) * (∏ P : ℙ K E, lam (projAction L P))⁻¹ *
          (∏ P : ℙ K E, scOfRep r0 hr0 L P) := by
        rw [hprod_lam, mul_inv_cancel, one_mul]
    _ = ∏ P : ℙ K E, (lam P * (lam (projAction L P))⁻¹ * scOfRep r0 hr0 L P) := by
        simp [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    _ = ∏ P : ℙ K E, scOfRep repFn hrep L P := Finset.prod_congr rfl fun P _ => (hrel P).symm

lemma phiGL_mul {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] (L₁ L₂ : E ≃ₗ[K] E) :
    phiGL (L₁ * L₂) = phiGL L₁ * phiGL L₂ := by
  let _ := Fintype.ofFinite (ℙ K E)
  let r0 : ℙ K E → E := Projectivization.rep
  have hr0 : ∀ P : ℙ K E, ∃ h : r0 P ≠ 0, Projectivization.mk K (r0 P) h = P :=
    fun P => ⟨P.rep_ne_zero, Projectivization.mk_rep P⟩
  have hsc : ∀ P, scOfRep r0 hr0 (L₁ * L₂) P = scOfRep r0 hr0 L₂ P * scOfRep r0 hr0 L₁ (projAction L₂ P) := by
    intro P
    refine (scOfRep_unique r0 hr0 (L₁ * L₂) P _ ?_).symm
    rw [projAction_mul]
    calc ((scOfRep r0 hr0 L₂ P * scOfRep r0 hr0 L₁ (projAction L₂ P) : Kˣ) : K) •
          r0 (projAction L₁ (projAction L₂ P))
        = (scOfRep r0 hr0 L₂ P : K) •
            ((scOfRep r0 hr0 L₁ (projAction L₂ P) : K) • r0 (projAction L₁ (projAction L₂ P))) := by
          simp [smul_smul]
      _ = (scOfRep r0 hr0 L₂ P : K) • L₁ (r0 (projAction L₂ P)) := by rw [scOfRep_spec]
      _ = L₁ ((scOfRep r0 hr0 L₂ P : K) • r0 (projAction L₂ P)) := (map_smul L₁ _ _).symm
      _ = (L₁ * L₂) (r0 P) := by rw [scOfRep_spec]; rfl
  calc phiGL (L₁ * L₂)
      = ∏ P : ℙ K E, (scOfRep r0 hr0 L₂ P * scOfRep r0 hr0 L₁ (projAction L₂ P)) :=
          Finset.prod_congr rfl fun P _ => hsc P
    _ = (∏ P : ℙ K E, scOfRep r0 hr0 L₂ P) * (∏ P : ℙ K E, scOfRep r0 hr0 L₁ (projAction L₂ P)) :=
          Finset.prod_mul_distrib
    _ = phiGL L₂ * phiGL L₁ := by
          congr 1
          exact Fintype.prod_bijective (projAction L₂) (projAction_bijective L₂) _ _ (fun _ => rfl)
    _ = phiGL L₁ * phiGL L₂ := mul_comm _ _

lemma phiGL_one {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] : phiGL (1 : E ≃ₗ[K] E) = 1 := by
  have h := phiGL_mul (1 : E ≃ₗ[K] E) 1
  rw [mul_one] at h
  exact left_eq_mul.1 h

lemma phiGL_pow {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] (L : E ≃ₗ[K] E) : ∀ r : ℕ, phiGL (L ^ r) = phiGL L ^ r
  | 0 => by simp [phiGL_one]
  | r + 1 => by rw [pow_succ, phiGL_mul, phiGL_pow L r, pow_succ]

lemma phiGL_inv {K E : Type*} [Field K] [Finite K] [AddCommGroup E] [Module K E]
    [Finite E] (L : E ≃ₗ[K] E) : phiGL L⁻¹ = (phiGL L)⁻¹ := by
  apply mul_left_cancel (a := phiGL L)
  rw [← phiGL_mul, mul_inv_cancel, phiGL_one, mul_inv_cancel]

private lemma phiGL_elemTransvLin {K : Type} [Field K] [Finite K] (p e a : ℕ)
    [Fact p.Prime] [CharP K p] (hcard : Nat.card K = p ^ e) (he : 1 ≤ e)
    {i j : Fin a} (hij : i ≠ j) (t : K) :
    phiGL (Matrix.SpecialLinearGroup.toLin' (Matrix.SpecialLinearGroup.transvection hij t)) = 1 := by
  classical
  let _ := Fintype.ofFinite K
  let L : (Fin a → K) ≃ₗ[K] (Fin a → K) :=
    Matrix.SpecialLinearGroup.toLin' (Matrix.SpecialLinearGroup.transvection hij t)
  have hLp : L ^ p = 1 := by
    apply linearToPerm_injective K (Fin a → K)
    rw [map_pow, map_one]
    exact elemTransv_pow_char p hij t
  have hpowp : phiGL L ^ p = 1 := by
    rw [← phiGL_pow, hLp, phiGL_one]
  have hpowq : phiGL L ^ (Fintype.card Kˣ) = 1 := pow_card_eq_one
  have hcardU : Fintype.card Kˣ = p ^ e - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, hcard]
  have hcop : Nat.Coprime p (Fintype.card Kˣ) := by
    rw [hcardU]
    have hpe : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hdvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    refine Nat.coprime_of_dvd fun q hq hqp hqd => ?_
    have hq_sub : q ∣ p ^ e - (p ^ e - 1) := Nat.dvd_sub (dvd_trans hqp hdvd) hqd
    rw [Nat.sub_sub_self hpe] at hq_sub
    exact hq.not_dvd_one hq_sub
  have hord : orderOf (phiGL L) ∣ Nat.gcd p (Fintype.card Kˣ) :=
    Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.2 hpowp) (orderOf_dvd_iff_pow_eq_one.2 hpowq)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at hord
  exact orderOf_eq_one_iff.1 hord

lemma phiGL_sl {K : Type} [Field K] [Finite K] {a : ℕ} (ha : 2 ≤ a)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Nat.card K = p ^ e) (he : 1 ≤ e)
    {s : Perm (Fin a → K)} (hs : s ∈ SLV K (Fin a → K)) :
    ∃ L : (Fin a → K) ≃ₗ[K] (Fin a → K), linearToPerm K (Fin a → K) L = s ∧ phiGL L = 1 := by
  rw [SLV_eq_closure_elemTransvections ha] at hs
  induction hs using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, t, rfl⟩ := hx
    exact ⟨Matrix.SpecialLinearGroup.toLin' (Matrix.SpecialLinearGroup.transvection hij t),
      rfl, phiGL_elemTransvLin p e a hcard he hij t⟩
  | one => exact ⟨1, rfl, phiGL_one⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨Lx, rfl, hx⟩ := ihx
    obtain ⟨Ly, rfl, hy⟩ := ihy
    exact ⟨Lx * Ly, map_mul _ _ _, by rw [phiGL_mul, hx, hy, mul_one]⟩
  | inv x _ ihx =>
    obtain ⟨Lx, rfl, hx⟩ := ihx
    exact ⟨Lx⁻¹, map_inv _ _, by rw [phiGL_inv, hx, inv_one]⟩

lemma phiGL_dgLin {K : Type} [Field K] [Finite K] {a : ℕ} (ha : 1 ≤ a) (c : Kˣ) :
    phiGL (dgLin (K := K) (d := a) ⟨0, ha⟩ c) = c := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite Kˣ
  let _ := Fintype.ofFinite (ℙ K (Fin a → K))
  let L := dgLin (K := K) (d := a) ⟨0, ha⟩ c
  let r : ℙ K (Fin a → K) → (Fin a → K) := fun P =>
    if P.rep ⟨0, ha⟩ = 0 then P.rep else (P.rep ⟨0, ha⟩)⁻¹ • P.rep
  have hr : ∀ P, ∃ h : r P ≠ 0, Projectivization.mk K (r P) h = P := by
    intro P
    by_cases h0 : P.rep ⟨0, ha⟩ = 0
    · refine ⟨by simp [r, h0, P.rep_ne_zero], ?_⟩
      simp [r, h0]
    · have hne : (P.rep ⟨0, ha⟩)⁻¹ • P.rep ≠ 0 :=
        smul_ne_zero (inv_ne_zero h0) P.rep_ne_zero
      refine ⟨by simpa [r, h0] using hne, ?_⟩
      simp only [r, h0, ↓reduceIte]
      have hmk_eq : Projectivization.mk K ((P.rep ⟨0, ha⟩)⁻¹ • P.rep) hne =
          Projectivization.mk K P.rep P.rep_ne_zero :=
        (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨(Units.mk0 (P.rep ⟨0, ha⟩) h0)⁻¹, by
          simp [Units.smul_def]⟩
      rw [hmk_eq, Projectivization.mk_rep]
  have hL0 : ∀ v : Fin a → K, L v ⟨0, ha⟩ = (c : K) * v ⟨0, ha⟩ := fun v => by
    simp [L, dgLin_apply]
  have hr0_zero : ∀ P, P.rep ⟨0, ha⟩ = 0 → scOfRep r hr L P = 1 := fun P h0 => by
    refine (scOfRep_unique r hr L P 1 ?_).symm
    have hP_fix : projAction L P = P := by
      have hv : L P.rep = P.rep := by
        ext j
        rw [dgLin_apply]
        split_ifs with hj
        · subst hj; simp [h0]
        · rfl
      show Projectivization.mk K (L P.rep) _ = P
      simp_rw [hv]
      exact Projectivization.mk_rep P
    rw [hP_fix, Units.val_one, one_smul]
    simp only [r, h0, ↓reduceIte]
    ext j
    rw [dgLin_apply]
    split_ifs with hj
    · subst hj; simp [h0]
    · rfl
  have hr0_nz : ∀ P, P.rep ⟨0, ha⟩ ≠ 0 → scOfRep r hr L P = c := fun P h0 => by
    refine (scOfRep_unique r hr L P c ?_).symm
    have hQ0 : (projAction L P).rep ⟨0, ha⟩ ≠ 0 := by
      have hmk := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep (projAction L P))
      obtain ⟨μ, hμ⟩ := hmk
      have h1 := congrFun hμ ⟨0, ha⟩
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hL0] at h1
      intro hz
      rw [hz] at h1
      have h1' : (μ : K) * ((c : K) * P.rep ⟨0, ha⟩) = 0 := h1
      exact mul_ne_zero c.ne_zero h0 ((mul_eq_zero.1 h1').resolve_left μ.ne_zero)
    have hrz1 : r (projAction L P) ⟨0, ha⟩ = 1 := by
      simp only [r, hQ0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hQ0]
    have hrzP : r P ⟨0, ha⟩ = 1 := by
      simp only [r, h0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ h0]
    have hsame : Projectivization.mk K (L (r P)) (fun h => (hr P).1 (L.injective (by simpa using h))) =
        Projectivization.mk K (r (projAction L P)) (hr _).1 := by
      rw [(hr _).2]
      obtain ⟨μ, hμ⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1
        ((hr P).2.trans (Projectivization.mk_rep P).symm)
      conv_rhs => rw [← Projectivization.mk_rep P]
      rw [projAction_mk]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨μ, ?_⟩
      have hμ' : (μ : K) • P.rep = r P := hμ
      change (μ : K) • L P.rep = L (r P)
      rw [← map_smul, hμ']
    obtain ⟨lam0, hlam0⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hsame
    have hc0 := congrFun hlam0 ⟨0, ha⟩
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hrz1, mul_one, hL0, hrzP] at hc0
    have hc0' : (lam0 : K) = (c : K) := hc0
    rw [← hc0']
    exact hlam0
  rw [phiGL_eq_prod_of_rep r hr L]
  let S_nz : Finset (ℙ K (Fin a → K)) := Finset.univ.filter fun P => P.rep ⟨0, ha⟩ ≠ 0
  have hprod : (∏ P : ℙ K (Fin a → K), scOfRep r hr L P) = ∏ P ∈ S_nz, c := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (ℙ K (Fin a → K)))
      (fun P => P.rep ⟨0, ha⟩ ≠ 0)]
    have h2 : (∏ P ∈ Finset.univ.filter (fun P : ℙ K (Fin a → K) => ¬ P.rep ⟨0, ha⟩ ≠ 0),
        scOfRep r hr L P) = 1 := by
      refine Finset.prod_eq_one fun P hP => ?_
      rw [Finset.mem_filter] at hP
      exact hr0_zero P (not_not.1 hP.2)
    rw [h2, mul_one]
    exact Finset.prod_congr rfl fun P hP => hr0_nz P (Finset.mem_filter.1 hP).2
  rw [hprod, Finset.prod_const]
  let eAff : (Fin (a - 1) → K) ≃ S_nz :=
    { toFun := fun v =>
        let w : Fin a → K := fun j => if hj : j.1 = 0 then 1 else v ⟨j.1 - 1, by omega⟩
        have hw0 : w ≠ 0 := fun h => by have := congrFun h ⟨0, ha⟩; simp [w] at this
        let P := Projectivization.mk K w hw0
        ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h0 => by
          obtain ⟨μ, hμ⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 (Projectivization.mk_rep P)
          have h0' := congrFun hμ ⟨0, ha⟩
          simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, h0, w, ↓reduceDIte, mul_one] at h0'
          exact μ.ne_zero h0'⟩⟩
      invFun := fun P j => (P.1.rep ⟨0, ha⟩)⁻¹ * P.1.rep ⟨j.1 + 1, by omega⟩
      left_inv := fun v => by
        ext j
        let w : Fin a → K := fun i => if hi : i.1 = 0 then 1 else v ⟨i.1 - 1, by omega⟩
        have hw0 : w ≠ 0 := fun h => by have := congrFun h ⟨0, ha⟩; simp [w] at this
        let P : ℙ K (Fin a → K) := Projectivization.mk K w hw0
        obtain ⟨μ, hμ⟩ := (Projectivization.mk_eq_mk_iff K P.rep w P.rep_ne_zero hw0).1
          (Projectivization.mk_rep P)
        have h0 := congrFun hμ ⟨0, ha⟩
        have hj := congrFun hμ ⟨j.1 + 1, by omega⟩
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, w, ↓reduceDIte, mul_one] at h0 hj
        have hμ0 : (μ : K) ≠ 0 := μ.ne_zero
        have hj' : (μ : K) * v j = P.rep ⟨j.1 + 1, by omega⟩ := by
          simpa using hj
        change (P.rep ⟨0, ha⟩)⁻¹ * P.rep ⟨j.1 + 1, by omega⟩ = v j
        rw [← h0, ← hj']
        field_simp [hμ0]
      right_inv := fun P => by
        have hP0 : P.1.rep ⟨0, ha⟩ ≠ 0 := (Finset.mem_filter.1 P.2).2
        ext1
        dsimp only
        conv_rhs => rw [← Projectivization.mk_rep P.1]
        refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨(Units.mk0 (P.1.rep ⟨0, ha⟩) hP0)⁻¹, ?_⟩
        ext j
        simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        split_ifs with hj
        · have hj0 : j = ⟨0, ha⟩ := Fin.ext hj
          subst hj0; simp [inv_mul_cancel₀ hP0]
        · have hj1 : (⟨(j.1 - 1) + 1, by have := j.2; omega⟩ : Fin a) = j :=
            Fin.ext (by dsimp only; omega)
          rw [hj1] }
  have hcardS : S_nz.card = Fintype.card K ^ (a - 1) := by
    rw [← Fintype.card_coe, ← Fintype.card_congr eAff, Fintype.card_fun, Fintype.card_fin]
  rw [hcardS]
  let q := Fintype.card K
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hdvd : (q - 1) ∣ q ^ (a - 1) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow q 1 (a - 1)
    simpa [one_pow] using this
  obtain ⟨m, hm⟩ := hdvd
  have hqpow : 1 ≤ q ^ (a - 1) := Nat.one_le_pow _ _ hq1
  have hsplit : q ^ (a - 1) = (q - 1) * m + 1 := by omega
  have hqU : q - 1 = Fintype.card Kˣ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card]
  rw [hsplit, pow_succ, pow_mul, hqU, pow_card_eq_one, one_pow, one_mul]

/-- `phiGL` coincides with `LinearEquiv.det` on `GL_a(K)` for finite fields `K` and `a ≥ 2`. -/
lemma phiGL_eq_det {K : Type} [Field K] [Finite K] {a : ℕ} (ha : 2 ≤ a)
    (p e : ℕ) [Fact p.Prime] [CharP K p] (hcard : Nat.card K = p ^ e) (he : 1 ≤ e)
    (L : (Fin a → K) ≃ₗ[K] (Fin a → K)) :
    phiGL L = LinearEquiv.det L := by
  have ha1 : 1 ≤ a := by omega
  let d := LinearEquiv.det L
  let S : (Fin a → K) ≃ₗ[K] (Fin a → K) := (dgLin (K := K) (d := a) ⟨0, ha1⟩ d)⁻¹ * L
  have hS_sl : linearToPerm K (Fin a → K) S ∈ SLV K (Fin a → K) :=
    ⟨S, by rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, det_dgLin]; simp [d], rfl⟩
  obtain ⟨S', hS'_eq, hS'_phi⟩ := phiGL_sl ha p e hcard he hS_sl
  have hSS' : S = S' := linearToPerm_injective K (Fin a → K) hS'_eq.symm
  have hLfac : L = dgLin (K := K) (d := a) ⟨0, ha1⟩ d * S := by simp [S]
  conv_lhs => rw [hLfac]
  rw [phiGL_mul, phiGL_dgLin ha1 d, hSS', hS'_phi, mul_one]

/-- Homomorphism `Kˣ →* ℂˣ` sending a generator `primU` of `Kˣ` to a `(q - 1)`-th root `ζ`. -/
def chiZeta {K : Type} [Field K] [Finite K] (primU : Kˣ)
    (hprim : Subgroup.zpowers primU = ⊤) (ζ : ℂ) (hζ0 : ζ ≠ 0)
    (hζ : ζ ^ (Nat.card Kˣ) = 1) : Kˣ →* ℂˣ :=
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite Kˣ
  let ζU : ℂˣ := Units.mk0 ζ hζ0
  let logU : Kˣ → ℤ := fun u => Classical.choose (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top u))
  have hlog : ∀ u : Kˣ, primU ^ logU u = u := fun u =>
    Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top u))
  have hord : orderOf primU = Nat.card Kˣ :=
    orderOf_eq_card_of_forall_mem_zpowers fun u => hprim ▸ Subgroup.mem_top u
  have hζU : ζU ^ Nat.card Kˣ = 1 := Units.ext (by simpa [ζU] using hζ)
  have hwell : ∀ k₁ k₂ : ℤ, primU ^ k₁ = primU ^ k₂ → ζU ^ k₁ = ζU ^ k₂ := fun k₁ k₂ h => by
    have hdiff : primU ^ (k₁ - k₂) = 1 := by rw [_root_.zpow_sub, h, mul_inv_cancel]
    have hdvd : (Nat.card Kˣ : ℤ) ∣ k₁ - k₂ := by
      rw [← hord]
      exact orderOf_dvd_iff_zpow_eq_one.2 hdiff
    obtain ⟨m, hm⟩ := hdvd
    have h1 : k₁ = k₂ + (Nat.card Kˣ : ℤ) * m := by omega
    rw [h1, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, hζU, _root_.one_zpow, mul_one]
  { toFun := fun u => ζU ^ logU u
    map_one' := hwell (logU 1) 0 (by rw [hlog 1, zpow_zero])
    map_mul' := fun u v => by
      have hm := hwell (logU (u * v)) (logU u + logU v) (by rw [_root_.zpow_add, hlog, hlog, hlog])
      simpa [_root_.zpow_add] using hm }

lemma chiZeta_apply_pow {K : Type} [Field K] [Finite K] (primU : Kˣ)
    (hprim : Subgroup.zpowers primU = ⊤) (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ζ ^ (Nat.card Kˣ) = 1)
    (r : ℕ) :
    ((chiZeta primU hprim ζ hζ0 hζ (primU ^ r) : ℂˣ) : ℂ) = ζ ^ r := by
  let ζU : ℂˣ := Units.mk0 ζ hζ0
  have hord : orderOf primU = Nat.card Kˣ :=
    orderOf_eq_card_of_forall_mem_zpowers fun u => hprim ▸ Subgroup.mem_top u
  have hζU : ζU ^ Nat.card Kˣ = 1 := Units.ext (by simpa [ζU] using hζ)
  let logU := Classical.choose (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top (primU ^ r)))
  have hlog : primU ^ logU = primU ^ (r : ℤ) := by
    simpa [zpow_natCast] using
      Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top (primU ^ r)))
  have hdiff : primU ^ (logU - (r : ℤ)) = 1 := by rw [_root_.zpow_sub, hlog, mul_inv_cancel]
  have hdvd : (Nat.card Kˣ : ℤ) ∣ logU - (r : ℤ) := by
    rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.2 hdiff
  obtain ⟨m, hm⟩ := hdvd
  have hl : logU = (r : ℤ) + (Nat.card Kˣ : ℤ) * m := by omega
  change (ζU ^ logU : ℂˣ).val = ζ ^ r
  rw [hl, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, zpow_natCast, hζU, _root_.one_zpow,
    mul_one]
  simp [ζU]

lemma chiZeta_ne_one_of_ne_one {K : Type} [Field K] [Finite K] (primU : Kˣ)
    (hprim : Subgroup.zpowers primU = ⊤) (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζ : ζ ^ (Nat.card Kˣ) = 1)
    (hζ_prim : IsPrimitiveRoot ζ (Nat.card Kˣ)) {u : Kˣ} (hu : u ≠ 1) :
    ((chiZeta primU hprim ζ hζ0 hζ u : ℂˣ) : ℂ) ≠ 1 := by
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite Kˣ
  let logU := Classical.choose (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top u))
  have hlog : primU ^ logU = u :=
    Classical.choose_spec (Subgroup.mem_zpowers_iff.1 (hprim ▸ Subgroup.mem_top u))
  intro heq
  change ((Units.mk0 ζ hζ0 ^ logU : ℂˣ) : ℂ) = 1 at heq
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] at heq
  have hord : orderOf primU = Nat.card Kˣ :=
    orderOf_eq_card_of_forall_mem_zpowers fun x => hprim ▸ Subgroup.mem_top x
  have hdvd : (Nat.card Kˣ : ℤ) ∣ logU :=
    (hζ_prim.zpow_eq_one_iff_dvd logU).1 heq
  rw [← hord] at hdvd
  have hu1 : primU ^ logU = 1 := orderOf_dvd_iff_zpow_eq_one.1 hdvd
  rw [hlog] at hu1
  exact hu hu1

end ClassicalModel

end GaloisGroups.E2E.Primitive.ComplexA4Bridge

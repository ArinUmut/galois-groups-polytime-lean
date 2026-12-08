/-
Copyright (c) 2026 GaloisGroups Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomO6MinusBlock

/-!
# Orthogonal Involution `g₀` and Block Schur Symmetry (`r₁₂ = r₂₁`) for `O⁻_6(2^f)`

Defines the linear orthogonal involution `g₀(a, b, u') = (a + b + B'(u', w*), b, u' + b • w*)`,
its induced permutations `o6mPiS` on `S` and `o6mPiN` on `N₁`, verifies invariance of `adjSMat`,
`eThetaCMat`, `ksnTransvAct`, `phi0Vec`, `liftVS`, and `liftWTheta`, and deduces `r₁₂ = r₂₁` via
`o6m_g0_schur_symmetry`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Matrix ComplexOrder
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups GaloisGroups.E2E.Primitive.OuterShared

section Helpers

lemma o6m_sq_eq_zero {F : Type*} [Field F] {x : F} (h : x ^ 2 = 0) : x = 0 :=
  mul_self_eq_zero.1 (by simpa [sq] using h)

lemma o6m_B_zero_left {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) (v : V) : qs.B 0 v = 0 := by
  rw [← zero_smul F v, qs.B_smul_left, zero_mul]

lemma o6m_Q_zero {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (qs : Char2QuadSpace F V) : qs.Q 0 = 0 := by
  simpa using qs.Q_smul 0 0

lemma o6m_dot_mulVec_comm {m n : ℕ} (u : Fin m → ℂ) (M : Matrix (Fin m) (Fin n) ℂ)
    (v : Fin n → ℂ) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma o6m_eTheta_row_sum_zero {inp' : Orth2fGeomInput} (hv' : ValidOrth2fQuad inp')
    [instF' : Field (F2qCarrier inp'.ops)] (hF' : instF' = F2qOps.toField inp'.ops hv'.hops)
    [CharP (F2qCarrier inp'.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp'.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp'.q + 1)))) = 0)
    {y' : Fin (enumN1Vecs inp'.ops inp'.qMat).length → ℂ}
    (hy' : y' ∈ LinearMap.range (eThetaCMat inp' α).toLin') :
    ∑ w' : Fin (enumN1Vecs inp'.ops inp'.qMat).length, y' w' = 0 := by
  obtain ⟨u', rfl⟩ := hy'
  change ∑ w', (eThetaCMat inp' α *ᵥ u') w' = 0
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w₀' _ => ?_
  rw [← Finset.sum_mul]
  have hsymm : ∀ w', eThetaCMat inp' α w' w₀' = eThetaCMat inp' α w₀' w' := fun w' => by
    have hs := congrFun (congrFun (eThetaCMat_symm hv' hp₀ hα) w₀') w'
    simpa [Matrix.transpose_apply] using hs
  simp_rw [hsymm, eThetaCMat_row_sum hv' hF' hp₀ hα w₀', zero_mul]

end Helpers

section G0Involution

noncomputable def o6mSqEquiv (F : Type*) [Field F] [CharP F 2] [Finite F] : F ≃ F :=
  Equiv.ofBijective (fun x : F => x ^ 2) ((Finite.injective_iff_bijective).1 fun x y hxy => by
    have h2 : (2 : F) = 0 := by rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    have h0 : (x + y) ^ 2 = 0 := by
      calc (x + y) ^ 2 = x ^ 2 + (2 : F) * x * y + y ^ 2 := by ring
        _ = x ^ 2 + 0 * x * y + y ^ 2 := by rw [h2]
        _ = y ^ 2 + y ^ 2 := by rw [hxy]; ring
        _ = 0 := CharTwo.add_self_eq_zero _
    have hxy0 : x + y = 0 := o6m_sq_eq_zero h0
    calc x = (x + y) + y := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = y := by rw [hxy0, zero_add])

lemma o6mSqEquiv_apply {F : Type*} [Field F] [CharP F 2] [Finite F] (x : F) :
    o6mSqEquiv F x = x ^ 2 := rfl

lemma o6mSqEquiv_symm_sq {F : Type*} [Field F] [CharP F 2] [Finite F] (c : F) :
    ((o6mSqEquiv F).symm c) ^ 2 = c :=
  (o6mSqEquiv F).apply_symm_apply c

lemma o6mSqEquiv_symm_eq_zero_iff {F : Type*} [Field F] [CharP F 2] [Finite F] (c : F) :
    (o6mSqEquiv F).symm c = 0 ↔ c = 0 := by
  constructor
  · intro h; rw [← o6mSqEquiv_symm_sq c, h]; simp
  · intro h; subst h; apply (o6mSqEquiv F).injective; simp [o6mSqEquiv_apply]

/-- Linear orthogonal involution `g₀(a, b, u') = (a + b + B'(u', w*), b, u' + b • w*)`
for `w* ∈ V'` with `Q'(w*) = 1`. -/
noncomputable def o6mG0Lin {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (Fin (2 * inp.m₀) → F2qCarrier inp.ops) →ₗ[F2qCarrier inp.ops]
      (Fin (2 * inp.m₀) → F2qCarrier inp.ops) :=
  let F := F2qCarrier inp.ops
  let V' := Fin (2 * (inp.m₀ - 1)) → F
  let raw : (F × F × V') →ₗ[F] (F × F × V') :=
    { toFun := fun p => (p.1 + p.2.1 + d.qs'.B p.2.2 wStar, p.2.1, p.2.2 + p.2.1 • wStar)
      map_add' := fun p₁ p₂ => by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · change (p₁.1 + p₂.1) + (p₁.2.1 + p₂.2.1) + d.qs'.B (p₁.2.2 + p₂.2.2) wStar =
            (p₁.1 + p₁.2.1 + d.qs'.B p₁.2.2 wStar) + (p₂.1 + p₂.2.1 + d.qs'.B p₂.2.2 wStar)
          rw [d.qs'.B_add_left]; ring
        · change p₁.2.2 + p₂.2.2 + (p₁.2.1 + p₂.2.1) • wStar =
            (p₁.2.2 + p₁.2.1 • wStar) + (p₂.2.2 + p₂.2.1 • wStar)
          rw [add_smul]; abel
      map_smul' := fun c p => by
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · change c * p.1 + c * p.2.1 + d.qs'.B (c • p.2.2) wStar =
            c * (p.1 + p.2.1 + d.qs'.B p.2.2 wStar)
          rw [d.qs'.B_smul_left]; ring
        · change c • p.2.2 + (c * p.2.1) • wStar = c • (p.2.2 + p.2.1 • wStar)
          rw [smul_add, smul_smul] }
  d.hypSplit.symm.toLinearMap.comp (raw.comp d.hypSplit.toLinearMap)

lemma o6mG0Lin_hypUnsplit {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
    (a b : F2qCarrier inp.ops) (u' : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    o6mG0Lin d wStar (d.hypUnsplit (a, b, u')) =
      d.hypUnsplit (a + b + d.qs'.B u' wStar, b, u' + b • wStar) := by
  have hsp : d.hypSplit (d.hypUnsplit (a, b, u')) = (a, b, u') :=
    d.hypSplit.apply_symm_apply (a, b, u')
  dsimp only [o6mG0Lin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change d.hypSplit.symm
      ((d.hypSplit (d.hypUnsplit (a, b, u'))).1 + (d.hypSplit (d.hypUnsplit (a, b, u'))).2.1 +
        d.qs'.B (d.hypSplit (d.hypUnsplit (a, b, u'))).2.2 wStar,
       (d.hypSplit (d.hypUnsplit (a, b, u'))).2.1,
       (d.hypSplit (d.hypUnsplit (a, b, u'))).2.2 +
        (d.hypSplit (d.hypUnsplit (a, b, u'))).2.1 • wStar) =
    d.hypSplit.symm (a + b + d.qs'.B u' wStar, b, u' + b • wStar)
  rw [hsp]

lemma o6mG0Lin_invol {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
    (v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) :
    o6mG0Lin d wStar (o6mG0Lin d wStar v) = v := by
  obtain ⟨⟨a, b, u'⟩, rfl⟩ := d.hypSplit.symm.surjective v
  change o6mG0Lin d wStar (o6mG0Lin d wStar (d.hypUnsplit (a, b, u'))) = d.hypUnsplit (a, b, u')
  rw [o6mG0Lin_hypUnsplit, o6mG0Lin_hypUnsplit]
  congr 1
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · rw [d.qs'.B_add_left, d.qs'.B_smul_left, d.qs'.B_self, mul_zero, add_zero]
    calc a + b + d.qs'.B u' wStar + b + d.qs'.B u' wStar
        = a + (b + b) + (d.qs'.B u' wStar + d.qs'.B u' wStar) := by ring
      _ = a := by simp only [CharTwo.add_self_eq_zero, add_zero]
  · ext k; simp [add_assoc, CharTwo.add_self_eq_zero]

lemma o6mG0Lin_Q {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) :
    d.qs.Q (o6mG0Lin d wStar v) = d.qs.Q v := by
  obtain ⟨⟨a, b, u'⟩, rfl⟩ := d.hypSplit.symm.surjective v
  change d.qs.Q (o6mG0Lin d wStar (d.hypUnsplit (a, b, u'))) = d.qs.Q (d.hypUnsplit (a, b, u'))
  rw [o6mG0Lin_hypUnsplit, d.hypUnsplit_Q, d.hypUnsplit_Q, d.qs'.polar, d.qs'.Q_smul, hw,
    d.qs'.B_smul_right]
  calc (a + b + d.qs'.B u' wStar) * b + (d.qs'.Q u' + b ^ 2 * 1 + b * d.qs'.B u' wStar)
      = a * b + d.qs'.Q u' + (b ^ 2 + b ^ 2) + (b * d.qs'.B u' wStar + b * d.qs'.B u' wStar) := by
          ring
    _ = a * b + d.qs'.Q u' := by simp only [CharTwo.add_self_eq_zero, add_zero]

lemma o6mG0Lin_B {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v₁ v₂ : Fin (2 * inp.m₀) → F2qCarrier inp.ops) :
    d.qs.B (o6mG0Lin d wStar v₁) (o6mG0Lin d wStar v₂) = d.qs.B v₁ v₂ := by
  have hB : ∀ x y, d.qs.B x y = d.qs.Q (x + y) + d.qs.Q x + d.qs.Q y := fun x y => by
    rw [d.qs.polar]
    have h2 : (2 : F2qCarrier inp.ops) = 0 := by
      rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    ring_nf; rw [h2]; ring
  rw [hB, hB, ← map_add, o6mG0Lin_Q d hw, o6mG0Lin_Q d hw, o6mG0Lin_Q d hw]

lemma o6mG0Lin_ne_zero {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)
    {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops} (hv0 : v ≠ 0) :
    o6mG0Lin d wStar v ≠ 0 := fun h => hv0 (by rw [← o6mG0Lin_invol d wStar v, h, map_zero])

lemma o6mG0Lin_e1 {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    (wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    o6mG0Lin d wStar d.e₁ = d.e₁ := by
  have he1 : d.e₁ = d.hypUnsplit (1, 0, 0) := by
    simp [HypSplitData.hypUnsplit, one_smul, zero_smul, add_zero, map_zero]
  rw [he1, o6mG0Lin_hypUnsplit, o6m_B_zero_left, add_zero, add_zero, zero_smul, add_zero]

noncomputable def o6mPiS {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1) :
    Fin inp.sReps.length ≃ Fin inp.sReps.length :=
  let g : Fin inp.sReps.length → Fin inp.sReps.length := fun s =>
    (sRepOfVec hv hF (o6mG0Lin d wStar (sVecAt inp s))
      (o6mG0Lin_ne_zero d wStar (sVecAt_ne_zero hv hF s))
      (by change d.qs.Q (o6mG0Lin d wStar (sVecAt inp s)) = 0
          rw [o6mG0Lin_Q d hw, sVecAt_Q hv hF s])).1
  have hg_prop : ∀ s, ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
      sVecAt inp (g s) = c • o6mG0Lin d wStar (sVecAt inp s) := fun s =>
    (sRepOfVec hv hF (o6mG0Lin d wStar (sVecAt inp s))
      (o6mG0Lin_ne_zero d wStar (sVecAt_ne_zero hv hF s))
      (by change d.qs.Q (o6mG0Lin d wStar (sVecAt inp s)) = 0
          rw [o6mG0Lin_Q d hw, sVecAt_Q hv hF s])).2
  have hg_invol : Function.Involutive g := fun s => by
    rcases hg_prop s with ⟨c₁, hc₁, h1⟩
    rcases hg_prop (g s) with ⟨c₂, hc₂, h2⟩
    have hvec : sVecAt inp (g (g s)) = (c₂ * c₁) • sVecAt inp s := by
      rw [h2, h1, map_smul, o6mG0Lin_invol, smul_smul]
    exact sVecAt_prop_inj hv hF (mul_ne_zero hc₂ hc₁) hvec
  hg_invol.toPerm

lemma o6mPiS_prop {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (s : Fin inp.sReps.length) :
    ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
      sVecAt inp (o6mPiS d hw s) = c • o6mG0Lin d wStar (sVecAt inp s) :=
  (sRepOfVec hv hF (o6mG0Lin d wStar (sVecAt inp s))
    (o6mG0Lin_ne_zero d wStar (sVecAt_ne_zero hv hF s))
    (by change d.qs.Q (o6mG0Lin d wStar (sVecAt inp s)) = 0
        rw [o6mG0Lin_Q d hw, sVecAt_Q hv hF s])).2

lemma o6mPiS_invol {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (s : Fin inp.sReps.length) :
    o6mPiS d hw (o6mPiS d hw s) = s :=
  (o6mPiS d hw).symm_apply_apply s

lemma o6mPiS_symm_eq {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1) :
    (o6mPiS d hw).symm = o6mPiS d hw :=
  Equiv.ext fun s => (o6mPiS d hw).symm_apply_eq.2 (o6mPiS_invol d hw s).symm

noncomputable def o6mPiN {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1) :
    Fin (enumN1Vecs inp.ops inp.qMat).length ≃ Fin (enumN1Vecs inp.ops inp.qMat).length :=
  let g : Fin (enumN1Vecs inp.ops inp.qMat).length →
      Fin (enumN1Vecs inp.ops inp.qMat).length := fun w =>
    (n1Equiv hv hF).symm ⟨o6mG0Lin d wStar (n1VecAt inp w),
      by change d.qs.Q (o6mG0Lin d wStar (n1VecAt inp w)) = 1
         rw [o6mG0Lin_Q d hw]; exact (n1Equiv hv hF w).2⟩
  have hg_vec : ∀ w, n1VecAt inp (g w) = o6mG0Lin d wStar (n1VecAt inp w) := fun w =>
    congrArg Subtype.val ((n1Equiv hv hF).apply_symm_apply _)
  have hg_invol : Function.Involutive g := fun w =>
    (n1Equiv hv hF).injective (Subtype.ext (by
      change n1VecAt inp (g (g w)) = n1VecAt inp w
      rw [hg_vec, hg_vec, o6mG0Lin_invol]))
  hg_invol.toPerm

lemma o6mPiN_vec {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    n1VecAt inp (o6mPiN d hw w) = o6mG0Lin d wStar (n1VecAt inp w) :=
  congrArg Subtype.val ((n1Equiv hv hF).apply_symm_apply
    ⟨o6mG0Lin d wStar (n1VecAt inp w),
      by change d.qs.Q (o6mG0Lin d wStar (n1VecAt inp w)) = 1
         rw [o6mG0Lin_Q d hw]; exact (n1Equiv hv hF w).2⟩)

lemma o6mPiN_invol {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    o6mPiN d hw (o6mPiN d hw w) = w :=
  (o6mPiN d hw).symm_apply_apply w

lemma o6mPiS_e1 {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1) :
    o6mPiS d hw ⟨d.ie, d.hie⟩ = ⟨d.ie, d.hie⟩ := by
  rcases o6mPiS_prop d hw ⟨d.ie, d.hie⟩ with ⟨c, hc, hvec⟩
  have he1 : sVecAt inp ⟨d.ie, d.hie⟩ = d.e₁ := rfl
  rw [he1, o6mG0Lin_e1] at hvec
  exact sVecAt_prop_inj hv hF hc hvec

lemma o6mPiS_v1_eq_v2 {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1) :
    o6mPiS d hw (d.sOutPoint 0) = d.sOutPoint wStar := by
  rcases d.sOutPoint_prop 0 with ⟨c₁, hc₁, hv1⟩
  rcases d.sOutPoint_prop wStar with ⟨c₂, hc₂, hv2⟩
  rcases o6mPiS_prop d hw (d.sOutPoint 0) with ⟨c₃, hc₃, hpi⟩
  have hQ0 : d.qs'.Q (0 : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) = 0 := o6m_Q_zero d.qs'
  rw [hv1, map_smul, hQ0, o6mG0Lin_hypUnsplit, zero_add, o6m_B_zero_left, add_zero,
    zero_add, one_smul, smul_smul] at hpi
  have hrel : sVecAt inp (o6mPiS d hw (d.sOutPoint 0)) =
      ((c₃ * c₁) * c₂⁻¹) • sVecAt inp (d.sOutPoint wStar) := by
    rw [hpi, hv2, hw, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
  exact sVecAt_prop_inj hv hF (mul_ne_zero (mul_ne_zero hc₃ hc₁) (inv_ne_zero hc₂)) hrel

lemma o6mPiS_sOutPred {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (s : Fin inp.sReps.length) :
    d.sOutPred (o6mPiS d hw s) ↔ d.sOutPred s := by
  rcases o6mPiS_prop d hw s with ⟨c, hc, hvec⟩
  rw [HypSplitData.sOutPred, hvec, d.qs.B_smul_right, ← o6mG0Lin_e1 d wStar, o6mG0Lin_B d hw]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]),
    fun h h0 => h ((mul_eq_zero.1 h0).resolve_left hc)⟩

lemma o6mPiS_cone {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    o6mPiS d hw (d.sConePoint hm3 c s') =
      d.sConePoint hm3 (c + d.qs'.B (d.sVecAt' s') wStar) s' := by
  rcases d.sConePoint_prop hm3 c s' with ⟨c₁, hc₁, h1⟩
  rcases d.sConePoint_prop hm3 (c + d.qs'.B (d.sVecAt' s') wStar) s' with ⟨c₂, hc₂, h2⟩
  rcases o6mPiS_prop d hw (d.sConePoint hm3 c s') with ⟨c₃, hc₃, hpi⟩
  rw [h1, map_smul, o6mG0Lin_hypUnsplit, add_zero, zero_smul, add_zero, smul_smul] at hpi
  have hrel : sVecAt inp (o6mPiS d hw (d.sConePoint hm3 c s')) =
      ((c₃ * c₁) * c₂⁻¹) • sVecAt inp (d.sConePoint hm3 (c + d.qs'.B (d.sVecAt' s') wStar) s') := by
    rw [hpi, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂, mul_one]
  exact sVecAt_prop_inj hv hF (mul_ne_zero (mul_ne_zero hc₃ hc₁) (inv_ne_zero hc₂)) hrel

lemma o6mPiN_perp {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    o6mPiN d hw (d.n1PerpVec hm3 a w') =
      d.n1PerpVec hm3 (a + d.qs'.B (d.n1VecAt' w') wStar) w' := by
  apply (n1Equiv hv hF).injective
  apply Subtype.ext
  change n1VecAt inp (o6mPiN d hw (d.n1PerpVec hm3 a w')) =
    n1VecAt inp (d.n1PerpVec hm3 (a + d.qs'.B (d.n1VecAt' w') wStar) w')
  rw [o6mPiN_vec, d.n1PerpVec_vec, o6mG0Lin_hypUnsplit, add_zero, zero_smul, add_zero,
    d.n1PerpVec_vec]

lemma o6m_ksnTransvAct_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) (s : Fin inp.sReps.length) :
    HypSplitData.ksnTransvAct inp (o6mPiN d hw w) (o6mPiS d hw s) =
      o6mPiS d hw (HypSplitData.ksnTransvAct inp w s) := by
  have hstep : ∀ (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) (s₀ : Fin inp.sReps.length),
      ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
        sVecAt inp (HypSplitData.ksnTransvAct inp w₀ s₀) =
          c • (sVecAt inp s₀ + d.qs.B (sVecAt inp s₀) (n1VecAt inp w₀) • n1VecAt inp w₀) :=
    fun w₀ s₀ => by
      obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv.hops hF _ _).1 (hv.transvAct_proj w₀ s₀)
      have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
      have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀] = inp.ops.one :=
        (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w₀.2)
      have htw := transvF2q_eq hv.hops hF (enumN1Vecs inp.ops inp.qMat)[w₀] inp.sReps[s₀] hwQ1
      have hwQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (n1VecAt inp w₀) = 1 :=
        (n1Equiv hv.toValidOrth2fQuad hF w₀).2
      have htw_apply := (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv_apply
        (n1VecAt inp w₀) hwQ (sVecAt inp s₀)
      refine ⟨c, hc, ?_⟩
      change (fun i => (⟨inp.sReps[HypSplitData.ksnTransvAct inp w₀ s₀] i⟩ : F2qCarrier inp.ops)) = _
      have hvec' : (fun i => (⟨inp.sReps[HypSplitData.ksnTransvAct inp w₀ s₀] i⟩ :
          F2qCarrier inp.ops)) =
          c • (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀]
            inp.sReps[s₀] i⟩ : F2qCarrier inp.ops)) := by
        convert hvec using 1
        rfl
      change (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀]
        inp.sReps[s₀] i⟩ : F2qCarrier inp.ops)) = _ at htw
      exact hvec'.trans (by rw [htw]; exact congrArg (c • ·) htw_apply)
  obtain ⟨c₁, hc₁, h1⟩ := hstep (o6mPiN d hw w) (o6mPiS d hw s)
  obtain ⟨c₂, hc₂, h2⟩ := hstep w s
  obtain ⟨cs, hcs, hs⟩ := o6mPiS_prop d hw s
  obtain ⟨cr, hcr, hr⟩ := o6mPiS_prop d hw (HypSplitData.ksnTransvAct inp w s)
  have hB : d.qs.B (sVecAt inp (o6mPiS d hw s)) (n1VecAt inp (o6mPiN d hw w)) =
      cs * d.qs.B (sVecAt inp s) (n1VecAt inp w) := by
    rw [hs, o6mPiN_vec, d.qs.B_smul_left, o6mG0Lin_B d hw]
  have hL : sVecAt inp (HypSplitData.ksnTransvAct inp (o6mPiN d hw w) (o6mPiS d hw s)) =
      (c₁ * cs) • o6mG0Lin d wStar
        (sVecAt inp s + d.qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w) := by
    rw [h1, hB, hs, o6mPiN_vec, map_add, map_smul, smul_add, smul_smul, smul_smul,
      ← mul_assoc c₁ cs _, ← smul_smul (c₁ * cs) _ _, ← smul_add]
  have hR : sVecAt inp (o6mPiS d hw (HypSplitData.ksnTransvAct inp w s)) =
      (cr * c₂) • o6mG0Lin d wStar
        (sVecAt inp s + d.qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w) := by
    rw [hr, h2, map_smul, smul_smul]
  have hrel : sVecAt inp (HypSplitData.ksnTransvAct inp (o6mPiN d hw w) (o6mPiS d hw s)) =
      ((c₁ * cs) * (cr * c₂)⁻¹) •
        sVecAt inp (o6mPiS d hw (HypSplitData.ksnTransvAct inp w s)) := by
    rw [hL, hR, smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hcr hc₂), mul_one]
  exact sVecAt_prop_inj hv.toValidOrth2fQuad hF
    (mul_ne_zero (mul_ne_zero hc₁ hcs) (inv_ne_zero (mul_ne_zero hcr hc₂))) hrel

lemma o6m_adjSMat_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (s₁ s₂ : Fin inp.sReps.length) :
    adjSMat inp (o6mPiS d hw s₁) (o6mPiS d hw s₂) = adjSMat inp s₁ s₂ := by
  rw [adjSMat, Matrix.of_apply, Matrix.of_apply, buildAdjSInt_entry, buildAdjSInt_entry]
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hB_iff : ∀ a b : Fin inp.sReps.length,
      evalPolarF2q inp.ops inp.qMat inp.sReps[a] inp.sReps[b] = inp.ops.zero ↔
        d.qs.B (sVecAt inp a) (sVecAt inp b) = 0 := fun a b => by
    constructor
    · intro h
      change (⟨evalPolarF2q inp.ops inp.qMat inp.sReps[a] inp.sReps[b]⟩ : F2qCarrier inp.ops) = 0
      rw [h, hz]
    · intro h
      have h1 := congrArg F2qCarrier.val h
      change evalPolarF2q inp.ops inp.qMat inp.sReps[a] inp.sReps[b] = (0 : F2qCarrier inp.ops).val at h1
      rwa [hz] at h1
  rcases o6mPiS_prop d hw s₁ with ⟨c₁, hc₁, h1⟩
  rcases o6mPiS_prop d hw s₂ with ⟨c₂, hc₂, h2⟩
  have hB_eq : d.qs.B (sVecAt inp (o6mPiS d hw s₁)) (sVecAt inp (o6mPiS d hw s₂)) = 0 ↔
      d.qs.B (sVecAt inp s₁) (sVecAt inp s₂) = 0 := by
    rw [h1, h2, d.qs.B_smul_left, d.qs.B_smul_right, o6mG0Lin_B d hw]
    exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hc₁)).resolve_left hc₂,
      fun h => by rw [h, mul_zero, mul_zero]⟩
  have hne_eq : o6mPiS d hw s₁ ≠ o6mPiS d hw s₂ ↔ s₁ ≠ s₂ :=
    ⟨fun h heq => h (congrArg _ heq), fun h heq => h ((o6mPiS d hw).injective heq)⟩
  simp only [hB_iff, hB_eq, hne_eq]

lemma o6m_eThetaCMat_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₁ w₂ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    eThetaCMat inp α (o6mPiN d hw w₁) (o6mPiN d hw w₂) = eThetaCMat inp α w₁ w₂ := by
  rw [buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα,
    buildEThetaInt_entry_eq hv.toValidOrth2fQuad hF hp₀ hα]
  have hne_eq : o6mPiN d hw w₁ = o6mPiN d hw w₂ ↔ w₁ = w₂ := (o6mPiN d hw).injective.eq_iff
  have hB : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B
      (n1VecAt inp (o6mPiN d hw w₁)) (n1VecAt inp (o6mPiN d hw w₂)) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp w₁) (n1VecAt inp w₂) := by
    change d.qs.B (n1VecAt inp (o6mPiN d hw w₁)) (n1VecAt inp (o6mPiN d hw w₂)) =
      d.qs.B (n1VecAt inp w₁) (n1VecAt inp w₂)
    rw [o6mPiN_vec, o6mPiN_vec, o6mG0Lin_B d hw]
  simp only [hne_eq, hB]

lemma o6m_phi0Vec_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (s : Fin inp.sReps.length) :
    phi0Vec hv hF d (o6mPiS d hw s) = phi0Vec hv hF d s := by
  have he1 : o6mPiS d hw s = ⟨d.ie, d.hie⟩ ↔ s = ⟨d.ie, d.hie⟩ := by
    calc o6mPiS d hw s = ⟨d.ie, d.hie⟩
        ↔ o6mPiS d hw s = o6mPiS d hw ⟨d.ie, d.hie⟩ := by rw [o6mPiS_e1 d hw]
      _ ↔ s = ⟨d.ie, d.hie⟩ := (o6mPiS d hw).injective.eq_iff
  simp only [phi0Vec, he1, o6mPiS_sOutPred d hw]

lemma o6m_liftVS_pi {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v : Fin d.inp'.sReps.length → ℂ) (s : Fin inp.sReps.length) :
    d.liftVS hm3 v (o6mPiS d hw s) = d.liftVS hm3 v s := by
  obtain ⟨p, rfl⟩ := (d.sHypEquiv hm3).symm.surjective s
  rcases p with (⟨⟩ | ⟨c, s'⟩) | u
  · rw [d.sHypEquiv_e1, o6mPiS_e1, d.liftVS_e1]
  · rw [d.sHypEquiv_cone, o6mPiS_cone, d.liftVS_cone, d.liftVS_cone]
  · rw [d.sHypEquiv_out]
    have hpred : d.sOutPred (o6mPiS d hw (d.sOutPoint u)) :=
      (o6mPiS_sOutPred d hw _).2 (d.sOutPoint_sOutPred u)
    have hpt : o6mPiS d hw (d.sOutPoint u) =
        d.sOutPoint (d.sOutEquiv ⟨o6mPiS d hw (d.sOutPoint u), hpred⟩) :=
      (congrArg Subtype.val (d.sOutEquiv.symm_apply_apply ⟨o6mPiS d hw (d.sOutPoint u), hpred⟩)).symm
    rw [hpt, d.liftVS_out, d.liftVS_out]

lemma o6m_liftWTheta_pi {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
    [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (y' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length → ℂ)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    d.liftWTheta hm3 y' (o6mPiN d hw w) = d.liftWTheta hm3 y' w := by
  obtain ⟨p, rfl⟩ := (d.n1HypEquiv hm3).surjective w
  rcases p with ⟨b, u⟩ | ⟨a, w'⟩
  · change d.liftWTheta hm3 y' (o6mPiN d hw (d.n1OutVec b u)) =
      d.liftWTheta hm3 y' (d.n1OutVec b u)
    rw [d.liftWTheta_out]
    obtain ⟨q, hq⟩ := (d.n1HypEquiv hm3).surjective (o6mPiN d hw (d.n1OutVec b u))
    rcases q with ⟨b', u'⟩ | ⟨a', w'⟩
    · rw [← hq]; exact d.liftWTheta_out hm3 y' b' u'
    · exfalso
      have hvec := congrArg (n1VecAt inp) hq
      change n1VecAt inp (d.n1PerpVec hm3 a' w') = n1VecAt inp (o6mPiN d hw (d.n1OutVec b u)) at hvec
      rw [d.n1PerpVec_vec, o6mPiN_vec, d.n1OutVec_vec, o6mG0Lin_hypUnsplit] at hvec
      exact absurd (d.hypUnsplit_inj hvec).2.1.symm b.2
  · change d.liftWTheta hm3 y' (o6mPiN d hw (d.n1PerpVec hm3 a w')) =
      d.liftWTheta hm3 y' (d.n1PerpVec hm3 a w')
    rw [o6mPiN_perp, d.liftWTheta_perp, d.liftWTheta_perp]

lemma o6m_mProjKSNOp_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (x : Fin inp.sReps.length → ℂ) (y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ)
    (s : Fin inp.sReps.length) :
    (mProjKSNOp (HypSplitData.ksnTransvAct inp) (x ∘ o6mPiS d hw) *ᵥ (y ∘ o6mPiN d hw))
        (o6mPiS d hw s) =
      (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ y) s := by
  simp only [Matrix.mulVec, dotProduct, mProjKSNOp, Function.comp_apply]
  let f : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := fun w =>
    x (o6mPiS d hw (HypSplitData.ksnTransvAct inp w (o6mPiS d hw s))) * y (o6mPiN d hw w)
  have hsum : (∑ w, f (o6mPiN d hw w)) = ∑ w, f w :=
    Fintype.sum_equiv (o6mPiN d hw) (fun w => f (o6mPiN d hw w)) f (fun _ => rfl)
  refine hsum.symm.trans (Finset.sum_congr rfl fun w _ => ?_)
  dsimp only [f]
  rw [o6m_ksnTransvAct_pi hv hF d hw w s, o6mPiS_invol, o6mPiN_invol]

end G0Involution

section SchurSymmetry

noncomputable def instPSMat (inp : Orth2fGeomInput) :
    Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))

private lemma instPSMat_symm {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    (instPSMat inp)ᵀ = instPSMat inp := by
  dsimp only [instPSMat]
  have hA : (adjSMat inp)ᵀ = adjSMat inp := hv.adjS_srg.1
  have hJ : (allOnesMat inp.sReps.length ℂ)ᵀ = allOnesMat inp.sReps.length ℂ := by
    ext i j; simp [allOnesMat]
  have hJA : allOnesMat inp.sReps.length ℂ * adjSMat inp =
      adjSMat inp * allOnesMat inp.sReps.length ℂ := by
    have hreg := hv.adjS_srg.2.2.1
    calc allOnesMat inp.sReps.length ℂ * adjSMat inp
        = (allOnesMat inp.sReps.length ℂ)ᵀ * (adjSMat inp)ᵀ := by rw [hA, hJ]
      _ = (adjSMat inp * allOnesMat inp.sReps.length ℂ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) •
            allOnesMat inp.sReps.length ℂ)ᵀ := by rw [hreg]
      _ = ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) •
            allOnesMat inp.sReps.length ℂ := by rw [Matrix.transpose_smul, hJ]
      _ = adjSMat inp * allOnesMat inp.sReps.length ℂ := hreg.symm
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, hJ, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, _root_.smul_sub, smul_smul]
  rw [hJA, mul_comm (inp.sReps.length : ℂ)]
  abel

private lemma instPSMat_real {inp : Orth2fGeomInput} (i j : Fin inp.sReps.length) :
    star (instPSMat inp i j) = instPSMat inp i j := by
  dsimp only [instPSMat]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul,
    star_sum, star_mul', star_inv₀, star_sub, star_intCast, star_natCast, adjSMat, allOnesMat,
    Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (· * ·) ?_ ?_
  · split_ifs <;> simp
  · split_ifs <;> simp

private lemma adjSMat_mulVec_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v : Fin inp.sReps.length → ℂ) :
    adjSMat inp *ᵥ (v ∘ o6mPiS d hw) = (adjSMat inp *ᵥ v) ∘ o6mPiS d hw := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  let f : Fin inp.sReps.length → ℂ := fun t => adjSMat inp s t * v (o6mPiS d hw t)
  have hsum : (∑ t, f (o6mPiS d hw t)) = ∑ t, f t :=
    Fintype.sum_equiv (o6mPiS d hw) (fun t => f (o6mPiS d hw t)) f (fun _ => rfl)
  refine hsum.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  dsimp only [f]
  rw [← o6m_adjSMat_pi hv hF d hw s (o6mPiS d hw t), o6mPiS_invol]

private lemma allOnesMat_mulVec_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v : Fin inp.sReps.length → ℂ) :
    allOnesMat inp.sReps.length ℂ *ᵥ (v ∘ o6mPiS d hw) =
      (allOnesMat inp.sReps.length ℂ *ᵥ v) ∘ o6mPiS d hw := by
  ext s
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, allOnesMat, Matrix.of_apply, one_mul]
  exact Fintype.sum_equiv (o6mPiS d hw) _ _ (fun _ => rfl)

private lemma instPSMat_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    (v : Fin inp.sReps.length → ℂ) :
    (instPSMat inp *ᵥ (v ∘ o6mPiS d hw)) = (instPSMat inp *ᵥ v) ∘ o6mPiS d hw := by
  dsimp only [instPSMat]
  have h1 : (((inp.sReps.length : ℂ) • (1 : Matrix (Fin inp.sReps.length) _ ℂ) -
      allOnesMat inp.sReps.length ℂ) *ᵥ (v ∘ o6mPiS d hw)) =
      (((inp.sReps.length : ℂ) • (1 : Matrix (Fin inp.sReps.length) _ ℂ) -
      allOnesMat inp.sReps.length ℂ) *ᵥ v) ∘ o6mPiS d hw := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, allOnesMat_mulVec_pi hv hF d hw,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  have h2 : ∀ u : Fin inp.sReps.length → ℂ,
      ((adjSMat inp - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) *ᵥ
        (u ∘ o6mPiS d hw)) =
      ((adjSMat inp - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) *ᵥ u) ∘
        o6mPiS d hw := fun u => by
    rw [Matrix.sub_mulVec, adjSMat_mulVec_pi hv hF d hw, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, h2, Matrix.mulVec_mulVec]
  ext s
  simp only [Matrix.smul_mulVec, Function.comp_apply, Pi.smul_apply, smul_eq_mul]

private lemma o6m_range_PS_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    {v : Fin inp.sReps.length → ℂ} (hv_mem : v ∈ vSubspace inp) :
    (v ∘ o6mPiS d hw) ∈ vSubspace inp := by
  rw [← mem_range_PS_iff_mem_vSubspace hv] at hv_mem ⊢
  obtain ⟨w, hw_eq⟩ := hv_mem
  refine ⟨w ∘ o6mPiS d hw, ?_⟩
  change instPSMat inp *ᵥ (w ∘ o6mPiS d hw) = v ∘ o6mPiS d hw
  rw [instPSMat_pi hv hF d hw]
  exact congrArg (· ∘ o6mPiS d hw) hw_eq

private lemma o6m_ker_PS_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    {v : Fin inp.sReps.length → ℂ} (hv_ker : v ∈ LinearMap.ker (instPSMat inp).toLin') :
    (v ∘ o6mPiS d hw) ∈ LinearMap.ker (instPSMat inp).toLin' := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv_ker ⊢
  rw [instPSMat_pi hv hF d hw]
  ext s; exact congrFun hv_ker (o6mPiS d hw s)

private lemma o6m_range_eTheta_pi {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (d : HypSplitData inp hv.toValidOrth2fQuad hF)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : d.qs'.Q wStar = 1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    {y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ}
    (hy : y ∈ LinearMap.range (eThetaCMat inp α).toLin') :
    (y ∘ o6mPiN d hw) ∈ LinearMap.range (eThetaCMat inp α).toLin' := by
  obtain ⟨u, rfl⟩ := hy
  refine ⟨u ∘ o6mPiN d hw, ?_⟩
  ext w
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Function.comp_apply]
  let f : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := fun w' =>
    eThetaCMat inp α (o6mPiN d hw w) w' * u w'
  have hsum : (∑ w', f (o6mPiN d hw w')) = ∑ w', f w' :=
    Fintype.sum_equiv (o6mPiN d hw) (fun w' => f (o6mPiN d hw w')) f (fun _ => rfl)
  refine (Finset.sum_congr rfl fun w' _ => ?_).trans hsum
  dsimp only [f]
  rw [o6m_eThetaCMat_pi hv hF d hw hp₀ hα w w']

lemma o6m_orth_ker_PS_mem_vSubspace {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    {u : Fin inp.sReps.length → ℂ}
    (hu : ∀ v ∈ LinearMap.ker (instPSMat inp).toLin', u ⬝ᵥ v = 0) :
    u ∈ vSubspace inp := by
  have hPS_eq : instPSMat inp =
      (((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹) •
        ((adjSMat inp - s2C inp • 1) * ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ)) :=
    rfl
  have hPS : LinearMap.range (instPSMat inp).toLin' = vSubspace inp := by
    rw [hPS_eq]; exact mem_range_PS_iff_mem_vSubspace hv
  rw [← hPS]
  have hidem : instPSMat inp * instPSMat inp = instPSMat inp := by
    have hP_sub : ∀ x ∈ LinearMap.range (instPSMat inp).toLin', instPSMat inp *ᵥ x = x := by
      intro x hx
      rw [hPS, mem_vSubspace_iff] at hx
      obtain ⟨hJx, hAx⟩ := hx
      have hS_pos : 0 < inp.sReps.length := by
        obtain ⟨ie, jf, _, hie, _⟩ := findHyperbolicPairs_head_spec hv.toValidOrth2fQuad
        omega
      have hS_ne : (inp.sReps.length : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS_pos.ne'
      have hrs_ne : rSC inp - s2C inp ≠ 0 := by
        dsimp only [rSC, s2C]
        have hq2 : (2 : ℤ) ≤ inp.q := by exact_mod_cast hv.hq_ge2
        have hpow_pos : (0 : ℤ) < (inp.q : ℤ) ^ (inp.m₀ - 2) := pow_pos (by omega) _
        have hpow_eq : (inp.q : ℤ) ^ (inp.m₀ - 1) = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 2) := by
          rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
        have hrsZ : (inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1) -
            (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1) ≠ 0 := by
          rw [hpow_eq]; rcases hv.hε with h | h <;> rw [h] <;> nlinarith
        exact_mod_cast hrsZ
      have h1 : ((inp.sReps.length : ℂ) • (1 : Matrix (Fin inp.sReps.length) _ ℂ) -
          allOnesMat inp.sReps.length ℂ) *ᵥ x = (inp.sReps.length : ℂ) • x := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hJx, sub_zero]
      have h2 : (adjSMat inp - s2C inp • (1 : Matrix (Fin inp.sReps.length) _ ℂ)) *ᵥ
          ((inp.sReps.length : ℂ) • x) =
          ((inp.sReps.length : ℂ) * (rSC inp - s2C inp)) • x := by
        rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAx,
          ← sub_smul, smul_smul]
      rw [hPS_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1, h2, smul_smul,
        show ((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹ *
          ((inp.sReps.length : ℂ) * (rSC inp - s2C inp)) = 1 by field_simp [hrs_ne, hS_ne],
        one_smul]
    ext i j
    have hmem : (fun k => instPSMat inp k j) ∈ LinearMap.range (instPSMat inp).toLin' :=
      ⟨Pi.single j 1, by ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    exact congrFun (hP_sub _ hmem) i
  let diff := u - instPSMat inp *ᵥ u
  have hdiff_ker : diff ∈ LinearMap.ker (instPSMat inp).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hidem, sub_self]
  have hstar_ker : (fun s => star (diff s)) ∈ LinearMap.ker (instPSMat inp).toLin' := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    ext s
    have hrow := congrFun hdiff_ker s
    change (instPSMat inp *ᵥ diff) s = 0 at hrow
    have hconj := congrArg star hrow
    rw [star_zero] at hconj
    change (instPSMat inp *ᵥ fun s => star (diff s)) s = 0
    rw [← hconj]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', instPSMat_real]
  have hdot1 : u ⬝ᵥ (fun s => star (diff s)) = 0 := hu _ hstar_ker
  have hdot2 : (instPSMat inp *ᵥ u) ⬝ᵥ (fun s => star (diff s)) = 0 := by
    rw [dotProduct_comm _ (fun s => star (diff s)), o6m_dot_mulVec_comm _ (instPSMat inp) u,
      instPSMat_symm hv]
    have h0 : instPSMat inp *ᵥ (fun s => star (diff s)) = 0 := hstar_ker
    rw [h0, zero_dotProduct]
  have hnorm : diff ⬝ᵥ (fun s => star (diff s)) = 0 := by
    change (u - instPSMat inp *ᵥ u) ⬝ᵥ (fun s => star (diff s)) = 0
    rw [sub_dotProduct, hdot1, hdot2, sub_zero]
  have hdiff0 : diff = 0 := by
    ext s
    have hsum_nonneg : ∀ t : Fin inp.sReps.length, 0 ≤ Complex.re (diff t * star (diff t)) := fun t => by
      have : diff t * star (diff t) = ((Complex.normSq (diff t) : ℝ) : ℂ) := Complex.mul_conj _
      rw [this, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    have hre0 : ∑ t : Fin inp.sReps.length, Complex.re (diff t * star (diff t)) = 0 := by
      have h := congrArg Complex.re hnorm
      simpa [dotProduct, Complex.re_sum] using h
    have hts := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hsum_nonneg t)).1 hre0 s (Finset.mem_univ s)
    have hns : Complex.normSq (diff s) = 0 := by
      have : diff s * star (diff s) = ((Complex.normSq (diff s) : ℝ) : ℂ) := Complex.mul_conj _
      rwa [this, Complex.ofReal_re] at hts
    exact Complex.normSq_eq_zero.1 hns
  refine ⟨u, ?_⟩
  change instPSMat inp *ᵥ u = u
  exact (sub_eq_zero.1 hdiff0).symm

lemma o6m_bRow_span_ker_PS {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα) (hB : B = buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα d p₀) :
    LinearIndependent ℂ (Sum.elim B.bTop B.bBot) ∧
      Submodule.span ℂ (Set.range (Sum.elim B.bTop B.bBot)) =
        LinearMap.ker (instPSMat inp).toLin' := by
  have hbBot_mem : ∀ r, B.bBot r ∈ LinearMap.ker (instPSMat inp).toLin' := fun r => by
    rw [B.hbBot_def]
    refine Fin.cases ?_ (fun k => ?_) r
    · exact phi0Vec_mem_ker_PS hv hF B.d hm3 hε
    · refine liftVS_zeroSum_mem_ker_PS hv hF B.d hm3 hε ?_
      have hv2 : ∀ s', B.v2Basis k s' = if s' = (B.eS' k).1 then 1 else if s' = B.p₀ then -1 else 0 :=
        B.hv2_def k
      simp_rw [hv2]
      have hne : (B.eS' k).1 ≠ B.p₀ := (B.eS' k).2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (B.eS' k).1), if_pos rfl,
        ← Finset.add_sum_erase (Finset.univ.erase (B.eS' k).1) _
          (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩),
        if_neg hne.symm, if_pos rfl]
      have h0 : (∑ x ∈ (Finset.univ.erase (B.eS' k).1).erase B.p₀,
          (if x = (B.eS' k).1 then (1 : ℂ) else if x = B.p₀ then -1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [if_neg (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1,
            if_neg (Finset.mem_erase.1 hx).1]
      rw [h0, add_zero]; ring
  have hbTop_mem : ∀ i, B.bTop i ∈ LinearMap.ker (instPSMat inp).toLin' := fun i => by
    subst hB
    exact buildO6mKSNBlock_bTop_mem_kerPS inp hv hF hm3 hε hp₀ hα d p₀ i
  have hbBot_ind : LinearIndependent ℂ B.bBot := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hce1 := congrFun hc ⟨B.d.ie, B.d.hie⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hce1
    rw [Fin.sum_univ_succ, B.hbBot_def] at hce1
    simp only [Fin.cases_zero, Fin.cases_succ, phi0Vec_e1, HypSplitData.liftVS_e1,
      mul_zero, Finset.sum_const_zero, add_zero] at hce1
    have hq21 : (inp.q : ℂ) ^ 2 + 1 ≠ 0 := by positivity
    have hc0 : c 0 = 0 := (mul_eq_zero.1 hce1).resolve_right hq21
    intro r
    refine Fin.cases hc0 (fun k0 => ?_) r
    have hc_k0 := congrFun hc (B.d.sConePoint (by omega) 0 (B.eS' k0).1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc_k0
    rw [Fin.sum_univ_succ, B.hbBot_def, hc0, zero_mul, zero_add] at hc_k0
    simp only [Fin.cases_succ, HypSplitData.liftVS_cone] at hc_k0
    have hterm : ∀ k : Fin (inp.q ^ 2),
        c k.succ * B.v2Basis k (B.eS' k0).1 = if k = k0 then c k0.succ else 0 := fun k => by
      rw [B.hv2_def k]
      have hne_p0 : (B.eS' k0).1 ≠ B.p₀ := (B.eS' k0).2
      by_cases hk : k = k0
      · subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
      · have hne_e : (B.eS' k0).1 ≠ (B.eS' k).1 := fun h => hk (B.eS'.injective (Subtype.ext h)).symm
        rw [if_neg hk, if_neg hne_e, if_neg hne_p0, mul_zero]
    simp_rw [hterm] at hc_k0
    simpa [Finset.sum_ite_eq', Finset.mem_univ] using hc_k0
  have hRow_ind : LinearIndependent ℂ (Sum.elim B.bTop B.bBot) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let sOutInd : Fin inp.sReps.length → ℂ := fun s => if B.d.sOutPred s then 1 else 0
    have ha0 : ∀ l : Fin (inp.q ^ 4),
        (∑ i : Fin (inp.q ^ 4), c (.inl i) * B.A₀ i l) = 0 := fun l => by
      have hdot := congrArg (· ⬝ᵥ B.colLeft l sOutInd) hc
      rw [zero_dotProduct, Fintype.sum_sum_type] at hdot
      simp only [Sum.elim_inl, Sum.elim_inr] at hdot
      have hbot0 : (∑ r : Fin (inp.q ^ 2 + 1), c (.inr r) * (B.bBot r ⬝ᵥ B.colLeft l sOutInd)) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [B.hcolLeft_sOut_bot r l, mul_zero]
      have htop : (∑ i : Fin (inp.q ^ 4), c (.inl i) * (B.bTop i ⬝ᵥ B.colLeft l sOutInd)) =
          ∑ i : Fin (inp.q ^ 4), c (.inl i) * B.A₀ i l :=
        Finset.sum_congr rfl fun i _ => by rw [B.hA₀_def i l]
      change (∑ i, c (.inl i) • B.bTop i + ∑ r, c (.inr r) • B.bBot r) ⬝ᵥ B.colLeft l sOutInd = 0 at hdot
      rw [add_dotProduct, sum_dotProduct, sum_dotProduct] at hdot
      have hdot_smul : ∀ (a : ℂ) (v w : Fin inp.sReps.length → ℂ), (a • v) ⬝ᵥ w = a * (v ⬝ᵥ w) :=
        fun a v w => smul_dotProduct a v w
      simp_rw [hdot_smul] at hdot
      rw [hbot0, add_zero, htop] at hdot
      exact hdot
    have hA0_c : (B.A₀)ᵀ *ᵥ (fun i => c (.inl i)) = 0 := by
      ext l; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm, ha0 l]
    have hA0_det : B.A₀.det ≠ 0 := by
      have h1 : B.A₀.det * B.A₀inv.det = 1 := by rw [← Matrix.det_mul, B.hA₀r, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one h1
    have hA0t_det : (B.A₀)ᵀ.det ≠ 0 := by rw [Matrix.det_transpose]; exact hA0_det
    have hc_top : (fun i => c (.inl i)) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hA0t_det hA0_c
    have hc_bot_sum : ∑ r : Fin (inp.q ^ 2 + 1), c (.inr r) • B.bBot r = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have h0 : ∑ i : Fin (inp.q ^ 4), c (.inl i) • B.bTop i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [congrFun hc_top i]; simp
      simpa [h0] using hc
    have hc_bot := Fintype.linearIndependent_iff.1 hbBot_ind (fun r => c (.inr r)) hc_bot_sum
    rintro (i | r)
    · exact congrFun hc_top i
    · exact hc_bot r
  have hle : Submodule.span ℂ (Set.range (Sum.elim B.bTop B.bBot)) ≤
      LinearMap.ker (instPSMat inp).toLin' := by
    rw [Submodule.span_le]
    rintro _ ⟨i | r, rfl⟩
    · exact hbTop_mem i
    · exact hbBot_mem r
  have hsrg := hv.b1_vs_srg_spec
  dsimp only at hsrg
  have hker_dim : Module.finrank ℂ (LinearMap.ker (instPSMat inp).toLin') =
      inp.q ^ 4 + (inp.q ^ 2 + 1) := by
    have hB1_dim : Module.finrank ℂ (LinearMap.ker (instPSMat inp).toLin') =
        (buildB1Block inp).length := by
      have hsp := hsrg.2.2.2.1
      have hind := hsrg.2.2.1
      change Submodule.span ℂ (Set.range (fun i : Fin (buildB1Block inp).length =>
        fun j : Fin inp.sReps.length => (((buildB1Block inp)[i].getD j.1 0 : ℤ) : ℂ))) =
        LinearMap.ker (instPSMat inp).toLin' at hsp
      rw [← hsp, finrank_span_eq_card hind, Fintype.card_fin]
    rw [hB1_dim, hsrg.1, hm3, hε, o6m_dim_sum inp.q hv.hq_ge2]
    ring
  have hspan_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim B.bTop B.bBot))) =
      inp.q ^ 4 + (inp.q ^ 2 + 1) := by
    rw [finrank_span_eq_card hRow_ind, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  exact ⟨hRow_ind, Submodule.eq_of_le_of_finrank_eq hle (by rw [hspan_dim, hker_dim])⟩

lemma o6m_wCol_span_eTheta {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (d : HypSplitData inp hv.toValidOrth2fQuad hF) (p₀ : Fin d.inp'.sReps.length)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα) (hB : B = buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα d p₀)
    (hB_d : B.d = d) :
    ∃ (eColLeft : (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) ⊕
          Fin (orthDS inp.m₀ inp.q inp.ε).toNat) ≃ Fin (inp.q ^ 4))
      (VS_mat : Matrix (Fin (orthDS inp.m₀ inp.q inp.ε).toNat) (Fin inp.sReps.length) ℂ),
      (∀ a, B.wLeft a ∈ LinearMap.range (eThetaCMat inp α).toLin') ∧
      (∀ b, (fun s => VS_mat b s) ∈ vSubspace inp) ∧
      LinearIndependent ℂ (Sum.elim B.wLeft B.wIn) ∧
      Submodule.span ℂ (Set.range (Sum.elim B.wLeft B.wIn)) =
        LinearMap.range (eThetaCMat inp α).toLin' ∧
      LinearIndependent ℂ (fun b => fun s => VS_mat b s) ∧
      Submodule.span ℂ (Set.range (fun b => fun s => VS_mat b s)) = vSubspace inp ∧
      ∀ l x, B.colLeft l x = match eColLeft.symm l with
        | .inl a => mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wLeft a
        | .inr b => fun s => x s * VS_mat b s := by
  have hrepr := buildO6mKSNBlock_colLeft_repr inp hv hF hm3 hε hp₀ hα d p₀
  rw [← hB] at hrepr
  rcases hrepr with ⟨eColLeft, VS_mat, hwLeft_mem, hVS_mem, hcolLeft_eq⟩
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if B.d.sOutPred s then 1 else 0
  have hcol_ind : LinearIndependent ℂ (fun l : Fin (inp.q ^ 4) => B.colLeft l sOutInd) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_dot : B.A₀ *ᵥ c = 0 := by
      ext i
      have h0 := congrArg (B.bTop i ⬝ᵥ ·) hc
      rw [dotProduct_zero, dotProduct_sum] at h0
      simp only [Matrix.mulVec, dotProduct]
      calc (∑ j : Fin (inp.q ^ 4), B.A₀ i j * c j)
          = ∑ j : Fin (inp.q ^ 4), c j * (B.bTop i ⬝ᵥ B.colLeft j sOutInd) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [B.hA₀_def i j, mul_comm]
        _ = ∑ x : Fin (inp.q ^ 4), B.bTop i ⬝ᵥ (c x • B.colLeft x sOutInd) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [dotProduct_smul, smul_eq_mul]
        _ = 0 := h0
    have hA0_det : B.A₀.det ≠ 0 := by
      have h1 : B.A₀.det * B.A₀inv.det = 1 := by rw [← Matrix.det_mul, B.hA₀r, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one h1
    exact fun l => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA0_det hc_dot) l
  have hw_ind : LinearIndependent ℂ (Sum.elim B.wLeft B.wIn) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hM_out : mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ
        (∑ a, c (.inl a) • B.wLeft a + ∑ j, c (.inr j) • B.wIn j) = 0 := by
      rw [Fintype.sum_sum_type] at hc
      simpa [Sum.elim_inl, Sum.elim_inr] using congrArg (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ ·) hc
    have hM_in : ∀ j, mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ B.wIn j = 0 := fun j => by
      rw [B.hwIn_def j]
      exact B.d.transvOp_sOut_liftWTheta_eq_zero (by omega) hp₀ hα (o6m_wIn_mem_range B j)
    have hsum_left : ∑ a, c (.inl a) • B.colLeft (eColLeft (.inl a)) sOutInd = 0 := by
      have h1 : mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ
          (∑ a, c (.inl a) • B.wLeft a + ∑ j, c (.inr j) • B.wIn j) =
          ∑ a, c (.inl a) • (mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ B.wLeft a) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_sum]
        simp_rw [Matrix.mulVec_smul, hM_in, smul_zero, Finset.sum_const_zero, add_zero]
      rw [h1] at hM_out
      refine hM_out.symm ▸ Finset.sum_congr rfl fun a _ => ?_
      rw [hcolLeft_eq (eColLeft (.inl a)) sOutInd, eColLeft.symm_apply_apply]
    have hc_left : ∀ a, c (.inl a) = 0 := fun a => by
      let c' : Fin (inp.q ^ 4) → ℂ := fun l => match eColLeft.symm l with
        | .inl a' => c (.inl a')
        | .inr _ => 0
      have hc'_sum : ∑ l : Fin (inp.q ^ 4), c' l • B.colLeft l sOutInd = 0 := by
        rw [← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
        have h0 : ∑ b : Fin (orthDS inp.m₀ inp.q inp.ε).toNat,
            c' (eColLeft (.inr b)) • B.colLeft (eColLeft (.inr b)) sOutInd = 0 :=
          Finset.sum_eq_zero fun b _ => by simp [c', eColLeft.symm_apply_apply]
        rw [h0, add_zero]
        simpa [c', eColLeft.symm_apply_apply] using hsum_left
      have hc'0 := Fintype.linearIndependent_iff.1 hcol_ind c' hc'_sum (eColLeft (.inl a))
      simpa [c', eColLeft.symm_apply_apply] using hc'0
    have hc_in_sum : ∑ j : Fin (inp.q ^ 2 + 1), c (.inr j) • B.wIn j = 0 := by
      rw [Fintype.sum_sum_type] at hc
      have h0 : ∑ a, c (.inl a) • B.wLeft a = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hc_left a, zero_smul]
      simpa [h0] using hc
    have hwIn_ind : LinearIndependent ℂ B.wIn := by
      have heq : B.wIn = B.d.liftWTheta (by omega) ∘ B.w'_row := funext B.hwIn_def
      rw [heq]
      exact B.hw'_ind.map' (B.d.liftWTheta_linear (by omega))
        (LinearMap.ker_eq_bot.2 (B.d.liftWTheta_injective (by omega)))
    have hc_in := Fintype.linearIndependent_iff.1 hwIn_ind (fun j => c (.inr j)) hc_in_sum
    rintro (a | j)
    · exact hc_left a
    · exact hc_in j
  have hw_le : Submodule.span ℂ (Set.range (Sum.elim B.wLeft B.wIn)) ≤
      LinearMap.range (eThetaCMat inp α).toLin' := by
    rw [Submodule.span_le]
    rintro _ ⟨a | j, rfl⟩
    · exact hwLeft_mem a
    · change B.wIn j ∈ _
      rw [B.hwIn_def j]
      exact B.d.liftWTheta_mem_range_eTheta (by omega) hp₀ hα (o6m_wIn_mem_range B j)
  have hw_dim := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
  dsimp only at hw_dim
  have hrange_dim : Module.finrank ℂ (LinearMap.range (eThetaCMat inp α).toLin') =
      (orthD0 inp.m₀ inp.q inp.ε).toNat := by
    rw [← hw_dim.2.2.2, finrank_span_eq_card hw_dim.2.2.1, Fintype.card_fin, hw_dim.1]
  have hw_span_dim : Module.finrank ℂ (Submodule.span ℂ (Set.range (Sum.elim B.wLeft B.wIn))) =
      (orthD0 inp.m₀ inp.q inp.ε).toNat := by
    rw [finrank_span_eq_card hw_ind, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hge := o6m_d0_ge inp.q hv.hq_ge2
    rw [hm3, hε] at *
    omega
  have hw_span : Submodule.span ℂ (Set.range (Sum.elim B.wLeft B.wIn)) =
      LinearMap.range (eThetaCMat inp α).toLin' :=
    Submodule.eq_of_le_of_finrank_eq hw_le (by rw [hw_span_dim, hrange_dim])
  have hsrg := hv.b1_vs_srg_spec
  dsimp only at hsrg
  have hVS_ind : LinearIndependent ℂ (fun b s => VS_mat b s) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let c' : Fin (inp.q ^ 4) → ℂ := fun l => match eColLeft.symm l with
      | .inl _ => 0
      | .inr b => c b
    have hc'_sum : ∑ l : Fin (inp.q ^ 4), c' l • B.colLeft l sOutInd = 0 := by
      rw [← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : ∑ a, c' (eColLeft (.inl a)) • B.colLeft (eColLeft (.inl a)) sOutInd = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [c', eColLeft.symm_apply_apply]
      rw [h0, zero_add]
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsub : ∀ b, c' (eColLeft (.inr b)) * B.colLeft (eColLeft (.inr b)) sOutInd s =
          sOutInd s * (c b * VS_mat b s) := fun b => by
        simp only [c', eColLeft.symm_apply_apply]
        rw [hcolLeft_eq (eColLeft (.inr b)) sOutInd, eColLeft.symm_apply_apply]
        dsimp only; ring
      simp_rw [hsub, ← Finset.mul_sum]
      have hcs := congrFun hc s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcs
      rw [hcs, mul_zero]
    intro b
    have hc'0 := Fintype.linearIndependent_iff.1 hcol_ind c' hc'_sum (eColLeft (.inr b))
    simpa [c', eColLeft.symm_apply_apply] using hc'0
  have hVS_span : Submodule.span ℂ (Set.range (fun b s => VS_mat b s)) = vSubspace inp := by
    have hle : Submodule.span ℂ (Set.range (fun b s => VS_mat b s)) ≤ vSubspace inp := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hVS_mem b
    have hPS_eq : instPSMat inp =
        (((rSC inp - s2C inp) * (inp.sReps.length : ℂ))⁻¹) •
          ((adjSMat inp - s2C inp • 1) * ((inp.sReps.length : ℂ) • 1 - allOnesMat inp.sReps.length ℂ)) :=
      rfl
    have hPS : LinearMap.range (instPSMat inp).toLin' = vSubspace inp := by
      rw [hPS_eq]; exact mem_range_PS_iff_mem_vSubspace hv
    have hVS_dim : Module.finrank ℂ (vSubspace inp) = (orthDS inp.m₀ inp.q inp.ε).toNat := by
      rw [← hPS]
      have hVS_len := hsrg.2.1
      have hVS_i := hsrg.2.2.2.2.1
      have hVS_sp := hsrg.2.2.2.2.2
      change Submodule.span ℂ (Set.range (fun i : Fin (buildVSBlock inp).length =>
        fun j : Fin inp.sReps.length => (((buildVSBlock inp)[i].getD j.1 0 : ℤ) : ℂ))) =
        LinearMap.range (instPSMat inp).toLin' at hVS_sp
      rw [← hVS_sp, finrank_span_eq_card hVS_i, Fintype.card_fin, hVS_len]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_eq_card hVS_ind, Fintype.card_fin, hVS_dim])
  refine ⟨eColLeft, VS_mat, hwLeft_mem, hVS_mem, hw_ind, hw_span, hVS_ind, hVS_span, fun l x => ?_⟩
  rw [hcolLeft_eq l x]
  rcases eColLeft.symm l <;> rfl

private lemma o6m_row_pi_decomp {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (hB : B = buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα B.d B.p₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : B.d.qs'.Q wStar = 1) :
    ∃ (Q₁ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ)
      (U₁ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ),
      Q₁ * Q₁ = 1 ∧
      ∀ i : Fin (inp.q ^ 4),
        (fun s => B.bTop i (o6mPiS B.d hw s)) =
          ∑ i', Q₁ i i' • B.bTop i' + ∑ r', U₁ i r' • B.bBot r' := by
  obtain ⟨hRow_ind, hRow_span⟩ := o6m_bRow_span_ker_PS hv hF hm3 hε hp₀ hα B.d B.p₀ B hB
  have hrow_pi : ∀ i : Fin (inp.q ^ 4),
      ∃ (qRow : Fin (inp.q ^ 4) → ℂ) (uRow : Fin (inp.q ^ 2 + 1) → ℂ),
        (fun s => B.bTop i (o6mPiS B.d hw s)) =
          ∑ i', qRow i' • B.bTop i' + ∑ r', uRow r' • B.bBot r' := fun i => by
    have hmem : (fun s => B.bTop i (o6mPiS B.d hw s)) ∈ LinearMap.ker (instPSMat inp).toLin' := by
      refine o6m_ker_PS_pi hv hF B.d hw ?_
      rw [hB]; exact buildO6mKSNBlock_bTop_mem_kerPS inp hv hF hm3 hε hp₀ hα B.d B.p₀ i
    rw [← hRow_span, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun i' => c (.inl i'), fun r' => c (.inr r'), ?_⟩
    rw [Fintype.sum_sum_type] at hc
    simpa [Sum.elim_inl, Sum.elim_inr] using hc.symm
  let Q₁ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ := fun i i' => (hrow_pi i).choose i'
  let U₁ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 2 + 1)) ℂ :=
    fun i r' => (hrow_pi i).choose_spec.choose r'
  have hQ₁_def : ∀ i : Fin (inp.q ^ 4),
      (fun s => B.bTop i (o6mPiS B.d hw s)) =
        ∑ i', Q₁ i i' • B.bTop i' + ∑ r', U₁ i r' • B.bBot r' :=
    fun i => (hrow_pi i).choose_spec.choose_spec
  refine ⟨Q₁, U₁, ?_, hQ₁_def⟩
  ext i₀ i₂
  have hbot_pi : ∀ r', (fun s => B.bBot r' (o6mPiS B.d hw s)) = B.bBot r' := fun r' => by
    ext s; rw [B.hbBot_def]
    refine Fin.cases ?_ (fun k => ?_) r'
    · exact o6m_phi0Vec_pi hv hF B.d hw s
    · exact o6m_liftVS_pi B.d (by omega) hw (B.v2Basis k) s
  have hcomp : B.bTop i₀ =
      ∑ i₂', (Q₁ * Q₁) i₀ i₂' • B.bTop i₂' +
        ∑ r', (Q₁ * U₁ + U₁) i₀ r' • B.bBot r' := by
    have h1 := congrArg (· ∘ o6mPiS B.d hw) (hQ₁_def i₀)
    have h_lhs : (fun s => B.bTop i₀ (o6mPiS B.d hw s)) ∘ o6mPiS B.d hw = B.bTop i₀ := by
      ext s; simp only [Function.comp_apply, o6mPiS_invol]
    rw [h_lhs] at h1
    rw [h1]
    ext s
    simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsub1 : (∑ i', Q₁ i₀ i' * B.bTop i' (o6mPiS B.d hw s)) =
        ∑ i', Q₁ i₀ i' * ((∑ i₂', Q₁ i' i₂' * B.bTop i₂' s) +
          ∑ r', U₁ i' r' * B.bBot r' s) :=
      Finset.sum_congr rfl fun i' _ => by
        have := congrFun (hQ₁_def i') s
        simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          congrArg (Q₁ i₀ i' * ·) this
    have hsub2 : (∑ r', U₁ i₀ r' * B.bBot r' (o6mPiS B.d hw s)) =
        ∑ r', U₁ i₀ r' * B.bBot r' s :=
      Finset.sum_congr rfl fun r' _ => by rw [congrFun (hbot_pi r') s]
    rw [hsub1, hsub2]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hQQ : (∑ i', ∑ i₂', Q₁ i₀ i' * (Q₁ i' i₂' * B.bTop i₂' s)) =
        ∑ i₂', (Q₁ * Q₁) i₀ i₂' * B.bTop i₂' s := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i₂' _ => by
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i' _ => by ring
    have hQU : (∑ i', ∑ r', Q₁ i₀ i' * (U₁ i' r' * B.bBot r' s)) +
        ∑ r', U₁ i₀ r' * B.bBot r' s =
        ∑ r', (Q₁ * U₁ + U₁) i₀ r' * B.bBot r' s := by
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r' _ => by
        simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun i' _ => by ring
    rw [add_assoc, hQU, hQQ]
  let cDiff : Fin (inp.q ^ 4) ⊕ Fin (inp.q ^ 2 + 1) → ℂ := fun x => match x with
    | .inl i => (Q₁ * Q₁) i₀ i - (1 : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ) i₀ i
    | .inr r => (Q₁ * U₁ + U₁) i₀ r
  have hsum0 : ∑ x, cDiff x • Sum.elim B.bTop B.bBot x = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [cDiff, Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin (inp.q ^ 4), (1 : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ) i₀ i • B.bTop i =
        B.bTop i₀ := by
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [Matrix.one_apply, hi.symm])
        (fun h => absurd (Finset.mem_univ i₀) h)]
      simp [Matrix.one_apply]
    rw [h1]
    calc ∑ i, (Q₁ * Q₁) i₀ i • B.bTop i - B.bTop i₀ + ∑ r, (Q₁ * U₁ + U₁) i₀ r • B.bBot r
        = (∑ i, (Q₁ * Q₁) i₀ i • B.bTop i + ∑ r, (Q₁ * U₁ + U₁) i₀ r • B.bBot r) - B.bTop i₀ := by
            abel
      _ = 0 := sub_eq_zero.2 hcomp.symm
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hRow_ind cDiff hsum0 (.inl i₂))

lemma o6m_g0_r12_eq_r21 {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (hm3 : inp.m₀ = 3) (hε : inp.ε = -1)
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (B : O6mKSNBlock inp hv hF hm3 hε hp₀ hα)
    (hB : B = buildO6mKSNBlock inp hv hF hm3 hε hp₀ hα B.d B.p₀)
    {wStar : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops} (hw : B.d.qs'.Q wStar = 1)
    (y_star : Fin (enumN1Vecs B.d.inp'.ops B.d.inp'.qMat).length → ℂ)
    (hy_star : y_star ∈ LinearMap.range (eThetaCMat B.d.inp' α).toLin') :
    let y : Fin (enumN1Vecs inp.ops inp.qMat).length → ℂ := B.d.liftWTheta (by omega) y_star
    let ev₁ : Fin inp.sReps.length → ℂ := fun s => if s = B.d.sOutPoint 0 then 1 else 0
    let ev₂ : Fin inp.sReps.length → ℂ := fun s => if s = B.d.sOutPoint wStar then 1 else 0
    let c₁ : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l ev₁
    let c₂ : Fin (inp.q ^ 4) → ℂ := fun l => B.bBot 0 ⬝ᵥ B.colLeft l ev₂
    let h₁ : Fin (inp.q ^ 4) → ℂ := fun i =>
      B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y)
    let h₂ : Fin (inp.q ^ 4) → ℂ := fun i =>
      B.bTop i ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y)
    c₁ ⬝ᵥ (B.A₀inv *ᵥ h₂) = c₂ ⬝ᵥ (B.A₀inv *ᵥ h₁) := by
  intro y ev₁ ev₂ c₁ c₂ h₁ h₂
  obtain ⟨Q₁, U₁, hQ₁_sq, hQ₁_def⟩ := o6m_row_pi_decomp hv hF hm3 hε hp₀ hα B hB hw
  obtain ⟨eColLeft, VS_mat, hwLeft_mem, hVS_mem, _, hw_span, _, hVS_span, hcolLeft_eq⟩ :=
    o6m_wCol_span_eTheta hv hF hm3 hε hp₀ hα B.d B.p₀ B hB rfl
  have hwLeft_pi : ∀ a, ∃ (cA : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)) → ℂ)
      (cJ : Fin (inp.q ^ 2 + 1) → ℂ),
      (fun w => B.wLeft a (o6mPiN B.d hw w)) = ∑ a', cA a' • B.wLeft a' + ∑ j', cJ j' • B.wIn j' := fun a => by
    have hmem : (fun w => B.wLeft a (o6mPiN B.d hw w)) ∈ LinearMap.range (eThetaCMat inp α).toLin' :=
      o6m_range_eTheta_pi hv hF B.d hw hp₀ hα (hwLeft_mem a)
    rw [← hw_span, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨fun a' => c (.inl a'), fun j' => c (.inr j'), ?_⟩
    rw [Fintype.sum_sum_type] at hc
    simpa [Sum.elim_inl, Sum.elim_inr] using hc.symm
  have hVS_pi : ∀ b, ∃ cB : Fin (orthDS inp.m₀ inp.q inp.ε).toNat → ℂ,
      (fun s => VS_mat b (o6mPiS B.d hw s)) = ∑ b', cB b' • (fun s => VS_mat b' s) := fun b => by
    have hmem : (fun s => VS_mat b (o6mPiS B.d hw s)) ∈ vSubspace inp :=
      o6m_range_PS_pi hv hF B.d hw (hVS_mem b)
    rw [← hVS_span, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  let S₂ : Matrix (Fin (inp.q ^ 4)) (Fin (inp.q ^ 4)) ℂ := fun l' l =>
    match eColLeft.symm l, eColLeft.symm l' with
    | .inl a, .inl a' => (hwLeft_pi a).choose a'
    | .inr b, .inr b' => (hVS_pi b).choose b'
    | _, _ => 0
  have hcol_pi_gen : ∀ l (x : Fin inp.sReps.length → ℂ),
      (fun s => B.colLeft l (x ∘ o6mPiS B.d hw) (o6mPiS B.d hw s)) =
        ∑ l', S₂ l' l • B.colLeft l' x +
          match eColLeft.symm l with
          | .inl a => ∑ j', (hwLeft_pi a).choose_spec.choose j' •
              (mProjKSNOp (HypSplitData.ksnTransvAct inp) x *ᵥ B.wIn j')
          | .inr _ => 0 := fun l x => by
    rw [hcolLeft_eq l (x ∘ o6mPiS B.d hw)]
    rcases hl : eColLeft.symm l with a | b
    · have hpi := (hwLeft_pi a).choose_spec.choose_spec
      ext s
      change (mProjKSNOp (HypSplitData.ksnTransvAct inp) (x ∘ o6mPiS B.d hw) *ᵥ B.wLeft a)
          (o6mPiS B.d hw s) = _
      have hwL_eq : B.wLeft a = (fun w => B.wLeft a (o6mPiN B.d hw w)) ∘ o6mPiN B.d hw := by
        ext w; simp only [Function.comp_apply, o6mPiN_invol]
      rw [hwL_eq, o6m_mProjKSNOp_pi hv hF B.d hw, hpi]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : ∑ b' : Fin (orthDS inp.m₀ inp.q inp.ε).toNat,
          S₂ (eColLeft (.inr b')) l * B.colLeft (eColLeft (.inr b')) x s = 0 :=
        Finset.sum_eq_zero fun b' _ => by
          dsimp only [S₂]; rw [hl, eColLeft.symm_apply_apply]; simp
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun a' _ => ?_
      dsimp only [S₂]
      rw [hl, eColLeft.symm_apply_apply, hcolLeft_eq (eColLeft (.inl a')) x, eColLeft.symm_apply_apply]
    · have hpi := (hVS_pi b).choose_spec
      ext s
      simp only [add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      rw [o6mPiS_invol]
      rw [← Fintype.sum_equiv eColLeft _ _ (fun _ => rfl), Fintype.sum_sum_type]
      have h0 : ∑ a' : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat - (inp.q ^ 2 + 1)),
          S₂ (eColLeft (.inl a')) l * B.colLeft (eColLeft (.inl a')) x s = 0 :=
        Finset.sum_eq_zero fun a' _ => by
          dsimp only [S₂]; rw [hl, eColLeft.symm_apply_apply]; simp
      rw [h0, zero_add]
      have hpi_s := congrFun hpi s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpi_s
      rw [hpi_s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      dsimp only [S₂]
      rw [hl, eColLeft.symm_apply_apply, hcolLeft_eq (eColLeft (.inr b')) x, eColLeft.symm_apply_apply]
      dsimp only; ring
  let sOutInd : Fin inp.sReps.length → ℂ := fun s => if B.d.sOutPred s then 1 else 0
  have hsOut_pi : sOutInd ∘ o6mPiS B.d hw = sOutInd := by
    ext s; simp only [sOutInd, Function.comp_apply, o6mPiS_sOutPred B.d hw]
  have hcol_sOut_pi : ∀ l, (fun s => B.colLeft l sOutInd (o6mPiS B.d hw s)) =
      ∑ l', S₂ l' l • B.colLeft l' sOutInd := fun l => by
    have h := hcol_pi_gen l sOutInd
    rw [hsOut_pi] at h
    rw [h]
    rcases eColLeft.symm l with a | b
    · have hwIn0 : ∀ j', mProjKSNOp (HypSplitData.ksnTransvAct inp) sOutInd *ᵥ B.wIn j' = 0 :=
        fun j' => by rw [B.hwIn_def j']; exact B.d.transvOp_sOut_liftWTheta_eq_zero (by omega) hp₀ hα (o6m_wIn_mem_range B j')
      simp_rw [hwIn0, smul_zero, Finset.sum_const_zero, add_zero]
    · simp only [add_zero]
  have hQAS' : Q₁ * B.A₀ = B.A₀ * S₂ := by
    ext i l
    have hL : (Q₁ * B.A₀) i l = (fun s => B.bTop i (o6mPiS B.d hw s)) ⬝ᵥ B.colLeft l sOutInd := by
      rw [hQ₁_def i, add_dotProduct]
      have h1 : (∑ i', Q₁ i i' • B.bTop i') ⬝ᵥ B.colLeft l sOutInd = (Q₁ * B.A₀) i l := by
        rw [Matrix.mul_apply, sum_dotProduct]
        exact Finset.sum_congr rfl fun i' _ => by
          rw [smul_dotProduct, smul_eq_mul, B.hA₀_def i' l]
      have h2 : (∑ r', U₁ i r' • B.bBot r') ⬝ᵥ B.colLeft l sOutInd = 0 := by
        rw [sum_dotProduct]
        exact Finset.sum_eq_zero fun r' _ => by
          rw [smul_dotProduct, smul_eq_mul]
          have hs0 : B.bBot r' ⬝ᵥ B.colLeft l sOutInd = 0 := B.hcolLeft_sOut_bot r' l
          rw [hs0, mul_zero]
      rw [h1, h2, add_zero]
    have hR : (B.A₀ * S₂) i l = B.bTop i ⬝ᵥ (fun s => B.colLeft l sOutInd (o6mPiS B.d hw s)) := by
      rw [hcol_sOut_pi l, Matrix.mul_apply, dotProduct_sum]
      exact Finset.sum_congr rfl fun l' _ => by
        rw [dotProduct_smul, smul_eq_mul, B.hA₀_def i l', mul_comm]
    rw [hL, hR]
    simp only [dotProduct]
    exact Fintype.sum_equiv (o6mPiS B.d hw)
      (fun s => B.bTop i (o6mPiS B.d hw s) * B.colLeft l sOutInd s)
      (fun s => B.bTop i s * B.colLeft l sOutInd (o6mPiS B.d hw s))
      fun s => by simp only [o6mPiS_invol]
  have hQAS : Q₁ * B.A₀ * S₂ = B.A₀ := by
    calc Q₁ * B.A₀ * S₂ = Q₁ * (B.A₀ * S₂) := Matrix.mul_assoc _ _ _
      _ = Q₁ * (Q₁ * B.A₀) := by rw [← hQAS']
      _ = (Q₁ * Q₁) * B.A₀ := (Matrix.mul_assoc _ _ _).symm
      _ = B.A₀ := by rw [hQ₁_sq, Matrix.one_mul]
  have hev_pi : ev₂ ∘ o6mPiS B.d hw = ev₁ := by
    ext s
    simp only [ev₁, ev₂, Function.comp_apply]
    have heq : o6mPiS B.d hw s = B.d.sOutPoint wStar ↔ s = B.d.sOutPoint 0 := by
      rw [← o6mPiS_v1_eq_v2 B.d hw]
      exact (o6mPiS B.d hw).injective.eq_iff
    simp only [heq]
  have hc_rel : c₁ = fun l => ∑ l', c₂ l' * S₂ l' l := by
    ext l
    have hbot0 : B.bBot 0 ∘ o6mPiS B.d hw = B.bBot 0 := by
      have hb0 : B.bBot 0 = phi0Vec hv hF B.d := by rw [B.hbBot_def]; simp
      ext s
      simp only [Function.comp_apply, hb0]
      exact o6m_phi0Vec_pi hv hF B.d hw s
    have hdot_pi : c₁ l = B.bBot 0 ⬝ᵥ (fun s => B.colLeft l (ev₂ ∘ o6mPiS B.d hw) (o6mPiS B.d hw s)) := by
      dsimp only [c₁]
      rw [hev_pi]
      conv_lhs => rw [← hbot0]
      simp only [dotProduct, Function.comp_apply]
      exact Fintype.sum_equiv (o6mPiS B.d hw)
        (fun s => B.bBot 0 (o6mPiS B.d hw s) * B.colLeft l ev₁ s)
        (fun s => B.bBot 0 s * B.colLeft l ev₁ (o6mPiS B.d hw s))
        fun s => by simp only [o6mPiS_invol]
    rw [hdot_pi, hcol_pi_gen l ev₂, dotProduct_add]
    have hmain : B.bBot 0 ⬝ᵥ (∑ l', S₂ l' l • B.colLeft l' ev₂) = ∑ l', c₂ l' * S₂ l' l := by
      rw [dotProduct_sum]
      exact Finset.sum_congr rfl fun l' _ => by
        rw [dotProduct_smul, smul_eq_mul, mul_comm]
    have hrest : (B.bBot 0 ⬝ᵥ match eColLeft.symm l with
          | .inl a => ∑ j', (hwLeft_pi a).choose_spec.choose j' •
              (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ B.wIn j')
          | .inr _ => 0) = 0 := by
      rcases eColLeft.symm l with a | b
      · rw [dotProduct_sum]
        exact Finset.sum_eq_zero fun j' _ => by
          rw [dotProduct_smul, smul_eq_mul, o6m_E0_eq_zero B ev₂ j', mul_zero]
      · exact dotProduct_zero _
    rw [hmain, hrest, add_zero]
  have hS₂_sq : S₂ * S₂ = 1 := by
    have h1 : B.A₀ * (S₂ * S₂) = B.A₀ * 1 := by
      calc B.A₀ * (S₂ * S₂) = (B.A₀ * S₂) * S₂ := (Matrix.mul_assoc _ _ _).symm
        _ = (Q₁ * B.A₀) * S₂ := by rw [hQAS']
        _ = Q₁ * B.A₀ * S₂ := rfl
        _ = B.A₀ := hQAS
        _ = B.A₀ * 1 := (Matrix.mul_one _).symm
    have h2 := congrArg (B.A₀inv * ·) h1
    rw [Matrix.mul_one] at h2
    rwa [← Matrix.mul_assoc, B.hA₀l, Matrix.one_mul] at h2
  have hc_rel' : c₂ = fun j => ∑ i, c₁ i * S₂ i j := by
    ext j
    calc c₂ j = ∑ k : Fin (inp.q ^ 4), c₂ k * (S₂ * S₂) k j := by
          rw [hS₂_sq]
          symm
          exact (Finset.sum_eq_single j
            (fun k _ hkj => by rw [Matrix.one_apply_ne hkj, mul_zero])
            (fun h => absurd (Finset.mem_univ j) h)).trans (by simp only [Matrix.one_apply_eq, mul_one])
      _ = ∑ k, ∑ i, c₂ k * S₂ k i * S₂ i j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (∑ k, c₂ k * S₂ k i) * S₂ i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i, c₁ i * S₂ i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hc_rel]
  have hB_rel : (Matrix.of fun i (_ : Fin (0 + 1)) => h₂ i) =
      Q₁ * (Matrix.of fun i (_ : Fin (0 + 1)) => h₁ i) := by
    ext i _
    have hy_pi : y ∘ o6mPiN B.d hw = y := by
      ext w; exact o6m_liftWTheta_pi B.d (by omega) hw y_star w
    have hz_pi : (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y) ∘ o6mPiS B.d hw =
        mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y := by
      have hev_pi' : ev₁ ∘ o6mPiS B.d hw = ev₂ := by
        ext t; rw [← hev_pi]; simp only [Function.comp_apply, o6mPiS_invol]
      ext s
      have h1 := o6m_mProjKSNOp_pi hv hF B.d hw ev₁ y s
      rw [hev_pi', hy_pi] at h1
      exact h1
    have hdot : h₂ i = (fun s => B.bTop i (o6mPiS B.d hw s)) ⬝ᵥ
        (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y) := by
      dsimp only [h₂]
      rw [← hz_pi]
      simp only [dotProduct, Function.comp_apply]
      let f : Fin inp.sReps.length → ℂ := fun s =>
        B.bTop i s * (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₂ *ᵥ y) s
      exact (Fintype.sum_equiv (o6mPiS B.d hw) (fun s => f (o6mPiS B.d hw s)) f (fun _ => rfl)).symm
    dsimp only [Matrix.of_apply]
    rw [hdot, hQ₁_def i, add_dotProduct]
    have hmain : (∑ i', Q₁ i i' • B.bTop i') ⬝ᵥ
        (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y) =
        ∑ i', Q₁ i i' * h₁ i' := by
      rw [sum_dotProduct]
      exact Finset.sum_congr rfl fun i' _ => by rw [smul_dotProduct, smul_eq_mul]
    have hbot0 : (∑ r', U₁ i r' • B.bBot r') ⬝ᵥ
        (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y) = 0 := by
      rw [sum_dotProduct]
      exact Finset.sum_eq_zero fun r' _ => by
        rw [smul_dotProduct, smul_eq_mul]
        have hev1_out : B.bBot r' ⬝ᵥ (mProjKSNOp (HypSplitData.ksnTransvAct inp) ev₁ *ᵥ y) = 0 := by
          rw [B.hbBot_def]
          refine Fin.cases ?_ (fun k => ?_) r'
          · exact phi0Vec_dot_M_any_liftWTheta_eq_zero hv hF B.d hm3 hε hp₀ hα hy_star ev₁
          · exact liftVS_dot_M_sOut_liftWTheta_eq_zero hv hF B.d (by omega) _ _ 0
        rw [hev1_out, mul_zero]
    rw [hmain, hbot0, add_zero]
    simp only [Matrix.mul_apply, Matrix.of_apply]
  have hsymm := o6m_g0_schur_symmetry B.A₀ B.A₀inv B.hA₀l B.hA₀r Q₁ S₂ hQ₁_sq hQAS c₁ c₂
    (Matrix.of fun i (_ : Fin (0 + 1)) => h₁ i)
    (Matrix.of fun i (_ : Fin (0 + 1)) => h₂ i) hc_rel' hB_rel
  have hj := congrFun hsymm 0
  simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.of_apply] using hj

end SchurSymmetry

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

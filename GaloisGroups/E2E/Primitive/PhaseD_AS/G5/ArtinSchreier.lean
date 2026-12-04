import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Action

/-!
# Family `G5` Quadratic Forms, Artin–Schreier Counts, and `Sp_{2m}(2^f)` Transitivity
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.ArtinSchreier`)

Defines the `G5` specification (`OmegaEpsF`, `spOmegaF`, `gammaSpOmegaF`, `IsF2Q_G5`),
the affine quadratic-form shift `quadShift` and Artin–Schreier trace `trAS`, proves the
exact zero-count / fiber-count convolution formula (`quad_sum_counts`), cardinality
`2 * |OmegaEpsF K m ε| = q^m (q^m + ε)`, order bound `|gammaSpOmegaF| ≤ q^{m(2m+1)+1}`
forcing `5 ≤ m` from `n^8 < |G|`, elementary hyperbolic-plane existence in char 2, and
transitivity of `spOmegaF` on `OmegaEpsF` via 2 symplectic transvections.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E

/-! ## 1. `OmegaEpsF`, `spOmegaF`, `gammaSpOmegaF`, and `IsF2Q_G5` -/

/-- Number of zeros of a function `Q : V → K`. -/
def zeroCountF {K V : Type*} [Zero K] [Fintype V] [DecidableEq K] (Q : V → K) : ℕ :=
  (Finset.univ.filter fun x => Q x = 0).card

theorem zeroCountF_comp {K V : Type*} [Zero K] [Fintype V] [DecidableEq K]
    (Q : V → K) (g : Perm V) : zeroCountF (fun x => Q (g x)) = zeroCountF Q := by
  simp only [zeroCountF, Finset.card_filter]
  exact Fintype.sum_equiv g _ _ fun _ => rfl

/-- Projective/quadratic-form set `O^ε` (`ε ∈ {1, -1}`) over `K = 𝔽_{2^f}` polarizing to
`stdSympEven K m`: forms with `|K|^{2m-1} + ε (|K| - 1) |K|^{m-1}` zeros in `K^{2m}`. -/
def OmegaEpsF (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (ε : ℤ) : Type _ :=
  {Q : QFormsOverF (stdSympEven K m) //
    (zeroCountF Q.1 : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) +
        ε * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (m - 1)}

noncomputable instance instFintypeOmegaEpsF (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (ε : ℤ) : Fintype (OmegaEpsF K m ε) :=
  @Fintype.ofFinite _ (Finite.of_injective
    (fun (Q : OmegaEpsF K m ε) => (Q.1.1 : (Fin (2 * m) → K) → K))
    (fun _ _ h => Subtype.ext (Subtype.ext (DFunLike.coe_injective h))))

/-- Action of a semilinear similitude `(g, σ, c)` in `ΓSp(K, K^{2m}, B)` on `QFormsOverF B` via
`Q'(x) = c * σ(Q(g⁻¹ x))`. -/
def gammaSpActOnQ {K : Type*} [Field K] (m : ℕ) {g : Perm (Fin (2 * m) → K)}
    {σ : K ≃+* K} {c : K} (_hc : c ≠ 0)
    (ha : ∀ x y, g (x + y) = g x + g y)
    (hs : ∀ (a : K) x, g (a • x) = σ a • g x)
    (hb : ∀ x y, stdSympEven K m (g x) (g y) = c * σ (stdSympEven K m x y))
    (Q : QFormsOverF (stdSympEven K m)) : QFormsOverF (stdSympEven K m) :=
  let ginv_add : ∀ x y, g⁻¹ (x + y) = g⁻¹ x + g⁻¹ y := fun x y => g.injective (by simp [ha])
  let ginv_smul : ∀ (a : K) x, g⁻¹ (a • x) = σ.symm a • g⁻¹ x := fun a x =>
    g.injective (by simp [hs, RingEquiv.apply_symm_apply])
  let hbinv : ∀ x y, stdSympEven K m x y = c * σ (stdSympEven K m (g⁻¹ x) (g⁻¹ y)) := fun x y => by
    have := hb (g⁻¹ x) (g⁻¹ y); simp only [perm_apply_inv_self] at this; exact this
  ⟨{ toFun := fun x => c * σ (Q.1 (g⁻¹ x))
     toFun_smul := fun a x => by
       rw [ginv_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
         RingEquiv.apply_symm_apply]
       ring
     exists_companion' := ⟨stdSympEven K m, fun x y => by
       have hq := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b (g⁻¹ x) (g⁻¹ y)) Q.2
       rw [QuadraticMap.polarBilin_apply_apply] at hq
       have h1 : Q.1 (g⁻¹ x + g⁻¹ y) = Q.1 (g⁻¹ x) + Q.1 (g⁻¹ y) + stdSympEven K m (g⁻¹ x) (g⁻¹ y) := by
         rw [QuadraticMap.map_add Q.1, hq]
       rw [ginv_add, h1, map_add, map_add, mul_add, mul_add, ← hbinv x y]⟩ },
   by
     refine LinearMap.ext₂ fun x y => ?_
     rw [QuadraticMap.polarBilin_apply_apply]
     dsimp only [QuadraticMap.polar]
     have hq := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b (g⁻¹ x) (g⁻¹ y)) Q.2
     rw [QuadraticMap.polarBilin_apply_apply] at hq
     have h1 : Q.1 (g⁻¹ x + g⁻¹ y) = Q.1 (g⁻¹ x) + Q.1 (g⁻¹ y) + stdSympEven K m (g⁻¹ x) (g⁻¹ y) := by
       rw [QuadraticMap.map_add Q.1, hq]
     change c * σ (Q.1 (g⁻¹ (x + y))) - c * σ (Q.1 (g⁻¹ x)) - c * σ (Q.1 (g⁻¹ y)) = stdSympEven K m x y
     rw [ginv_add, h1, map_add, map_add, mul_add, mul_add, ← hbinv x y]
     ring⟩

/-- `Sp_{2m}(K)` acting on `O^ε` via `Q ↦ Q ∘ g⁻¹`. -/
def spOmegaF (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (ε : ℤ) :
    Subgroup (Perm (OmegaEpsF K m ε)) where
  carrier := {π | ∃ g ∈ Sp K (Fin (2 * m) → K) (stdSympEven K m),
    ∀ (Q : OmegaEpsF K m ε) x, (π Q).1.1 x = Q.1.1 (g⁻¹ x)}
  one_mem' := ⟨1, (Sp _ _ _).one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ * g₂, (Sp _ _ _).mul_mem hg₁ hg₂, fun Q x => ?_⟩
    rw [Perm.mul_apply, h₁, h₂, mul_inv_rev, Perm.mul_apply]
  inv_mem' := by
    rintro π ⟨g, hg, h⟩
    refine ⟨g⁻¹, (Sp _ _ _).inv_mem hg, fun Q x => ?_⟩
    have := h (π⁻¹ Q) (g x)
    rw [perm_apply_inv_self, perm_inv_apply_self] at this
    rw [inv_inv, ← this]

/-- `ΓSp_{2m}(K)` acting on `O^ε` via `Q ↦ c · σ(Q ∘ g⁻¹)`. -/
def gammaSpOmegaF (K : Type*) [Field K] [Fintype K] [DecidableEq K] (m : ℕ) (ε : ℤ) :
    Subgroup (Perm (OmegaEpsF K m ε)) where
  carrier := {π | ∃ (g : Perm (Fin (2 * m) → K)) (σ : K ≃+* K) (c : K),
    c ≠ 0 ∧ (∀ x y, g (x + y) = g x + g y) ∧
    (∀ (a : K) x, g (a • x) = σ a • g x) ∧
    (∀ x y, stdSympEven K m (g x) (g y) = c * σ (stdSympEven K m x y)) ∧
    ∀ (Q : OmegaEpsF K m ε) x, (π Q).1.1 x = c * σ (Q.1.1 (g⁻¹ x))}
  one_mem' := ⟨1, RingEquiv.refl K, 1, one_ne_zero, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => (one_mul _).symm, fun _ _ => by simp⟩
  mul_mem' := by
    rintro π₁ π₂ ⟨g₁, σ₁, c₁, hc₁, ha₁, hs₁, hb₁, h₁⟩ ⟨g₂, σ₂, c₂, hc₂, ha₂, hs₂, hb₂, h₂⟩
    refine ⟨g₁ * g₂, σ₂.trans σ₁, c₁ * σ₁ c₂, mul_ne_zero hc₁ (by simpa using hc₂),
      fun x y => by simp only [Perm.mul_apply, ha₂, ha₁],
      fun a x => by simp only [Perm.mul_apply, hs₂, hs₁, RingEquiv.trans_apply],
      fun x y => by simp only [Perm.mul_apply, hb₁, hb₂, map_mul, RingEquiv.trans_apply, mul_assoc],
      fun Q x => ?_⟩
    rw [Perm.mul_apply, h₁, h₂]
    simp only [mul_inv_rev, Perm.mul_apply, map_mul, mul_assoc, RingEquiv.trans_apply]
  inv_mem' := by
    rintro π ⟨g, σ, c, hc, ha, hs, hb, h⟩
    refine ⟨g⁻¹, σ.symm, σ.symm c⁻¹, by simpa using hc,
      fun x y => g.injective (by simp [ha]),
      fun a x => g.injective (by simp [hs, RingEquiv.apply_symm_apply]),
      fun x y => ?_, fun Q x => ?_⟩
    · have h0 := hb (g⁻¹ x) (g⁻¹ y)
      simp only [perm_apply_inv_self] at h0
      rw [h0, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]
    · have h0 := h (π⁻¹ Q) (g x)
      rw [perm_apply_inv_self, perm_inv_apply_self] at h0
      rw [inv_inv, h0, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hc, map_one, one_mul]

private noncomputable instance instFintypeGaloisField2 (e : ℕ) :
    Fintype (GaloisField 2 e) := Fintype.ofFinite _

private noncomputable instance instDecidableEqGaloisField2 (e : ℕ) :
    DecidableEq (GaloisField 2 e) := Classical.decEq _

/-- Family `G5` specification (`Sp_{2m}(2^f) ≤ G ≤ ΓSp_{2m}(2^f)` on `O^±`, `q = 2^f ≥ 4`, `m ≥ 3`). -/
def IsF2Q_G5 {f_poly : ℤ[X]} (G : Subgroup (Perm (Fin f_poly.natDegree))) : Prop :=
  ∃ (f m : ℕ) (ε : ℤ) (e : Fin f_poly.natDegree ≃ OmegaEpsF (GaloisField 2 f) m ε),
    2 ≤ f ∧ 3 ≤ m ∧ (ε = 1 ∨ ε = -1) ∧
    spOmegaF (GaloisField 2 f) m ε ≤ G.map (Equiv.permCongrHom e).toMonoidHom ∧
    G.map (Equiv.permCongrHom e).toMonoidHom ≤ gammaSpOmegaF (GaloisField 2 f) m ε

/-! ## 2. `hypQ0`, `quadShift`, `vecEquivQForms`, and `trAS` -/

/-- Standard hyperbolic quadratic form `Q₀(x) = ∑ i, x_{2i} x_{2i+1}` on `Fin (2 * m) → K`. -/
def hypQ0 (K : Type*) [Field K] [CharP K 2] (m : ℕ) : QuadraticForm K (Fin (2 * m) → K) where
  toFun x := ∑ i : Fin m, x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩
  toFun_smul c x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  exists_companion' := ⟨stdSympEven K m, fun x y => by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    simp only [stdSympEven, LinearMap.mk₂_apply, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    linear_combination (y ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩) * h2⟩

theorem hypQ0_polar {K : Type*} [Field K] [CharP K 2] (m : ℕ) :
    QuadraticMap.polarBilin (hypQ0 K m) = stdSympEven K m := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [QuadraticMap.polarBilin_apply_apply]
  dsimp only [QuadraticMap.polar]
  simp only [hypQ0, stdSympEven, LinearMap.mk₂_apply, QuadraticMap.coe_mk, Pi.add_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  linear_combination (y ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩) * h2

theorem stdSympEven_symm_char2 {K : Type*} [Field K] [CharP K 2] (m : ℕ)
    (x y : Fin (2 * m) → K) :
    stdSympEven K m x y = stdSympEven K m y x := by
  have hneg : ∀ a : K, -a = a := fun a =>
    (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  rw [← LinearMap.BilinForm.IsAlt.neg_eq (stdSympEven_isAlt K m), hneg]

/-- Shift of a quadratic form `Q` by `(B(v, ·))^2` in characteristic 2. -/
def quadShift {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) (v : Fin (2 * m) → K) : QFormsOverF (stdSympEven K m) :=
  ⟨{ toFun := fun x => Q.1 x + (stdSympEven K m v x) ^ 2
     toFun_smul := fun c x => by
       rw [QuadraticMap.map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
     exists_companion' := ⟨stdSympEven K m, fun x y => by
       have hq := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b x y) Q.2
       rw [QuadraticMap.polarBilin_apply_apply] at hq
       have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
       have hadd : Q.1 (x + y) = Q.1 x + Q.1 y + stdSympEven K m x y := by
         rw [QuadraticMap.map_add Q.1, hq]
       rw [hadd, map_add]
       calc Q.1 x + Q.1 y + stdSympEven K m x y + (stdSympEven K m v x + stdSympEven K m v y) ^ 2
           = Q.1 x + stdSympEven K m v x ^ 2 + (Q.1 y + stdSympEven K m v y ^ 2) + stdSympEven K m x y +
               2 * (stdSympEven K m v x * stdSympEven K m v y) := by ring
         _ = Q.1 x + stdSympEven K m v x ^ 2 + (Q.1 y + stdSympEven K m v y ^ 2) + stdSympEven K m x y := by
             rw [h2, zero_mul, add_zero]⟩ },
   by
     refine LinearMap.ext₂ fun x y => ?_
     rw [QuadraticMap.polarBilin_apply_apply]
     dsimp only [QuadraticMap.polar]
     have hq := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b x y) Q.2
     rw [QuadraticMap.polarBilin_apply_apply] at hq
     have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
     have hadd : Q.1 (x + y) = Q.1 x + Q.1 y + stdSympEven K m x y := by
       rw [QuadraticMap.map_add Q.1, hq]
     change Q.1 (x + y) + stdSympEven K m v (x + y) ^ 2 - (Q.1 x + stdSympEven K m v x ^ 2) -
       (Q.1 y + stdSympEven K m v y ^ 2) = stdSympEven K m x y
     rw [hadd, map_add]
     ring_nf
     simp only [h2, mul_zero, add_zero]⟩

@[simp] theorem quadShift_apply {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) (v x : Fin (2 * m) → K) :
    (quadShift Q v).1 x = Q.1 x + (stdSympEven K m v x) ^ 2 := rfl

theorem quadShift_zero {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) : quadShift Q 0 = Q := by
  apply Subtype.ext; ext x; simp

theorem quadShift_add {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) (u v : Fin (2 * m) → K) :
    quadShift (quadShift Q u) v = quadShift Q (u + v) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  apply Subtype.ext; ext x
  simp only [quadShift_apply, LinearMap.BilinForm.add_left]
  calc Q.1 x + stdSympEven K m u x ^ 2 + stdSympEven K m v x ^ 2
      = Q.1 x + (stdSympEven K m u x + stdSympEven K m v x) ^ 2 -
          2 * (stdSympEven K m u x * stdSympEven K m v x) := by ring
    _ = Q.1 x + (stdSympEven K m u x + stdSympEven K m v x) ^ 2 := by rw [h2, zero_mul, sub_zero]

theorem quadShift_inj {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    (Q : QFormsOverF (stdSympEven K m)) : Function.Injective (quadShift Q) := by
  intro u v h
  apply eq_of_sub_eq_zero
  apply (stdSympEven_nondeg K m).1
  intro x
  have hx : (quadShift Q u).1 x = (quadShift Q v).1 x := congrArg (fun P => P.1 x) h
  simp only [quadShift_apply] at hx
  have hsq : (stdSympEven K m (u - v) x) ^ 2 = 0 := by
    have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [LinearMap.BilinForm.sub_left]
    calc (stdSympEven K m u x - stdSympEven K m v x) ^ 2
        = stdSympEven K m u x ^ 2 - stdSympEven K m v x ^ 2 -
            2 * (stdSympEven K m u x * stdSympEven K m v x - stdSympEven K m v x ^ 2) := by ring
      _ = 0 := by rw [h2, zero_mul, sub_zero]; exact sub_eq_zero.2 (add_left_cancel hx)
  exact sq_eq_zero_iff.1 hsq

/-- Every `Q : QFormsOverF (stdSympEven K m)` is uniquely `quadShift ⟨hypQ0 K m, _⟩ v`. -/
noncomputable def vecEquivQForms {K : Type*} [Field K] [Finite K] [CharP K 2] (m : ℕ) :
    (Fin (2 * m) → K) ≃ QFormsOverF (stdSympEven K m) := by
  classical
  let q0 : QFormsOverF (stdSympEven K m) := ⟨hypQ0 K m, hypQ0_polar m⟩
  let toFun : (Fin (2 * m) → K) → QFormsOverF (stdSympEven K m) := fun v => quadShift q0 v
  let linEquivDual := (stdSympEven K m).toDual (stdSympEven_nondeg K m)
  let invFun : QFormsOverF (stdSympEven K m) → (Fin (2 * m) → K) := fun Q =>
    linEquivDual.symm
      { toFun := fun x => (frob2Equiv K).symm (Q.1 x - q0.1 x)
        map_add' := fun x y => by
          have hq1 := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b x y) Q.2
          have hq0 := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b x y) q0.2
          rw [QuadraticMap.polarBilin_apply_apply] at hq1 hq0
          have hadd1 : Q.1 (x + y) = Q.1 x + Q.1 y + stdSympEven K m x y := by
            rw [QuadraticMap.map_add Q.1, hq1]
          have hadd0 : q0.1 (x + y) = q0.1 x + q0.1 y + stdSympEven K m x y := by
            rw [QuadraticMap.map_add q0.1, hq0]
          have hsub : Q.1 (x + y) - q0.1 (x + y) = (Q.1 x - q0.1 x) + (Q.1 y - q0.1 y) := by
            rw [hadd1, hadd0]; ring
          rw [hsub, map_add]
        map_smul' := fun c x => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, ← mul_sub,
            map_mul, ← sq, ← frob2Equiv_apply c, RingEquiv.symm_apply_apply] }
  refine ⟨toFun, invFun, fun v => ?_, fun Q => ?_⟩
  · apply linEquivDual.injective
    apply LinearMap.ext; intro x
    have h1 : linEquivDual (invFun (toFun v)) x = (frob2Equiv K).symm ((toFun v).1 x - q0.1 x) :=
      LinearMap.congr_fun (linEquivDual.apply_symm_apply _) x
    have h2 : (toFun v).1 x - q0.1 x = (stdSympEven K m v x) ^ 2 := by
      change q0.1 x + (stdSympEven K m v x) ^ 2 - q0.1 x = (stdSympEven K m v x) ^ 2; ring
    rw [h1, h2, ← frob2Equiv_apply, RingEquiv.symm_apply_apply, LinearMap.BilinForm.toDual_def]
  · apply Subtype.ext; ext x
    change q0.1 x + (linEquivDual (invFun Q) x) ^ 2 = Q.1 x
    have hl : linEquivDual (invFun Q) x = (frob2Equiv K).symm (Q.1 x - q0.1 x) :=
      LinearMap.congr_fun (linEquivDual.apply_symm_apply _) x
    rw [hl, ← frob2Equiv_apply, RingEquiv.apply_symm_apply, add_sub_cancel]

/-- Any two quadratic forms polarizing to `stdSympEven K m` differ by a unique shift `quadShift`. -/
theorem exists_unique_quadShift {K : Type*} [Field K] [Finite K] [CharP K 2] {m : ℕ}
    (Q₁ Q₂ : QFormsOverF (stdSympEven K m)) : ∃! v : Fin (2 * m) → K, Q₂ = quadShift Q₁ v := by
  let q0 : QFormsOverF (stdSympEven K m) := ⟨hypQ0 K m, hypQ0_polar m⟩
  let u₁ := (vecEquivQForms m).symm Q₁
  let u₂ := (vecEquivQForms m).symm Q₂
  have h1 : Q₁ = quadShift q0 u₁ := ((vecEquivQForms m).apply_symm_apply Q₁).symm
  have h2 : Q₂ = quadShift q0 u₂ := ((vecEquivQForms m).apply_symm_apply Q₂).symm
  have hsum : u₁ + (u₁ + u₂) = u₂ := by
    ext i; simp only [Pi.add_apply]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  have hshift : Q₂ = quadShift Q₁ (u₁ + u₂) := by
    rw [h1, quadShift_add, hsum, ← h2]
  exact ⟨u₁ + u₂, hshift, fun v hv => quadShift_inj Q₁ (hv.symm.trans hshift)⟩

/-- Characteristic-2 Artin–Schreier trace `trAS f x = ∑_{k < f} x^{2^k}` on `K = 𝔽_{2^f}`. -/
def trAS (f : ℕ) {K : Type*} [Field K] (x : K) : K :=
  ∑ k ∈ Finset.range f, x ^ (2 ^ k)

theorem trAS_zero (f : ℕ) {K : Type*} [Field K] : trAS f (0 : K) = 0 := by
  simp only [trAS]
  exact Finset.sum_eq_zero fun k _ => zero_pow (pow_ne_zero k (by norm_num))

theorem trAS_add (f : ℕ) {K : Type*} [Field K] [CharP K 2] (x y : K) :
    trAS f (x + y) = trAS f x + trAS f y := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [trAS, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => add_pow_char_pow x y 2 k

theorem trAS_sq (f : ℕ) {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) (x : K) :
    trAS f (x ^ 2) = trAS f x := by
  have hq : x ^ (2 ^ f) = x := by rw [← hcard]; exact FiniteField.pow_card x
  simp only [trAS]
  have hshift : (∑ k ∈ Finset.range f, (x ^ 2) ^ (2 ^ k)) =
      ∑ k ∈ Finset.range f, x ^ (2 ^ (k + 1)) :=
    Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm 2 (2 ^ k), ← pow_succ]
  rw [hshift]
  have h1 := Finset.sum_range_succ (fun k => x ^ (2 ^ k)) f
  have h0 := Finset.sum_range_succ' (fun k => x ^ (2 ^ k)) f
  linear_combination h1 - h0 + hq - (by simp : x ^ (2 ^ 0) = x)

theorem trAS_sq_eq_self (f : ℕ) {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) (x : K) :
    trAS f x = 0 ∨ trAS f x = 1 := by
  have htr_sq : (trAS f x) ^ 2 = trAS f (x ^ 2) := by
    calc (trAS f x) ^ 2 = frobenius K 2 (trAS f x) := (frobenius_def _ _).symm
      _ = ∑ k ∈ Finset.range f, (x ^ (2 ^ k)) ^ 2 := by simp only [trAS, map_sum, frobenius_def]
      _ = trAS f (x ^ 2) := by
          simp only [trAS]
          exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul, mul_comm, pow_mul]
  have hpoly : trAS f x * (trAS f x - 1) = 0 := by
    rw [mul_sub, mul_one, ← sq, htr_sq, trAS_sq f hcard x, sub_self]
  rcases mul_eq_zero.1 hpoly with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

theorem trAS_eq_zero_iff (f : ℕ) (hf : 1 ≤ f) {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) (a : K) :
    trAS f a = 0 ↔ ∃ t : K, t + t ^ 2 = a := by
  let φ : K →+ K :=
    { toFun := fun t => t + t ^ 2
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc x + y + (x + y) ^ 2 = x + y + (x ^ 2 + 2 * x * y + y ^ 2) := by ring
          _ = (x + x ^ 2) + (y + y ^ 2) := by rw [h2, zero_mul, zero_mul]; ring }
  let trH : K →+ K := ⟨⟨trAS f, trAS_zero f⟩, trAS_add f⟩
  have hsub : φ.range ≤ trH.ker := by
    rintro _ ⟨t, rfl⟩
    change trAS f (t + t ^ 2) = 0
    rw [trAS_add, trAS_sq f hcard t]
    exact CharTwo.add_self_eq_zero _
  have hkerφ : Nat.card φ.ker = 2 := by
    letI : DecidableEq K := Classical.decEq K
    have hset : (φ.ker : Set K) = (({(0 : K), (1 : K)} : Finset K) : Set K) := by
      ext t
      simp only [AddMonoidHom.mem_ker, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      change t + t ^ 2 = 0 ↔ t = 0 ∨ t = 1
      have hneg : ∀ x : K, -x = x := fun x =>
        (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)).symm
      have hfac : t + t ^ 2 = t * (t - 1) := by rw [mul_sub, mul_one, sub_eq_add_neg, hneg, sq, add_comm]
      rw [hfac, mul_eq_zero, sub_eq_zero]
    change Nat.card (φ.ker : Set K) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair zero_ne_one]
  have hcard_K : Nat.card K = 2 ^ f := Nat.card_eq_fintype_card.trans hcard
  have h1 : Nat.card φ.range * Nat.card φ.ker = Nat.card K := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm,
      ← AddSubgroup.index_eq_card]
    exact AddSubgroup.card_mul_index φ.ker
  rw [hkerφ, hcard_K] at h1
  have hker_le : Nat.card trH.ker ≤ 2 ^ (f - 1) := by
    letI : DecidableEq K := Classical.decEq K
    let p : K[X] := ∑ k ∈ Finset.range f, (X : K[X]) ^ (2 ^ k)
    have hpne : p ≠ 0 := fun h0 => by
      have hcoeff := congrArg (Polynomial.lcoeff K (2 ^ (f - 1))) h0
      rw [map_sum, map_zero] at hcoeff
      simp only [p, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow] at hcoeff
      have hsum : (∑ k ∈ Finset.range f, if (2 ^ (f - 1) : ℕ) = 2 ^ k then (1 : K) else 0) = 1 := by
        rw [Finset.sum_eq_single (f - 1)]
        · simp
        · intro k _ hne'; rw [if_neg]; intro he
          exact hne' ((Nat.pow_right_injective (by norm_num)).eq_iff.1 he.symm)
        · intro hmem; exact absurd (Finset.mem_range.2 (by omega)) hmem
      rw [hsum] at hcoeff; exact one_ne_zero hcoeff
    have hpdeg : p.natDegree ≤ 2 ^ (f - 1) :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk =>
        (Polynomial.natDegree_X_pow_le _).trans
          (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.1 hk; omega)))
    let S : Finset K := Finset.univ.filter fun x : K => trAS f x = 0
    have hS : S ⊆ p.roots.toFinset := fun x hx => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot,
        ← Polynomial.coe_evalRingHom, map_sum]
      simpa [p, trAS] using (Finset.mem_filter.1 hx).2
    calc Nat.card trH.ker
          = Nat.card S := Nat.card_congr (Equiv.subtypeEquivRight fun x => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
      _ = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hS
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' _
      _ ≤ 2 ^ (f - 1) := hpdeg
  have hpow2 : 2 ^ f = 2 * 2 ^ (f - 1) := by
    have hf' : f = (f - 1) + 1 := by omega
    conv_lhs => rw [hf', pow_succ']
  have heq_sub : φ.range = trH.ker := by
    by_contra hne
    have hlt : Nat.card φ.range < Nat.card trH.ker :=
      AddSubgroup.card_lt_of_lt (lt_of_le_of_ne hsub hne)
    omega
  constructor
  · intro ha
    have ha' : a ∈ trH.ker := ha
    rw [← heq_sub] at ha'
    exact ha'
  · rintro ⟨t, rfl⟩
    exact hsub ⟨t, rfl⟩

theorem card_trAS_eq_zero (f : ℕ) (hf : 1 ≤ f) {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 2 ^ f) :
    2 * (Finset.univ.filter fun x : K => trAS f x = 0).card = Fintype.card K := by
  let φ : K →+ K :=
    { toFun := fun t => t + t ^ 2
      map_zero' := by simp
      map_add' := fun x y => by
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        calc x + y + (x + y) ^ 2 = x + y + (x ^ 2 + 2 * x * y + y ^ 2) := by ring
          _ = (x + x ^ 2) + (y + y ^ 2) := by rw [h2, zero_mul, zero_mul]; ring }
  have hkerφ : Nat.card φ.ker = 2 := by
    have hset : (φ.ker : Set K) = (({(0 : K), (1 : K)} : Finset K) : Set K) := by
      ext t
      simp only [AddMonoidHom.mem_ker, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      change t + t ^ 2 = 0 ↔ t = 0 ∨ t = 1
      have hneg : ∀ x : K, -x = x := fun x =>
        (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero x)).symm
      have hfac : t + t ^ 2 = t * (t - 1) := by rw [mul_sub, mul_one, sub_eq_add_neg, hneg, sq, add_comm]
      rw [hfac, mul_eq_zero, sub_eq_zero]
    change Nat.card (φ.ker : Set K) = 2
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_pair zero_ne_one]
  have h1 : Nat.card φ.range * Nat.card φ.ker = Nat.card K := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm,
      ← AddSubgroup.index_eq_card]
    exact AddSubgroup.card_mul_index φ.ker
  have hrange : Nat.card φ.range = (Finset.univ.filter fun x : K => trAS f x = 0).card := by
    have heq : (φ.range : Set K) = ((Finset.univ.filter fun x : K => trAS f x = 0 : Finset K) : Set K) := by
      ext x; simp [φ, trAS_eq_zero_iff f hf hcard]
    change Nat.card (φ.range : Set K) = _
    rw [heq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hrange, hkerφ, Nat.card_eq_fintype_card, mul_comm] at h1
  exact h1

theorem exists_trAS_eq_one (f : ℕ) (hf : 1 ≤ f) {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 2 ^ f) : ∃ a : K, trAS f a = 1 := by
  have hc := card_trAS_eq_zero f hf hcard
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have hlt : (Finset.univ.filter fun x : K => trAS f x = 0).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ⟨a, (trAS_sq_eq_self f hcard a).resolve_left ha⟩

/-! ## 3. Binary counts, inductive convolution, and `|OmegaEpsF|` -/

/-- Exact zero- and nonzero-fiber counts for `q(x₀, x₁) = x₀ x₁ + (v₀ x₁ + v₁ x₀)^2` over `𝔽_{2^f}`. -/
theorem binary_quad_counts {f : ℕ} (hf : 1 ≤ f) {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [CharP K 2] (hcard : Fintype.card K = 2 ^ f) (v₀ v₁ : K) :
    let q := Fintype.card K
    let ε : ℤ := if trAS f (v₀ * v₁) = 0 then 1 else -1
    (((Finset.univ : Finset (K × K)).filter fun x => x.1 * x.2 + (v₀ * x.2 + v₁ * x.1) ^ 2 = 0).card : ℤ) =
      (q : ℤ) + ε * ((q : ℤ) - 1) ∧
    ∀ c : K, c ≠ 0 →
      (((Finset.univ : Finset (K × K)).filter fun x => x.1 * x.2 + (v₀ * x.2 + v₁ * x.1) ^ 2 = c).card : ℤ) =
        (q : ℤ) - ε := by
  classical
  let q := Fintype.card K
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  let Q2 : K × K → K := fun x => x.1 * x.2 + (v₀ * x.2 + v₁ * x.1) ^ 2
  have hQ2_scale : ∀ (s : K) (x : K × K), Q2 (s * x.1, s * x.2) = s ^ 2 * Q2 x := fun s x => by
    dsimp [Q2]; ring
  -- Nonzero fibers all have the same cardinality via `s ↦ s^2` bijectivity on `Kˣ`.
  have hfib_eq : ∀ c₁ c₂ : K, c₁ ≠ 0 → c₂ ≠ 0 →
      ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c₁).card =
      ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c₂).card := by
    intro c₁ c₂ hc₁ hc₂
    let s : K := (frob2Equiv K).symm (c₂ / c₁)
    have hs2 : s ^ 2 = c₂ / c₁ := by
      rw [← frob2Equiv_apply, RingEquiv.apply_symm_apply]
    have hs : s ≠ 0 := fun h0 => div_ne_zero hc₂ hc₁ (by rw [← hs2, h0]; simp)
    refine Finset.card_bij (fun x _ => (s * x.1, s * x.2)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [hQ2_scale, hx, hs2, div_mul_cancel₀ _ hc₁]
    · intro x _ y _ hxy
      exact Prod.ext (mul_left_cancel₀ hs (congrArg Prod.fst hxy))
        (mul_left_cancel₀ hs (congrArg Prod.snd hxy))
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(s⁻¹ * y.1, s⁻¹ * y.2), ?_, Prod.ext (mul_inv_cancel_left₀ hs _) (mul_inv_cancel_left₀ hs _)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hQ2_scale, hy, inv_pow, hs2, inv_div, div_mul_cancel₀ _ hc₂]
  have hsum_fibs : ∀ c₀ : K, c₀ ≠ 0 →
      ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = 0).card +
        (q - 1) * ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c₀).card = q * q := by
    intro c₀ hc₀
    have htot : ∑ c : K, ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c).card =
        Fintype.card (K × K) := by
      rw [← Finset.card_biUnion (fun a _ b _ hab =>
        Finset.disjoint_filter.2 fun _ _ ha hb => hab (ha.symm.trans hb))]
      have hunion : (Finset.univ.biUnion fun c : K => (Finset.univ : Finset (K × K)).filter fun x => Q2 x = c) =
          Finset.univ := by ext x; simp
      rw [hunion, Finset.card_univ]
    rw [Fintype.card_prod, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at htot
    have herase : (∑ c ∈ Finset.univ.erase (0 : K),
        ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c).card) =
        (q - 1) * ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c₀).card := by
      rw [Finset.sum_congr rfl fun c hc => hfib_eq c c₀ (Finset.mem_erase.1 hc).1 hc₀,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    rw [herase] at htot
    exact htot
  have hq_ge : 2 ≤ q := by dsimp [q]; rw [hcard]; exact Nat.le_self_pow (by omega) 2
  by_cases htr : trAS f (v₀ * v₁) = 0
  · simp only [htr, ↓reduceIte, one_mul]
    obtain ⟨t, ht⟩ := (trAS_eq_zero_iff f hf hcard (v₀ * v₁)).1 htr
    have hsplit : ∃ e : (K × K) ≃ (K × K), ∀ x, Q2 x = (e x).1 * (e x).2 := by
      by_cases hv1 : v₁ = 0
      · subst hv1
        refine ⟨{ toFun := fun x => (x.1 + v₀ ^ 2 * x.2, x.2)
                  invFun := fun y => (y.1 + v₀ ^ 2 * y.2, y.2)
                  left_inv := fun x => Prod.ext (by linear_combination (v₀ ^ 2 * x.2) * h2) rfl
                  right_inv := fun y => Prod.ext (by linear_combination (v₀ ^ 2 * y.2) * h2) rfl },
          fun x => by dsimp [Q2]; ring⟩
      · refine ⟨{ toFun := fun x => (v₁ * x.1 + (v₀ + t / v₁) * x.2,
                      v₁ * x.1 + (v₀ + (t + 1) / v₁) * x.2)
                  invFun := fun y =>
                    ((y.1 + (v₀ + t / v₁) * (v₁ * (y.1 + y.2))) / v₁,
                      v₁ * (y.1 + y.2))
                  left_inv := fun x => by
                    dsimp only
                    have hsum : (v₁ * x.1 + (v₀ + t / v₁) * x.2) +
                        (v₁ * x.1 + (v₀ + (t + 1) / v₁) * x.2) = x.2 / v₁ := by
                      field_simp [hv1]
                      linear_combination (v₁ ^ 2 * x.1 + v₀ * v₁ * x.2 + t * x.2) * h2
                    rw [hsum, mul_div_cancel₀ _ hv1]
                    refine Prod.ext ?_ rfl
                    field_simp [hv1]
                    linear_combination (v₀ * v₁ * x.2 + t * x.2) * h2
                  right_inv := fun y => by
                    dsimp only
                    refine Prod.ext ?_ ?_
                    · rw [mul_div_cancel₀ _ hv1]
                      linear_combination ((v₀ + t / v₁) * (v₁ * (y.1 + y.2))) * h2
                    · rw [mul_div_cancel₀ _ hv1]
                      have h1 : (v₀ + t / v₁) * (v₁ * (y.1 + y.2)) = (v₀ * v₁ + t) * (y.1 + y.2) := by
                        field_simp [hv1]
                      have h2' : (v₀ + (t + 1) / v₁) * (v₁ * (y.1 + y.2)) = (v₀ * v₁ + t + 1) * (y.1 + y.2) := by
                        field_simp [hv1]; ring
                      rw [h1, h2']
                      linear_combination (y.1 + (v₀ * v₁ + t) * (y.1 + y.2)) * h2 },
          fun x => by
            dsimp only [Q2, Equiv.coe_fn_mk]
            have ht' : t + t ^ 2 = v₀ * v₁ := ht
            field_simp [hv1]
            linear_combination -(v₁ ^ 2 * t * x.1 * x.2 + v₀ * v₁ * t * x.2 ^ 2 + v₀ * v₁ * x.2 ^ 2) * h2 -
              x.2 ^ 2 * ht'⟩
    obtain ⟨e, he⟩ := hsplit
    have hZ : ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = 0).card = 2 * q - 1 := by
      have hcard_eq : ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = 0).card =
          ((Finset.univ : Finset (K × K)).filter fun y => y.1 * y.2 = 0).card := by
        refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← he x, hx]
        · intro y hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [he, e.apply_symm_apply, hy]
      rw [hcard_eq]
      have hU : ((Finset.univ : Finset (K × K)).filter fun y => y.1 * y.2 = 0) =
          ({(0 : K)} ×ˢ (Finset.univ : Finset K)) ∪ ((Finset.univ : Finset K) ×ˢ {(0 : K)}) := by
        ext ⟨a, b⟩; simp [mul_eq_zero, eq_comm]
      have hI : ({(0 : K)} ×ˢ (Finset.univ : Finset K)) ∩ ((Finset.univ : Finset K) ×ˢ {(0 : K)}) =
          {((0 : K), (0 : K))} := by ext ⟨a, b⟩; simp [eq_comm]
      rw [hU, Finset.card_union, hI]
      simp [q, two_mul]
    refine ⟨by rw [hZ]; omega, fun c hc => ?_⟩
    have hsf := hsum_fibs c hc
    rw [hZ] at hsf
    have hmul : (q - 1) * ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c).card =
        (q - 1) * (q - 1) := by
      have hq1 : 1 ≤ q := by omega
      have h2q1 : 1 ≤ 2 * q := by omega
      zify [hq1, h2q1] at hsf ⊢; nlinarith
    have hfc := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
    rw [hfc]; omega
  · simp only [htr, ↓reduceIte]
    have hZ : ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = 0).card = 1 := by
      have hset : ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = 0) = {((0 : K), (0 : K))} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro h0
          have hv1 : v₁ ≠ 0 := fun h => htr (by rw [h, mul_zero, trAS_zero])
          by_cases hb : b = 0
          · subst hb
            simp only [Q2, mul_zero, zero_add, sq_eq_zero_iff, mul_eq_zero] at h0
            exact ⟨h0.resolve_left hv1, rfl⟩
          · exfalso
            apply htr
            rw [trAS_eq_zero_iff f hf hcard]
            let s : K := v₁ * (a / b) + v₀
            refine ⟨v₁ * s, ?_⟩
            have hdiv : a / b + s ^ 2 = 0 := by
              have hdiv0 : Q2 (a, b) / b ^ 2 = 0 := by rw [h0, zero_div]
              rw [← hdiv0]
              dsimp only [Q2, s]
              field_simp [hb]
              ring
            have hmul : v₁ * (a / b) = s + v₀ := by
              dsimp only [s]; linear_combination -v₀ * h2
            calc v₁ * s + (v₁ * s) ^ 2 = v₁ * (s + v₁ * s ^ 2) := by ring
              _ = v₁ * (v₁ * (a / b) + v₀ + v₁ * s ^ 2) := by
                    rw [show s = v₁ * (a / b) + v₀ from rfl]
              _ = v₁ * (v₁ * (a / b + s ^ 2) + v₀) := by ring
              _ = v₁ * (v₁ * 0 + v₀) := by rw [hdiv]
              _ = v₀ * v₁ := by ring
        · rintro ⟨rfl, rfl⟩; simp [Q2]
      rw [hset, Finset.card_singleton]
    refine ⟨by rw [hZ]; ring, fun c hc => ?_⟩
    have hsf := hsum_fibs c hc
    rw [hZ] at hsf
    have hmul : (q - 1) * ((Finset.univ : Finset (K × K)).filter fun x => Q2 x = c).card =
        (q - 1) * (q + 1) := by
      have hq1 : 1 ≤ q := by omega
      zify [hq1] at hsf ⊢; nlinarith
    have hfc := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1) hmul
    rw [hfc]; omega

/-- Convolution step for fiber counts of `Q₁(x) + Q₂(y)` over a char-2 finite field `K`. -/
private theorem quad_conv_counts {K V₁ V₂ : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (Q₁ : V₁ → K) (Q₂ : V₂ → K) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ε₁ ε₂ : ℤ)
    (hZ₁ : ((Finset.univ.filter fun x => Q₁ x = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * a - 1) + ε₁ * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (a - 1))
    (hN₁ : ∀ c : K, c ≠ 0 → ((Finset.univ.filter fun x => Q₁ x = c).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * a - 1) - ε₁ * (Fintype.card K : ℤ) ^ (a - 1))
    (hZ₂ : ((Finset.univ.filter fun y => Q₂ y = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * b - 1) + ε₂ * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (b - 1))
    (hN₂ : ∀ c : K, c ≠ 0 → ((Finset.univ.filter fun y => Q₂ y = c).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * b - 1) - ε₂ * (Fintype.card K : ℤ) ^ (b - 1)) :
    (((Finset.univ : Finset (V₁ × V₂)).filter fun p => Q₁ p.1 + Q₂ p.2 = 0).card : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * (a + b) - 1) +
        (ε₁ * ε₂) * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (a + b - 1) ∧
    ∀ c : K, c ≠ 0 →
      (((Finset.univ : Finset (V₁ × V₂)).filter fun p => Q₁ p.1 + Q₂ p.2 = c).card : ℤ) =
        (Fintype.card K : ℤ) ^ (2 * (a + b) - 1) -
          (ε₁ * ε₂) * (Fintype.card K : ℤ) ^ (a + b - 1) := by
  let q : ℤ := (Fintype.card K : ℤ)
  have hfib_sum : ∀ c : K,
      (((Finset.univ : Finset (V₁ × V₂)).filter fun p => Q₁ p.1 + Q₂ p.2 = c).card : ℤ) =
      ∑ d : K, ((Finset.univ.filter fun x : V₁ => Q₁ x = d).card : ℤ) *
        ((Finset.univ.filter fun y : V₂ => Q₂ y = c + d).card : ℤ) := by
    intro c
    have hnat : ((Finset.univ : Finset (V₁ × V₂)).filter fun p => Q₁ p.1 + Q₂ p.2 = c).card =
        ∑ d : K, (Finset.univ.filter fun x : V₁ => Q₁ x = d).card *
          (Finset.univ.filter fun y : V₂ => Q₂ y = c + d).card := by
      have hpart : ((Finset.univ : Finset (V₁ × V₂)).filter fun p => Q₁ p.1 + Q₂ p.2 = c) =
          Finset.univ.biUnion fun d : K =>
            (Finset.univ.filter fun x : V₁ => Q₁ x = d) ×ˢ
              (Finset.univ.filter fun y : V₂ => Q₂ y = c + d) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product]
        constructor
        · intro h; refine ⟨Q₁ x, rfl, ?_⟩
          rw [← h, add_comm (Q₁ x) (Q₂ y), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        · rintro ⟨d, rfl, h⟩
          rw [h, ← add_assoc, add_comm (Q₁ x) c, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hpart, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun d _ => Finset.card_product _ _
      · intro d₁ _ d₂ _ hne
        exact Finset.disjoint_left.2 fun ⟨x, y⟩ h1 h2 => by
          simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
          exact hne (h1.1.2.symm.trans h2.1.2)
    rw [hnat]; push_cast; rfl
  have hexp1 : q ^ (2 * (a + b) - 1) = q * q ^ (2 * a - 1) * q ^ (2 * b - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hexp2 : q ^ (a + b - 1) = q * q ^ (a - 1) * q ^ (b - 1) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  constructor
  · rw [hfib_sum 0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
    simp only [zero_add]
    have herase : (∑ d ∈ Finset.univ.erase (0 : K),
        ((Finset.univ.filter fun x : V₁ => Q₁ x = d).card : ℤ) *
          ((Finset.univ.filter fun y : V₂ => Q₂ y = d).card : ℤ)) =
        (q - 1) * ((q ^ (2 * a - 1) - ε₁ * q ^ (a - 1)) * (q ^ (2 * b - 1) - ε₂ * q ^ (b - 1))) := by
      rw [Finset.sum_congr rfl fun d hd => by
            rw [hN₁ d (Finset.mem_erase.1 hd).1, hN₂ d (Finset.mem_erase.1 hd).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul]
      have hq1 : 1 ≤ Fintype.card K := Fintype.card_pos
      simp [q, Int.ofNat_sub hq1]
    rw [herase, hZ₁, hZ₂, hexp1, hexp2]; ring
  · intro c hc
    rw [hfib_sum c, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩)]
    rw [add_zero, CharTwo.add_self_eq_zero, hZ₁, hN₂ c hc, hN₁ c hc, hZ₂]
    have herase : (∑ d ∈ (Finset.univ.erase (0 : K)).erase c,
        ((Finset.univ.filter fun x : V₁ => Q₁ x = d).card : ℤ) *
          ((Finset.univ.filter fun y : V₂ => Q₂ y = c + d).card : ℤ)) =
        (q - 2) * ((q ^ (2 * a - 1) - ε₁ * q ^ (a - 1)) * (q ^ (2 * b - 1) - ε₂ * q ^ (b - 1))) := by
      rw [Finset.sum_congr rfl fun d hd => by
            have hdc : d ≠ c := (Finset.mem_erase.1 hd).1
            have hd0 : d ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hd).2).1
            have hcd0 : c + d ≠ 0 := fun h => hdc (by
              have := congrArg (c + ·) h
              rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at this)
            rw [hN₁ d hd0, hN₂ (c + d) hcd0],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, nsmul_eq_mul]
      have hq2 : 2 ≤ Fintype.card K := by
        have : 1 < Fintype.card K := Fintype.one_lt_card
        omega
      simp only [q]
      have : ((Fintype.card K - 1 - 1 : ℕ) : ℤ) = (Fintype.card K : ℤ) - 2 := by omega
      rw [this]
    rw [herase, hexp1, hexp2]; ring

/-- Exact zero- and nonzero-fiber counts of `quadShift ⟨hypQ0 K m, _⟩ v` for every `m ≥ 1`. -/
theorem quad_sum_counts {f m : ℕ} (hf : 1 ≤ f) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) (v : Fin (2 * m) → K) :
    let q := Fintype.card K
    let ε : ℤ := if trAS f (hypQ0 K m v) = 0 then 1 else -1
    (zeroCountF (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ v).1 : ℤ) =
      (q : ℤ) ^ (2 * m - 1) + ε * ((q : ℤ) - 1) * (q : ℤ) ^ (m - 1) ∧
    ∀ c : K, c ≠ 0 →
      (((Finset.univ : Finset (Fin (2 * m) → K)).filter fun x =>
          (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ v).1 x = c).card : ℤ) =
        (q : ℤ) ^ (2 * m - 1) - ε * (q : ℤ) ^ (m - 1) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => (eq_neg_of_add_eq_zero_left (CharTwo.add_self_eq_zero a)).symm
  have hQ_exp : ∀ (r : ℕ) (w x : Fin (2 * r) → K),
      (quadShift ⟨hypQ0 K r, hypQ0_polar r⟩ w).1 x =
      ∑ i : Fin r, (x ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ +
        (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ +
         w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩) ^ 2) := by
    intro r w x
    change hypQ0 K r x + (stdSympEven K r w x) ^ 2 = _
    dsimp only [hypQ0, QuadraticMap.coe_mk, stdSympEven, LinearMap.mk₂_apply]
    have hsq_sum : (∑ i : Fin r, (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ -
        w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩)) ^ 2 =
        ∑ i : Fin r, (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ +
        w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩) ^ 2 := by
      calc (∑ i : Fin r, (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ -
              w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩)) ^ 2
          = frobenius K 2 (∑ i : Fin r, (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ -
              w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩)) := (frobenius_def _ _).symm
        _ = ∑ i : Fin r, (w ⟨2 * i.1, by omega⟩ * x ⟨2 * i.1 + 1, by omega⟩ -
              w ⟨2 * i.1 + 1, by omega⟩ * x ⟨2 * i.1, by omega⟩) ^ 2 := by
              simp only [map_sum, frobenius_def]
        _ = _ := Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg, hneg]
    rw [hsq_sum, ← Finset.sum_add_distrib]
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      let e1 : (Fin (2 * 1) → K) ≃ (K × K) :=
        { toFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
          invFun := fun p j => if j.1 = 0 then p.1 else p.2
          left_inv := fun x => by ext j; fin_cases j <;> rfl
          right_inv := fun ⟨a, b⟩ => rfl }
      have he1 : ∀ x : Fin (2 * 1) → K,
          (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v).1 x =
          (e1 x).1 * (e1 x).2 + (v ⟨0, by omega⟩ * (e1 x).2 + v ⟨1, by omega⟩ * (e1 x).1) ^ 2 := by
        intro x; rw [hQ_exp 1 v x, Fin.sum_univ_one]; rfl
      have hhyp1 : hypQ0 K 1 v = v ⟨0, by omega⟩ * v ⟨1, by omega⟩ := by
        simp [hypQ0]
      have hbin := binary_quad_counts hf hcard (v ⟨0, by omega⟩) (v ⟨1, by omega⟩)
      have hcard_fib : ∀ c : K,
          ((Finset.univ : Finset (Fin (2 * 1) → K)).filter fun x =>
            (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v).1 x = c).card =
          ((Finset.univ : Finset (K × K)).filter fun y =>
            y.1 * y.2 + (v ⟨0, by omega⟩ * y.2 + v ⟨1, by omega⟩ * y.1) ^ 2 = c).card := fun c => by
        refine Finset.card_bij (fun x _ => e1 x) ?_ (fun _ _ _ _ h => e1.injective h) ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← he1 x, hx]
        · intro y hy; refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rw [he1, e1.apply_symm_apply, hy]
      rw [hhyp1]
      refine ⟨?_, fun c hc => ?_⟩
      · simpa only [zeroCountF, hcard_fib 0, show 2 * (0 + 1) - 1 = 1 from rfl,
          show 0 + 1 - 1 = 0 from rfl, pow_one, pow_zero, mul_one] using hbin.1
      · simpa only [hcard_fib c, show 2 * (0 + 1) - 1 = 1 from rfl,
          show 0 + 1 - 1 = 0 from rfl, pow_one, pow_zero, mul_one] using hbin.2 c hc
    · have hm1 : 1 ≤ m := by omega
      let v₁ : Fin (2 * m) → K := fun j => v ⟨j.1, by omega⟩
      let v₂ : Fin (2 * 1) → K := fun j => v ⟨2 * m + j.1, by omega⟩
      let eSplit : (Fin (2 * (m + 1)) → K) ≃ (Fin (2 * m) → K) × (Fin (2 * 1) → K) :=
        { toFun := fun x => (fun j => x ⟨j.1, by omega⟩, fun j => x ⟨2 * m + j.1, by omega⟩)
          invFun := fun p j => if h : j.1 < 2 * m then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - 2 * m, by omega⟩
          left_inv := fun x => by
            ext j; dsimp; split_ifs with h
            · rfl
            · congr 1; apply Fin.ext; dsimp; omega
          right_inv := fun ⟨p1, p2⟩ => by
            refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
            · simp [j.2]
            · have hn : ¬ 2 * m + j.1 < 2 * m := by omega
              simp [hn] }
      have hsplit_Q : ∀ x : Fin (2 * (m + 1)) → K,
          (quadShift ⟨hypQ0 K (m + 1), hypQ0_polar (m + 1)⟩ v).1 x =
          (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ v₁).1 (eSplit x).1 +
          (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 (eSplit x).2 := by
        intro x
        rw [hQ_exp (m + 1) v x, hQ_exp m v₁, hQ_exp 1 v₂, Fin.sum_univ_castSucc, Fin.sum_univ_one]
        rfl
      have hhyp_split : hypQ0 K (m + 1) v = hypQ0 K m v₁ + hypQ0 K 1 v₂ := by
        simp only [hypQ0, QuadraticMap.coe_mk]
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_one]
        rfl
      have hε_mul : (if trAS f (hypQ0 K (m + 1) v) = 0 then (1 : ℤ) else -1) =
          (if trAS f (hypQ0 K m v₁) = 0 then (1 : ℤ) else -1) *
          (if trAS f (hypQ0 K 1 v₂) = 0 then (1 : ℤ) else -1) := by
        rw [hhyp_split, trAS_add]
        rcases trAS_sq_eq_self f hcard (hypQ0 K m v₁) with h1 | h1 <;>
        rcases trAS_sq_eq_self f hcard (hypQ0 K 1 v₂) with h2' | h2' <;>
        simp [h1, h2', CharTwo.add_self_eq_zero]
      have ih1 := ih hm1 v₁ hQ_exp
      have ih2 : (zeroCountF (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 : ℤ) =
          (Fintype.card K : ℤ) ^ (2 * 1 - 1) +
            (if trAS f (hypQ0 K 1 v₂) = 0 then (1 : ℤ) else -1) *
              ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (1 - 1) ∧
          ∀ c : K, c ≠ 0 →
            (((Finset.univ : Finset (Fin (2 * 1) → K)).filter fun x =>
                (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 x = c).card : ℤ) =
              (Fintype.card K : ℤ) ^ (2 * 1 - 1) -
                (if trAS f (hypQ0 K 1 v₂) = 0 then (1 : ℤ) else -1) * (Fintype.card K : ℤ) ^ (1 - 1) := by
        let e1 : (Fin (2 * 1) → K) ≃ (K × K) :=
          { toFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
            invFun := fun p j => if j.1 = 0 then p.1 else p.2
            left_inv := fun x => by ext j; fin_cases j <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have he1 : ∀ x : Fin (2 * 1) → K,
            (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 x =
            (e1 x).1 * (e1 x).2 + (v₂ ⟨0, by omega⟩ * (e1 x).2 + v₂ ⟨1, by omega⟩ * (e1 x).1) ^ 2 := by
          intro x; rw [hQ_exp 1 v₂ x, Fin.sum_univ_one]; rfl
        have hhyp1 : hypQ0 K 1 v₂ = v₂ ⟨0, by omega⟩ * v₂ ⟨1, by omega⟩ := by
          simp [hypQ0]
        have hbin := binary_quad_counts hf hcard (v₂ ⟨0, by omega⟩) (v₂ ⟨1, by omega⟩)
        have hcard_fib : ∀ c : K,
            ((Finset.univ : Finset (Fin (2 * 1) → K)).filter fun x =>
              (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 x = c).card =
            ((Finset.univ : Finset (K × K)).filter fun y =>
              y.1 * y.2 + (v₂ ⟨0, by omega⟩ * y.2 + v₂ ⟨1, by omega⟩ * y.1) ^ 2 = c).card := fun c => by
          refine Finset.card_bij (fun x _ => e1 x) ?_ (fun _ _ _ _ h => e1.injective h) ?_
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [← he1 x, hx]
          · intro y hy; refine ⟨e1.symm y, ?_, e1.apply_symm_apply y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [he1, e1.apply_symm_apply, hy]
        rw [hhyp1]
        exact ⟨by simpa only [zeroCountF, hcard_fib 0, show 2 * 1 - 1 = 1 from rfl,
            show 1 - 1 = 0 from rfl, pow_one, pow_zero, mul_one] using hbin.1,
          fun c hc => by simpa only [hcard_fib c, show 2 * 1 - 1 = 1 from rfl,
            show 1 - 1 = 0 from rfl, pow_one, pow_zero, mul_one] using hbin.2 c hc⟩
      have hconv := quad_conv_counts
        (fun x => (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ v₁).1 x)
        (fun y => (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 y)
        m 1 hm1 le_rfl _ _ ih1.1 ih1.2 ih2.1 ih2.2
      have hcard_eq : ∀ c : K,
          ((Finset.univ : Finset (Fin (2 * (m + 1)) → K)).filter fun x =>
            (quadShift ⟨hypQ0 K (m + 1), hypQ0_polar (m + 1)⟩ v).1 x = c).card =
          ((Finset.univ : Finset ((Fin (2 * m) → K) × (Fin (2 * 1) → K))).filter fun p =>
            (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ v₁).1 p.1 +
              (quadShift ⟨hypQ0 K 1, hypQ0_polar 1⟩ v₂).1 p.2 = c).card := fun c => by
        refine Finset.card_bij (fun x _ => eSplit x) ?_ (fun _ _ _ _ h => eSplit.injective h) ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [← hsplit_Q x, hx]
        · intro p hp; refine ⟨eSplit.symm p, ?_, eSplit.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [hsplit_Q, eSplit.apply_symm_apply, hp]
      rw [hε_mul]
      exact ⟨by simpa only [zeroCountF, hcard_eq 0] using hconv.1,
        fun c hc => by simpa only [hcard_eq c] using hconv.2 c hc⟩

/-- Characterization of `quadShift P.1 v ∈ OmegaEpsF K m ε`: holds iff `trAS f (P.1.1 v) = 0`. -/
theorem quadShift_mem_OmegaEpsF_iff {f m : ℕ} (hf : 1 ≤ f) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (P : OmegaEpsF K m ε) (v : Fin (2 * m) → K) :
    ((zeroCountF (quadShift P.1 v).1 : ℤ) =
      (Fintype.card K : ℤ) ^ (2 * m - 1) +
        ε * ((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (m - 1)) ↔
    trAS f (P.1.1 v) = 0 := by
  let q0 : QFormsOverF (stdSympEven K m) := ⟨hypQ0 K m, hypQ0_polar m⟩
  let u := (vecEquivQForms m).symm P.1
  have hP : P.1 = quadShift q0 u := ((vecEquivQForms m).apply_symm_apply P.1).symm
  have hPv : quadShift P.1 v = quadShift q0 (u + v) := by rw [hP, quadShift_add]
  have hc1 := (quad_sum_counts hf hm hcard u).1
  have hc2 := (quad_sum_counts hf hm hcard (u + v)).1
  have hq2 : 2 ≤ Fintype.card K := by rw [hcard]; exact Nat.le_self_pow (by omega) 2
  have hfac_ne : (((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (m - 1)) ≠ 0 :=
    mul_ne_zero (by omega) (pow_ne_zero _ (by omega))
  have hεu : (if trAS f (hypQ0 K m u) = 0 then (1 : ℤ) else -1) = ε := by
    have h1 := P.2
    rw [hP] at h1
    have heq := hc1.symm.trans h1
    have hmul : ((if trAS f (hypQ0 K m u) = 0 then (1 : ℤ) else -1) - ε) *
        (((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (m - 1)) = 0 := by linear_combination heq
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hfac_ne)
  have htr_rel : trAS f (hypQ0 K m (u + v)) = trAS f (hypQ0 K m u) + trAS f (P.1.1 v) := by
    have hhyp : hypQ0 K m (u + v) = hypQ0 K m u + hypQ0 K m v + stdSympEven K m u v := by
      have hpol := congrArg (fun b : LinearMap.BilinForm K (Fin (2 * m) → K) => b u v) (hypQ0_polar (K := K) m)
      rw [QuadraticMap.polarBilin_apply_apply] at hpol
      rw [QuadraticMap.map_add (hypQ0 K m), hpol]
    have hPv_val : P.1.1 v = hypQ0 K m v + (stdSympEven K m u v) ^ 2 := by rw [hP]; rfl
    rw [hhyp, hPv_val, trAS_add, trAS_add, trAS_add, trAS_sq f hcard]
    ring
  rw [hPv, hc2]
  constructor
  · intro h
    have hεuv : (if trAS f (hypQ0 K m (u + v)) = 0 then (1 : ℤ) else -1) = ε := by
      have hmul : ((if trAS f (hypQ0 K m (u + v)) = 0 then (1 : ℤ) else -1) - ε) *
          (((Fintype.card K : ℤ) - 1) * (Fintype.card K : ℤ) ^ (m - 1)) = 0 := by linear_combination h
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hfac_ne)
    have hsame : trAS f (hypQ0 K m (u + v)) = trAS f (hypQ0 K m u) := by
      rcases trAS_sq_eq_self f hcard (hypQ0 K m (u + v)) with h1 | h1 <;>
      rcases trAS_sq_eq_self f hcard (hypQ0 K m u) with h2 | h2 <;>
      simp [h1, h2] at hεu hεuv ⊢ <;> linarith
    have hadd0 := htr_rel.symm.trans hsame
    have h := congrArg (trAS f (hypQ0 K m u) + ·) hadd0
    simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using h
  · intro h0
    rw [htr_rel, h0, add_zero, hεu]

/-- Exact cardinality of `OmegaEpsF K m ε`: `2 * |OmegaEpsF K m ε| = q^m (q^m + ε)`. -/
theorem card_OmegaEpsF_mul_two {f m : ℕ} (hf : 1 ≤ f) (hm : 1 ≤ m)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (hcard : Fintype.card K = 2 ^ f) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    2 * (Fintype.card (OmegaEpsF K m ε) : ℤ) =
      (Fintype.card K : ℤ) ^ m * ((Fintype.card K : ℤ) ^ m + ε) := by
  let q : ℤ := (Fintype.card K : ℤ)
  have hq2 : 2 ≤ Fintype.card K := by rw [hcard]; exact Nat.le_self_pow (by omega) 2
  have hfac_ne : ((q - 1) * q ^ (m - 1)) ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ (by omega))
  -- Identify `OmegaEpsF K m ε` with `{v : Fin (2 * m) → K // ε_v = ε}` via `vecEquivQForms`.
  let S : Finset (Fin (2 * m) → K) :=
    Finset.univ.filter fun v => (if trAS f (hypQ0 K m v) = 0 then (1 : ℤ) else -1) = ε
  have hcard_S : Fintype.card (OmegaEpsF K m ε) = S.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun P => ⟨(vecEquivQForms m).symm P.1, ?_⟩
        invFun := fun v => ⟨vecEquivQForms m v.1, ?_⟩
        left_inv := fun P => Subtype.ext ((vecEquivQForms m).apply_symm_apply P.1)
        right_inv := fun v => Subtype.ext ((vecEquivQForms m).symm_apply_apply v.1) }
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hc := (quad_sum_counts hf hm hcard ((vecEquivQForms m).symm P.1)).1
      have hP : (vecEquivQForms m ((vecEquivQForms m).symm P.1)) = P.1 :=
        (vecEquivQForms m).apply_symm_apply P.1
      change (zeroCountF (vecEquivQForms m ((vecEquivQForms m).symm P.1)).1 : ℤ) = _ at hc
      rw [hP, P.2] at hc
      have hmul : ((if trAS f (hypQ0 K m ((vecEquivQForms m).symm P.1)) = 0 then (1 : ℤ) else -1) - ε) *
          ((q - 1) * q ^ (m - 1)) = 0 := by linear_combination -hc
      exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_right hfac_ne)
    · have hv := (Finset.mem_filter.1 v.2).2
      have hc := (quad_sum_counts hf hm hcard v.1).1
      rw [hv] at hc
      exact hc
  -- Compute `2 * #{v : trAS f (hypQ0 K m v) = 0} = q^m * (q^m + 1)`.
  let S0 : Finset (Fin (2 * m) → K) := Finset.univ.filter fun v => trAS f (hypQ0 K m v) = 0
  have hS0 : 2 * (S0.card : ℤ) = q ^ m * (q ^ m + 1) := by
    have hbase := quad_sum_counts hf hm hcard (0 : Fin (2 * m) → K)
    have h0_eq : ∀ x, (quadShift ⟨hypQ0 K m, hypQ0_polar m⟩ 0).1 x = hypQ0 K m x := fun x => by
      change hypQ0 K m x + (stdSympEven K m 0 x) ^ 2 = hypQ0 K m x
      simp
    have hhyp0 : hypQ0 K m 0 = 0 := map_zero _
    simp only [hhyp0, trAS_zero, ↓reduceIte] at hbase
    have hZ0 : ((Finset.univ.filter fun x : Fin (2 * m) → K => hypQ0 K m x = 0).card : ℤ) =
        q ^ (2 * m - 1) + (q - 1) * q ^ (m - 1) := by
      simpa only [zeroCountF, h0_eq, one_mul] using hbase.1
    have hN0 : ∀ c : K, c ≠ 0 →
        ((Finset.univ.filter fun x : Fin (2 * m) → K => hypQ0 K m x = c).card : ℤ) =
        q ^ (2 * m - 1) - q ^ (m - 1) := fun c hc => by
      simpa only [h0_eq, one_mul] using hbase.2 c hc
    let T0 : Finset K := Finset.univ.filter fun c => trAS f c = 0
    have hT0_card : 2 * (T0.card : ℤ) = q := by
      have h := card_trAS_eq_zero f hf hcard
      change 2 * T0.card = Fintype.card K at h
      have hZ : ((2 * T0.card : ℕ) : ℤ) = (Fintype.card K : ℤ) := congrArg (Int.ofNat) h
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hZ
    have h0_mem : (0 : K) ∈ T0 := Finset.mem_filter.2 ⟨Finset.mem_univ _, trAS_zero f⟩
    have hS0_part : S0 = T0.biUnion fun c => Finset.univ.filter fun x : Fin (2 * m) → K => hypQ0 K m x = c := by
      ext x; simp [S0, T0]
    have hS0_card : (S0.card : ℤ) =
        ∑ c ∈ T0, ((Finset.univ.filter fun x : Fin (2 * m) → K => hypQ0 K m x = c).card : ℤ) := by
      rw [hS0_part, Finset.card_biUnion]
      · push_cast; rfl
      · intro a _ b _ hab; exact Finset.disjoint_filter.2 fun _ _ ha hb => hab (ha.symm.trans hb)
    rw [hS0_card, ← Finset.add_sum_erase _ _ h0_mem, hZ0]
    have herase : (∑ c ∈ T0.erase 0,
        ((Finset.univ.filter fun x : Fin (2 * m) → K => hypQ0 K m x = c).card : ℤ)) =
        ((T0.card : ℤ) - 1) * (q ^ (2 * m - 1) - q ^ (m - 1)) := by
      rw [Finset.sum_congr rfl fun c hc => hN0 c (Finset.mem_erase.1 hc).1,
        Finset.sum_const, Finset.card_erase_of_mem h0_mem, nsmul_eq_mul]
      have hpos : 1 ≤ T0.card := Finset.card_pos.2 ⟨0, h0_mem⟩
      rw [Int.ofNat_sub hpos]; simp
    rw [herase]
    have hexp1 : q * q ^ (2 * m - 1) = q ^ m * q ^ m := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    have hexp2 : q * q ^ (m - 1) = q ^ m := by
      rw [← pow_succ']; congr 1; omega
    linear_combination (q ^ (2 * m - 1) - q ^ (m - 1)) * hT0_card + hexp1 + hexp2
  rw [hcard_S]
  rcases hε with rfl | rfl
  · have hSS0 : S = S0 := by
      ext v; simp only [S, S0, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]
    rw [hSS0, hS0]
  · have hcomp : S.card + S0.card = Fintype.card (Fin (2 * m) → K) := by
      have hdisj : Disjoint S S0 := Finset.disjoint_filter.2 fun v _ h1 h2 => by
        simp [h2] at h1
      have hunion : S ∪ S0 = Finset.univ := by
        ext v; simp only [S, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : trAS f (hypQ0 K m v) = 0
        · exact Or.inr h
        · exact Or.inl (by simp [h])
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hVcard : (Fintype.card (Fin (2 * m) → K) : ℤ) = q ^ m * q ^ m := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rw [← pow_add, two_mul]
    have hcompZ : (S.card : ℤ) + (S0.card : ℤ) = q ^ m * q ^ m := by
      rw [← hVcard]; exact_mod_cast hcomp
    linear_combination 2 * hcompZ - hS0


end GaloisGroups.E2E.Primitive

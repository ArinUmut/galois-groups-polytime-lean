import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomThm32

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Equivariance & Non-Vanishing Closure
(`OuterShared.Orth2fKSN.EquivBridge`)

Discharges the change-of-basis matrices `(L, Q, R)` and determinant identities automatically for
every orthogonal transformation `g ∈ O(V, Q)` on `ValidOrth2fGeomInput inp`:
1. `ksnGOV inp hv hF` (`O(V, Q)` on `F2qCarrier inp.ops`) and its derived subgroup
   `ksnOmega inp hv hF := ⁅ksnGOV inp hv hF, ksnGOV inp hv hF⁆`.
2. Induced permutations `ksnPermS : ksnGOV inp hv hF →* Perm (Fin S)` and
   `ksnPermN1 : ksnGOV inp hv hF →* Perm (Fin N₁)`, transvections `ksnTransv hv hF w₀`, and
   equivariance with `transvAct`.
3. Unique change-of-basis matrices `(ksnL, ksnQ, ksnR)` via `basisChangeMat`, proving
   `det(ksnL g) * det(ksnR g) = sign(ksnPermS g)` from the `ker PS ⊕ range PS` basis
   `B₁ ++ V_S`, and `ksnQDetHom : ksnGOV inp hv hF →* ℂˣ`.
4. Automatic determinant identities (`det(L) * det(R) = 1` and `det(Q) = 1` on `ksnOmega`;
   `det(L) * det(R) = 1` and `det(Q) = -1` on `g₀ * ksnTransv w₀` for `g₀ ∈ ksnOmega`).
5. Unconditional `mProjKSNMatrix_nonvanishing` for all `ValidOrth2fGeomInput inp`, backed by
   `GeomThm32.buildZ0Witness_isSome`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

section GeneralBasisChange

private lemma span_mem_coeffs {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    {v : Fin m → ℂ} (hv : v ∈ U) :
    ∃ c : Fin d → ℂ, ∑ k : Fin d, c k • M k = v := by
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hv
  exact hv

/-- Unique change-of-basis matrix `A` satisfying `M i (π⁻¹ j) = (A * M) i j` when `M`'s rows are
linearly independent and `π` preserves their span. -/
noncomputable def basisChangeMat {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (_hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    (π : Equiv.Perm (Fin m))
    (hpres : ∀ i : Fin d, (fun j : Fin m => M i (π⁻¹ j)) ∈ U) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k => Classical.choose (span_mem_coeffs M hspan (hpres i)) k

theorem basisChangeMat_spec {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    (π : Equiv.Perm (Fin m))
    (hpres : ∀ i : Fin d, (fun j : Fin m => M i (π⁻¹ j)) ∈ U) :
    ∀ i : Fin d, ∀ j : Fin m,
      M i (π⁻¹ j) = (basisChangeMat M hlin hspan π hpres * M) i j := by
  intro i j
  have hc := Classical.choose_spec (span_mem_coeffs M hspan (hpres i))
  have hj := congrFun hc j
  simpa [basisChangeMat, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
    hj.symm

theorem basisChangeMat_unique {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    (π : Equiv.Perm (Fin m)) (A B : Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, M i (π⁻¹ j) = (A * M) i j)
    (hB : ∀ i j, M i (π⁻¹ j) = (B * M) i j) : A = B := by
  ext i k
  have h0 : ∑ r : Fin d, (A i r - B i r) • M r = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    have h1 : (∑ r : Fin d, A i r * M r j) = M i (π⁻¹ j) := by
      simpa [Matrix.mul_apply] using (hA i j).symm
    have h2 : (∑ r : Fin d, B i r * M r j) = M i (π⁻¹ j) := by
      simpa [Matrix.mul_apply] using (hB i j).symm
    rw [h1, h2, sub_self]
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hlin _ h0 k)

theorem basisChangeMat_one {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    (hpres1 : ∀ i : Fin d, (fun j : Fin m => M i ((1 : Equiv.Perm (Fin m))⁻¹ j)) ∈ U) :
    basisChangeMat M hlin hspan 1 hpres1 = 1 :=
  (basisChangeMat_unique M hlin 1 1 (basisChangeMat M hlin hspan 1 hpres1)
    (fun i j => by simp [Matrix.one_mul])
    (basisChangeMat_spec M hlin hspan 1 hpres1)).symm

theorem basisChangeMat_mul {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    (π₁ π₂ : Equiv.Perm (Fin m))
    (h1 : ∀ i : Fin d, (fun j : Fin m => M i (π₁⁻¹ j)) ∈ U)
    (h2 : ∀ i : Fin d, (fun j : Fin m => M i (π₂⁻¹ j)) ∈ U)
    (h12 : ∀ i : Fin d, (fun j : Fin m => M i ((π₁ * π₂)⁻¹ j)) ∈ U) :
    basisChangeMat M hlin hspan (π₁ * π₂) h12 =
      basisChangeMat M hlin hspan π₂ h2 * basisChangeMat M hlin hspan π₁ h1 := by
  refine basisChangeMat_unique M hlin (π₁ * π₂) _ _
    (basisChangeMat_spec M hlin hspan (π₁ * π₂) h12) fun i j => ?_
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hstep : ∀ k : Fin d, (basisChangeMat M hlin hspan π₁ h1 * M) k j = M k (π₁⁻¹ j) :=
    fun k => (basisChangeMat_spec M hlin hspan π₁ h1 k j).symm
  simp_rw [hstep]
  have h2' : (∑ k : Fin d, basisChangeMat M hlin hspan π₂ h2 i k * M k (π₁⁻¹ j)) =
      (basisChangeMat M hlin hspan π₂ h2 * M) i (π₁⁻¹ j) := by
    rw [Matrix.mul_apply]
  rw [h2', ← basisChangeMat_spec M hlin hspan π₂ h2 i (π₁⁻¹ j)]
  simp [Equiv.Perm.mul_apply]

theorem basisChangeMat_det_ne_zero {d m : ℕ} (M : Matrix (Fin d) (Fin m) ℂ)
    (hlin : LinearIndependent ℂ (fun i : Fin d => M i))
    {U : Submodule ℂ (Fin m → ℂ)}
    (hspan : Submodule.span ℂ (Set.range fun i : Fin d => M i) = U)
    (π : Equiv.Perm (Fin m))
    (hpres : ∀ i : Fin d, (fun j : Fin m => M i (π⁻¹ j)) ∈ U)
    (hpres_inv : ∀ i : Fin d, (fun j : Fin m => M i ((π⁻¹)⁻¹ j)) ∈ U) :
    (basisChangeMat M hlin hspan π hpres).det ≠ 0 := by
  have hmul : basisChangeMat M hlin hspan π hpres *
      basisChangeMat M hlin hspan π⁻¹ hpres_inv = 1 := by
    refine (basisChangeMat_unique M hlin 1 1
      (basisChangeMat M hlin hspan π hpres * basisChangeMat M hlin hspan π⁻¹ hpres_inv)
      (fun i j => by simp [Matrix.one_mul]) fun i j => ?_).symm
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hstep : ∀ k : Fin d, (basisChangeMat M hlin hspan π⁻¹ hpres_inv * M) k j =
        M k ((π⁻¹)⁻¹ j) :=
      fun k => (basisChangeMat_spec M hlin hspan π⁻¹ hpres_inv k j).symm
    simp_rw [hstep]
    have h2' : (∑ k : Fin d, basisChangeMat M hlin hspan π hpres i k * M k ((π⁻¹)⁻¹ j)) =
        (basisChangeMat M hlin hspan π hpres * M) i ((π⁻¹)⁻¹ j) := by
      rw [Matrix.mul_apply]
    rw [h2', ← basisChangeMat_spec M hlin hspan π hpres i ((π⁻¹)⁻¹ j)]
    simp
  intro hdet0
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, hdet0, zero_mul] at hdet
  exact zero_ne_one hdet

end GeneralBasisChange

section OrthogonalGroup

/-- Orthogonal group `O(V, Q)` on `F2qCarrier inp.ops` for a `ValidOrth2fQuad inp`. -/
noncomputable def ksnGOV (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    Subgroup ((Fin (2 * inp.m₀) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
      (Fin (2 * inp.m₀) → F2qCarrier inp.ops)) :=
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  { carrier := {g | ∀ v, qs.Q (g v) = qs.Q v}
    one_mem' := fun _ => rfl
    mul_mem' := fun hg1 hg2 v => (hg1 _).trans (hg2 v)
    inv_mem' := fun {g} hg v => by
      have h := (hg (g⁻¹ v)).symm
      simpa using h }

/-- Derived subgroup `Ω(V, Q) := [O(V, Q), O(V, Q)]` inside `ksnGOV inp hv hF`. -/
noncomputable def ksnOmega (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    Subgroup (ksnGOV inp hv hF) :=
  ⁅(⊤ : Subgroup (ksnGOV inp hv hF)), (⊤ : Subgroup (ksnGOV inp hv hF))⁆

lemma ksnGOV_preserves_B {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (u v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) :
    (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (g.1 u) (g.1 v) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B u v := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hgQ : ∀ x, qs.Q (g.1 x) = qs.Q x := g.2
  have hQ1 : qs.B (g.1 u) (g.1 v) = qs.Q (g.1 u + g.1 v) + qs.Q (g.1 u) + qs.Q (g.1 v) := by
    have hp := qs.polar (g.1 u) (g.1 v)
    calc qs.B (g.1 u) (g.1 v)
        = qs.B (g.1 u) (g.1 v) + (qs.Q (g.1 u) + qs.Q (g.1 u)) + (qs.Q (g.1 v) + qs.Q (g.1 v)) := by
            simp [CharTwo.add_self_eq_zero]
      _ = (qs.Q (g.1 u) + qs.Q (g.1 v) + qs.B (g.1 u) (g.1 v)) + qs.Q (g.1 u) + qs.Q (g.1 v) := by
            ring
      _ = qs.Q (g.1 u + g.1 v) + qs.Q (g.1 u) + qs.Q (g.1 v) := by rw [← hp]
  have hQ2 : qs.B u v = qs.Q (u + v) + qs.Q u + qs.Q v := by
    have hp := qs.polar u v
    calc qs.B u v
        = qs.B u v + (qs.Q u + qs.Q u) + (qs.Q v + qs.Q v) := by
            simp [CharTwo.add_self_eq_zero]
      _ = (qs.Q u + qs.Q v + qs.B u v) + qs.Q u + qs.Q v := by ring
      _ = qs.Q (u + v) + qs.Q u + qs.Q v := by rw [← hp]
  rw [hQ1, hQ2, ← map_add g.1, hgQ (u + v), hgQ u, hgQ v]

/-- Orthogonal transvection `t_{w₀} ∈ ksnGOV inp hv hF` associated to `w₀ : Fin N₁`. -/
noncomputable def ksnTransv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) : ksnGOV inp hv hF :=
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  let hwQ : qs.Q (n1VecAt inp w₀) = 1 :=
    (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2
      ((mem_enumN1Vecs_iff inp.ops (by have := hv.hq_ge2; omega)).1 (List.getElem_mem w₀.2))
  ⟨{ toLinearMap := qs.transv (n1VecAt inp w₀) hwQ
     invFun := qs.transv (n1VecAt inp w₀) hwQ
     left_inv := qs.transv_involution (n1VecAt inp w₀) hwQ
     right_inv := qs.transv_involution (n1VecAt inp w₀) hwQ },
   fun v => by simpa using qs.transv_preserves_Q (n1VecAt inp w₀) hwQ v⟩

private lemma permSFun_exists {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (s : Fin inp.sReps.length) :
    ∃ i : Fin inp.sReps.length,
      projEqB inp.ops inp.sReps[i] (fun k => (g.1 (sVecAt inp s) k).val) = true := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hgQ : ∀ x, qs.Q (g.1 x) = qs.Q x := g.2
  have hgv_nz : ∃ k, (g.1 (sVecAt inp s) k).val ≠ inp.ops.zero := by
    by_contra h0
    push Not at h0
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    have hg0 : g.1 (sVecAt inp s) = 0 := funext fun k => by
      rw [Pi.zero_apply, hz]; exact congrArg F2qCarrier.mk (h0 k)
    exact sVecAt_ne_zero hv hF s (g.1.injective (hg0.trans (map_zero g.1).symm))
  have hgv_Q : evalQuadF2q inp.ops inp.qMat (fun k => (g.1 (sVecAt inp s) k).val) = inp.ops.zero :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).1
      ((hgQ (sVecAt inp s)).trans (sVecAt_Q hv hF s))
  obtain ⟨s', hs'_mem, hs'_proj⟩ :=
    hv.hsReps_complete (fun k => (g.1 (sVecAt inp s) k).val) hgv_nz hgv_Q
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.1 hs'_mem
  exact ⟨⟨idx, hlt⟩, hs'_proj⟩

private noncomputable def permSFun {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (s : Fin inp.sReps.length) : Fin inp.sReps.length :=
  Classical.choose (permSFun_exists hv hF g s)

private lemma permSFun_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (s : Fin inp.sReps.length) :
    ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ g.1 (sVecAt inp s) = c • sVecAt inp (permSFun hv hF g s) := by
  have hch := Classical.choose_spec (permSFun_exists hv hF g s)
  obtain ⟨c, hc, hce⟩ := (projEqB_iff hv.hops hF _ _).1 hch
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have hce' : sVecAt inp (permSFun hv hF g s) = c • g.1 (sVecAt inp s) := hce
  rw [hce', smul_smul, inv_mul_cancel₀ hc, one_smul]

private lemma permSFun_unique {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) {s s' : Fin inp.sReps.length}
    (h : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ g.1 (sVecAt inp s) = c • sVecAt inp s') :
    permSFun hv hF g s = s' := by
  obtain ⟨c1, hc1, h1⟩ := permSFun_spec hv hF g s
  obtain ⟨c2, hc2, h2⟩ := h
  have heq : sVecAt inp (permSFun hv hF g s) = (c1⁻¹ * c2) • sVecAt inp s' := by
    calc sVecAt inp (permSFun hv hF g s)
        = c1⁻¹ • (c1 • sVecAt inp (permSFun hv hF g s)) := by
            rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
      _ = c1⁻¹ • g.1 (sVecAt inp s) := by rw [← h1]
      _ = (c1⁻¹ * c2) • sVecAt inp s' := by rw [h2, smul_smul]
  exact sVecAt_prop_inj hv hF (mul_ne_zero (inv_ne_zero hc1) hc2) heq

private lemma permSFun_one {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (s : Fin inp.sReps.length) : permSFun hv hF 1 s = s :=
  permSFun_unique hv hF 1 ⟨1, one_ne_zero, by simp⟩

private lemma permSFun_mul {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g1 g2 : ksnGOV inp hv hF) (s : Fin inp.sReps.length) :
    permSFun hv hF (g1 * g2) s = permSFun hv hF g1 (permSFun hv hF g2 s) := by
  obtain ⟨c2, hc2, h2⟩ := permSFun_spec hv hF g2 s
  obtain ⟨c1, hc1, h1⟩ := permSFun_spec hv hF g1 (permSFun hv hF g2 s)
  refine permSFun_unique hv hF (g1 * g2) ⟨c2 * c1, mul_ne_zero hc2 hc1, ?_⟩
  change g1.1 (g2.1 (sVecAt inp s)) = _
  rw [h2, map_smul, h1, smul_smul]

/-- Permutation homomorphism of `ksnGOV inp hv hF` on singular lines `Fin S`. -/
noncomputable def ksnPermS {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    ksnGOV inp hv hF →* Equiv.Perm (Fin inp.sReps.length) where
  toFun g :=
    { toFun := permSFun hv hF g
      invFun := permSFun hv hF g⁻¹
      left_inv := fun s => by rw [← permSFun_mul, inv_mul_cancel, permSFun_one]
      right_inv := fun s => by rw [← permSFun_mul, mul_inv_cancel, permSFun_one] }
  map_one' := Equiv.ext (permSFun_one hv hF)
  map_mul' g1 g2 := Equiv.ext (permSFun_mul hv hF g1 g2)

/-- Permutation homomorphism of `ksnGOV inp hv hF` on norm-one vectors `Fin N₁`. -/
noncomputable def ksnPermN1 {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] :
    ksnGOV inp hv hF →* Equiv.Perm (Fin (enumN1Vecs inp.ops inp.qMat).length) where
  toFun g :=
    let e := n1Equiv hv hF
    let hgQ : ∀ x, (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (g.1 x) =
        (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q x := g.2
    let hgInvQ : ∀ x, (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (g⁻¹.1 x) =
        (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q x := g⁻¹.2
    { toFun := fun w => e.symm ⟨g.1 (e w).1, (hgQ (e w).1).trans (e w).2⟩
      invFun := fun w => e.symm ⟨g⁻¹.1 (e w).1, (hgInvQ (e w).1).trans (e w).2⟩
      left_inv := fun w => by
        apply e.injective
        simp only [Equiv.apply_symm_apply, Subtype.ext_iff]
        exact g.1.left_inv (e w).1
      right_inv := fun w => by
        apply e.injective
        simp only [Equiv.apply_symm_apply, Subtype.ext_iff]
        exact g.1.right_inv (e w).1 }
  map_one' := Equiv.ext fun w => by simp
  map_mul' g1 g2 := by
    let e := n1Equiv hv hF
    refine Equiv.ext fun w => e.injective ?_
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
    rfl

lemma ksnPermN1_apply_vec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    n1VecAt inp (ksnPermN1 hv hF g w) = g.1 (n1VecAt inp w) := by
  let e := n1Equiv hv hF
  let hgQ : ∀ x, (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (g.1 x) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q x := g.2
  rw [← n1Equiv_apply_val hv hF (ksnPermN1 hv hF g w), ← n1Equiv_apply_val hv hF w]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g.1 (e w).1, (hgQ (e w).1).trans (e w).2⟩)

lemma ksnPermS_transv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    ksnPermS hv hF (ksnTransv hv hF w₀) = hv.transvPerm w₀ := by
  refine Equiv.ext fun s => ?_
  dsimp only [ksnPermS, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  have hproj := hv.transvAct_proj w₀ s
  obtain ⟨c, hc, hce⟩ := (projEqB_iff hv.hops hF _ _).1 hproj
  have hq1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops (by have := hv.hq_ge2; omega)).1 (List.getElem_mem w₀.2)
  have hwQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (n1VecAt inp w₀) = 1 :=
    (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2 hq1
  have htw := transvF2q_eq hv.hops hF (enumN1Vecs inp.ops inp.qMat)[w₀] inp.sReps[s] hq1
  refine permSFun_unique hv hF (ksnTransv hv hF w₀) ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  change (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv (n1VecAt inp w₀) hwQ (sVecAt inp s) = _
  have htw' : (fun i => { val := transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w₀] inp.sReps[s] i :
      F2qCarrier inp.ops }) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv (n1VecAt inp w₀) hwQ (sVecAt inp s) :=
    htw
  have hce' : sVecAt inp (hv.transvPerm w₀ s) =
      c • (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv
        (n1VecAt inp w₀) hwQ (sVecAt inp s) := by
    rw [← htw']; exact hce
  rw [hce', smul_smul, inv_mul_cancel₀ hc, one_smul]

lemma ksnPermN1_transv {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    ksnPermN1 hv hF (ksnTransv hv hF w₀) = transvN1Perm hv w₀ := by
  refine Equiv.ext fun w => (n1Equiv hv hF).injective (Subtype.ext ?_)
  rw [n1Equiv_apply_val hv hF, n1Equiv_apply_val hv hF, ksnPermN1_apply_vec hv hF,
    transvN1Perm_apply_vec hv hF w₀ w]
  rfl

lemma ksnPermS_comm_transvAct {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (w : Fin (enumN1Vecs inp.ops inp.qMat).length)
    (s : Fin inp.sReps.length) :
    let act := buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
      (fun u => inp.sReps.getD u.1 (fun _ => inp.ops.zero))
    ksnPermS hv hF g (act w s) = act (ksnPermN1 hv hF g w) (ksnPermS hv hF g s) := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  intro act
  have hact_eq : ∀ u t, act u t = hv.transvPerm u t := fun u t =>
    (buildTransvActFromTable_eq inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat) _ u t).symm
  rw [hact_eq, hact_eq, ← ksnPermS_transv hv hF w, ← ksnPermS_transv hv hF (ksnPermN1 hv hF g w)]
  change ksnPermS hv hF g (ksnPermS hv hF (ksnTransv hv hF w) s) =
    ksnPermS hv hF (ksnTransv hv hF (ksnPermN1 hv hF g w)) (ksnPermS hv hF g s)
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
  have hwQ : qs.Q (n1VecAt inp w) = 1 :=
    (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2
      ((mem_enumN1Vecs_iff inp.ops (by have := hv.hq_ge2; omega)).1 (List.getElem_mem w.2))
  have hwQ' : qs.Q (n1VecAt inp (ksnPermN1 hv hF g w)) = 1 :=
    (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2
      ((mem_enumN1Vecs_iff inp.ops (by have := hv.hq_ge2; omega)).1
        (List.getElem_mem (ksnPermN1 hv hF g w).2))
  have hconj : g * ksnTransv hv hF w = ksnTransv hv hF (ksnPermN1 hv hF g w) * g := by
    refine Subtype.ext (LinearEquiv.ext fun v => ?_)
    change g.1 (qs.transv (n1VecAt inp w) hwQ v) =
      qs.transv (n1VecAt inp (ksnPermN1 hv hF g w)) hwQ' (g.1 v)
    rw [qs.transv_apply, qs.transv_apply, map_add, map_smul, ksnPermN1_apply_vec hv hF,
      ksnGOV_preserves_B hv hF g]
  rw [hconj]

private lemma ksnPermS_spec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (s : Fin inp.sReps.length) :
    ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ g.1 (sVecAt inp s) = c • sVecAt inp (ksnPermS hv hF g s) :=
  permSFun_spec hv hF g s

private lemma evalPolar_zero_of_orth_perm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) {i j i' j' : Fin inp.sReps.length}
    {ci cj : F2qCarrier inp.ops} (hci : ci ≠ 0) (hcj : cj ≠ 0)
    (hi : g.1 (sVecAt inp i) = ci • sVecAt inp i')
    (hj : g.1 (sVecAt inp j) = cj • sVecAt inp j') :
    evalPolarF2q inp.ops inp.qMat inp.sReps[i'] inp.sReps[j'] = inp.ops.zero ↔
      evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero := by
  rw [← toChar2QuadSpace_B_eq_zero_iff (qMat := inp.qMat) hv.hops hF inp.sReps[i'] inp.sReps[j'],
    ← toChar2QuadSpace_B_eq_zero_iff (qMat := inp.qMat) hv.hops hF inp.sReps[i] inp.sReps[j]]
  have hsi : sVecAt inp i' = ci⁻¹ • g.1 (sVecAt inp i) := by
    rw [hi, smul_smul, inv_mul_cancel₀ hci, one_smul]
  have hsj : sVecAt inp j' = cj⁻¹ • g.1 (sVecAt inp j) := by
    rw [hj, smul_smul, inv_mul_cancel₀ hcj, one_smul]
  change (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (sVecAt inp i') (sVecAt inp j') = 0 ↔
    (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (sVecAt inp i) (sVecAt inp j) = 0
  rw [hsi, hsj, Char2QuadSpace.B_smul_left, Char2QuadSpace.B_smul_right,
    ksnGOV_preserves_B hv hF g]
  simp [inv_ne_zero hci, inv_ne_zero hcj]

lemma ksnPermS_preserves_adjS {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (i j : Fin inp.sReps.length) :
    adjSMat inp (ksnPermS hv hF g i) (ksnPermS hv hF g j) = adjSMat inp i j := by
  rw [adjSMat, Matrix.of_apply, Matrix.of_apply, buildAdjSInt_entry, buildAdjSInt_entry]
  have hneq : (ksnPermS hv hF g i ≠ ksnPermS hv hF g j) ↔ (i ≠ j) :=
    (ksnPermS hv hF g).injective.ne_iff
  obtain ⟨ci, hci, hi_eq⟩ := ksnPermS_spec hv hF g i
  obtain ⟨cj, hcj, hj_eq⟩ := ksnPermS_spec hv hF g j
  have hB0 := evalPolar_zero_of_orth_perm hv hF g hci hcj hi_eq hj_eq
  have hprop : (ksnPermS hv hF g i ≠ ksnPermS hv hF g j ∧
      evalPolarF2q inp.ops inp.qMat inp.sReps[ksnPermS hv hF g i]
        inp.sReps[ksnPermS hv hF g j] = inp.ops.zero) ↔
      (i ≠ j ∧ evalPolarF2q inp.ops inp.qMat inp.sReps[i] inp.sReps[j] = inp.ops.zero) :=
    and_congr hneq hB0
  split_ifs <;>
    first | rfl | exact absurd (hprop.1 ‹_›) ‹_› | exact absurd (hprop.2 ‹_›) ‹_›

lemma ksnPermN1_preserves_eThetaCMat {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g : ksnGOV inp hv hF) (u v : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    eThetaCMat inp α (ksnPermN1 hv hF g u) (ksnPermN1 hv hF g v) = eThetaCMat inp α u v := by
  rw [buildEThetaInt_entry_eq hv hF hp₀ hα, buildEThetaInt_entry_eq hv hF hp₀ hα]
  have hpi : (ksnPermN1 hv hF g u = ksnPermN1 hv hF g v) ↔ (u = v) :=
    (ksnPermN1 hv hF g).injective.eq_iff
  have hB : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B
        (n1VecAt inp (ksnPermN1 hv hF g u)) (n1VecAt inp (ksnPermN1 hv hF g v)) =
      (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).B (n1VecAt inp u) (n1VecAt inp v) := by
    rw [ksnPermN1_apply_vec hv hF, ksnPermN1_apply_vec hv hF]
    exact ksnGOV_preserves_B hv hF g _ _
  simp only [hpi, hB]

end OrthogonalGroup

section AutomaticRep

private noncomputable def srgProjMat (inp : Orth2fGeomInput) :
    Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
  let A := adjSMat inp
  let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
  let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
  let J := allOnesMat inp.sReps.length ℂ
  (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))

private lemma b1_lin_span (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let B₁ := mProjB1Mat (K := ℂ) (d₀ + dS) inp.sReps.length (buildB1Block inp)
    LinearIndependent ℂ (fun i : Fin (d₀ + dS) => B₁ i) ∧
      Submodule.span ℂ (Set.range fun i : Fin (d₀ + dS) => B₁ i) =
        LinearMap.ker (srgProjMat inp).toLin' := by
  have hsrg := hv.b1_vs_srg_spec
  let e : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) ≃
      Fin (buildB1Block inp).length := (Fin.castOrderIso hsrg.1.symm).toEquiv
  have hfun : (fun i : Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) =>
      mProjB1Mat (K := ℂ) ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
        inp.sReps.length (buildB1Block inp) i) =
      (fun k : Fin (buildB1Block inp).length => fun j : Fin inp.sReps.length =>
        (((buildB1Block inp)[k].getD j.1 0 : ℤ) : ℂ)) ∘ e := by
    ext i j
    have hi : i.1 < (buildB1Block inp).length := by omega
    change (((buildB1Block inp).getD i.1 []).getD j.1 0 : ℂ) =
      (((buildB1Block inp)[e i].getD j.1 0 : ℤ) : ℂ)
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hsrg.2.2.1.comp e e.injective
  · rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hsrg.2.2.2.1

private lemma vs_lin_span (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp) :
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let VS := mProjVSMat (K := ℂ) dS inp.sReps.length (buildVSBlock inp)
    LinearIndependent ℂ (fun i : Fin dS => VS i) ∧
      Submodule.span ℂ (Set.range fun i : Fin dS => VS i) =
        LinearMap.range (srgProjMat inp).toLin' := by
  have hsrg := hv.b1_vs_srg_spec
  let e : Fin (orthDS inp.m₀ inp.q inp.ε).toNat ≃ Fin (buildVSBlock inp).length :=
    (Fin.castOrderIso hsrg.2.1.symm).toEquiv
  have hfun : (fun i : Fin (orthDS inp.m₀ inp.q inp.ε).toNat =>
      mProjVSMat (K := ℂ) (orthDS inp.m₀ inp.q inp.ε).toNat inp.sReps.length
        (buildVSBlock inp) i) =
      (fun k : Fin (buildVSBlock inp).length => fun j : Fin inp.sReps.length =>
        (((buildVSBlock inp)[k].getD j.1 0 : ℤ) : ℂ)) ∘ e := by
    ext i j
    have hi : i.1 < (buildVSBlock inp).length := by omega
    change (((buildVSBlock inp).getD i.1 []).getD j.1 0 : ℂ) =
      (((buildVSBlock inp)[e i].getD j.1 0 : ℤ) : ℂ)
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hsrg.2.2.2.2.1.comp e e.injective
  · rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hsrg.2.2.2.2.2

private lemma wtheta_lin_span (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let N₁ := (enumN1Vecs inp.ops inp.qMat).length
    let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
    let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ N₁ WθList α
    LinearIndependent ℂ (fun a : Fin d₀ => Wθ a) ∧
      Submodule.span ℂ (Set.range fun a : Fin d₀ => Wθ a) =
        LinearMap.range (eThetaCMat inp α).toLin' := by
  have hspec := buildWThetaBlock_spec hv hp₀ hα
  let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
  let e : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat ≃ Fin WθList.length :=
    (Fin.castOrderIso hspec.1.symm).toEquiv
  have hfun : (fun a : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat =>
      mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
        (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length WθList α a) =
      (fun a : Fin WθList.length => fun u : Fin (enumN1Vecs inp.ops inp.qMat).length =>
        polyEvalC ((WθList[a].getD u.1 []).map fun z : ℤ => (z : ℚ)) α) ∘ e := by
    ext a u
    have h1 := polyEvalC_wTheta_eq inp hv α (e a) u
    dsimp only at h1
    rw [Function.comp_apply, ← h1]
    simp only [mProjKSNWθMat, e, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hspec.2.2.1.comp e e.injective
  · rw [hfun, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hspec.2.2.2

private lemma ksnPermS_preserves_srgProjMat {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (g : ksnGOV inp hv hF) (i j : Fin inp.sReps.length) :
    srgProjMat inp (ksnPermS hv hF g i) (ksnPermS hv hF g j) = srgProjMat inp i j := by
  have hA : ∀ a b, adjSMat inp (ksnPermS hv hF g a) (ksnPermS hv hF g b) = adjSMat inp a b :=
    ksnPermS_preserves_adjS hv hF g
  have hJ : ∀ a b, (adjSMat inp * allOnesMat inp.sReps.length ℂ)
        (ksnPermS hv hF g a) (ksnPermS hv hF g b) =
      (adjSMat inp * allOnesMat inp.sReps.length ℂ) a b := by
    intro a b
    simp only [Matrix.mul_apply, allOnesMat, Matrix.of_apply, mul_one]
    exact (Fintype.sum_equiv (ksnPermS hv hF g)
      (fun k => adjSMat inp (ksnPermS hv hF g a) (ksnPermS hv hF g k))
      (fun k => adjSMat inp (ksnPermS hv hF g a) k) (fun _ => rfl)).symm.trans
      (Finset.sum_congr rfl fun k _ => hA a k)
  have hall : ∀ a b, allOnesMat inp.sReps.length ℂ a b = 1 := fun _ _ => rfl
  dsimp only [srgProjMat]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.sub_apply, Matrix.one_apply, hA, hJ, hall, (ksnPermS hv hF g).injective.eq_iff]

private lemma srgProjMat_idemp {inp : Orth2fGeomInput} (hv : ValidOrth2fGeomInput inp) :
    srgProjMat inp * srgProjMat inp = srgProjMat inp := by
  obtain ⟨hSymm, htr, hreg, hsrg⟩ := hv.adjS_srg
  have hm2 := hv.hm_ge2
  have hq2 := hv.hq_ge2
  have hS_pos : 0 < inp.sReps.length := by
    have hmul := orthSCard_mul_sub_one inp.m₀ inp.q inp.ε hv.hε (by omega) hq2
    have hS_eq := hv.toValidOrth2fQuad.sReps_length_eq
    rw [← hS_eq] at hmul
    have hq1 : (0 : ℤ) < inp.q - 1 := by omega
    have h1 : (2 : ℤ) ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := by
      have hm1 : 1 ≤ inp.m₀ - 1 := by omega
      calc (2 : ℤ) ≤ (inp.q : ℤ) := by omega
        _ = (inp.q : ℤ) ^ 1 := (pow_one _).symm
        _ ≤ (inp.q : ℤ) ^ (inp.m₀ - 1) := pow_le_pow_right₀ (by omega) hm1
    have h2 : (4 : ℤ) ≤ (inp.q : ℤ) ^ inp.m₀ :=
      calc (4 : ℤ) = 2 ^ 2 := by norm_num
        _ ≤ (inp.q : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
        _ ≤ (inp.q : ℤ) ^ inp.m₀ := pow_le_pow_right₀ (by omega) hm2
    have hmul_pos : 0 < (inp.sReps.length : ℤ) * ((inp.q : ℤ) - 1) := by
      rw [hmul]
      rcases hv.hε with h | h <;> rw [h] <;> nlinarith
    nlinarith
  obtain ⟨hrs_z, hkr_z, hks_z, _⟩ :=
    orth_srg_params inp.m₀ inp.q inp.ε hv.hε hv.hm_bridge hv.hq_ge2
  have hrsC : ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) ≠
      ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) := by exact_mod_cast hrs_z
  have hkrC : ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) ≠
      ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) := by exact_mod_cast hkr_z
  have hksC : ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) ≠
      ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) := by exact_mod_cast hks_z
  obtain ⟨_, _, hPSS, _⟩ :=
    srg_eigenspace_decomp hS_pos (adjSMat inp) hSymm htr hrsC hkrC hksC hreg hsrg
  exact hPSS

private lemma srgProjMat_pres_ker_range {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv hF) :
    (∀ v ∈ LinearMap.ker (srgProjMat inp).toLin',
      (fun j => v ((ksnPermS hv hF g)⁻¹ j)) ∈ LinearMap.ker (srgProjMat inp).toLin') ∧
    (∀ v ∈ LinearMap.range (srgProjMat inp).toLin',
      (fun j => v ((ksnPermS hv hF g)⁻¹ j)) ∈ LinearMap.range (srgProjMat inp).toLin') := by
  let π := ksnPermS hv hF g
  have hP : ∀ a b, srgProjMat inp (π⁻¹ a) (π⁻¹ b) = srgProjMat inp a b := fun a b => by
    have h1 := ksnPermS_preserves_srgProjMat hv hF g (π⁻¹ a) (π⁻¹ b)
    simpa [π] using h1.symm
  constructor
  · intro v hv_ker
    change srgProjMat inp *ᵥ (fun j => v (π⁻¹ j)) = 0
    ext a
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : (∑ j : Fin inp.sReps.length, srgProjMat inp a j * v (π⁻¹ j)) =
        ∑ k : Fin inp.sReps.length, srgProjMat inp (π⁻¹ a) k * v k :=
      Fintype.sum_equiv π⁻¹
        (fun j => srgProjMat inp a j * v (π⁻¹ j))
        (fun k => srgProjMat inp (π⁻¹ a) k * v k)
        (fun j => by rw [← hP a j])
    rw [hsum]
    simpa [Matrix.mulVec, dotProduct] using congrFun hv_ker (π⁻¹ a)
  · rintro v ⟨y, rfl⟩
    refine ⟨fun j => y (π⁻¹ j), ?_⟩
    ext a
    change (srgProjMat inp *ᵥ (fun j => y (π⁻¹ j))) a = (srgProjMat inp *ᵥ y) (π⁻¹ a)
    simp only [Matrix.mulVec, dotProduct]
    exact Fintype.sum_equiv π⁻¹
      (fun j => srgProjMat inp a j * y (π⁻¹ j))
      (fun k => srgProjMat inp (π⁻¹ a) k * y k)
      (fun j => by rw [← hP a j])

/-- Automatic `L` change-of-basis matrix for `buildB1Block inp` under `g ∈ ksnGOV inp hv.toValidOrth2fQuad hF`. -/
noncomputable def ksnL (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv.toValidOrth2fQuad hF) :
    Matrix (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat))
      (Fin ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)) ℂ :=
  let hls := b1_lin_span inp hv
  basisChangeMat _ hls.1 hls.2 (ksnPermS hv.toValidOrth2fQuad hF g) fun i =>
    (srgProjMat_pres_ker_range hv.toValidOrth2fQuad hF g).1 _
      (hls.2 ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- Automatic `R` change-of-basis matrix for `buildVSBlock inp` under `g ∈ ksnGOV inp hv.toValidOrth2fQuad hF`. -/
noncomputable def ksnR (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv.toValidOrth2fQuad hF) :
    Matrix (Fin (orthDS inp.m₀ inp.q inp.ε).toNat)
      (Fin (orthDS inp.m₀ inp.q inp.ε).toNat) ℂ :=
  let hls := vs_lin_span inp hv
  basisChangeMat _ hls.1 hls.2 (ksnPermS hv.toValidOrth2fQuad hF g) fun i =>
    (srgProjMat_pres_ker_range hv.toValidOrth2fQuad hF g).2 _
      (hls.2 ▸ Submodule.subset_span ⟨i, rfl⟩)

private lemma ksnPermN1_preserves_wtheta_span (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g : ksnGOV inp hv hF) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let N₁ := (enumN1Vecs inp.ops inp.qMat).length
    let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
    let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ N₁ WθList α
    ∀ a : Fin d₀, (fun u : Fin N₁ => Wθ a ((ksnPermN1 hv hF g)⁻¹ u)) ∈
      LinearMap.range (eThetaCMat inp α).toLin' := by
  intro d₀ N₁ WθList Wθ a
  have hls := wtheta_lin_span inp hv α hp₀ hα
  have ha : Wθ a ∈ LinearMap.range (eThetaCMat inp α).toLin' :=
    hls.2 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨y, hy⟩ := ha
  refine ⟨fun u => y ((ksnPermN1 hv hF g)⁻¹ u), ?_⟩
  ext u
  change (eThetaCMat inp α *ᵥ (fun k => y ((ksnPermN1 hv hF g)⁻¹ k))) u =
    Wθ a ((ksnPermN1 hv hF g)⁻¹ u)
  rw [← hy]
  simp only [Matrix.mulVec, dotProduct]
  have hE : ∀ x z, eThetaCMat inp α ((ksnPermN1 hv hF g)⁻¹ x) ((ksnPermN1 hv hF g)⁻¹ z) =
      eThetaCMat inp α x z := fun x z => by
    have h1 := ksnPermN1_preserves_eThetaCMat hv hF hp₀ hα g
      ((ksnPermN1 hv hF g)⁻¹ x) ((ksnPermN1 hv hF g)⁻¹ z)
    simpa using h1.symm
  exact Fintype.sum_equiv (ksnPermN1 hv hF g)⁻¹
    (fun j => eThetaCMat inp α u j * y ((ksnPermN1 hv hF g)⁻¹ j))
    (fun k => eThetaCMat inp α ((ksnPermN1 hv hF g)⁻¹ u) k * y k)
    (fun j => by rw [← hE u j])

/-- Automatic `Q` change-of-basis matrix for `buildWThetaBlock inp` under `g ∈ ksnGOV inp hv hF`. -/
noncomputable def ksnQ (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g : ksnGOV inp hv hF) :
    Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
      (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat) ℂ :=
  let hls := wtheta_lin_span inp hv α hp₀ hα
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let N₁ := (enumN1Vecs inp.ops inp.qMat).length
  let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
  let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ N₁ WθList α
  basisChangeMat Wθ hls.1 hls.2 (ksnPermN1 hv hF g)
    (ksnPermN1_preserves_wtheta_span inp hv hF α hp₀ hα g)

theorem ksnL_eqv (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv.toValidOrth2fQuad hF) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let B₁ := mProjB1Mat (K := ℂ) (d₀ + dS) inp.sReps.length (buildB1Block inp)
    ∀ r t, B₁ r ((ksnPermS hv.toValidOrth2fQuad hF g)⁻¹ t) = (ksnL inp hv hF g * B₁) r t := by
  unfold ksnL
  exact basisChangeMat_spec _ (b1_lin_span inp hv).1 (b1_lin_span inp hv).2 _ _

theorem ksnR_eqv (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv.toValidOrth2fQuad hF) :
    let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
    let VS := mProjVSMat (K := ℂ) dS inp.sReps.length (buildVSBlock inp)
    ∀ b t, VS b ((ksnPermS hv.toValidOrth2fQuad hF g)⁻¹ t) = (ksnR inp hv hF g * VS) b t := by
  unfold ksnR
  exact basisChangeMat_spec _ (vs_lin_span inp hv).1 (vs_lin_span inp hv).2 _ _

theorem ksnQ_eqv (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g : ksnGOV inp hv hF) :
    let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
    let N₁ := (enumN1Vecs inp.ops inp.qMat).length
    let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)
    let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ N₁ WθList α
    ∀ a u, Wθ a ((ksnPermN1 hv hF g)⁻¹ u) = (ksnQ inp hv hF α hp₀ hα g * Wθ) a u := by
  unfold ksnQ
  exact basisChangeMat_spec _ (wtheta_lin_span inp hv α hp₀ hα).1
    (wtheta_lin_span inp hv α hp₀ hα).2 _ _

theorem ksnL_mul_ksnR_det (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (g : ksnGOV inp hv.toValidOrth2fQuad hF) :
    (ksnL inp hv hF g).det * (ksnR inp hv hF g).det =
      ((ksnPermS hv.toValidOrth2fQuad hF g).sign : ℂ) := by
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let S := inp.sReps.length
  let B₁ := mProjB1Mat (K := ℂ) (d₀ + dS) S (buildB1Block inp)
  let VS := mProjVSMat (K := ℂ) dS S (buildVSBlock inp)
  let M_BV : Matrix (Fin (d₀ + dS) ⊕ Fin dS) (Fin S) ℂ :=
    fun r t => r.elim (fun i => B₁ i t) (fun j => VS j t)
  have hb1 := b1_lin_span inp hv
  have hvs := vs_lin_span inp hv
  have hP_idemp : srgProjMat inp * srgProjMat inp = srgProjMat inp := srgProjMat_idemp hv
  have hdim_sum : (d₀ + dS) + dS = S := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (srgProjMat inp).toLin'
    rw [Module.finrank_fin_fun] at hrk
    have hB1_dim : Module.finrank ℂ (LinearMap.ker (srgProjMat inp).toLin') = d₀ + dS := by
      rw [← hb1.2, finrank_span_eq_card hb1.1, Fintype.card_fin]
    have hVS_dim : Module.finrank ℂ (LinearMap.range (srgProjMat inp).toLin') = dS := by
      rw [← hvs.2, finrank_span_eq_card hvs.1, Fintype.card_fin]
    omega
  let eDim : (Fin (d₀ + dS) ⊕ Fin dS) ≃ Fin S :=
    finSumFinEquiv.trans (Fin.castOrderIso hdim_sum).toEquiv
  have hBV_lin : LinearIndependent ℂ (fun r : Fin (d₀ + dS) ⊕ Fin dS => M_BV r) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    let vKer : Fin S → ℂ := ∑ i : Fin (d₀ + dS), c (.inl i) • B₁ i
    let vRng : Fin S → ℂ := ∑ j : Fin dS, c (.inr j) • VS j
    have hv_ker : vKer ∈ LinearMap.ker (srgProjMat inp).toLin' := by
      rw [← hb1.2]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hv_rng : vRng ∈ LinearMap.range (srgProjMat inp).toLin' := by
      rw [← hvs.2]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hsum0 : vKer + vRng = 0 := by
      simpa [vKer, vRng, M_BV, Fintype.sum_sum_type] using hc
    have hv_k0 : vKer = 0 := by
      have hsub : vKer = -vRng := eq_neg_of_add_eq_zero_left hsum0
      have hmem : vRng ∈ LinearMap.ker (srgProjMat inp).toLin' := by
        rw [← neg_neg vRng, ← hsub]; exact Submodule.neg_mem _ hv_ker
      obtain ⟨y, hy⟩ := hv_rng
      have hfix : srgProjMat inp *ᵥ vRng = vRng := by
        rw [← hy]; change srgProjMat inp *ᵥ (srgProjMat inp *ᵥ y) = srgProjMat inp *ᵥ y
        rw [Matrix.mulVec_mulVec, hP_idemp]
      have hv_r0 : vRng = 0 := hfix.symm.trans hmem
      rw [hsub, hv_r0, neg_zero]
    have hv_r0 : vRng = 0 := by rw [hv_k0, zero_add] at hsum0; exact hsum0
    rcases r with i | j
    · exact Fintype.linearIndependent_iff.1 hb1.1 (fun i => c (.inl i)) hv_k0 i
    · exact Fintype.linearIndependent_iff.1 hvs.1 (fun j => c (.inr j)) hv_r0 j
  let M_sq : Matrix (Fin S) (Fin S) ℂ := M_BV.reindex eDim (Equiv.refl (Fin S))
  have hM_det : M_sq.det ≠ 0 := by
    intro h0
    obtain ⟨y, hy_ne, hy0⟩ :=
      (Matrix.exists_mulVec_eq_zero_iff (M := M_sqᵀ)).2 (by rw [Matrix.det_transpose]; exact h0)
    apply hy_ne
    ext k
    have hsum_y : ∑ r : Fin (d₀ + dS) ⊕ Fin dS, y (eDim r) • M_BV r = 0 := by
      ext t
      have ht := congrFun hy0 t
      have heqv : (∑ r : Fin (d₀ + dS) ⊕ Fin dS, y (eDim r) * M_BV r t) =
          ∑ m : Fin S, y m * M_sq m t :=
        Fintype.sum_equiv eDim (fun r => y (eDim r) * M_BV r t)
          (fun m => y m * M_sq m t) (fun r => by
            dsimp only [M_sq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
              Equiv.refl_apply]
            rw [Equiv.symm_apply_apply])
      have hdot : (M_sqᵀ *ᵥ y) t = ∑ m : Fin S, y m * M_sq m t := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        exact Finset.sum_congr rfl fun m _ => mul_comm (M_sq m t) (y m)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [heqv, ← hdot]
      exact ht
    have hli := Fintype.linearIndependent_iff.1 hBV_lin (fun r => y (eDim r)) hsum_y (eDim.symm k)
    simpa [Equiv.apply_symm_apply] using hli
  let π := ksnPermS hv.toValidOrth2fQuad hF g
  let P_π : Matrix (Fin S) (Fin S) ℂ := π.permMatrix ℂ
  have hblk_eq : Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g) * M_BV = M_BV * P_π := by
    ext r t
    have hRP : (M_BV * P_π) r t = M_BV r (π⁻¹ t) := by
      simp only [P_π, Matrix.mul_apply, Equiv.Perm.permMatrix]
      have hiff : ∀ x : Fin S, (π x = t) ↔ x = π⁻¹ t := fun x =>
        ⟨fun h => by rw [← h]; exact (Equiv.symm_apply_apply π x).symm,
         fun h => by rw [h]; exact Equiv.apply_symm_apply π t⟩
      simp [hiff]
    rw [hRP]
    rcases r with i | j
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0 : (∑ x : Fin dS,
          (Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g)) (.inl i) (.inr x) *
            M_BV (.inr x) t) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (0 : ℂ) * M_BV (.inr x) t = 0; rw [zero_mul]
      rw [h0, add_zero]
      exact (ksnL_eqv inp hv hF g i t).symm
    · rw [Matrix.mul_apply, Fintype.sum_sum_type]
      have h0 : (∑ x : Fin (d₀ + dS),
          (Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g)) (.inr j) (.inl x) *
            M_BV (.inl x) t) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        change (0 : ℂ) * M_BV (.inl x) t = 0; rw [zero_mul]
      rw [h0, zero_add]
      exact (ksnR_eqv inp hv hF g j t).symm
  have hsq_eq : (Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g)).reindex eDim eDim * M_sq =
      M_sq * P_π := by
    ext a b
    have h1 := congrArg (fun M : Matrix _ _ ℂ => M (eDim.symm a) b) hblk_eq
    have heqv : (∑ k : Fin (d₀ + dS) ⊕ Fin dS,
        (Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g)) (eDim.symm a) k * M_BV k b) =
        ∑ m : Fin S,
          (Matrix.fromBlocks (ksnL inp hv hF g) 0 0 (ksnR inp hv hF g)).reindex eDim eDim a m *
            M_sq m b :=
      Fintype.sum_equiv eDim _ _ (fun k => by
        simp only [M_sq, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
          Equiv.refl_apply, Equiv.symm_apply_apply])
    have hRP2 : (M_BV * P_π) (eDim.symm a) b = (M_sq * P_π) a b := rfl
    rw [Matrix.mul_apply, ← heqv]
    exact h1.trans hRP2
  have hdet_eq := congrArg Matrix.det hsq_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_permutation, mul_comm M_sq.det] at hdet_eq
  exact mul_right_cancel₀ hM_det hdet_eq

/-- Determinant homomorphism `g ↦ det(ksnQ g)` into `ℂˣ`. -/
noncomputable def ksnQDetHom (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0) :
    ksnGOV inp hv hF →* ℂˣ where
  toFun g := Units.mk0 (ksnQ inp hv hF α hp₀ hα g).det
    (by
      dsimp only [ksnQ]
      exact basisChangeMat_det_ne_zero _ (wtheta_lin_span inp hv α hp₀ hα).1
        (wtheta_lin_span inp hv α hp₀ hα).2 (ksnPermN1 hv hF g)
        (ksnPermN1_preserves_wtheta_span inp hv hF α hp₀ hα g)
        (by
          simpa only [← map_inv] using
            ksnPermN1_preserves_wtheta_span inp hv hF α hp₀ hα g⁻¹))
  map_one' := by
    apply Units.ext
    change (ksnQ inp hv hF α hp₀ hα 1).det = 1
    let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
      (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
      ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)) α
    have h1 : ksnQ inp hv hF α hp₀ hα 1 = 1 := by
      refine basisChangeMat_unique Wθ (wtheta_lin_span inp hv α hp₀ hα).1 1 _ _
        (fun a u => ?_) (fun a u => by simp [Matrix.one_mul])
      have hq := ksnQ_eqv inp hv hF α hp₀ hα 1 a u
      rw [MonoidHom.map_one, inv_one, Equiv.Perm.coe_one, id_eq] at hq
      exact hq
    rw [h1, Matrix.det_one]
  map_mul' g1 g2 := by
    apply Units.ext
    change (ksnQ inp hv hF α hp₀ hα (g1 * g2)).det =
      (ksnQ inp hv hF α hp₀ hα g1).det * (ksnQ inp hv hF α hp₀ hα g2).det
    let Wθ := mProjKSNWθMat (K := ℂ) (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
      (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length
      ((buildWThetaBlock inp).get (buildWThetaBlock_isSome hv)) α
    have hmul : ksnQ inp hv hF α hp₀ hα (g1 * g2) =
        ksnQ inp hv hF α hp₀ hα g2 * ksnQ inp hv hF α hp₀ hα g1 := by
      refine basisChangeMat_unique Wθ (wtheta_lin_span inp hv α hp₀ hα).1
        (ksnPermN1 hv hF (g1 * g2)) _ _
        (basisChangeMat_spec Wθ (wtheta_lin_span inp hv α hp₀ hα).1
          (wtheta_lin_span inp hv α hp₀ hα).2 (ksnPermN1 hv hF (g1 * g2))
          (ksnPermN1_preserves_wtheta_span inp hv hF α hp₀ hα (g1 * g2)))
        fun a u => ?_
      have hs1 := ksnQ_eqv inp hv hF α hp₀ hα g1
      have hs2 := ksnQ_eqv inp hv hF α hp₀ hα g2
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      have hstep : ∀ k, (ksnQ inp hv hF α hp₀ hα g1 * Wθ) k u = Wθ k ((ksnPermN1 hv hF g1)⁻¹ u) :=
        fun k => (hs1 k u).symm
      simp_rw [hstep]
      have h2' : (∑ k, ksnQ inp hv hF α hp₀ hα g2 a k * Wθ k ((ksnPermN1 hv hF g1)⁻¹ u)) =
          (ksnQ inp hv hF α hp₀ hα g2 * Wθ) a ((ksnPermN1 hv hF g1)⁻¹ u) := by
        rw [Matrix.mul_apply]
      rw [h2', ← hs2 a ((ksnPermN1 hv hF g1)⁻¹ u), map_mul, _root_.mul_inv_rev]
      rfl
    rw [hmul, Matrix.det_mul, mul_comm]

private lemma mem_ker_of_commutator_abelian {G A : Type*} [Group G] [CommGroup A]
    (φ : G →* A) {g : G} (hg : g ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) : φ g = 1 := by
  have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ φ.ker :=
    Subgroup.commutator_le.2 fun a _ b _ => by
      rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
        mul_comm (φ a) (φ b), mul_assoc (φ b) (φ a) (φ a)⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  exact MonoidHom.mem_ker.1 (hle hg)

theorem ksnOmega_det_eq_one (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g : ksnGOV inp hv.toValidOrth2fQuad hF)
    (hg : g ∈ ksnOmega inp hv.toValidOrth2fQuad hF) :
    (ksnL inp hv hF g).det * (ksnR inp hv hF g).det = 1 ∧
      (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g).det = 1 := by
  let signHom : ksnGOV inp hv.toValidOrth2fQuad hF →* ℤˣ :=
    Equiv.Perm.sign.comp (ksnPermS hv.toValidOrth2fQuad hF)
  have hsign1 : signHom g = 1 := mem_ker_of_commutator_abelian signHom hg
  have hq1 : ksnQDetHom inp hv.toValidOrth2fQuad hF α hp₀ hα g = 1 :=
    mem_ker_of_commutator_abelian (ksnQDetHom inp hv.toValidOrth2fQuad hF α hp₀ hα) hg
  refine ⟨?_, congrArg Units.val hq1⟩
  rw [ksnL_mul_ksnR_det inp hv hF g]
  have hs : (ksnPermS hv.toValidOrth2fQuad hF g).sign = 1 := hsign1
  simp [hs]

theorem ksnTransv_det_eq (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    (ksnL inp hv hF (ksnTransv hv.toValidOrth2fQuad hF w₀)).det *
        (ksnR inp hv hF (ksnTransv hv.toValidOrth2fQuad hF w₀)).det = 1 ∧
      (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα (ksnTransv hv.toValidOrth2fQuad hF w₀)).det = -1 := by
  constructor
  · rw [ksnL_mul_ksnR_det inp hv hF, ksnPermS_transv hv.toValidOrth2fQuad hF w₀,
      hv.toValidOrth2fQuad.transvPerm_sign hm w₀]
    norm_num
  · have hQ := ksnQ_eqv inp hv.toValidOrth2fQuad hF α hp₀ hα (ksnTransv hv.toValidOrth2fQuad hF w₀)
    rw [ksnPermN1_transv hv.toValidOrth2fQuad hF w₀] at hQ
    let WθList := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
    let WθMat : Matrix (Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
        (Fin (enumN1Vecs inp.ops inp.qMat).length) ℂ :=
      Matrix.of fun r c => polyEvalC ((WθList.getD r.1 []).getD c.1 [] |>.map fun z : ℤ => (z : ℚ)) α
    have hW_eq : ∀ (a : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
        (u : Fin (enumN1Vecs inp.ops inp.qMat).length),
        mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length
          (orthD0 inp.m₀ inp.q inp.ε).toNat (enumN1Vecs inp.ops inp.qMat).length WθList α a u =
          WθMat a u := by
      have hlen := (buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα).1
      intro a u
      have hr : a.1 < WθList.length := by rw [hlen]; exact a.2
      have hp := polyEvalC_wTheta_eq inp hv.toValidOrth2fQuad α ⟨a.1, hr⟩ u
      dsimp only [mProjKSNWθMat] at hp ⊢
      dsimp only [WθMat, Matrix.of_apply]
      rw [List.getD_eq_getElem _ _ hr] at hp ⊢
      dsimp only [WθList]
      simp only [Fin.getElem_fin] at hp
      exact hp
    have hQ' : ∀ (a : Fin (orthD0 inp.m₀ inp.q inp.ε).toNat)
        (u : Fin (enumN1Vecs inp.ops inp.qMat).length),
        WθMat a ((transvN1Perm hv.toValidOrth2fQuad w₀)⁻¹ u) =
          (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα (ksnTransv hv.toValidOrth2fQuad hF w₀) * WθMat) a u := by
      intro a u
      have h1 := hQ a u
      rw [← hW_eq a ((transvN1Perm hv.toValidOrth2fQuad w₀)⁻¹ u), h1, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hW_eq k u]
    exact (wTheta_involution_det hv.toValidOrth2fQuad hm hp₀ hα w₀
      (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα (ksnTransv hv.toValidOrth2fQuad hF w₀)) hQ').2

theorem ksnCosetAnti_det_eq (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    (α : ℂ) (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (g₀ : ksnGOV inp hv.toValidOrth2fQuad hF)
    (hg₀ : g₀ ∈ ksnOmega inp hv.toValidOrth2fQuad hF)
    (w₀ : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    let g := g₀ * ksnTransv hv.toValidOrth2fQuad hF w₀
    (ksnL inp hv hF g).det * (ksnR inp hv hF g).det = 1 ∧
      (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g).det = -1 := by
  intro g
  obtain ⟨hLR0, hQ0⟩ := ksnOmega_det_eq_one inp hv hF α hp₀ hα g₀ hg₀
  obtain ⟨hLR1, hQ1⟩ := ksnTransv_det_eq inp hv hF hm α hp₀ hα w₀
  constructor
  · rw [ksnL_mul_ksnR_det inp hv hF g, map_mul, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have h0 : ((ksnPermS hv.toValidOrth2fQuad hF g₀).sign : ℂ) = 1 := by
      rw [← ksnL_mul_ksnR_det inp hv hF g₀]; exact hLR0
    have h1 : ((ksnPermS hv.toValidOrth2fQuad hF (ksnTransv hv.toValidOrth2fQuad hF w₀)).sign : ℂ) = 1 := by
      rw [← ksnL_mul_ksnR_det inp hv hF (ksnTransv hv.toValidOrth2fQuad hF w₀)]; exact hLR1
    rw [h0, h1, mul_one]
  · have hmQ := congrArg Units.val
      ((ksnQDetHom inp hv.toValidOrth2fQuad hF α hp₀ hα).map_mul g₀
        (ksnTransv hv.toValidOrth2fQuad hF w₀))
    change (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g).det =
      (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα g₀).det *
        (ksnQ inp hv.toValidOrth2fQuad hF α hp₀ hα (ksnTransv hv.toValidOrth2fQuad hF w₀)).det at hmQ
    rw [hmQ, hQ0, hQ1, one_mul]

end AutomaticRep

section UnconditionalNonvanishing

private lemma exists_cycPsi_root' (q : ℕ) (hq : 2 ≤ q) (hqeven : 2 ∣ q) :
    let p₀ := smallestOddPrimeDiv (q + 1)
    ∃ α : ℂ, p₀.Prime ∧ Irreducible (toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ))) ∧
      polyEvalC ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 ∧
      Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0 ∧ 1 ≤ (cycPsi p₀).length := by
  intro p₀
  have hp3 := three_le_smallestOddPrimeDiv_add_one hq hqeven
  have hp₀ : p₀.Prime := smallestOddPrimeDiv_prime (by omega)
  have hirr : Irreducible (toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ))) :=
    irreducible_toPolyQ_cycPsi hp₀
  have hlen : 2 ≤ (cycPsi p₀).length := two_le_buildPsi_length hq hqeven
  have hnat_pos : 0 < ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective,
      ← Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]
    exact (irreducible_cycPsi hp₀).natDegree_pos
  have hp_ne : (monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ) ≠ 0 := fun h => by
    simp [h] at hnat_pos
  have hdeg_ne : ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact Nat.cast_ne_zero.2 hnat_pos.ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root
    ((monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℂ)) hdeg_ne
  have hα : Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def] using hα_root
  have hroot : polyEvalC ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 :=
    (polyEvalC_cycPsi_eq_zero_iff hp₀.one_le α).2 hα
  exact ⟨α, hp₀, hirr, hroot, hα, by omega⟩

/-- Genuine geometric `mProjKSNMatrix` non-vanishing for every `ValidOrth2fGeomInput` (`O⁺_{2m₀}(q)`
with `m₀ ≥ 2`, and `O⁻_{2m₀}(q)` with `m₀ ≥ 3`). Backed by `GeomThm32.buildZ0Witness_isSome`. -/
theorem mProjKSNMatrix_nonvanishing (inp : Orth2fGeomInput) (hv : ValidOrth2fGeomInput inp) :
    ∃ (α : ℂ), (smallestOddPrimeDiv (inp.q + 1)).Prime ∧
      Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0 ∧
      ∃ z₀ : List ℤ,
        z₀.length = inp.sReps.length ∧
        let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
        let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
        let n1Vecs := enumN1Vecs inp.ops inp.qMat
        let transvAct := buildTransvAct inp.ops inp.qMat n1Vecs
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))
        let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
        (mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) inp.sReps.length (buildB1Block inp))
          (mProjKSNWθMat (cycPsi (smallestOddPrimeDiv (inp.q + 1))).length d₀ n1Vecs.length Wθ α)
          (mProjVSMat dS inp.sReps.length (buildVSBlock inp))
          (fun s => (z₀.getD s.1 0 : ℂ))).det ≠ 0 := by
  obtain ⟨α, hp₀, hirr, hroot, hα, hψ_pos⟩ := exists_cycPsi_root' inp.q hv.hq_ge2 hv.hq_even
  let Wθ := (buildWThetaBlock inp).get (buildWThetaBlock_isSome hv.toValidOrth2fQuad)
  have hWθ_eq : buildWThetaBlock inp = some Wθ := (Option.some_get _).symm
  have hz_some := buildZ0Witness_isSome inp hv Wθ hWθ_eq
  dsimp only at hz_some
  cases hz : buildZ0Witness inp (buildPsi inp.q)
      (mProjKSNRingEntries (buildPsi inp.q).length inp.sReps.length
        (enumN1Vecs inp.ops inp.qMat).length
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))
        (buildB1Block inp) Wθ (buildVSBlock inp))
      ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) with
  | none => rw [hz] at hz_some; simp at hz_some
  | some z₀ =>
    have hsound := buildZ0WitnessRec_sound inp.m₀ inp (buildPsi inp.q) _ _ hz
    have hsrg := hv.b1_vs_srg_spec
    have hW_spec := buildWThetaBlock_spec hv.toValidOrth2fQuad hp₀ hα
    have hinv : ∀ w s, buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
        (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)) w
        (buildTransvAct inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
          (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero)) w s) = s :=
      fun w s => by
        have htb := (checkTransvInv_iff _).1 hv.toValidOrth2fQuad.checkTransvInv_true w s
        simpa [buildTransvActFromTable_eq] using htb
    have hψ_def : buildPsi inp.q = cycPsi (smallestOddPrimeDiv (inp.q + 1)) := rfl
    rw [hψ_def] at hsound
    exact ⟨α, hp₀, hα, z₀, hsound.1,
      mProjKSNMatrix_det_ne_zero_of_matRankCyc_eq hirr hψ_pos _ hinv
        (buildB1Block inp) Wθ (buildVSBlock inp) hsrg.1 hW_spec.1 hsrg.2.1 z₀ hsound.2 hα hroot⟩

end UnconditionalNonvanishing

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

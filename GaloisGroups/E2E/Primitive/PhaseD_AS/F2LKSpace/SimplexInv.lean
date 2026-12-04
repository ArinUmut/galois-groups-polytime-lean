import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.SimplexCount

/-!
# Family `F2.L`: Theorem 23.6 `PGL` Semi-Invariance, Frobenius, and `N_m`-Invariance (`SimplexInv`)

Proves the symmetry and transformation laws of `simplexCycSLP` and `simplexP1SLP` under `PΓL_d(q)`:
1. `simplexLinVal_comp_pgl` & `simplexCyc_pgl_semiinv`: `PGL_d(K)` scales `F_ζ(x)` by
   `θ_ζ(det L)^{N₁}` (using `ComplexA4Bridge.phiGL_eq_det`).
2. `cvecK_frob_eq` & `simplexP1_frob_inv`: coordinate Frobenius `φ` preserves normalized vectors
   `cvecK G` literally and maps `F_{ζ^p}(x ∘ φ) = F_ζ(x)`, hence fixes `simplexP1SLP`.
3. `simplexP1_pgl_eval`, `simplexP1_km_inv`, `simplexP1_diag_pow_eval`, and
   `pgammaL_coset_decomp_nm`: every `g ∈ PΓL_d(K)` decomposes as `g = δ^r * h` (`0 ≤ r < m`,
   `h ∈ N_m = K_m ⋊ ⟨φ⟩`), and `(simplexP1SLP.relabel g).eval x = (simplexP1SLP.relabel (δ^r)).eval x`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section SimplexInvLaws

lemma eval_vdmCurveAt_powBase_comp {M : ℕ} (u w t : ℤ) (g : Perm (Fin M)) (P : Fin M) (x : Fin M → ℂ) :
    (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval (x ∘ g) =
      (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M (g P)) u w t).eval x := by
  have : NeZero M := ⟨by have := P.2; omega⟩
  rw [ComplexA4Bridge.eval_vdmCurveAt, ComplexA4Bridge.eval_vdmCurveAt]
  have hlen1 : (ComplexA4Bridge.powBase M P).length = M := by simp [ComplexA4Bridge.powBase]
  have hlen2 : (ComplexA4Bridge.powBase M (g P)).length = M := by simp [ComplexA4Bridge.powBase]
  refine Fintype.sum_equiv (finCongr (by rw [hlen1, hlen2])) _ _ fun j => ?_
  congr 1
  have h1 : (ComplexA4Bridge.powBase M P).get j = ComplexA4Bridge.powVarSLP M P j.1 := by
    rw [List.get_eq_getElem]
    simp only [ComplexA4Bridge.powBase, List.getElem_map, List.getElem_range]
  have h2 : (ComplexA4Bridge.powBase M (g P)).get (finCongr (by rw [hlen1, hlen2]) j) =
      ComplexA4Bridge.powVarSLP M (g P) j.1 := by
    rw [List.get_eq_getElem]
    simp only [ComplexA4Bridge.powBase, List.getElem_map, List.getElem_range]
    rfl
  rw [h1, h2, ComplexA4Bridge.eval_powVarSLP, ComplexA4Bridge.eval_powVarSLP]
  rfl

/-- `PGL` action on a single `m`-simplex linear form `ℓ_C^{(θ)}`. -/
theorem simplexLinVal_comp_pgl {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] [Nontrivial (Fin S.d → GaloisField S.p S.e)]
    (G : VerifiedProjGeom n Lb S) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (m : ℕ) (C C' : List (Fin M)) (hC : C.length = m) (hC' : C'.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (hli' : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C'.length => fun j => G.eK (S.cvec (C'.get i) j)))
    (L : (Fin S.d → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e] (Fin S.d → GaloisField S.p S.e))
    (g : Perm (Fin M))
    (hg : g = permCongr G.ι.symm (projHom (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
      ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩))
    (eIdx : Fin m ≃ Fin m)
    (heIdx : ∀ i : Fin m, C'.get ⟨(eIdx i).1, by omega⟩ = g (C.get ⟨i.1, by omega⟩))
    (y : Fin M → ℂ) :
    simplexLinVal G θ m C hC hli (y ∘ g) =
      (∏ i : Fin m, (θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι (C.get ⟨i.1, by omega⟩))) : ℂ)) *
        simplexLinVal G θ m C' hC' hli' y := by
  classical
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  let sc : Fin m → Kˣ := fun i =>
    ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι (C.get ⟨i.1, by omega⟩))
  have hg_proj : ∀ x : Fin M, G.ι (g x) = ComplexA4Bridge.projAction L (G.ι x) := fun x => by
    rw [hg, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    conv_lhs => rw [← Projectivization.mk_rep (G.ι x)]
    conv_rhs => rw [← Projectivization.mk_rep (G.ι x)]
    rw [ComplexA4Bridge.projAction_mk]
    exact GaloisGroups.E2E.projPerm_mk _ _ _ _
  have hL_cvec : ∀ i : Fin m,
      L (fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) =
        (sc i : K) • (fun j => G.eK (S.cvec (C'.get ⟨(eIdx i).1, by omega⟩) j)) := fun i => by
    have h1 := ComplexA4Bridge.scOfRep_spec (cvecK G) (cvecK_rep G) L (G.ι (C.get ⟨i.1, by omega⟩))
    rw [← hg_proj, ← heIdx i] at h1
    have hcvecK_ι : ∀ P : Fin M, cvecK G (G.ι P) = fun j => G.eK (S.cvec P j) := fun P =>
      funext fun j => by simp [cvecK]
    rw [hcvecK_ι, hcvecK_ι] at h1
    exact h1.symm
  unfold simplexLinVal
  by_cases hm0 : 0 < m
  · rw [dite_eq_left hm0, dite_eq_left hm0]
    rw [← mul_assoc, mul_comm (∏ i : Fin m, (θ (sc i) : ℂ)), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    let eC : (Fin m → Kˣ) ≃ (Fin m → Kˣ) :=
      { toFun := fun c j => c (eIdx.symm j) * sc (eIdx.symm j)
        invFun := fun c' i => c' (eIdx i) * (sc i)⁻¹
        left_inv := fun c => funext fun i => by simp
        right_inv := fun c' => funext fun j => by simp }
    refine Fintype.sum_equiv eC _ _ fun c => ?_
    have hprod : ∏ j : Fin m, eC c j = (∏ i : Fin m, c i) * (∏ i : Fin m, sc i) := by
      rw [← Finset.prod_mul_distrib]
      exact Fintype.prod_equiv eIdx.symm _ _ fun _ => rfl
    have hcoeff : (((θ (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) =
        (∏ i : Fin m, (θ (sc i) : ℂ)) * (((θ (∏ j : Fin m, eC c j))⁻¹ : ℂˣ) : ℂ) := by
      have hu : (θ (∏ i : Fin m, c i))⁻¹ = (∏ i : Fin m, θ (sc i)) * (θ (∏ j : Fin m, eC c j))⁻¹ := by
        rw [hprod, map_mul, mul_inv, mul_left_comm, ← map_prod, mul_inv_cancel, mul_one]
      have hval := congrArg Units.val hu
      rw [Units.val_mul] at hval
      have hprod_val : ((∏ i : Fin m, θ (sc i) : ℂˣ) : ℂ) = ∏ i : Fin m, (θ (sc i) : ℂ) :=
        map_prod (Units.coeHom ℂ) _ _
      rw [hprod_val] at hval
      exact hval
    have hpt : ∀ (hv1 : (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) ≠ 0)
        (hv2 : (∑ j : Fin m, (eC c j : K) • fun l => G.eK (S.cvec (C'.get ⟨j.1, by omega⟩) l)) ≠ 0),
        g (G.ι.symm (Projectivization.mk K
          (∑ i : Fin m, (c i : K) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) hv1)) =
        G.ι.symm (Projectivization.mk K
          (∑ j : Fin m, (eC c j : K) • fun l => G.eK (S.cvec (C'.get ⟨j.1, by omega⟩) l)) hv2) := by
      intro hv1 hv2
      apply G.ι.injective
      rw [hg_proj, G.ι.apply_symm_apply, G.ι.apply_symm_apply, ComplexA4Bridge.projAction_mk]
      refine (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, ?_⟩
      rw [one_smul, map_sum]
      refine (Fintype.sum_equiv eIdx _ _ fun i => ?_).symm
      rw [map_smul, hL_cvec i, smul_smul]
      simp [eC]
    change (((θ (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) * y (g _) = _
    rw [hcoeff, hpt _ _, mul_assoc]
  · rw [dite_eq_right hm0, dite_eq_right hm0, mul_zero]

/-- Full `PGL_d(K)` semi-invariance of `simplexCycSLP` at every `m`-th root of unity `ζ`:
evaluating at `x ∘ g` multiplies the value by `θ(det L)^{N₁}`. -/
theorem simplexCyc_pgl_semiinv {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 1 ≤ m) (hmd : m ≤ S.d)
    (hmdvd : m ∣ S.q - 1) (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1)
    (u w t : ℤ) (L : (Fin S.d → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e] (Fin S.d → GaloisField S.p S.e))
    (x : Fin M → ℂ) :
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : (GaloisField S.p S.e)ˣ := Units.mk0 (G.eK prim) hprim.1
    have hprim_gen : Subgroup.zpowers primU = ⊤ := by
      have hcardK : Nat.card (GaloisField S.p S.e) = S.q := by
        rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      have hcardU : Nat.card (GaloisField S.p S.e)ˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
      rw [eq_top_iff]; intro a _
      have h1 : Nat.card (Subgroup.zpowers primU) = Nat.card (GaloisField S.p S.e)ˣ := by
        rw [Nat.card_zpowers, hprim.2, hcardU]
      rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) h1]; trivial
    have hζq : ζ ^ Nat.card (GaloisField S.p S.e)ˣ = 1 := by
      have hcardU : Nat.card (GaloisField S.p S.e)ˣ = S.q - 1 := by
        rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζm, one_pow]
    let θ := ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq
    let g : Perm (Fin M) := permCongr G.ι.symm (projHom (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
      ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
    let simplices := enumSimplices S m
    let N₁ := (card_simplices_containing_pt G m hm hmd).choose
    (∑ r : Fin m, ((simplexCycSLP S hM prim m simplices u w t).getD r.1 ⟨[.const 0]⟩).eval (x ∘ g) * ζ ^ r.1) =
      (((θ (LinearEquiv.det L)) : ℂ) ^ N₁) *
        (∑ r : Fin m, ((simplexCycSLP S hM prim m simplices u w t).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) := by
  classical
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (ℙ K (Fin S.d → K)) := Fintype.ofFinite _
  intro prim hprim primU hprim_gen hζq θ g simplices N₁
  have hN₁_spec := (card_simplices_containing_pt G m hm hmd).choose_spec
  have hcyc_x := ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by omega : 0 < m))
    (simplices.map (simplexFactorVdmSLP S hM prim m u w t)) x hζm
  have hcyc_xg := ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by omega : 0 < m))
    (simplices.map (simplexFactorVdmSLP S hM prim m u w t)) (x ∘ g) hζm
  unfold simplexCycSLP
  rw [hcyc_xg, hcyc_x]
  let y : Fin M → ℂ := fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval x
  have hfac_eval : ∀ (z : Fin M → ℂ) (C : List (Fin M)) (hC : C ∈ simplices),
      (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t C).getD r.1 ⟨[.const 0]⟩).eval z * ζ ^ r.1) =
        simplexLinVal G θ m C ((enumSimplices_spec G m).2.2 C |>.1 hC).1
          ((enumSimplices_spec G m).2.2 C |>.1 hC).2.2
          (fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval z) := fun z C hC =>
    eval_simplexFactorVdmSLP G hM m hm hmdvd ζ hζ0 hζm u w t C _ _ z
  have hnd := (enumSimplices_spec G m).1
  rw [List.map_map, List.map_map, ← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  have hmap_simp : ∀ (C : List (Fin M)) (hC : C ∈ simplices),
      ∃ C' : List (Fin M), ∃ hC' : C' ∈ simplices, ∃ e : Fin m ≃ Fin m,
        ∀ i : Fin m, C'.get ⟨(e i).1, by rw [((enumSimplices_spec G m).2.2 C' |>.1 hC').1]; exact (e i).2⟩ =
          g (C.get ⟨i.1, by rw [((enumSimplices_spec G m).2.2 C |>.1 hC).1]; exact i.2⟩) := by
    intro C hC
    obtain ⟨hClen, hCpw, hCli⟩ := (enumSimplices_spec G m).2.2 C |>.1 hC
    have hCnd : C.Nodup := hCpw.imp ne_of_lt
    let S' : Finset (Fin M) := C.toFinset.image g
    let C' := S'.sort (· ≤ ·)
    have hC'_card : S'.card = m := by
      rw [Finset.card_image_of_injective _ g.injective, List.toFinset_card_of_nodup hCnd, hClen]
    have hC'_len : C'.length = m := by rw [Finset.length_sort, hC'_card]
    have hC'_nd : C'.Nodup := S'.sort_nodup (· ≤ ·)
    have hC'_pw : C'.Pairwise (· < ·) :=
      ((S'.pairwise_sort (· ≤ ·)).and hC'_nd).imp fun h => lt_of_le_of_ne h.1 h.2
    have hmem' : ∀ i : Fin m, g (C.get ⟨i.1, by omega⟩) ∈ C' := fun i =>
      (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨C.get ⟨i.1, by omega⟩, List.mem_toFinset.2 (List.get_mem _ _), rfl⟩)
    let fE : Fin m → Fin m := fun i =>
      ⟨(Classical.choose (List.mem_iff_get.1 (hmem' i))).1, by
        have hlt := (Classical.choose (List.mem_iff_get.1 (hmem' i))).2; omega⟩
    have hfE_inj : Function.Injective fE := fun i₁ i₂ h => by
      have hv : Classical.choose (List.mem_iff_get.1 (hmem' i₁)) =
          Classical.choose (List.mem_iff_get.1 (hmem' i₂)) :=
        Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      have h1 := Classical.choose_spec (List.mem_iff_get.1 (hmem' i₁))
      have h2 := Classical.choose_spec (List.mem_iff_get.1 (hmem' i₂))
      have heq := g.injective (h1.symm.trans ((congrArg C'.get hv).trans h2))
      exact Fin.ext (congrArg (Fin.val : Fin C.length → ℕ) ((List.Nodup.get_inj_iff hCnd).1 heq))
    let e : Fin m ≃ Fin m := Equiv.ofBijective fE ((Fintype.bijective_iff_injective_and_card fE).2 ⟨hfE_inj, rfl⟩)
    have he_spec : ∀ i : Fin m, C'.get ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ = g (C.get ⟨i.1, by omega⟩) :=
      fun i => Classical.choose_spec (List.mem_iff_get.1 (hmem' i))
    have hg_proj : ∀ u : Fin M, G.ι (g u) = ComplexA4Bridge.projAction L (G.ι u) := fun u => by
      rw [permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      conv_lhs => rw [← Projectivization.mk_rep (G.ι u)]
      conv_rhs => rw [← Projectivization.mk_rep (G.ι u)]
      rw [ComplexA4Bridge.projAction_mk]
      exact GaloisGroups.E2E.projPerm_mk _ _ _ _
    have hC'_li : LinearIndependent K (fun i : Fin C'.length => fun j => G.eK (S.cvec (C'.get i) j)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      let sc' : Fin m → Kˣ := fun i =>
        ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι (C.get ⟨i.1, by omega⟩))
      have hsumL : L (∑ i : Fin m, (a ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ * (sc' i : K)⁻¹) •
          fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) = 0 := by
        rw [map_sum]
        have hterm : ∀ i : Fin m, L ((a ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ * (sc' i : K)⁻¹) •
            fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) =
            a ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ • fun j => G.eK (S.cvec (C'.get ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩) j) := fun i => by
          have hsc := ComplexA4Bridge.scOfRep_spec (cvecK G) (cvecK_rep G) L (G.ι (C.get ⟨i.1, by omega⟩))
          rw [← hg_proj, ← he_spec i] at hsc
          have hcvecK_ι : ∀ P : Fin M, cvecK G (G.ι P) = fun j => G.eK (S.cvec P j) := fun P =>
            funext fun j => by simp [cvecK]
          rw [hcvecK_ι, hcvecK_ι] at hsc
          rw [map_smul, ← hsc, smul_smul]
          simp [sc']
        simp_rw [hterm]
        have hbij := Fintype.sum_equiv (e.trans (finCongr hC'_len.symm)) _
          (fun j : Fin C'.length => a j • fun l => G.eK (S.cvec (C'.get j) l)) (fun _ => rfl)
        exact hbij.trans ha
      have h0 : (∑ i : Fin m, (a ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ * (sc' i : K)⁻¹) •
          fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j)) = 0 :=
        L.injective (hsumL.trans (map_zero L).symm)
      have hz := Fintype.linearIndependent_iff.1 hCli (fun i : Fin C.length =>
        a ⟨(e ⟨i.1, by omega⟩).1, by rw [hC'_len]; exact (e ⟨i.1, by omega⟩).2⟩ * (sc' ⟨i.1, by omega⟩ : K)⁻¹) (by
          convert h0 using 1
          exact Fintype.sum_equiv (finCongr hClen) _ _ fun _ => rfl)
      intro j
      have hj := hz ⟨(e.symm ⟨j.1, by omega⟩).1, by omega⟩
      have hjj : (⟨(e ⟨(e.symm ⟨j.1, by omega⟩).1, by omega⟩).1, lt_of_lt_of_eq (Fin.isLt _) hC'_len.symm⟩ : Fin C'.length) = j := by
        apply Fin.ext; simp
      rw [hjj] at hj
      exact (mul_eq_zero.1 hj).resolve_right (inv_ne_zero (sc' _).ne_zero)
    have hC'_mem : C' ∈ simplices := (enumSimplices_spec G m).2.2 C' |>.2 ⟨hC'_len, hC'_pw, hC'_li⟩
    exact ⟨C', hC'_mem, e, he_spec⟩
  let mapC : simplices.toFinset → simplices.toFinset := fun C =>
    ⟨(hmap_simp C.1 (List.mem_toFinset.1 C.2)).choose,
      List.mem_toFinset.2 (hmap_simp C.1 (List.mem_toFinset.1 C.2)).choose_spec.1⟩
  have hmapC_inj : Function.Injective mapC := fun C₁ C₂ h => by
    apply Subtype.ext
    have heqC : (mapC C₁).1 = (mapC C₂).1 := congrArg Subtype.val h
    have hsp1 := (enumSimplices_spec G m).2.2 C₁.1 |>.1 (List.mem_toFinset.1 C₁.2)
    have hsp2 := (enumSimplices_spec G m).2.2 C₂.1 |>.1 (List.mem_toFinset.1 C₂.2)
    refine list_eq_of_pairwise_lt_of_mem_iff hsp1.2.1 hsp2.2.1 fun P => ?_
    have hmem_map : ∀ (C : simplices.toFinset) (P : Fin M), P ∈ C.1 ↔ g P ∈ (mapC C).1 := fun C P => by
      have hs := (hmap_simp C.1 (List.mem_toFinset.1 C.2)).choose_spec
      obtain ⟨e, he⟩ := hs.2
      have hCl : C.1.length = m := ((enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)).1
      have hCl' : (mapC C).1.length = m := ((enumSimplices_spec G m).2.2 _ |>.1 hs.1).1
      constructor
      · intro hPC
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hPC
        rw [← he ⟨i.1, by omega⟩]; exact List.get_mem _ _
      · intro hgP
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hgP
        have hje := he (e.symm ⟨j.1, by omega⟩)
        have hget : (mapC C).1.get ⟨(e (e.symm ⟨j.1, by omega⟩)).1, lt_of_lt_of_eq (Fin.isLt _) hCl'.symm⟩ = (mapC C).1.get j := by
          congr 1; apply Fin.ext; simp
        rw [hget, hj] at hje
        rw [g.injective hje]; exact List.get_mem _ _
    rw [hmem_map C₁ P, heqC, ← hmem_map C₂ P]
  have hmapC_bij : Function.Bijective mapC :=
    (Fintype.bijective_iff_injective_and_card mapC).2 ⟨hmapC_inj, rfl⟩
  have hstep_C : ∀ C : simplices.toFinset,
      (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t C.1).getD r.1 ⟨[.const 0]⟩).eval (x ∘ g) * ζ ^ r.1) =
        (∏ P ∈ C.1.toFinset, (θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι P)) : ℂ)) *
          (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t (mapC C).1).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) := by
    intro C
    have hCmem := List.mem_toFinset.1 C.2
    have hC'mem := List.mem_toFinset.1 (mapC C).2
    rw [hfac_eval (x ∘ g) C.1 hCmem, hfac_eval x (mapC C).1 hC'mem]
    have hy_comp : (fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval (x ∘ g)) =
        y ∘ g := funext fun P => eval_vdmCurveAt_powBase_comp u w t g P x
    rw [hy_comp]
    obtain ⟨e, he⟩ := (hmap_simp C.1 hCmem).choose_spec.2
    rw [simplexLinVal_comp_pgl G θ m C.1 (mapC C).1
      ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).1
      ((enumSimplices_spec G m).2.2 (mapC C).1 |>.1 hC'mem).1
      ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).2.2
      ((enumSimplices_spec G m).2.2 (mapC C).1 |>.1 hC'mem).2.2 L g rfl e he y]
    congr 1
    have hCnd := ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).2.1.imp ne_of_lt
    have hClen := ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).1
    refine Finset.prod_bij (fun i _ => C.1.get ⟨i.1, by omega⟩)
      (fun i _ => List.mem_toFinset.2 (List.get_mem _ _))
      (fun i₁ _ i₂ _ h => Fin.ext (congrArg (Fin.val : Fin C.1.length → ℕ) ((List.Nodup.get_inj_iff hCnd).1 h)))
      (fun P hP => by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hP)
        exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [← Finset.prod_attach simplices.toFinset, ← Finset.prod_attach simplices.toFinset]
  have hLHS_split : (∏ C ∈ simplices.toFinset.attach,
      (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t C.1).getD r.1 ⟨[.const 0]⟩).eval (x ∘ g) * ζ ^ r.1)) =
      (∏ C ∈ simplices.toFinset.attach,
        ∏ P ∈ C.1.toFinset, (θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι P)) : ℂ)) *
      (∏ C ∈ simplices.toFinset.attach,
        (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t (mapC C).1).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun C _ => hstep_C C
  dsimp only [Function.comp_apply]
  rw [hLHS_split]
  congr 1
  · let fP : Fin M → ℂ := fun P => (θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L (G.ι P)) : ℂ)
    have hswap : (∏ C ∈ simplices.toFinset.attach, ∏ P ∈ C.1.toFinset, fP P) =
        ∏ P : Fin M, (fP P) ^ N₁ := by
      have h1 : (∏ C ∈ simplices.toFinset.attach, ∏ P ∈ C.1.toFinset, fP P) =
          ∏ C ∈ simplices.toFinset, ∏ P : Fin M, if P ∈ C then fP P else 1 := by
        rw [Finset.prod_attach simplices.toFinset fun C => ∏ P ∈ C.toFinset, fP P]
        refine Finset.prod_congr rfl fun C _ => ?_
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext P; simp [List.mem_toFinset]
      rw [h1, Finset.prod_comm]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]
      congr 1
      have hfilt : (simplices.toFinset.filter fun C => P ∈ C) = (simplices.filter fun C => decide (P ∈ C)).toFinset := by
        ext C; simp [List.mem_toFinset]
      rw [hfilt, List.toFinset_card_of_nodup (hnd.filter _), hN₁_spec.1 P]
    rw [hswap, Finset.prod_pow]
    congr 1
    have hcardK : Nat.card K = S.p ^ S.e := GaloisField.card S.p S.e (by have := G.he; omega)
    have hphi := ComplexA4Bridge.phiGL_eq_det (K := K) (a := S.d) (by have := G.hd9; omega) S.p S.e hcardK G.he L
    have hprod := ComplexA4Bridge.phiGL_eq_prod_of_rep (cvecK G) (cvecK_rep G) L
    rw [← hphi, hprod, map_prod]
    have hcast : (((∏ P : ℙ K (Fin S.d → K), θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L P) : ℂˣ) : ℂ)) =
        ∏ P : ℙ K (Fin S.d → K), (θ (ComplexA4Bridge.scOfRep (cvecK G) (cvecK_rep G) L P) : ℂ) :=
      map_prod (Units.coeHom ℂ) _ _
    rw [hcast]
    exact Fintype.prod_equiv G.ι fP _ fun _ => rfl
  · exact Fintype.prod_bijective mapC hmapC_bij _ _ fun _ => rfl

/-- Coordinate Frobenius `φ` preserves normalized vectors `cvecK G` literally! -/
theorem cvecK_frob_eq {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (P : Fin M) :
    haveI := G.hp
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let φ : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)
    (fun j => G.eK (S.cvec (φ P) j)) = fun j => (G.eK (S.cvec P j)) ^ S.p := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  let φ : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K)
    ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)
  have hpow_ne : (fun j : Fin S.d => (G.eK (S.cvec P j)) ^ S.p) ≠ 0 := fun h0 =>
    G.hcvec_ne P (funext fun j => eq_zero_of_pow_eq_zero (congrFun h0 j))
  have hmk : Projectivization.mk K (fun j => G.eK (S.cvec (φ P) j)) (G.hcvec_ne (φ P)) =
      Projectivization.mk K (fun j => (G.eK (S.cvec P j)) ^ S.p) hpow_ne := by
    rw [← G.hι_mk (φ P)]
    simp only [φ, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [G.hι_mk P]
    change GaloisGroups.E2E.projPerm _ (Projectivization.mk K _ (G.hcvec_ne P)) = _
    rw [GaloisGroups.E2E.projPerm_mk _ _ (G.hcvec_ne P) hpow_ne]
    exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; rfl⟩
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
  obtain ⟨i1, hi1_one, hi1_lt⟩ := G.hcvec_norm P
  obtain ⟨i2, hi2_one, hi2_lt⟩ := G.hcvec_norm (φ P)
  have hi_eq : i1 = i2 := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := congrFun hc i1
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hi1_one, one_pow, hi2_lt i1 hlt, mul_one] at h0
      exact c.ne_zero h0
    · have h0 := congrFun hc i2
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hi2_one, hi1_lt i2 hgt,
        zero_pow G.hp.out.ne_zero, mul_zero] at h0
      exact one_ne_zero h0.symm
  subst hi_eq
  have hc1 : (c : K) = 1 := by
    have h0 := congrFun hc i1
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hi1_one, one_pow, hi2_one, mul_one] at h0
    exact h0
  funext j
  have hj := congrFun hc j
  simp only [Units.smul_def, hc1, one_smul] at hj
  exact hj.symm

/-- Coordinate Frobenius `φ` fixes `simplexP1SLP` identically on every `x : Fin M → ℂ`. -/
theorem simplexP1_frob_inv {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmdvd : m ∣ S.q - 1)
    (t₀ u w t : ℤ) (x : Fin M → ℂ) :
    haveI := G.hp
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let φ : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩)
    let prim := findPrimElemFin S
    ((simplexP1SLP S hM prim m (enumSimplices S m) t₀ u w t).relabel φ).eval x =
      (simplexP1SLP S hM prim m (enumSimplices S m) t₀ u w t).eval x := by
  classical
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  intro K φ prim
  let _ : Fintype K := Fintype.ofFinite K
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by
    rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hprim_gen : Subgroup.zpowers primU = ⊤ := by
    rw [eq_top_iff]; intro a _
    have h1 : Nat.card (Subgroup.zpowers primU) = Nat.card Kˣ := by rw [Nat.card_zpowers, hprim.2, hcardU]
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) h1]; trivial
  set simplices := enumSimplices S m
  have hnd := (enumSimplices_spec G m).1
  rw [SLP.eval_relabel]
  unfold simplexP1SLP
  rw [ComplexA4Bridge.eval_p1ResSLP m hm, ComplexA4Bridge.eval_p1ResSLP m hm]
  have hcyc_len : (simplexCycSLP S hM prim m simplices u w t).length = m :=
    ComplexA4Bridge.cyclicPolyProdSLP_length (by omega) _
  have hcop_pq : Nat.Coprime S.p (S.q - 1) := by
    have hpe : 1 ≤ S.p ^ S.e := Nat.one_le_pow _ _ G.hp.out.pos
    have hdvd : S.p ∣ S.p ^ S.e := dvd_pow_self S.p (by have := G.he; omega)
    refine Nat.coprime_of_dvd fun r hr hrp hrq => ?_
    have hrq' : r ∣ S.p ^ S.e - 1 := by rwa [G.hq]
    have h1 := Nat.dvd_sub (dvd_trans hrp hdvd) hrq'
    rw [Nat.sub_sub_self hpe] at h1
    exact hr.not_dvd_one h1
  have hcop_pm : Nat.Coprime S.p m := hcop_pq.coprime_dvd_right hmdvd
  let eRoot : (Polynomial.cyclotomic m ℂ).rootSet ℂ ≃ (Polynomial.cyclotomic m ℂ).rootSet ℂ :=
    Equiv.ofBijective (fun ζ => ⟨(ζ : ℂ) ^ S.p, by
      have hprim_ζ : IsPrimitiveRoot (ζ : ℂ) m :=
        (Polynomial.isRoot_cyclotomic_iff (n := m) (μ := (ζ : ℂ))).1
          (by simpa [Polynomial.mem_rootSet] using (Polynomial.mem_rootSet.1 ζ.2).2)
      have hprim_p : IsPrimitiveRoot ((ζ : ℂ) ^ S.p) m := hprim_ζ.pow_of_coprime S.p hcop_pm
      exact Polynomial.mem_rootSet.2 ⟨Polynomial.cyclotomic_ne_zero m ℂ, by
        simpa using (Polynomial.isRoot_cyclotomic_iff (n := m) (μ := (ζ : ℂ) ^ S.p)).2 hprim_p⟩⟩) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun ζ₁ ζ₂ h => ?_, rfl⟩
      have hpow : (ζ₁ : ℂ) ^ S.p = (ζ₂ : ℂ) ^ S.p := congrArg Subtype.val h
      have hbez : (1 : ℤ) = (S.p : ℤ) * Nat.gcdA S.p m + (m : ℤ) * Nat.gcdB S.p m := by
        have hgcd := Nat.gcd_eq_gcd_ab S.p m
        rwa [hcop_pm.gcd_eq_one, Nat.cast_one] at hgcd
      have h1 : (ζ₁ : ℂ) ^ m = 1 := ((Polynomial.isRoot_cyclotomic_iff (n := m)).1
        (by simpa [Polynomial.mem_rootSet] using (Polynomial.mem_rootSet.1 ζ₁.2).2)).pow_eq_one
      have h2 : (ζ₂ : ℂ) ^ m = 1 := ((Polynomial.isRoot_cyclotomic_iff (n := m)).1
        (by simpa [Polynomial.mem_rootSet] using (Polynomial.mem_rootSet.1 ζ₂.2).2)).pow_eq_one
      have hred : ∀ z : ℂ, z ^ m = 1 → (z ^ S.p) ^ Nat.gcdA S.p m = z := fun z hz => by
        rw [← zpow_natCast, ← zpow_mul]
        have hz1 : z ^ ((m : ℤ) * Nat.gcdB S.p m) = 1 := by
          rw [zpow_mul, zpow_natCast, hz, one_zpow]
        have heq1 : (S.p : ℤ) * Nat.gcdA S.p m = 1 - (m : ℤ) * Nat.gcdB S.p m := by linarith
        rw [heq1, zpow_sub₀ (fun h0 => by rw [h0, zero_pow (by omega)] at hz; exact zero_ne_one hz),
          zpow_one, hz1, div_one]
      exact Subtype.ext ((hred ζ₁ h1).symm.trans ((congrArg (· ^ Nat.gcdA S.p m) hpow).trans (hred ζ₂ h2))))
  -- Coordinate Frobenius bijection on `simplices.toFinset`.
  have hmap_frob : ∀ (C : List (Fin M)) (hC : C ∈ simplices),
      ∃ C' : List (Fin M), ∃ hC' : C' ∈ simplices, ∃ e : Fin m ≃ Fin m,
        ∀ i : Fin m, C'.get ⟨(e i).1, by rw [((enumSimplices_spec G m).2.2 C' |>.1 hC').1]; exact (e i).2⟩ =
          φ (C.get ⟨i.1, by rw [((enumSimplices_spec G m).2.2 C |>.1 hC).1]; exact i.2⟩) := by
    intro C hC
    obtain ⟨hClen, hCpw, hCli⟩ := (enumSimplices_spec G m).2.2 C |>.1 hC
    have hCnd : C.Nodup := hCpw.imp ne_of_lt
    let S' : Finset (Fin M) := C.toFinset.image φ
    let C' := S'.sort (· ≤ ·)
    have hC'_card : S'.card = m := by
      rw [Finset.card_image_of_injective _ φ.injective, List.toFinset_card_of_nodup hCnd, hClen]
    have hC'_len : C'.length = m := by rw [Finset.length_sort, hC'_card]
    have hC'_nd : C'.Nodup := S'.sort_nodup (· ≤ ·)
    have hC'_pw : C'.Pairwise (· < ·) :=
      ((S'.pairwise_sort (· ≤ ·)).and hC'_nd).imp fun h => lt_of_le_of_ne h.1 h.2
    have hmem' : ∀ i : Fin m, φ (C.get ⟨i.1, by omega⟩) ∈ C' := fun i =>
      (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨C.get ⟨i.1, by omega⟩, List.mem_toFinset.2 (List.get_mem _ _), rfl⟩)
    let fE : Fin m → Fin m := fun i =>
      ⟨(Classical.choose (List.mem_iff_get.1 (hmem' i))).1, by
        have hlt := (Classical.choose (List.mem_iff_get.1 (hmem' i))).2; omega⟩
    have hfE_inj : Function.Injective fE := fun i₁ i₂ h => by
      have hv : Classical.choose (List.mem_iff_get.1 (hmem' i₁)) =
          Classical.choose (List.mem_iff_get.1 (hmem' i₂)) := Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      have h1 := Classical.choose_spec (List.mem_iff_get.1 (hmem' i₁))
      have h2 := Classical.choose_spec (List.mem_iff_get.1 (hmem' i₂))
      have heq := φ.injective (h1.symm.trans ((congrArg C'.get hv).trans h2))
      exact Fin.ext (congrArg (Fin.val : Fin C.length → ℕ) ((List.Nodup.get_inj_iff hCnd).1 heq))
    let e : Fin m ≃ Fin m := Equiv.ofBijective fE ((Fintype.bijective_iff_injective_and_card fE).2 ⟨hfE_inj, rfl⟩)
    have he_spec : ∀ i : Fin m, C'.get ⟨(e i).1, by rw [hC'_len]; exact (e i).2⟩ = φ (C.get ⟨i.1, by omega⟩) :=
      fun i => Classical.choose_spec (List.mem_iff_get.1 (hmem' i))
    have hC'_li : LinearIndependent K (fun i : Fin C'.length => fun j => G.eK (S.cvec (C'.get i) j)) := by
      rw [Fintype.linearIndependent_iff]; intro a ha
      let fr : K ≃+* K := frobAut K S.p
      have hsum0 : ∑ i : Fin C.length,
          fr.symm (a ⟨(e ⟨i.1, by omega⟩).1, by rw [hC'_len]; exact (e _).2⟩) •
            (fun l => G.eK (S.cvec (C.get i) l)) = 0 := by
        funext l
        apply fr.injective
        rw [Pi.zero_apply, map_zero]
        have hfr_sum : fr (∑ i : Fin C.length,
            fr.symm (a ⟨(e ⟨i.1, by omega⟩).1, by rw [hC'_len]; exact (e _).2⟩) *
              G.eK (S.cvec (C.get i) l)) =
            ∑ i : Fin C.length, a ⟨(e ⟨i.1, by omega⟩).1, by rw [hC'_len]; exact (e _).2⟩ *
              G.eK (S.cvec (C'.get ⟨(e ⟨i.1, by omega⟩).1, by rw [hC'_len]; exact (e _).2⟩) l) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcf := congrFun (cvecK_frob_eq G (C.get i)) l
          change G.eK (S.cvec (φ (C.get i)) l) = (G.eK (S.cvec (C.get i) l)) ^ S.p at hcf
          have hci : C.get ⟨(⟨i.1, by omega⟩ : Fin m).1, by omega⟩ = C.get i := rfl
          rw [map_mul, fr.apply_symm_apply, he_spec ⟨i.1, by omega⟩, hci, hcf]
          rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfr_sum]
        have hbij := Fintype.sum_equiv ((finCongr hClen).trans (e.trans (finCongr hC'_len.symm))) _
          (fun j : Fin C'.length => a j * G.eK (S.cvec (C'.get j) l)) (fun _ => rfl)
        exact hbij.trans (by simpa [Finset.sum_apply] using congrFun ha l)
      have hz := Fintype.linearIndependent_iff.1 hCli _ hsum0
      intro j
      have hj := hz ⟨(e.symm ⟨j.1, by omega⟩).1, by omega⟩
      have hjj : (⟨(e ⟨(e.symm ⟨j.1, by omega⟩).1, by omega⟩).1, lt_of_lt_of_eq (Fin.isLt _) hC'_len.symm⟩ : Fin C'.length) = j := by
        apply Fin.ext; simp
      rw [hjj] at hj
      exact fr.symm.injective (hj.trans (map_zero fr.symm).symm)
    exact ⟨C', (enumSimplices_spec G m).2.2 C' |>.2 ⟨hC'_len, hC'_pw, hC'_li⟩, e, he_spec⟩
  let mapF : simplices.toFinset → simplices.toFinset := fun C =>
    ⟨(hmap_frob C.1 (List.mem_toFinset.1 C.2)).choose,
      List.mem_toFinset.2 (hmap_frob C.1 (List.mem_toFinset.1 C.2)).choose_spec.1⟩
  have hmapF_bij : Function.Bijective mapF := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun C₁ C₂ h => ?_, rfl⟩
    apply Subtype.ext
    have heqC : (mapF C₁).1 = (mapF C₂).1 := congrArg Subtype.val h
    have hsp1 := (enumSimplices_spec G m).2.2 C₁.1 |>.1 (List.mem_toFinset.1 C₁.2)
    have hsp2 := (enumSimplices_spec G m).2.2 C₂.1 |>.1 (List.mem_toFinset.1 C₂.2)
    refine list_eq_of_pairwise_lt_of_mem_iff hsp1.2.1 hsp2.2.1 fun P => ?_
    have hmem_map : ∀ (C : simplices.toFinset) (P : Fin M), P ∈ C.1 ↔ φ P ∈ (mapF C).1 := fun C P => by
      have hs := (hmap_frob C.1 (List.mem_toFinset.1 C.2)).choose_spec
      obtain ⟨e, he⟩ := hs.2
      have hCl : C.1.length = m := ((enumSimplices_spec G m).2.2 C.1 |>.1 (List.mem_toFinset.1 C.2)).1
      have hCl' : (mapF C).1.length = m := ((enumSimplices_spec G m).2.2 _ |>.1 hs.1).1
      constructor
      · intro hPC; obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hPC; rw [← he ⟨i.1, by omega⟩]; exact List.get_mem _ _
      · intro hφP
        obtain ⟨j, hj⟩ := List.mem_iff_get.1 hφP
        have hje := he (e.symm ⟨j.1, by omega⟩)
        have hget : (mapF C).1.get ⟨(e (e.symm ⟨j.1, by omega⟩)).1, lt_of_lt_of_eq (Fin.isLt _) hCl'.symm⟩ = (mapF C).1.get j := by
          congr 1; apply Fin.ext; simp
        rw [hget, hj] at hje
        rw [φ.injective hje]; exact List.get_mem _ _
    rw [hmem_map C₁ P, heqC, ← hmem_map C₂ P]
  -- Raising to `S.p` is a bijection on `Kˣ`.
  let powP : Kˣ ≃ Kˣ := Equiv.ofBijective (fun u : Kˣ => u ^ S.p) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v h => ?_, rfl⟩
    have hu : (u : K) ^ S.p = (v : K) ^ S.p := congrArg Units.val h
    exact Units.ext ((frobAut K S.p).injective hu))
  have hF_frob : ∀ ζ : (Polynomial.cyclotomic m ℂ).rootSet ℂ,
      (∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
        ((simplexCycSLP S hM prim m simplices u w t).get j).eval (x ∘ φ) * ((eRoot ζ : ℂ)) ^ (j : ℕ)) =
      (∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
        ((simplexCycSLP S hM prim m simplices u w t).get j).eval x * (ζ : ℂ) ^ (j : ℕ)) := by
    intro ζ
    have hζ_prim : IsPrimitiveRoot (ζ : ℂ) m :=
      (Polynomial.isRoot_cyclotomic_iff (n := m)).1
        (by simpa [Polynomial.mem_rootSet] using (Polynomial.mem_rootSet.1 ζ.2).2)
    have hζm : (ζ : ℂ) ^ m = 1 := hζ_prim.pow_eq_one
    have hζ0 : (ζ : ℂ) ≠ 0 := hζ_prim.ne_zero (by omega)
    have hζpm : ((eRoot ζ : ℂ)) ^ m = 1 := by
      change ((ζ : ℂ) ^ S.p) ^ m = 1; rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
    have hζp0 : ((eRoot ζ : ℂ)) ≠ 0 := pow_ne_zero _ hζ0
    have hζq : (ζ : ℂ) ^ Nat.card Kˣ = 1 := by
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζm, one_pow]
    have hζpq : ((eRoot ζ : ℂ)) ^ Nat.card Kˣ = 1 := by
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζpm, one_pow]
    let θ := ComplexA4Bridge.chiZeta primU hprim_gen (ζ : ℂ) hζ0 hζq
    let θp := ComplexA4Bridge.chiZeta primU hprim_gen (eRoot ζ : ℂ) hζp0 hζpq
    have hθ_rel : ∀ a : Kˣ, θp a = θ (a ^ S.p) := fun a => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top a)
      apply Units.ext
      have hpow_z : ∀ (z : ℂ) (hz0 : z ≠ 0) (hzq : z ^ Nat.card Kˣ = 1) (n : ℤ),
          ((ComplexA4Bridge.chiZeta primU hprim_gen z hz0 hzq (primU ^ n) : ℂˣ) : ℂ) = z ^ n := fun z hz0 hzq n => by
        cases n with
        | ofNat r => simpa using ComplexA4Bridge.chiZeta_apply_pow primU hprim_gen z hz0 hzq r
        | negSucc r =>
          have hpos := ComplexA4Bridge.chiZeta_apply_pow primU hprim_gen z hz0 hzq (r + 1)
          rw [zpow_negSucc, map_inv, Units.val_inv_eq_inv_val]
          simpa [zpow_negSucc] using congrArg Inv.inv hpos
      have h1 : (primU ^ k) ^ S.p = primU ^ (k * (S.p : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
      rw [← hk, h1, hpow_z _ hζp0 hζpq k, hpow_z _ hζ0 hζq (k * (S.p : ℤ))]
      change ((ζ : ℂ) ^ S.p) ^ k = (ζ : ℂ) ^ (k * (S.p : ℤ))
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    have hrew : ∀ (z : Fin M → ℂ) (ξ : ℂ),
        (∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
          ((simplexCycSLP S hM prim m simplices u w t).get j).eval z * ξ ^ (j : ℕ)) =
        ∑ r : Fin m, ((simplexCycSLP S hM prim m simplices u w t).getD r.1 ⟨[.const 0]⟩).eval z * ξ ^ r.1 := fun z ξ => by
      refine Fintype.sum_equiv (finCongr hcyc_len) _ _ fun j => ?_
      simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ j.2]; rfl
    rw [hrew (x ∘ φ) (eRoot ζ : ℂ), hrew x (ζ : ℂ)]
    unfold simplexCycSLP
    rw [ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by omega : 0 < m)) _ (x ∘ φ) hζpm,
      ComplexA4Bridge.eval_cyclicPolyProdSLP_root (hm := (by omega : 0 < m)) _ x hζm,
      List.map_map, List.map_map, ← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd,
      ← Finset.prod_attach simplices.toFinset, ← Finset.prod_attach simplices.toFinset]
    let y : Fin M → ℂ := fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval x
    refine Fintype.prod_bijective mapF hmapF_bij _ _ fun C => ?_
    have hCmem := List.mem_toFinset.1 C.2
    have hC'mem := List.mem_toFinset.1 (mapF C).2
    have hClen : C.1.length = m := ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).1
    have hC'len : (mapF C).1.length = m := ((enumSimplices_spec G m).2.2 (mapF C).1 |>.1 hC'mem).1
    dsimp only [Function.comp_apply]
    rw [eval_simplexFactorVdmSLP G hM m (by omega) hmdvd (eRoot ζ : ℂ) hζp0 hζpm u w t C.1
        hClen ((enumSimplices_spec G m).2.2 C.1 |>.1 hCmem).2.2 (x ∘ φ),
      eval_simplexFactorVdmSLP G hM m (by omega) hmdvd (ζ : ℂ) hζ0 hζm u w t (mapF C).1
        hC'len ((enumSimplices_spec G m).2.2 (mapF C).1 |>.1 hC'mem).2.2 x]
    have hy_comp : (fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval (x ∘ φ)) =
        y ∘ φ := funext fun P => eval_vdmCurveAt_powBase_comp u w t φ P x
    rw [hy_comp]
    obtain ⟨e, he⟩ := (hmap_frob C.1 hCmem).choose_spec.2
    unfold simplexLinVal
    rw [dite_eq_left (by omega : 0 < m), dite_eq_left (by omega : 0 < m)]
    apply congrArg (((S.q - 1 : ℂ)⁻¹) * ·)
    let eC : (Fin m → Kˣ) ≃ (Fin m → Kˣ) :=
      { toFun := fun c j => powP (c (e.symm j))
        invFun := fun c' i => powP.symm (c' (e i))
        left_inv := fun c => funext fun i => by simp
        right_inv := fun c' => funext fun j => by simp }
    refine Fintype.sum_equiv eC _ _ fun c => ?_
    have hprod : ∏ j : Fin m, eC c j = (∏ i : Fin m, c i) ^ S.p := by
      rw [← Finset.prod_pow]
      exact Fintype.prod_equiv e.symm _ _ fun _ => rfl
    have hcoeff : (((θp (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) = (((θ (∏ j : Fin m, eC c j))⁻¹ : ℂˣ) : ℂ) := by
      rw [hprod, hθ_rel]
    have hpt : ∀ (hv1 : (∑ i : Fin m, (c i : K) • fun l => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) l)) ≠ 0)
        (hv2 : (∑ j : Fin m, (eC c j : K) • fun l => G.eK (S.cvec ((mapF C).1.get ⟨j.1, by omega⟩) l)) ≠ 0),
        φ (G.ι.symm (Projectivization.mk K
          (∑ i : Fin m, (c i : K) • fun l => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) l)) hv1)) =
        G.ι.symm (Projectivization.mk K
          (∑ j : Fin m, (eC c j : K) • fun l => G.eK (S.cvec ((mapF C).1.get ⟨j.1, by omega⟩) l)) hv2) := by
      intro hv1 hv2
      apply G.ι.injective
      simp only [φ, permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      change GaloisGroups.E2E.projPerm _ (Projectivization.mk K _ hv1) = _
      have hvec_frob : (coordAut S.d (frobAut K S.p))
          (∑ i : Fin m, (c i : K) • fun r => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) r)) =
          ∑ j : Fin m, (eC c j : K) • fun l => G.eK (S.cvec ((mapF C).1.get ⟨j.1, by omega⟩) l) := by
        funext l
        change (frobAut K S.p) ((∑ i : Fin m, (c i : K) • fun r => G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) r)) l) = _
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Fintype.sum_equiv e _ _ fun i => ?_
        have hhe := he i
        change (mapF C).1.get ⟨(e i).1, _⟩ = φ (C.1.get ⟨i.1, _⟩) at hhe
        have hcf := congrFun (cvecK_frob_eq G (C.1.get ⟨i.1, by omega⟩)) l
        change G.eK (S.cvec (φ (C.1.get ⟨i.1, by omega⟩)) l) = (G.eK (S.cvec (C.1.get ⟨i.1, by omega⟩) l)) ^ S.p at hcf
        rw [hhe, hcf]
        simp [eC, powP, frobAut, frobenius_def]
      rw [GaloisGroups.E2E.projPerm_mk _ _ hv1 (by change (coordAut S.d (frobAut K S.p)) _ ≠ 0; rw [hvec_frob]; exact hv2)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul]; exact hvec_frob.symm⟩
    change (((θp (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) * y (φ _) = _
    rw [hcoeff, hpt _ _]
  rw [← Finset.prod_attach ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset,
      ← Finset.prod_attach ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset]
  let eRoot' : ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset ≃
      ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset :=
    { toFun := fun ζ => ⟨(eRoot ⟨ζ.1, Set.mem_toFinset.1 ζ.2⟩).1,
        Set.mem_toFinset.2 (eRoot ⟨ζ.1, Set.mem_toFinset.1 ζ.2⟩).2⟩
      invFun := fun ζ => ⟨(eRoot.symm ⟨ζ.1, Set.mem_toFinset.1 ζ.2⟩).1,
        Set.mem_toFinset.2 (eRoot.symm ⟨ζ.1, Set.mem_toFinset.1 ζ.2⟩).2⟩
      left_inv := fun ζ => Subtype.ext (by simp)
      right_inv := fun ζ => Subtype.ext (by simp) }
  exact (Fintype.prod_equiv eRoot'
    (fun ζ => (t₀ : ℂ) - ∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
      ((simplexCycSLP S hM prim m simplices u w t).get j).eval x * (ζ.1 : ℂ) ^ (j : ℕ))
    (fun ζ => (t₀ : ℂ) - ∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
      ((simplexCycSLP S hM prim m simplices u w t).get j).eval (x ∘ φ) * (ζ.1 : ℂ) ^ (j : ℕ))
    fun ζ => by rw [← hF_frob ⟨ζ.1, Set.mem_toFinset.1 ζ.2⟩]; rfl).symm

/-- Explicit evaluation of `simplexP1SLP` under any `L ∈ GL_d(K)`. -/
theorem simplexP1_pgl_eval {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ S.d)
    (hmdvd : m ∣ S.q - 1) (t₀ u w t : ℤ)
    (L : (Fin S.d → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e] (Fin S.d → GaloisField S.p S.e))
    (x : Fin M → ℂ) :
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    haveI : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    let K := GaloisField S.p S.e
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
    let g : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
    let N₁ := (card_simplices_containing_pt G m (by omega) hmd).choose
    ((simplexP1SLP S hM prim m (enumSimplices S m) t₀ u w t).relabel g).eval x =
      ∏ ζ ∈ ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset.attach,
        ((t₀ : ℂ) -
          (let hprim_gen : Subgroup.zpowers primU = ⊤ := by
            have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
            have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
            rw [eq_top_iff]; intro a _
            rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])]; trivial
           let hζ_prim : IsPrimitiveRoot (ζ.1 : ℂ) m :=
            (Polynomial.isRoot_cyclotomic_iff (n := m)).1
              (Polynomial.mem_rootSet.1 (Set.mem_toFinset.1 ζ.2)).2
           let hζq : (ζ.1 : ℂ) ^ Nat.card Kˣ = 1 := by
            have hcardU : Nat.card Kˣ = S.q - 1 := by
              rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
            rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζ_prim.pow_eq_one, one_pow]
           ((ComplexA4Bridge.chiZeta primU hprim_gen (ζ.1 : ℂ) (hζ_prim.ne_zero (by omega)) hζq (LinearEquiv.det L) : ℂˣ) : ℂ) ^ N₁) *
            ∑ j : Fin (simplexCycSLP S hM prim m (enumSimplices S m) u w t).length,
              ((simplexCycSLP S hM prim m (enumSimplices S m) u w t).get j).eval x * (ζ.1 : ℂ) ^ (j : ℕ)) := by
  classical
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  let K := GaloisField S.p S.e
  intro K' prim hprim primU g N₁
  set simplices := enumSimplices S m
  have hcyc_len : (simplexCycSLP S hM prim m simplices u w t).length = m :=
    ComplexA4Bridge.cyclicPolyProdSLP_length (by omega) _
  rw [SLP.eval_relabel]
  unfold simplexP1SLP
  rw [ComplexA4Bridge.eval_p1ResSLP m hm, ← Finset.prod_attach]
  refine Finset.prod_congr rfl fun ζ _ => ?_
  have hζ_prim : IsPrimitiveRoot (ζ.1 : ℂ) m :=
    (Polynomial.isRoot_cyclotomic_iff (n := m)).1
      (Polynomial.mem_rootSet.1 (Set.mem_toFinset.1 ζ.2)).2
  have hrew : ∀ z : Fin M → ℂ,
      (∑ j : Fin (simplexCycSLP S hM prim m simplices u w t).length,
        ((simplexCycSLP S hM prim m simplices u w t).get j).eval z * (ζ.1 : ℂ) ^ (j : ℕ)) =
      ∑ r : Fin m, ((simplexCycSLP S hM prim m simplices u w t).getD r.1 ⟨[.const 0]⟩).eval z * (ζ.1 : ℂ) ^ r.1 := fun z => by
    refine Fintype.sum_equiv (finCongr hcyc_len) _ _ fun j => ?_
    simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ j.2]; rfl
  rw [hrew, hrew]
  have hsemi := simplexCyc_pgl_semiinv G hM m (by omega) hmd hmdvd (ζ.1 : ℂ)
    (hζ_prim.ne_zero (by omega)) hζ_prim.pow_eq_one u w t L x
  exact congrArg ((t₀ : ℂ) - ·) hsemi

/-- Every `L ∈ GL_d(K)` with `det L ∈ (Kˣ)^m` (in particular every `g ∈ PSL_d(K)`) fixes `simplexP1SLP`. -/
theorem simplexP1_km_inv {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ S.d)
    (hmdvd : m ∣ S.q - 1) (t₀ u w t : ℤ)
    (L : (Fin S.d → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e] (Fin S.d → GaloisField S.p S.e))
    (hdet : ∃ a : (GaloisField S.p S.e)ˣ, LinearEquiv.det L = a ^ m) (x : Fin M → ℂ) :
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    let K := GaloisField S.p S.e
    let g : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K)
      ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
    ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).relabel g).eval x =
      (simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).eval x := by
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  have : NeZero (m : ℂ) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  intro K g
  rw [simplexP1_pgl_eval G hM m hm hmd hmdvd t₀ u w t L x]
  unfold simplexP1SLP
  rw [ComplexA4Bridge.eval_p1ResSLP m hm, ← Finset.prod_attach ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset]
  refine Finset.prod_congr rfl fun ζ _ => ?_
  obtain ⟨a, ha⟩ := hdet
  have hζ_prim : IsPrimitiveRoot (ζ.1 : ℂ) m :=
    (Polynomial.isRoot_cyclotomic_iff (n := m)).1
      (Polynomial.mem_rootSet.1 (Set.mem_toFinset.1 ζ.2)).2
  have hθ1 : ∀ (primU : (GaloisField S.p S.e)ˣ) (hpg : Subgroup.zpowers primU = ⊤)
      (hζ0 : (ζ.1 : ℂ) ≠ 0) (hζq : (ζ.1 : ℂ) ^ Nat.card (GaloisField S.p S.e)ˣ = 1),
      ((ComplexA4Bridge.chiZeta primU hpg (ζ.1 : ℂ) hζ0 hζq (a ^ m) : ℂˣ) : ℂ) = 1 := fun primU hpg hζ0 hζq => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hpg ▸ Subgroup.mem_top a)
    have hpow : (primU ^ k) ^ m = (primU ^ m) ^ k := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
    rw [← hk, hpow, map_zpow]
    have hm1 : ComplexA4Bridge.chiZeta primU hpg (ζ.1 : ℂ) hζ0 hζq (primU ^ m) = 1 := Units.ext (by
      simpa using (ComplexA4Bridge.chiZeta_apply_pow primU hpg (ζ.1 : ℂ) hζ0 hζq m).trans hζ_prim.pow_eq_one)
    rw [hm1, one_zpow]; rfl
  simp only [ha, hθ1, one_pow, one_mul]

lemma dgLin_pow {K : Type} [Field K] {d : ℕ} (i₀ : Fin d) (c : Kˣ) (k : ℕ) :
    (dgLin i₀ c) ^ k = dgLin i₀ (c ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    apply LinearEquiv.ext; intro v; funext j
    simp only [FunLike.coe_one_eq_id, id_eq, dgLin_apply]; split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    apply LinearEquiv.ext; intro v; funext j
    rw [mul_apply_eq_comp, dgLin_apply, dgLin_apply, dgLin_apply]
    split_ifs
    · simp [mul_assoc]
    · rfl

/-- Evaluation of `simplexP1SLP` under powers `δ^r` of the diagonal generator `δ = diagGenPerm S hM prim`. -/
theorem simplexP1_diag_pow_eval {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ S.d)
    (hmdvd : m ∣ S.q - 1) (t₀ u w t : ℤ) (r : ℕ) (x : Fin M → ℂ) :
    let prim := findPrimElemFin S
    let δ := diagGenPerm S hM prim
    let N₁ := (card_simplices_containing_pt G m (by omega) hmd).choose
    ((simplexP1SLP S hM prim m (enumSimplices S m) t₀ u w t).relabel (δ ^ r)).eval x =
      ∏ ζ ∈ (Polynomial.cyclotomic m ℂ).rootSet ℂ,
        ((t₀ : ℂ) - ((ζ : ℂ) ^ (r * N₁)) *
          ∑ j : Fin (simplexCycSLP S hM prim m (enumSimplices S m) u w t).length,
            ((simplexCycSLP S hM prim m (enumSimplices S m) u w t).get j).eval x * (ζ : ℂ) ^ (j : ℕ)) := by
  have := G.hp
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  intro prim δ N₁
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  let L : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r)
  have hδr : δ ^ r =
      permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) := by
    have h1 : δ = permCongrHom G.ι.symm (projHom K (Fin S.d → K)
        ⟨linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU),
          GLV_le_GammaL _ _ ⟨dgLin ⟨0, by have := G.hd9; omega⟩ primU, rfl⟩⟩) := by
      change diagGenPerm S hM prim = _
      rw [diagGenPerm_spec G hM]; rfl
    rw [h1, ← map_pow, ← map_pow]
    change permCongr G.ι.symm _ = permCongr G.ι.symm _
    congr 2; apply Subtype.ext
    change (linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU)) ^ r =
      linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r))
    rw [← map_pow (linearToPerm K (Fin S.d → K)), dgLin_pow]
  rw [hδr, simplexP1_pgl_eval G hM m hm hmd hmdvd t₀ u w t L x]
  conv_rhs => rw [← Finset.prod_attach ((Polynomial.cyclotomic m ℂ).rootSet ℂ).toFinset]
  refine Finset.prod_congr rfl fun ζ _ => ?_
  have hdet : LinearEquiv.det L = primU ^ r := det_dgLin _ _
  rw [hdet]
  dsimp only [primU, prim, N₁]
  rw [ComplexA4Bridge.chiZeta_apply_pow, ← pow_mul]

/-- Coset decomposition of every `g ∈ PΓL_d(K)` along `δ^r * h` (`0 ≤ r < m`, `h ∈ K_m ⋊ ⟨φ⟩`),
showing `((simplexP1SLP ...).relabel g).eval x = ((simplexP1SLP ...).relabel (δ ^ r)).eval x`. -/
theorem pgammaL_coset_decomp_nm {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime]
    (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 2 ≤ m) (hmd : m ≤ S.d)
    (hmdvd : m ∣ S.q - 1) (t₀ u w t : ℤ)
    {g : Perm (Fin M)}
    (hg : g ∈ (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)).map
      (permCongrHom G.ι.symm).toMonoidHom) :
    haveI : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
    ∃ (r : Fin m) (s : ℕ),
      (∀ x : Fin M → ℂ,
        ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).relabel g).eval x =
          ((simplexP1SLP S hM (findPrimElemFin S) m (enumSimplices S m) t₀ u w t).relabel
            ((diagGenPerm S hM (findPrimElemFin S)) ^ r.1)).eval x) ∧
      ∃ (L : (Fin S.d → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e] (Fin S.d → GaloisField S.p S.e)),
        (∃ a : (GaloisField S.p S.e)ˣ, LinearEquiv.det L = a ^ m) ∧
        g = (diagGenPerm S hM (findPrimElemFin S)) ^ r.1 *
            permCongr G.ι.symm (projHom (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
              ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) *
            (permCongr G.ι.symm (projHom (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
              ⟨coordAut S.d (frobAut (GaloisField S.p S.e) S.p),
                coordAut_mem S.d (frobAut (GaloisField S.p S.e) S.p)⟩)) ^ s := by
  have : Nonempty (Fin S.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  let K := GaloisField S.p S.e
  set prim := findPrimElemFin S
  have hprim := findPrimElemFin_spec G
  set primU : Kˣ := Units.mk0 (G.eK prim) hprim.1
  have hcardK : Nat.card K = S.q := by rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Nat.card Kˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
  have hprim_gen : Subgroup.zpowers primU = ⊤ := by
    rw [eq_top_iff]; intro a _
    rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) (by rw [Nat.card_zpowers, hprim.2, hcardU])]; trivial
  -- Unpack `g ∈ PΓL` as `g_L0 * φ^s`.
  obtain ⟨π, hπ, rfl⟩ := hg
  rw [PGammaL_eq_range] at hπ
  obtain ⟨γ, rfl⟩ := hπ
  obtain ⟨σ, hσ_add, hσ_smul⟩ := γ.2
  -- Every ring automorphism `σ` of `GaloisField S.p S.e` is a power `(frobAut K S.p)^s`.
  have hσ_pow : ∃ s : ℕ, σ = (frobAut K S.p) ^ s := by
    obtain ⟨j, hj⟩ := ringAut_pow_frob K S.p σ
    exact ⟨j, RingEquiv.ext fun x => (hj x).trans (frobAut_pow_apply S.p j x).symm⟩
  obtain ⟨s, hs⟩ := hσ_pow
  -- Write `γ.1 = L0 * (coordAut (frobAut K S.p))^s` where `L0` is `K`-linear!
  let φ_g : GammaL K (Fin S.d → K) := ⟨coordAut S.d (frobAut K S.p), coordAut_mem S.d (frobAut K S.p)⟩
  let L0_perm : Perm (Fin S.d → K) := γ.1 * (φ_g.1 ^ s)⁻¹
  have hφ_pow_smul : ∀ (k : ℕ) (c : K) (v : Fin S.d → K),
      (φ_g.1 ^ k) (c • v) = ((frobAut K S.p) ^ k) c • (φ_g.1 ^ k) v := by
    intro k; induction k with
    | zero => intro c v; simp
    | succ k ih =>
      intro c v
      rw [pow_succ', Perm.mul_apply, ih, pow_succ']
      funext j
      change (frobAut K S.p) (((frobAut K S.p) ^ k) c * ((φ_g.1 ^ k) v) j) = _
      rw [map_mul]; rfl
  have hφ_pow_add : ∀ (k : ℕ) (v w : Fin S.d → K),
      (φ_g.1 ^ k) (v + w) = (φ_g.1 ^ k) v + (φ_g.1 ^ k) w := by
    intro k; induction k with
    | zero => intro v w; simp
    | succ k ih =>
      intro v w; rw [pow_succ', Perm.mul_apply, ih]
      funext j; change (frobAut K S.p) (((φ_g.1 ^ k) v) j + ((φ_g.1 ^ k) w) j) = _
      rw [map_add]; rfl
  have hφ_inv_apply : ∀ v : Fin S.d → K, (φ_g.1 ^ s) ((φ_g.1 ^ s)⁻¹ v) = v := fun v => by
    rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  let L0 : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) :=
    { toEquiv := L0_perm
      map_add' := fun v w => by
        change γ.1 ((φ_g.1 ^ s)⁻¹ (v + w)) = γ.1 ((φ_g.1 ^ s)⁻¹ v) + γ.1 ((φ_g.1 ^ s)⁻¹ w)
        have hadd_inv : (φ_g.1 ^ s)⁻¹ (v + w) = (φ_g.1 ^ s)⁻¹ v + (φ_g.1 ^ s)⁻¹ w := by
          apply (φ_g.1 ^ s).injective
          rw [hφ_pow_add, hφ_inv_apply, hφ_inv_apply, hφ_inv_apply]
        rw [hadd_inv, hσ_add]
      map_smul' := fun c v => by
        change γ.1 ((φ_g.1 ^ s)⁻¹ (c • v)) = c • γ.1 ((φ_g.1 ^ s)⁻¹ v)
        have hsmul_inv : (φ_g.1 ^ s)⁻¹ (c • v) = (((frobAut K S.p) ^ s)⁻¹ c) • (φ_g.1 ^ s)⁻¹ v := by
          apply (φ_g.1 ^ s).injective
          rw [hφ_pow_smul, hφ_inv_apply, hφ_inv_apply]
          have hc : ((frobAut K S.p) ^ s) (((frobAut K S.p) ^ s)⁻¹ c) = c := by
            change (((frobAut K S.p) ^ s) * ((frobAut K S.p) ^ s)⁻¹) c = c
            rw [mul_inv_cancel]; rfl
          rw [hc]
        rw [hsmul_inv, hσ_smul, hs]
        have hc : ((frobAut K S.p) ^ s) (((frobAut K S.p) ^ s)⁻¹ c) = c := by
          change (((frobAut K S.p) ^ s) * ((frobAut K S.p) ^ s)⁻¹) c = c
          rw [mul_inv_cancel]; rfl
        rw [hc] }
  -- Write `det L0 = primU ^ k`, split `k = q_k * m + r` (`0 ≤ r < m`), and let `L = dgLin(primU^{-r}) * L0`!
  obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top (LinearEquiv.det L0))
  let rNat : ℕ := (kZ % (m : ℤ)).toNat
  have hr_lt : rNat < m := by
    have h1 := Int.emod_lt_of_pos kZ (by omega : (0 : ℤ) < m)
    have h2 := Int.emod_nonneg kZ (by omega : (m : ℤ) ≠ 0)
    omega
  let r : Fin m := ⟨rNat, hr_lt⟩
  let D_r : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r.1)
  let L : (Fin S.d → K) ≃ₗ[K] (Fin S.d → K) := D_r⁻¹ * L0
  have hL_det : ∃ a : Kˣ, LinearEquiv.det L = a ^ m := by
    refine ⟨primU ^ (kZ / (m : ℤ)), ?_⟩
    rw [map_mul, map_inv, det_dgLin, ← hkZ]
    have hdiv : kZ = (m : ℤ) * (kZ / (m : ℤ)) + (r.1 : ℤ) := by
      have h2 := Int.emod_nonneg kZ (by omega : (m : ℤ) ≠ 0)
      have hr_eq : (r.1 : ℤ) = kZ % (m : ℤ) := Int.toNat_of_nonneg h2
      rw [hr_eq]; exact (Int.mul_ediv_add_emod kZ m).symm
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, mul_comm (primU ^ r.1)⁻¹,
      mul_assoc, mul_inv_cancel, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm (m : ℤ), zpow_mul, zpow_natCast]
  have hδr : (diagGenPerm S hM prim) ^ r.1 =
      permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ D_r, GLV_le_GammaL _ _ ⟨D_r, rfl⟩⟩) := by
    have h1 : diagGenPerm S hM prim = permCongrHom G.ι.symm (projHom K (Fin S.d → K)
        ⟨linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU),
          GLV_le_GammaL _ _ ⟨dgLin ⟨0, by have := G.hd9; omega⟩ primU, rfl⟩⟩) := by
      rw [diagGenPerm_spec G hM]; rfl
    rw [h1, ← map_pow, ← map_pow]
    change permCongr G.ι.symm _ = permCongr G.ι.symm _
    congr 2; apply Subtype.ext
    change (linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ primU)) ^ r.1 =
      linearToPerm K (Fin S.d → K) (dgLin ⟨0, by have := G.hd9; omega⟩ (primU ^ r.1))
    rw [← map_pow (linearToPerm K (Fin S.d → K)), dgLin_pow]
  have hfac_eq : permCongrHom G.ι.symm (projHom K (Fin S.d → K) γ) =
      (diagGenPerm S hM prim) ^ r.1 *
      permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩) *
      (permCongr G.ι.symm (projHom K (Fin S.d → K) φ_g)) ^ s := by
    rw [hδr]
    change permCongrHom G.ι.symm (projHom K _ γ) =
      permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ D_r, _⟩) *
      permCongrHom G.ι.symm (projHom K _ ⟨linearToPerm _ _ L, _⟩) *
      (permCongrHom G.ι.symm (projHom K _ φ_g)) ^ s
    rw [← map_pow (permCongrHom G.ι.symm), ← map_mul, ← map_mul, ← map_pow, ← map_mul, ← map_mul]
    congr 2; apply Subtype.ext
    change γ.1 = linearToPerm K _ D_r * linearToPerm K _ (D_r⁻¹ * L0) * φ_g.1 ^ s
    rw [← map_mul, mul_inv_cancel_left]
    change γ.1 = (γ.1 * (φ_g.1 ^ s)⁻¹) * φ_g.1 ^ s
    group
  refine ⟨r, s, fun x => ?_, L, hL_det, hfac_eq⟩
  let P := simplexP1SLP S hM prim m (enumSimplices S m) t₀ u w t
  let gL : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K) ⟨linearToPerm _ _ L, GLV_le_GammaL _ _ ⟨L, rfl⟩⟩)
  let φ : Perm (Fin M) := permCongr G.ι.symm (projHom K (Fin S.d → K) φ_g)
  have hφ_pow_inv : ∀ (k : ℕ) (z : Fin M → ℂ), (P.relabel (φ ^ k)).eval z = P.eval z := by
    intro k; induction k with
    | zero => intro z; simp [SLP.eval_relabel]
    | succ k ih =>
      intro z
      rw [pow_succ']
      have h1 : (P.relabel (φ * φ ^ k)).eval z = (P.relabel (φ ^ k)).eval (z ∘ φ) := by
        simp [SLP.eval_relabel, Function.comp_def]
      rw [h1, ih (z ∘ φ), ← SLP.eval_relabel]
      exact simplexP1_frob_inv G hM m hm hmdvd t₀ u w t z
  change (P.relabel (permCongrHom G.ι.symm (projHom K (Fin S.d → K) γ))).eval x =
    (P.relabel ((diagGenPerm S hM prim) ^ r.1)).eval x
  rw [hfac_eq]
  have h1 : (P.relabel ((diagGenPerm S hM prim) ^ r.1 * gL * φ ^ s)).eval x =
      (P.relabel (φ ^ s)).eval (x ∘ ⇑((diagGenPerm S hM prim) ^ r.1 * gL)) := by
    simp [SLP.eval_relabel, Function.comp_def]
  have h2 : P.eval (x ∘ ⇑((diagGenPerm S hM prim) ^ r.1 * gL)) =
      (P.relabel gL).eval (x ∘ ⇑((diagGenPerm S hM prim) ^ r.1)) := by
    simp [SLP.eval_relabel, Function.comp_def]
  rw [h1, hφ_pow_inv s, h2, simplexP1_km_inv G hM m hm hmd hmdvd t₀ u w t L hL_det, ← SLP.eval_relabel]

end SimplexInvLaws

end GaloisGroups.E2E.Primitive

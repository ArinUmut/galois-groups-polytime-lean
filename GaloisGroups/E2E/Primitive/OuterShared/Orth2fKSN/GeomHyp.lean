import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomPerp

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Hyperbolic Splitting & `E_θ` Sums
(`OuterShared.Orth2fKSN.GeomHyp`)

Establishes the Witt-hyperbolic decomposition of `(S, N₁)` under the first hyperbolic pair `(e₁, f₁)`
found by `findHyperbolicPairs`, the `transvAct` image on `S_out`, and the `E_θ` reality / row-sum
identities:
1. `HypSplitData`, `hypSplit` (`V ≃ₗ F × F × V'`), `sHypEquiv` (`S ≃ (Unit ⊕ F × S') ⊕ V'`),
   `n1HypEquiv` (`N₁ ≃ (F^× × V') ⊕ (F × N₁')`).
2. `transvAct_sOut_e1`, `transvAct_sOut_cone`, `transvAct_sOut_out`.
3. `eThetaVal_zero_eq`, `eThetaVal_induced_eq`, `eThetaVal_real`, `eThetaVal_add_inv_eq_zero`,
   `eThetaCMat_row_sum`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. Concrete Hyperbolic Splitting on `(S, N₁)` -/

section HypSplit

/-- Projective representative vector in `F2qCarrier inp.ops` at index `s`. -/
@[reducible] def sVecAt (inp : Orth2fGeomInput) (s : Fin inp.sReps.length) :
    Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  vecToCarrier inp.sReps[s] inp.ops

theorem sVecAt_ne_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    (s : Fin inp.sReps.length) :
    sVecAt inp s ≠ 0 := fun h0 => by
  obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hk0' : sVecAt inp s k0 = 0 := congrFun h0 k0
  rw [hz] at hk0'
  exact hk0 (congrArg F2qCarrier.val hk0')

theorem sVecAt_Q {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (s : Fin inp.sReps.length) :
    (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (sVecAt inp s) = 0 :=
  (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2
    (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2))

theorem sVecAt_prop_inj {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    {s₁ s₂ : Fin inp.sReps.length} {c : F2qCarrier inp.ops} (hc : c ≠ 0)
    (h : sVecAt inp s₁ = c • sVecAt inp s₂) : s₁ = s₂ := by
  have hp : projEqB inp.ops inp.sReps[s₁] inp.sReps[s₂] = true :=
    (projEqB_iff hv.hops hF inp.sReps[s₁] inp.sReps[s₂]).2 ⟨c, hc, h⟩
  exact hv.sRep_unique_of_projEqB s₁ s₂ hp (projEqB_refl inp.ops inp.sReps[s₂])

/-- Canonical projective index of a nonzero singular vector `v`. -/
noncomputable def sRepOfVec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) (hv_nz : v ≠ 0)
    (hvQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q v = 0) :
    {s : Fin inp.sReps.length // ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ sVecAt inp s = c • v} := by
  let vFin : Fin (2 * inp.m₀) → Fin inp.q := fun i => (v i).val
  have hvFin_nz : ∃ i, vFin i ≠ inp.ops.zero := by
    by_contra h0; push Not at h0
    apply hv_nz
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    funext i; exact F2qCarrier.ext ((h0 i).trans (congrArg F2qCarrier.val hz.symm))
  have hvFin_Q : evalQuadF2q inp.ops inp.qMat vFin = inp.ops.zero :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF vFin).1 hvQ
  have hex : ∃ s : Fin inp.sReps.length, projEqB inp.ops inp.sReps[s] vFin = true := by
    obtain ⟨rep, hmem, hproj⟩ := hv.hsReps_complete vFin hvFin_nz hvFin_Q
    obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨s, hs⟩, hproj⟩
  let s := Classical.choose hex
  have hspec : projEqB inp.ops inp.sReps[s] vFin = true := Classical.choose_spec hex
  exact ⟨s, (projEqB_iff hv.hops hF inp.sReps[s] vFin).1 hspec⟩

theorem sRepOfVec_eq_iff {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    {s : Fin inp.sReps.length} {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops}
    (hs_prop : ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ sVecAt inp s = c • v)
    {t : Fin inp.sReps.length}
    (ht_prop : ∃ d : F2qCarrier inp.ops, d ≠ 0 ∧ sVecAt inp t = d • v) : s = t := by
  rcases hs_prop with ⟨c, hc, hsc⟩
  rcases ht_prop with ⟨d, hd, htd⟩
  refine sVecAt_prop_inj hv hF (mul_ne_zero hc (inv_ne_zero hd)) ?_
  calc sVecAt inp s = c • v := hsc
    _ = c • ((d⁻¹ * d) • v) := by rw [inv_mul_cancel₀ hd, one_smul]
    _ = (c * d⁻¹) • (d • v) := by rw [smul_smul, smul_smul, mul_assoc]
    _ = (c * d⁻¹) • sVecAt inp t := by rw [← htd]

theorem inducedHyperbolicSubInput_B_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {ie jf : ℕ} (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero)
    (u v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    let inp' := inducedHyperbolicSubInput inp ie jf
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    let qs' := toChar2QuadSpace inp.ops inp'.qMat hv.hops hF
    let heQ := hv.hsReps_mem_sing _ (List.getElem_mem hie)
    let hfQ := hv.hsReps_mem_sing _ (List.getElem_mem hjf)
    let eV' := f2qVPerpEquiv hv hF heQ hfQ hBef
    qs'.B u v = qs.B (eV'.symm u).1 (eV'.symm v).1 := by
  intro inp' qs qs' heQ hfQ eV'
  have hQ_add : qs'.Q (u + v) = qs.Q ((eV'.symm u).1 + (eV'.symm v).1) := by
    have h := inducedHyperbolicSubInput_Q_eq hv hF hie hjf hBef (u + v)
    dsimp only at h
    change qs'.Q (u + v) = qs.Q (eV'.symm (u + v)).1 at h
    rw [h, map_add]; rfl
  have hQ_u : qs'.Q u = qs.Q (eV'.symm u).1 :=
    inducedHyperbolicSubInput_Q_eq hv hF hie hjf hBef u
  have hQ_v : qs'.Q v = qs.Q (eV'.symm v).1 :=
    inducedHyperbolicSubInput_Q_eq hv hF hie hjf hBef v
  have hpol' := qs'.polar u v
  have hpol := qs.polar (eV'.symm u).1 (eV'.symm v).1
  change qs'.Q (u + v) = qs'.Q u + qs'.Q v + qs'.B u v at hpol'
  rw [hQ_add, hQ_u, hQ_v, hpol] at hpol'
  have h2f : (2 : F2qCarrier inp.ops) = 0 := by
    rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have hzero : qs.Q (eV'.symm u).1 * 2 + qs.Q (eV'.symm v).1 * 2 = 0 := by
    rw [h2f]; ring
  calc qs'.B u v = qs'.B u v + (qs.Q (eV'.symm u).1 * 2 + qs.Q (eV'.symm v).1 * 2) := by
          rw [hzero, add_zero]
    _ = qs.B (eV'.symm u).1 (eV'.symm v).1 := by
          calc qs'.B u v + (qs.Q (eV'.symm u).1 * 2 + qs.Q (eV'.symm v).1 * 2)
              = (qs.Q (eV'.symm u).1 + qs.Q (eV'.symm v).1 + qs'.B u v) +
                  (qs.Q (eV'.symm u).1 + qs.Q (eV'.symm v).1) := by ring
            _ = (qs.Q (eV'.symm u).1 + qs.Q (eV'.symm v).1 + qs.B (eV'.symm u).1 (eV'.symm v).1) +
                  (qs.Q (eV'.symm u).1 + qs.Q (eV'.symm v).1) := by rw [← hpol']
            _ = qs.B (eV'.symm u).1 (eV'.symm v).1 +
                  (qs.Q (eV'.symm u).1 * 2 + qs.Q (eV'.symm v).1 * 2) := by ring
            _ = qs.B (eV'.symm u).1 (eV'.symm v).1 := by rw [hzero, add_zero]

/-- Package the first hyperbolic pair `(e₁, f₁)` from `findHyperbolicPairs` and its linear
equivalence `hypSplit : V ≃ₗ F × F × V'`. -/
structure HypSplitData (inp : Orth2fGeomInput) (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] where
  ie : ℕ
  jf : ℕ
  rest : List (ℕ × ℕ)
  hie : ie < inp.sReps.length
  hjf : jf < inp.sReps.length
  hfp : findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ = (ie, jf) :: rest
  hne_ij : ie ≠ jf
  hBef_fin : evalPolarF2q inp.ops inp.qMat inp.sReps[ie] inp.sReps[jf] ≠ inp.ops.zero

noncomputable def mkHypSplitData {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] : HypSplitData inp hv hF :=
  let h := findHyperbolicPairs_head_spec hv
  let ie := Classical.choose h
  let h1 := Classical.choose_spec h
  let jf := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let rest := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let hie := Classical.choose h3
  let h4 := Classical.choose_spec h3
  let hjf := Classical.choose h4
  let h5 := Classical.choose_spec h4
  ⟨ie, jf, rest, hie, hjf, h5.1, h5.2.1, h5.2.2⟩

namespace HypSplitData

variable {inp : Orth2fGeomInput} {hv : ValidOrth2fQuad inp}
variable [instF : Field (F2qCarrier inp.ops)] {hF : instF = F2qOps.toField inp.ops hv.hops}
variable [CharP (F2qCarrier inp.ops) 2]

abbrev qs (_d : HypSplitData inp hv hF) :
    Char2QuadSpace (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) :=
  toChar2QuadSpace inp.ops inp.qMat hv.hops hF

abbrev inp' (d : HypSplitData inp hv hF) : Orth2fGeomInput :=
  inducedHyperbolicSubInput inp d.ie d.jf

abbrev qs' (d : HypSplitData inp hv hF) :
    Char2QuadSpace (F2qCarrier inp.ops) (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
  toChar2QuadSpace inp.ops d.inp'.qMat hv.hops hF

abbrev e₁ (d : HypSplitData inp hv hF) : Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  sVecAt inp ⟨d.ie, d.hie⟩

abbrev f₀ (d : HypSplitData inp hv hF) : Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  sVecAt inp ⟨d.jf, d.hjf⟩

noncomputable def β (d : HypSplitData inp hv hF) : F2qCarrier inp.ops := d.qs.B d.e₁ d.f₀

theorem β_ne_zero (d : HypSplitData inp hv hF) : d.β ≠ 0 := fun h0 => by
  apply d.hBef_fin
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have h0' : (⟨evalPolarF2q inp.ops inp.qMat (inp.sReps[d.ie]'d.hie) (inp.sReps[d.jf]'d.hjf)⟩ :
      F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := h0.trans hz
  exact congrArg F2qCarrier.val h0'

noncomputable def f₁ (d : HypSplitData inp hv hF) : Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  d.β⁻¹ • d.f₀

theorem e₁_Q (d : HypSplitData inp hv hF) : d.qs.Q d.e₁ = 0 :=
  sVecAt_Q hv hF ⟨d.ie, d.hie⟩

theorem f₀_Q (d : HypSplitData inp hv hF) : d.qs.Q d.f₀ = 0 :=
  sVecAt_Q hv hF ⟨d.jf, d.hjf⟩

theorem f₁_Q (d : HypSplitData inp hv hF) : d.qs.Q d.f₁ = 0 := by
  rw [f₁, d.qs.Q_smul, d.f₀_Q, mul_zero]

theorem e₁_f₁_B (d : HypSplitData inp hv hF) : d.qs.B d.e₁ d.f₁ = 1 := by
  rw [f₁, d.qs.B_smul_right, show d.qs.B d.e₁ d.f₀ = d.β from rfl, inv_mul_cancel₀ d.β_ne_zero]

theorem perp_eq (d : HypSplitData inp hv hF) :
    perpSubmodule d.qs d.e₁ d.f₁ = perpSubmodule d.qs d.e₁ d.f₀ := by
  ext v
  simp only [perpSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, f₁, d.qs.B_smul_left]
  exact and_congr_right fun _ =>
    ⟨fun h => by
      have h0 : d.β * (d.β⁻¹ * d.qs.B d.f₀ v) = 0 := by rw [h, mul_zero]
      rwa [← mul_assoc, mul_inv_cancel₀ d.β_ne_zero, one_mul] at h0,
     fun h => by rw [h, mul_zero]⟩

noncomputable def eV' (d : HypSplitData inp hv hF) :
    perpSubmodule d.qs d.e₁ d.f₀ ≃ₗ[F2qCarrier inp.ops]
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
  f2qVPerpEquiv hv hF (hv.hsReps_mem_sing _ (List.getElem_mem d.hie))
    (hv.hsReps_mem_sing _ (List.getElem_mem d.hjf)) d.hBef_fin

theorem qs'_Q (d : HypSplitData inp hv hF) (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs'.Q u = d.qs.Q (d.eV'.symm u).1 :=
  inducedHyperbolicSubInput_Q_eq hv hF d.hie d.hjf d.hBef_fin u

theorem qs'_B (d : HypSplitData inp hv hF)
    (u v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs'.B u v = d.qs.B (d.eV'.symm u).1 (d.eV'.symm v).1 :=
  inducedHyperbolicSubInput_B_eq hv hF d.hie d.hjf d.hBef_fin u v

noncomputable def hypUnsplit (d : HypSplitData inp hv hF)
    (p : F2qCarrier inp.ops × F2qCarrier inp.ops × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)) :
    Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
  p.1 • d.e₁ + p.2.1 • d.f₁ + (d.eV'.symm p.2.2).1

noncomputable def hypSplit (d : HypSplitData inp hv hF) :
    (Fin (2 * inp.m₀) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
      F2qCarrier inp.ops × F2qCarrier inp.ops × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
  let sp := hyperbolicSplitEquiv d.qs d.e₁ d.f₁ d.e₁_Q d.f₁_Q d.e₁_f₁_B
  let ePerp : perpSubmodule d.qs d.e₁ d.f₁ ≃ₗ[F2qCarrier inp.ops]
      perpSubmodule d.qs d.e₁ d.f₀ :=
    LinearEquiv.ofEq _ _ d.perp_eq
  { toFun := fun v => let p := sp v; (p.1.1, p.1.2, d.eV' (ePerp p.2))
    invFun := d.hypUnsplit
    map_add' := fun u v => by
      simp only [sp, ePerp, Prod.fst_add, Prod.snd_add, map_add]
      rfl
    map_smul' := fun c v => by
      simp only [sp, ePerp, Prod.smul_fst, Prod.smul_snd, map_smul]
      rfl
    left_inv := fun v => by
      dsimp only [sp, ePerp, hypUnsplit]
      have hsym : (d.eV'.symm (d.eV' (LinearEquiv.ofEq _ _ d.perp_eq (sp v).2))).1 = (sp v).2.1 := by
        rw [LinearEquiv.symm_apply_apply]; rfl
      rw [hsym]
      exact sp.left_inv v
    right_inv := fun ⟨a, b, u⟩ => by
      dsimp only [sp, ePerp, hypUnsplit]
      have hu_mem : (d.eV'.symm u).1 ∈ perpSubmodule d.qs d.e₁ d.f₁ := by
        rw [d.perp_eq]; exact (d.eV'.symm u).2
      have hsp := sp.right_inv ((a, b), ⟨(d.eV'.symm u).1, hu_mem⟩)
      change sp (a • d.e₁ + b • d.f₁ + (d.eV'.symm u).1) = ((a, b), ⟨(d.eV'.symm u).1, hu_mem⟩) at hsp
      rw [hsp]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      change d.eV' ⟨(d.eV'.symm u).1, (d.eV'.symm u).2⟩ = u
      exact d.eV'.apply_symm_apply u }

theorem hypUnsplit_Q (d : HypSplitData inp hv hF) (a b : F2qCarrier inp.ops)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs.Q (d.hypUnsplit (a, b, u)) = a * b + d.qs'.Q u := by
  have hu_mem : (d.eV'.symm u).1 ∈ perpSubmodule d.qs d.e₁ d.f₁ := by
    rw [d.perp_eq]; exact (d.eV'.symm u).2
  have hq := hyperbolicSplitEquiv_Q d.qs d.e₁ d.f₁ d.e₁_Q d.f₁_Q d.e₁_f₁_B a b ⟨(d.eV'.symm u).1, hu_mem⟩
  change d.qs.Q (d.hypUnsplit (a, b, u)) = a * b + d.qs.Q (d.eV'.symm u).1 at hq
  rw [hq, d.qs'_Q]

theorem hypUnsplit_B (d : HypSplitData inp hv hF) (a₁ b₁ a₂ b₂ : F2qCarrier inp.ops)
    (u₁ u₂ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs.B (d.hypUnsplit (a₁, b₁, u₁)) (d.hypUnsplit (a₂, b₂, u₂)) =
      a₁ * b₂ + a₂ * b₁ + d.qs'.B u₁ u₂ := by
  have hadd : d.hypUnsplit (a₁, b₁, u₁) + d.hypUnsplit (a₂, b₂, u₂) =
      d.hypUnsplit (a₁ + a₂, b₁ + b₂, u₁ + u₂) := by
    change d.hypSplit.symm (a₁, b₁, u₁) + d.hypSplit.symm (a₂, b₂, u₂) =
      d.hypSplit.symm ((a₁, b₁, u₁) + (a₂, b₂, u₂))
    exact (map_add d.hypSplit.symm _ _).symm
  have hpol := d.qs.polar (d.hypUnsplit (a₁, b₁, u₁)) (d.hypUnsplit (a₂, b₂, u₂))
  rw [hadd, d.hypUnsplit_Q, d.hypUnsplit_Q, d.hypUnsplit_Q, d.qs'.polar] at hpol
  have h2f : (2 : F2qCarrier inp.ops) = 0 := by
    rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
  have hzero : (a₁ * b₁ * 2 + d.qs'.Q u₁ * 2 + a₂ * b₂ * 2 + d.qs'.Q u₂ * 2 :
      F2qCarrier inp.ops) = 0 := by
    rw [h2f]; ring
  calc d.qs.B (d.hypUnsplit (a₁, b₁, u₁)) (d.hypUnsplit (a₂, b₂, u₂))
      = d.qs.B (d.hypUnsplit (a₁, b₁, u₁)) (d.hypUnsplit (a₂, b₂, u₂)) +
          (a₁ * b₁ * 2 + d.qs'.Q u₁ * 2 + a₂ * b₂ * 2 + d.qs'.Q u₂ * 2) := by
            rw [hzero, add_zero]
    _ = a₁ * b₂ + a₂ * b₁ + d.qs'.B u₁ u₂ := by
          calc _ = (a₁ * b₁ + d.qs'.Q u₁ + (a₂ * b₂ + d.qs'.Q u₂) +
                d.qs.B (d.hypUnsplit (a₁, b₁, u₁)) (d.hypUnsplit (a₂, b₂, u₂))) +
                (a₁ * b₁ + d.qs'.Q u₁ + (a₂ * b₂ + d.qs'.Q u₂)) := by ring
            _ = ((a₁ + a₂) * (b₁ + b₂) + (d.qs'.Q u₁ + d.qs'.Q u₂ + d.qs'.B u₁ u₂)) +
                  (a₁ * b₁ + d.qs'.Q u₁ + (a₂ * b₂ + d.qs'.Q u₂)) := by rw [← hpol]
            _ = a₁ * b₂ + a₂ * b₁ + d.qs'.B u₁ u₂ +
                  (a₁ * b₁ * 2 + d.qs'.Q u₁ * 2 + a₂ * b₂ * 2 + d.qs'.Q u₂ * 2) := by ring
            _ = a₁ * b₂ + a₂ * b₁ + d.qs'.B u₁ u₂ := by rw [hzero, add_zero]

theorem hypUnsplit_smul (d : HypSplitData inp hv hF) (l a b : F2qCarrier inp.ops)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    l • d.hypUnsplit (a, b, u) = d.hypUnsplit (l * a, l * b, l • u) := by
  have h1 : l • d.hypSplit.symm (a, b, u) = d.hypSplit.symm (l • (a, b, u)) :=
    (map_smul d.hypSplit.symm l (a, b, u)).symm
  exact h1

theorem hypUnsplit_B_e₁ (d : HypSplitData inp hv hF) (a b : F2qCarrier inp.ops)
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.qs.B d.e₁ (d.hypUnsplit (a, b, u)) = b := by
  have he1 : d.e₁ = d.hypUnsplit (1, 0, 0) := by
    simp [hypUnsplit, one_smul, zero_smul, add_zero, map_zero]
  conv_lhs => rw [he1]
  rw [d.hypUnsplit_B, one_mul, mul_zero, add_zero]
  have hz : d.qs'.B 0 u = 0 := by simpa using d.qs'.B_smul_left 0 0 u
  rw [hz, add_zero]

theorem hypUnsplit_inj (d : HypSplitData inp hv hF)
    {a₁ b₁ a₂ b₂ : F2qCarrier inp.ops} {u₁ u₂ : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops}
    (h : d.hypUnsplit (a₁, b₁, u₁) = d.hypUnsplit (a₂, b₂, u₂)) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ u₁ = u₂ := by
  have h1 := congrArg d.hypSplit h
  change d.hypSplit (d.hypSplit.symm (a₁, b₁, u₁)) = d.hypSplit (d.hypSplit.symm (a₂, b₂, u₂)) at h1
  rw [d.hypSplit.apply_symm_apply, d.hypSplit.apply_symm_apply] at h1
  exact ⟨congrArg Prod.fst h1, congrArg (fun p => p.2.1) h1, congrArg (fun p => p.2.2) h1⟩

/-! ### Partitions of `S` and `N₁` under `HypSplitData` -/

def sOutPred (d : HypSplitData inp hv hF) (s : Fin inp.sReps.length) : Prop :=
  d.qs.B d.e₁ (sVecAt inp s) ≠ 0

theorem buildSOutVec_entry_eq (d : HypSplitData inp hv hF) (s : Fin inp.sReps.length) :
    (((buildSOutVec inp.ops inp.qMat inp.sReps d.ie).getD s.1 0 : ℤ) : ℂ) =
      if d.sOutPred s then 1 else 0 := by
  have hlen : (buildSOutVec inp.ops inp.qMat inp.sReps d.ie).length = inp.sReps.length := by
    simp [buildSOutVec]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact s.2)]
  simp only [buildSOutVec, List.getElem_map]
  have hie_get : inp.sReps.getD d.ie (fun _ => inp.ops.zero) = inp.sReps[d.ie]'d.hie :=
    List.getD_eq_getElem _ _ d.hie
  simp_rw [hie_get]
  have hiff : evalPolarF2q inp.ops inp.qMat (inp.sReps[d.ie]'d.hie) inp.sReps[s] = inp.ops.zero ↔
      ¬ d.sOutPred s := by
    rw [← toChar2QuadSpace_B_eq_zero_iff hv.hops hF (inp.sReps[d.ie]'d.hie) inp.sReps[s]]
    change d.qs.B d.e₁ (sVecAt inp s) = 0 ↔ ¬ d.qs.B d.e₁ (sVecAt inp s) ≠ 0
    simp
  split_ifs with h1 h2 h2
  · exact absurd h2 (hiff.1 h1)
  · simp
  · simp
  · exact absurd (hiff.2 h2) h1

noncomputable def sOutPoint (d : HypSplitData inp hv hF)
    (x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : Fin inp.sReps.length :=
  (sRepOfVec hv hF (d.hypUnsplit (d.qs'.Q x, 1, x))
    (fun h0 => by
      have h1 := d.hypUnsplit_B_e₁ (d.qs'.Q x) 1 x
      rw [h0] at h1
      have hz : d.qs.B d.e₁ 0 = 0 := by simpa using d.qs.B_smul_right 0 d.e₁ 0
      rw [hz] at h1; exact one_ne_zero h1.symm)
    (by
      have hq := d.hypUnsplit_Q (d.qs'.Q x) 1 x
      rw [hq, mul_one, CharTwo.add_self_eq_zero])).1

theorem sOutPoint_prop (d : HypSplitData inp hv hF)
    (x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧
      sVecAt inp (d.sOutPoint x) = c • d.hypUnsplit (d.qs'.Q x, 1, x) :=
  (sRepOfVec hv hF _ _ _).2

theorem sOutPoint_sOutPred (d : HypSplitData inp hv hF)
    (x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    d.sOutPred (d.sOutPoint x) := by
  rcases d.sOutPoint_prop x with ⟨c, hc, hvec⟩
  rw [sOutPred, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]
  exact hc

noncomputable def sOutEquiv (d : HypSplitData inp hv hF) :
    {s : Fin inp.sReps.length // d.sOutPred s} ≃
      (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) where
  toFun s := (d.hypSplit ((d.qs.B d.e₁ (sVecAt inp s.1))⁻¹ • sVecAt inp s.1)).2.2
  invFun x := ⟨d.sOutPoint x, d.sOutPoint_sOutPred x⟩
  left_inv s := Subtype.ext (by
    let sv := sVecAt inp s.1
    let b := d.qs.B d.e₁ sv
    have hb : b ≠ 0 := s.2
    let sp := d.hypSplit (b⁻¹ • sv)
    let x := sp.2.2
    have hsp_b : sp.2.1 = 1 := by
      have h1 := d.hypSplit.symm_apply_apply (b⁻¹ • sv)
      have hB := d.hypUnsplit_B_e₁ sp.1 sp.2.1 x
      change d.qs.B d.e₁ (d.hypSplit.symm sp) = _ at hB
      rw [h1, d.qs.B_smul_right] at hB
      rw [← hB]; exact inv_mul_cancel₀ hb
    have hQ : d.qs.Q (b⁻¹ • sv) = 0 := by
      rw [d.qs.Q_smul, sVecAt_Q hv hF s.1, mul_zero]
    have hsp_a : sp.1 = d.qs'.Q x := by
      have h1 := d.hypSplit.symm_apply_apply (b⁻¹ • sv)
      have hQ' := d.hypUnsplit_Q sp.1 sp.2.1 x
      change d.qs.Q (d.hypSplit.symm sp) = _ at hQ'
      rw [h1, hQ, hsp_b, mul_one] at hQ'
      have h0 : d.qs'.Q x + sp.1 = 0 := by
        calc d.qs'.Q x + sp.1 = sp.1 + d.qs'.Q x := add_comm _ _
          _ = 0 := hQ'.symm
      calc sp.1 = (d.qs'.Q x + sp.1) + d.qs'.Q x := by
              rw [add_comm (d.qs'.Q x) sp.1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = 0 + d.qs'.Q x := by rw [h0]
        _ = d.qs'.Q x := zero_add _
    have hvec_eq : b⁻¹ • sv = d.hypUnsplit (d.qs'.Q x, 1, x) := by
      calc b⁻¹ • sv = d.hypSplit.symm sp := (d.hypSplit.symm_apply_apply _).symm
        _ = d.hypUnsplit (d.qs'.Q x, 1, x) := by
            change d.hypUnsplit (sp.1, sp.2.1, x) = _
            rw [hsp_a, hsp_b]
    have hself : sVecAt inp s.1 = b • d.hypUnsplit (d.qs'.Q x, 1, x) := by
      rw [← hvec_eq, smul_smul, mul_inv_cancel₀ hb, one_smul]
    exact (sRepOfVec_eq_iff hv hF ⟨b, hb, hself⟩ (d.sOutPoint_prop x)).symm)
  right_inv x := by
    dsimp only
    rcases d.sOutPoint_prop x with ⟨c, hc, hvec⟩
    have hB : d.qs.B d.e₁ (sVecAt inp (d.sOutPoint x)) = c := by
      rw [hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one]
    rw [hB, hvec, smul_smul, inv_mul_cancel₀ hc, one_smul]
    change (d.hypSplit (d.hypSplit.symm (d.qs'.Q x, 1, x))).2.2 = x
    rw [d.hypSplit.apply_symm_apply]

abbrev sVecAt' (d : HypSplitData inp hv hF) (s' : Fin d.inp'.sReps.length) :
    Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops :=
  fun k => ⟨d.inp'.sReps[s'] k⟩

abbrev n1VecAt' (d : HypSplitData inp hv hF) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops :=
  fun k => ⟨(enumN1Vecs inp.ops d.inp'.qMat)[w'] k⟩

theorem sVecAt'_ne_zero (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (s' : Fin d.inp'.sReps.length) : d.sVecAt' s' ≠ 0 := by
  let hv' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  exact sVecAt_ne_zero hv' hF s'

theorem sVecAt'_Q (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (s' : Fin d.inp'.sReps.length) : d.qs'.Q (d.sVecAt' s') = 0 := by
  let hv' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  exact sVecAt_Q hv' hF s'

theorem sVecAt'_prop_inj (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {s₁' s₂' : Fin d.inp'.sReps.length} {c : F2qCarrier inp.ops} (hc : c ≠ 0)
    (h : d.sVecAt' s₁' = c • d.sVecAt' s₂') : s₁' = s₂' := by
  let hv' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  exact sVecAt_prop_inj hv' hF hc h

noncomputable def sRepOfVec' (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) (hv_nz : v ≠ 0) (hvQ : d.qs'.Q v = 0) :
    {s' : Fin d.inp'.sReps.length // ∃ c : F2qCarrier inp.ops, c ≠ 0 ∧ d.sVecAt' s' = c • v} := by
  let hv' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  exact sRepOfVec hv' hF v hv_nz hvQ

noncomputable def n1Equiv' (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    Fin (enumN1Vecs inp.ops d.inp'.qMat).length ≃
      {v : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops // d.qs'.Q v = 1} := by
  let hv' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  let _instF' : Field (F2qCarrier d.inp'.ops) := instF
  have _instC' : CharP (F2qCarrier d.inp'.ops) 2 := ‹_›
  exact n1Equiv hv' hF

theorem n1Equiv'_apply (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    (d.n1Equiv' hm3 w').1 = d.n1VecAt' w' := by
  rfl

noncomputable def sConePoint (d : HypSplitData inp hv hF)
    (hm3 : 3 ≤ inp.m₀) (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    Fin inp.sReps.length :=
  (sRepOfVec hv hF (d.hypUnsplit (c, 0, d.sVecAt' s'))
    (fun h0 => by
      have h1 := d.hypUnsplit_inj (h0.trans (map_zero d.hypSplit.symm).symm)
      exact d.sVecAt'_ne_zero hm3 s' h1.2.2)
    (by
      have hq := d.hypUnsplit_Q c 0 (d.sVecAt' s')
      rw [hq, mul_zero, zero_add]
      exact d.sVecAt'_Q hm3 s')).1

theorem sConePoint_prop (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    ∃ lam : F2qCarrier inp.ops, lam ≠ 0 ∧
      sVecAt inp (d.sConePoint hm3 c s') = lam • d.hypUnsplit (c, 0, d.sVecAt' s') :=
  (sRepOfVec hv hF _ _ _).2

theorem sConePoint_inj (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {c₁ c₂ : F2qCarrier inp.ops} {s₁' s₂' : Fin d.inp'.sReps.length}
    (h : d.sConePoint hm3 c₁ s₁' = d.sConePoint hm3 c₂ s₂') : c₁ = c₂ ∧ s₁' = s₂' := by
  let hv' : ValidOrth2fQuad d.inp' := inducedHyperbolicSubInput_valid hv hm3 d.hie d.hjf d.hBef_fin
  rcases d.sConePoint_prop hm3 c₁ s₁' with ⟨l₁, hl₁, h1⟩
  rcases d.sConePoint_prop hm3 c₂ s₂' with ⟨l₂, hl₂, h2⟩
  have hvec : l₁ • d.hypUnsplit (c₁, 0, d.sVecAt' s₁') =
      l₂ • d.hypUnsplit (c₂, 0, d.sVecAt' s₂') := by
    rw [← h1, ← h2, h]
  have hvec' : d.hypUnsplit (l₁ * c₁, 0, l₁ • d.sVecAt' s₁') =
      d.hypUnsplit (l₂ * c₂, 0, l₂ • d.sVecAt' s₂') := by
    have hs1 := d.hypUnsplit_smul l₁ c₁ 0 (d.sVecAt' s₁')
    have hs2 := d.hypUnsplit_smul l₂ c₂ 0 (d.sVecAt' s₂')
    rw [mul_zero] at hs1 hs2
    rw [← hs1, ← hs2]; exact hvec
  obtain ⟨hc_eq, _, hs_eq⟩ := d.hypUnsplit_inj hvec'
  have hs'_eq : s₁' = s₂' := d.sVecAt'_prop_inj hm3 (mul_ne_zero (inv_ne_zero hl₁) hl₂) (by
    calc d.sVecAt' s₁' = l₁⁻¹ • (l₁ • d.sVecAt' s₁') := by
          rw [smul_smul, inv_mul_cancel₀ hl₁, one_smul]
      _ = (l₁⁻¹ * l₂) • d.sVecAt' s₂' := by rw [hs_eq, smul_smul])
  subst hs'_eq
  have hl_eq : l₁ = l₂ := by
    obtain ⟨k0, hk0⟩ := hv'.hsReps_mem_nonzero d.inp'.sReps[s₁'] (List.getElem_mem s₁'.2)
    have hzk0 : d.sVecAt' s₁' k0 ≠ 0 := fun h0 => by
      have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
      exact hk0 (congrArg F2qCarrier.val (h0.trans hz))
    have hk := congrFun hs_eq k0
    change l₁ * d.sVecAt' s₁' k0 = l₂ * d.sVecAt' s₁' k0 at hk
    exact mul_right_cancel₀ hzk0 hk
  subst hl_eq
  exact ⟨mul_left_cancel₀ hl₁ hc_eq, rfl⟩

theorem sConePoint_not_sOutPred (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    ¬ d.sOutPred (d.sConePoint hm3 c s') := by
  rcases d.sConePoint_prop hm3 c s' with ⟨l, _, hvec⟩
  rw [sOutPred, hvec, d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero]
  exact not_not.2 rfl

theorem sConePoint_ne_e1 (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    d.sConePoint hm3 c s' ≠ ⟨d.ie, d.hie⟩ := fun h => by
  rcases d.sConePoint_prop hm3 c s' with ⟨l, hl, hvec⟩
  have h1 : d.hypUnsplit (1, 0, 0) = l • d.hypUnsplit (c, 0, d.sVecAt' s') := by
    have he1 : d.e₁ = d.hypUnsplit (1, 0, 0) := by
      simp [hypUnsplit, one_smul, zero_smul, add_zero, map_zero]
    rw [← he1]; change sVecAt inp ⟨d.ie, d.hie⟩ = _; rw [← h, hvec]
  have h2 : d.hypUnsplit (1, 0, 0) = d.hypUnsplit (l * c, 0, l • d.sVecAt' s') := by
    have hs := d.hypUnsplit_smul l c 0 (d.sVecAt' s')
    rw [mul_zero] at hs
    rw [h1, hs]
  have hs0 := (d.hypUnsplit_inj h2).2.2
  exact d.sVecAt'_ne_zero hm3 s' ((smul_eq_zero.1 hs0.symm).resolve_left hl)

theorem e1_not_sOutPred (d : HypSplitData inp hv hF) : ¬ d.sOutPred ⟨d.ie, d.hie⟩ := by
  rw [sOutPred]; change ¬ d.qs.B d.e₁ d.e₁ ≠ 0; simp [d.qs.B_self]

theorem sPerp_split (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    {s : Fin inp.sReps.length} (hs : ¬ d.sOutPred s) :
    s = ⟨d.ie, d.hie⟩ ∨ ∃ c s', s = d.sConePoint hm3 c s' := by
  let p := d.hypSplit (sVecAt inp s)
  have hb0 : p.2.1 = 0 := by
    have hB := d.hypUnsplit_B_e₁ p.1 p.2.1 p.2.2
    change d.qs.B d.e₁ (d.hypSplit.symm p) = p.2.1 at hB
    rw [d.hypSplit.symm_apply_apply] at hB
    rw [← hB]; exact not_not.1 hs
  have hQ0 : d.qs'.Q p.2.2 = 0 := by
    have hQ := d.hypUnsplit_Q p.1 p.2.1 p.2.2
    change d.qs.Q (d.hypSplit.symm p) = p.1 * p.2.1 + d.qs'.Q p.2.2 at hQ
    rw [d.hypSplit.symm_apply_apply, hb0, mul_zero, zero_add, sVecAt_Q hv hF s] at hQ
    exact hQ.symm
  by_cases hp0 : p.2.2 = 0
  · left
    have ha0 : p.1 ≠ 0 := fun ha => sVecAt_ne_zero hv hF s (by
      calc sVecAt inp s = d.hypUnsplit p := (d.hypSplit.symm_apply_apply _).symm
        _ = 0 := by rw [show p = (0, 0, 0) from Prod.ext ha (Prod.ext hb0 hp0)]; exact map_zero d.hypSplit.symm)
    have hvec0 : d.hypUnsplit (p.1, 0, 0) = p.1 • d.e₁ := by
      dsimp only [hypUnsplit]
      rw [zero_smul, add_zero, map_zero, ZeroMemClass.coe_zero, add_zero]
    have hvec : sVecAt inp s = p.1 • d.e₁ := by
      calc sVecAt inp s = d.hypUnsplit p := (d.hypSplit.symm_apply_apply _).symm
        _ = d.hypUnsplit (p.1, 0, 0) := congrArg d.hypUnsplit (Prod.ext rfl (Prod.ext hb0 hp0))
        _ = p.1 • d.e₁ := hvec0
    exact sVecAt_prop_inj hv hF ha0 hvec
  · right
    let s' := (d.sRepOfVec' hm3 p.2.2 hp0 hQ0).1
    rcases (d.sRepOfVec' hm3 p.2.2 hp0 hQ0).2 with ⟨lam, hlam, hs'_eq⟩
    refine ⟨lam * p.1, s', ?_⟩
    have hvec : sVecAt inp s = lam⁻¹ • d.hypUnsplit (lam * p.1, 0, d.sVecAt' s') := by
      have h1 := d.hypUnsplit_smul lam p.1 0 p.2.2
      rw [mul_zero] at h1
      calc sVecAt inp s = d.hypUnsplit (p.1, 0, p.2.2) := by
            conv_lhs => rw [← d.hypSplit.symm_apply_apply (sVecAt inp s)]
            change d.hypUnsplit (p.1, p.2.1, p.2.2) = _; rw [hb0]
        _ = lam⁻¹ • (lam • d.hypUnsplit (p.1, 0, p.2.2)) := by
            rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
        _ = lam⁻¹ • d.hypUnsplit (lam * p.1, 0, d.sVecAt' s') := by
            rw [h1, hs'_eq]
    exact sRepOfVec_eq_iff hv hF ⟨lam⁻¹, inv_ne_zero hlam, hvec⟩
      (d.sConePoint_prop hm3 (lam * p.1) s')

/-- Explicit partition `Fin S ≃ (Unit ⊕ F × Fin S') ⊕ V'`. -/
noncomputable def sHypEquiv (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    Fin inp.sReps.length ≃
      (Unit ⊕ (F2qCarrier inp.ops × Fin d.inp'.sReps.length)) ⊕
        (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :=
  let eOut : {s : Fin inp.sReps.length // d.sOutPred s} ⊕ {s : Fin inp.sReps.length // ¬ d.sOutPred s} ≃
      Fin inp.sReps.length := Equiv.sumCompl d.sOutPred
  let ePerp : Unit ⊕ (F2qCarrier inp.ops × Fin d.inp'.sReps.length) ≃
      {s : Fin inp.sReps.length // ¬ d.sOutPred s} :=
    Equiv.ofBijective
      (fun x => match x with
        | .inl () => ⟨⟨d.ie, d.hie⟩, d.e1_not_sOutPred⟩
        | .inr (c, s') => ⟨d.sConePoint hm3 c s', d.sConePoint_not_sOutPred hm3 c s'⟩)
      ⟨fun x y hxy => by
        rcases x with ⟨⟩ | ⟨c₁, s₁'⟩ <;> rcases y with ⟨⟩ | ⟨c₂, s₂'⟩
        · rfl
        · exact absurd (congrArg Subtype.val hxy).symm (d.sConePoint_ne_e1 hm3 c₂ s₂')
        · exact absurd (congrArg Subtype.val hxy) (d.sConePoint_ne_e1 hm3 c₁ s₁')
        · have hsub : d.sConePoint hm3 c₁ s₁' = d.sConePoint hm3 c₂ s₂' :=
            congrArg Subtype.val hxy
          obtain ⟨hc, hs'⟩ := d.sConePoint_inj hm3 hsub
          rw [hc, hs'],
       fun ⟨s, hs⟩ => by
        rcases d.sPerp_split hm3 hs with h | ⟨c, s', h⟩
        · exact ⟨.inl (), Subtype.ext h.symm⟩
        · exact ⟨.inr (c, s'), Subtype.ext h.symm⟩⟩
  eOut.symm.trans ((Equiv.sumComm _ _).trans (Equiv.sumCongr ePerp.symm d.sOutEquiv))

theorem sHypEquiv_e1 (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    (d.sHypEquiv hm3).symm (.inl (.inl ())) = ⟨d.ie, d.hie⟩ := rfl

theorem sHypEquiv_cone (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    (d.sHypEquiv hm3).symm (.inl (.inr (c, s'))) = d.sConePoint hm3 c s' := rfl

theorem sHypEquiv_out (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (x : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (d.sHypEquiv hm3).symm (.inr x) = d.sOutPoint x := rfl

/-! ### Partition of `N₁` under `HypSplitData` -/

noncomputable def n1OutVec (d : HypSplitData inp hv hF) (b : {b : F2qCarrier inp.ops // b ≠ 0})
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) : Fin (enumN1Vecs inp.ops inp.qMat).length :=
  (n1Equiv hv hF).symm ⟨d.hypUnsplit (b.1⁻¹ + b.1 * d.qs'.Q u, b.1, b.1 • u), by
    rw [d.hypUnsplit_Q, d.qs'.Q_smul, add_mul, inv_mul_cancel₀ b.2]
    have hmul : b.1 * d.qs'.Q u * b.1 = b.1 ^ 2 * d.qs'.Q u := by ring
    rw [hmul, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩

theorem n1OutVec_vec (d : HypSplitData inp hv hF) (b : {b : F2qCarrier inp.ops // b ≠ 0})
    (u : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    n1VecAt inp (d.n1OutVec b u) = d.hypUnsplit (b.1⁻¹ + b.1 * d.qs'.Q u, b.1, b.1 • u) :=
  congrArg Subtype.val ((n1Equiv hv hF).apply_symm_apply _)

noncomputable def n1PerpVec (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    Fin (enumN1Vecs inp.ops inp.qMat).length :=
  (n1Equiv hv hF).symm ⟨d.hypUnsplit (a, 0, d.n1VecAt' w'), by
    rw [d.hypUnsplit_Q, mul_zero, zero_add]
    exact (d.n1Equiv' hm3 w').2⟩

theorem n1PerpVec_vec (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (a : F2qCarrier inp.ops) (w' : Fin (enumN1Vecs inp.ops d.inp'.qMat).length) :
    n1VecAt inp (d.n1PerpVec hm3 a w') = d.hypUnsplit (a, 0, d.n1VecAt' w') :=
  congrArg Subtype.val ((n1Equiv hv hF).apply_symm_apply _)

noncomputable def n1HypEquiv (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    ({b : F2qCarrier inp.ops // b ≠ 0} × (Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops)) ⊕
      (F2qCarrier inp.ops × Fin (enumN1Vecs inp.ops d.inp'.qMat).length) ≃
      Fin (enumN1Vecs inp.ops inp.qMat).length :=
  Equiv.ofBijective
    (fun x => match x with
      | .inl (b, u) => d.n1OutVec b u
      | .inr (a, w') => d.n1PerpVec hm3 a w')
    ⟨fun x y hxy => by
      have hv_eq := congrArg (n1VecAt inp) hxy
      rcases x with ⟨⟨b₁, hb₁⟩, u₁⟩ | ⟨a₁, w₁'⟩ <;> rcases y with ⟨⟨b₂, hb₂⟩, u₂⟩ | ⟨a₂, w₂'⟩
      · rw [d.n1OutVec_vec, d.n1OutVec_vec] at hv_eq
        obtain ⟨_, hb_eq, hu_eq⟩ := d.hypUnsplit_inj hv_eq
        subst hb_eq
        have hu' : u₁ = u₂ := by
          rw [← one_smul (F2qCarrier inp.ops) u₁, ← inv_mul_cancel₀ hb₁, ← smul_smul, hu_eq,
            smul_smul, inv_mul_cancel₀ hb₁, one_smul]
        simp [hu']
      · rw [d.n1OutVec_vec, d.n1PerpVec_vec] at hv_eq
        exact absurd (d.hypUnsplit_inj hv_eq).2.1 hb₁
      · rw [d.n1PerpVec_vec, d.n1OutVec_vec] at hv_eq
        exact absurd (d.hypUnsplit_inj hv_eq).2.1.symm hb₂
      · rw [d.n1PerpVec_vec, d.n1PerpVec_vec] at hv_eq
        obtain ⟨ha, _, hw_eq⟩ := d.hypUnsplit_inj hv_eq
        have hw' : w₁' = w₂' := (d.n1Equiv' hm3).injective (Subtype.ext hw_eq)
        rw [ha, hw'],
     fun w => by
      let p := d.hypSplit (n1VecAt inp w)
      have hw_split : n1VecAt inp w = d.hypUnsplit p := (d.hypSplit.symm_apply_apply _).symm
      have hwQ : p.1 * p.2.1 + d.qs'.Q p.2.2 = 1 := by
        rw [← d.hypUnsplit_Q, ← hw_split]; exact (n1Equiv hv hF w).2
      by_cases hb : p.2.1 = 0
      · have hQ' : d.qs'.Q p.2.2 = 1 := by rwa [hb, mul_zero, zero_add] at hwQ
        let w' := (d.n1Equiv' hm3).symm ⟨p.2.2, hQ'⟩
        refine ⟨.inr (p.1, w'), (n1Equiv hv hF).injective (Subtype.ext ?_)⟩
        change n1VecAt inp (d.n1PerpVec hm3 p.1 w') = n1VecAt inp w
        rw [d.n1PerpVec_vec, hw_split]
        have hw'_vec : d.n1VecAt' w' = p.2.2 :=
          congrArg Subtype.val ((d.n1Equiv' hm3).apply_symm_apply _)
        rw [hw'_vec]; change d.hypUnsplit (p.1, 0, p.2.2) = d.hypUnsplit (p.1, p.2.1, p.2.2); rw [hb]
      · let u := p.2.1⁻¹ • p.2.2
        have ha_eq : p.1 = p.2.1⁻¹ + p.2.1 * d.qs'.Q u := by
          have hQu : d.qs'.Q u = (p.2.1⁻¹) ^ 2 * d.qs'.Q p.2.2 := d.qs'.Q_smul _ _
          have h2 : p.2.1 * (p.1 - (p.2.1⁻¹ + p.2.1 * d.qs'.Q u)) = 0 := by
            rw [mul_sub, mul_add, mul_inv_cancel₀ hb, hQu]
            have hmul : p.2.1 * (p.2.1 * ((p.2.1⁻¹) ^ 2 * d.qs'.Q p.2.2)) = d.qs'.Q p.2.2 := by
              field_simp [hb]
            rw [hmul, mul_comm p.2.1 p.1, sub_eq_add_neg, CharTwo.neg_eq, ← add_assoc,
              add_comm (p.1 * p.2.1 + 1) (d.qs'.Q p.2.2), ← add_assoc,
              add_comm (d.qs'.Q p.2.2) (p.1 * p.2.1), hwQ, CharTwo.add_self_eq_zero]
          exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hb)
        refine ⟨.inl (⟨p.2.1, hb⟩, u), (n1Equiv hv hF).injective (Subtype.ext ?_)⟩
        change n1VecAt inp (d.n1OutVec ⟨p.2.1, hb⟩ u) = n1VecAt inp w
        rw [d.n1OutVec_vec, hw_split, ← ha_eq, show p.2.1 • u = p.2.2 by
          rw [smul_smul, mul_inv_cancel₀ hb, one_smul]]⟩

/-! ### `transvAct` action on `S_out` -/

def ksnTransvAct (inp : Orth2fGeomInput) :
    Fin (enumN1Vecs inp.ops inp.qMat).length → Fin inp.sReps.length → Fin inp.sReps.length :=
  buildTransvActFromTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.sReps.length
    (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) (S := inp.sReps.length)
      inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
      (fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)))

theorem transvAct_sOut_iff (d : HypSplitData inp hv hF)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) (s : Fin inp.sReps.length) :
    d.sOutPred (ksnTransvAct inp w s) ↔
      d.qs.B d.e₁ (sVecAt inp s + d.qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w) ≠ 0 := by
  have hproj := hv.transvAct_proj w s
  obtain ⟨c, hc, hvec⟩ := (projEqB_iff hv.hops hF _ _).1 hproj
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hwQ1 : evalQuadF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w.2)
  have htw := transvF2q_eq hv.hops hF (enumN1Vecs inp.ops inp.qMat)[w] inp.sReps[s] hwQ1
  have hwQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q (n1VecAt inp w) = 1 :=
    (n1Equiv hv hF w).2
  have htw_apply : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv (n1VecAt inp w) hwQ
      (sVecAt inp s) =
      sVecAt inp s + d.qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w :=
    (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).transv_apply _ hwQ _
  have hvec' : sVecAt inp (ksnTransvAct inp w s) =
      c • (sVecAt inp s + d.qs.B (sVecAt inp s) (n1VecAt inp w) • n1VecAt inp w) := by
    rw [← htw_apply]
    change (fun i => (⟨inp.sReps[ksnTransvAct inp w s] i⟩ : F2qCarrier inp.ops)) = _
    change (fun i => (⟨transvF2q inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)[w] inp.sReps[s] i⟩ :
      F2qCarrier inp.ops)) = _ at htw
    rw [htw] at hvec
    exact hvec
  rw [sOutPred, hvec', d.qs.B_smul_right]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h h0 => h ((mul_eq_zero.1 h0).resolve_left hc)⟩

theorem transvAct_sOut_e1 (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀) :
    (∀ (b : {b : F2qCarrier inp.ops // b ≠ 0}) u,
      d.sOutPred (ksnTransvAct inp (d.n1OutVec b u) ⟨d.ie, d.hie⟩)) ∧
    (∀ a w', ¬ d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 a w') ⟨d.ie, d.hie⟩)) := by
  refine ⟨fun b u => ?_, fun a w' => ?_⟩
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, d.qs.B_self,
      zero_add, d.n1OutVec_vec]
    change d.qs.B d.e₁ (d.hypUnsplit _) * d.qs.B d.e₁ (d.hypUnsplit _) ≠ 0
    rw [d.hypUnsplit_B_e₁]; exact mul_ne_zero b.2 b.2
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, d.qs.B_self,
      zero_add, d.n1PerpVec_vec]
    change ¬ d.qs.B d.e₁ (d.hypUnsplit _) * d.qs.B d.e₁ (d.hypUnsplit _) ≠ 0
    rw [d.hypUnsplit_B_e₁, mul_zero]; exact not_not.2 rfl

theorem transvAct_sOut_cone (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (c : F2qCarrier inp.ops) (s' : Fin d.inp'.sReps.length) :
    (∀ (b : {b : F2qCarrier inp.ops // b ≠ 0}) u,
      d.sOutPred (ksnTransvAct inp (d.n1OutVec b u) (d.sConePoint hm3 c s')) ↔
        d.qs'.B u (d.sVecAt' s') ≠ c) ∧
    (∀ a w', ¬ d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 a w') (d.sConePoint hm3 c s'))) := by
  rcases d.sConePoint_prop hm3 c s' with ⟨lam, hlam, hsc⟩
  refine ⟨fun b u => ?_, fun a w' => ?_⟩
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsc,
      d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero, zero_add, d.n1OutVec_vec,
      d.qs.B_smul_left, d.qs.B_symm (d.hypUnsplit (c, 0, _)), d.hypUnsplit_B,
      d.hypUnsplit_B_e₁, d.qs'.B_smul_left]
    simp only [mul_zero, zero_add]
    have hcalc : lam * (c * b.1 + b.1 * d.qs'.B u (d.sVecAt' s')) * b.1 =
        (lam * b.1 ^ 2) * (d.qs'.B u (d.sVecAt' s') + c) := by ring
    rw [hcalc]
    constructor
    · intro h heq
      apply h; rw [heq, CharTwo.add_self_eq_zero, mul_zero]
    · intro h h0
      rcases mul_eq_zero.1 h0 with hlb | hsum
      · exact (mul_ne_zero hlam (pow_ne_zero 2 b.2)) hlb
      · apply h
        calc d.qs'.B u (d.sVecAt' s')
            = (d.qs'.B u (d.sVecAt' s') + c) + c := by
                rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = c := by rw [hsum, zero_add]
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsc,
      d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_zero, zero_add, d.n1PerpVec_vec, d.hypUnsplit_B_e₁,
      mul_zero]
    exact not_not.2 rfl

theorem transvAct_sOut_out (d : HypSplitData inp hv hF) (hm3 : 3 ≤ inp.m₀)
    (z : Fin (2 * (inp.m₀ - 1)) → F2qCarrier inp.ops) :
    (∀ (b : {b : F2qCarrier inp.ops // b ≠ 0}) u,
      d.sOutPred (ksnTransvAct inp (d.n1OutVec b u) (d.sOutPoint z)) ↔
        d.qs'.Q (u + z) ≠ 0) ∧
    (∀ a w', d.sOutPred (ksnTransvAct inp (d.n1PerpVec hm3 a w') (d.sOutPoint z))) := by
  rcases d.sOutPoint_prop z with ⟨lam, hlam, hsz⟩
  refine ⟨fun b u => ?_, fun a w' => ?_⟩
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsz,
      d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one, d.n1OutVec_vec, d.qs.B_smul_left,
      d.hypUnsplit_B, d.hypUnsplit_B_e₁, d.qs'.B_smul_right, mul_one]
    have hpol := d.qs'.polar u z
    have hQ_uz : d.qs'.Q (u + z) = d.qs'.Q u + d.qs'.Q z + d.qs'.B u z := hpol
    have hbinv : (b.1⁻¹ + b.1 * d.qs'.Q u) * 1 * b.1 = 1 + b.1 ^ 2 * d.qs'.Q u := by
      field_simp [b.2]
    have hcalc : lam + lam * (d.qs'.Q z * b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) +
          b.1 * d.qs'.B z u) * b.1 =
        lam * b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z) := by
      rw [d.qs'.B_symm z u]
      have hbinv' : (b.1⁻¹ + b.1 * d.qs'.Q u) * b.1 = 1 + b.1 ^ 2 * d.qs'.Q u := by
        simpa using hbinv
      calc lam + lam * (d.qs'.Q z * b.1 + (b.1⁻¹ + b.1 * d.qs'.Q u) +
            b.1 * d.qs'.B u z) * b.1
          = lam * (1 + (b.1⁻¹ + b.1 * d.qs'.Q u) * b.1) +
            lam * (b.1 ^ 2 * (d.qs'.Q z + d.qs'.B u z)) := by ring
        _ = lam * (1 + (1 + b.1 ^ 2 * d.qs'.Q u)) +
            lam * (b.1 ^ 2 * (d.qs'.Q z + d.qs'.B u z)) := by rw [hbinv']
        _ = lam * ((1 + 1) + b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z)) := by ring
        _ = lam * (0 + b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z)) := by
            rw [CharTwo.add_self_eq_zero]
        _ = lam * b.1 ^ 2 * (d.qs'.Q u + d.qs'.Q z + d.qs'.B u z) := by ring
    rw [hcalc, ← hQ_uz]
    constructor
    · intro h h0; apply h; rw [h0, mul_zero]
    · intro h h0; exact h ((mul_eq_zero.1 h0).resolve_left (mul_ne_zero hlam (pow_ne_zero 2 b.2)))
  · rw [d.transvAct_sOut_iff, d.qs.B_add_right, d.qs.B_smul_right, hsz,
      d.qs.B_smul_right, d.hypUnsplit_B_e₁, mul_one, d.n1PerpVec_vec, d.hypUnsplit_B_e₁,
      mul_zero, add_zero]
    exact hlam

end HypSplitData

end HypSplit

/-! ## 2. Properties of `eThetaVal` and `eThetaCMat` -/

section EThetaProps

theorem eThetaVal_zero_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    (α : ℂ) :
    eThetaVal inp hv α hF 0 = -(inp.ε : ℂ) := by
  simp [eThetaVal]

theorem eThetaVal_induced_eq {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    {ie jf : ℕ} (hm3 : 3 ≤ inp.m₀) (hie : ie < inp.sReps.length) (hjf : jf < inp.sReps.length)
    (hBef : evalPolarF2q inp.ops inp.qMat (inp.sReps[ie]'hie) (inp.sReps[jf]'hjf) ≠ inp.ops.zero)
    (α : ℂ) (k : F2qCarrier inp.ops) :
    let inp' := inducedHyperbolicSubInput inp ie jf
    let hv' := inducedHyperbolicSubInput_valid hv hm3 hie hjf hBef
    let _instF' : Field (F2qCarrier inp'.ops) := instF
    eThetaVal inp hv α hF k = eThetaVal inp' hv' α hF k := by
  intro inp' hv' _instF'
  unfold eThetaVal muC0 muG
  rfl

theorem eThetaVal_real {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (k₀ : F2qCarrier inp.ops) :
    star (eThetaVal inp hv α hF k₀) = eThetaVal inp hv α hF k₀ := by
  let p₀ := smallestOddPrimeDiv (inp.q + 1)
  have hp3 : 3 ≤ p₀ := three_le_smallestOddPrimeDiv_add_one hv.hq_ge2 hv.hq_even
  have hdvd : p₀ ∣ inp.q + 1 := smallestOddPrimeDiv_dvd (by omega)
  obtain ⟨hqpow, _, _, _, _⟩ := prim_root_sum_mod_eq_zero hp₀ hp3 hdvd hα
  have hnormSq : Complex.normSq α = 1 := by
    have hpow : Complex.normSq α ^ (inp.q + 1) = 1 := by
      rw [← map_pow Complex.normSq, hqpow, map_one]
    exact (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg α) (by omega : inp.q + 1 ≠ 0)).1 hpow
  have hstar_α : star α = α⁻¹ := by
    have hmul : α * star α = 1 := by
      change α * (starRingEnd ℂ) α = 1
      rw [Complex.mul_conj, hnormSq]; simp
    exact eq_inv_of_mul_eq_one_right hmul
  have hsum : eThetaVal inp hv α hF k₀ =
      ∑ m : Fin (inp.q + 1), (-(inp.ε : ℂ) * α ^ m.1) *
        (if (toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m.1)).snd = k₀
          then 1 else 0) := by
    have hs := eVal_mu_sum hv hF hp₀ hα (fun k => if k = k₀ then (1 : ℂ) else 0)
    rw [Finset.sum_eq_single k₀] at hs
    · simp only [ite_true, mul_one] at hs
      exact hs
    · intro k _ hk; simp [hk]
    · intro hk; exact absurd (Finset.mem_univ k₀) hk
  rw [hsum]
  change (starRingEnd ℂ) (∑ m : Fin (inp.q + 1), (-(inp.ε : ℂ) * α ^ m.1) *
        (if (toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m.1)).snd = k₀
          then (1 : ℂ) else 0)) = _
  rw [map_sum]
  let hc₀ : ∀ u : F2qCarrier inp.ops, u ^ 2 + u + ⟨muC0 hv⟩ ≠ 0 := by
    let hspec := findIrredC0_spec inp.ops (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm
    intro u h0
    apply hspec u.val
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    have hadd : (u ^ 2 + (u + (⟨muC0 hv⟩ : F2qCarrier inp.ops))).val =
        inp.ops.add (inp.ops.mul u.val u.val) (inp.ops.add u.val (muC0 hv)) := by
      subst hF; simp [sq]; rfl
    change inp.ops.add (inp.ops.mul u.val u.val) (inp.ops.add u.val (muC0 hv)) = inp.ops.zero
    rw [← hadd, ← add_assoc, h0, hz]
  let _instAS : Field (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) := asExtField hc₀
  let g1 := toASExt inp.ops (muC0 hv) (muG hv)
  have hpow : ∀ m : ℕ, toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m) = g1 ^ m :=
    fun m => toASExt_pow hv.hops hF (muC0 hv) hc₀ (fun _ _ => rfl) rfl (muG hv) m
  have hg_spec := findMuGenerator_spec inp.ops
    (Option.some_get (findMuGenerator_isSome inp.ops hv.hops (muC0 hv)
      (Option.some_get (findIrredC0_isSome inp.ops hv.hops)).symm)).symm
  have hq1 : g1 ^ (inp.q + 1) = 1 := by
    rw [← hpow, show f2q2Pow inp.ops (muC0 hv) (muG hv) (inp.q + 1) = f2q2One inp.ops from hg_spec.1]
    exact toASExt_one hv.hops hF (muC0 hv)
  have hg_ne0 : g1 ≠ 0 := fun h0 => by
    have hq0 : g1 ^ (inp.q + 1) = 0 := by rw [h0, zero_pow (by omega)]
    rw [hq1] at hq0; exact one_ne_zero hq0
  let gU : (ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops))ˣ := Units.mk0 g1 hg_ne0
  have hgU_q1 : gU ^ (inp.q + 1) = 1 := Units.ext (by change g1 ^ (inp.q + 1) = 1; exact hq1)
  have hnm1 : normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) (g1.fst, g1.snd) = 1 :=
    norm_eq_one_of_pow_add_one hv.hops hv.hq_even hv.hq_ge2 hF hc₀ rfl gU hgU_q1
  have hnm : ∀ m : ℕ, normAS (⟨muC0 hv⟩ : F2qCarrier inp.ops) ((g1 ^ m).fst, (g1 ^ m).snd) = 1 := by
    intro m; induction m with
    | zero => simp [normAS, show (1 : ASExt (⟨muC0 hv⟩ : F2qCarrier inp.ops)) = ⟨1, 0⟩ from rfl]
    | succ m ih =>
      rw [pow_succ]
      change normAS _ (let z := asMul (g1 ^ m) g1; (z.fst, z.snd)) = 1
      rw [normAS_asMul, ih, hnm1, mul_one]
  let invIdx : Fin (inp.q + 1) → Fin (inp.q + 1) := fun m =>
    ⟨if m.1 = 0 then 0 else inp.q + 1 - m.1, by split_ifs with h <;> omega⟩
  have hinv_invol : ∀ m : Fin (inp.q + 1), invIdx (invIdx m) = m := fun m => by
    apply Fin.ext; dsimp only [invIdx]; split_ifs with h1 h2 <;> omega
  refine Fintype.sum_equiv ⟨invIdx, invIdx, hinv_invol, hinv_invol⟩ _ _ fun m => ?_
  have hα_inv : (star α) ^ m.1 = α ^ (invIdx m).1 := by
    rw [hstar_α]
    dsimp only [invIdx]
    split_ifs with hm0
    · simp [hm0]
    · have hmul1 : α ^ (inp.q + 1 - m.1) * α ^ m.1 = 1 := by
        rw [← pow_add, show inp.q + 1 - m.1 + m.1 = inp.q + 1 by omega, hqpow]
      rw [inv_pow]
      exact (eq_inv_of_mul_eq_one_left hmul1).symm
  have hsnd_eq : (toASExt inp.ops (muC0 hv)
        (f2q2Pow inp.ops (muC0 hv) (muG hv) (invIdx m).1)).snd =
      (toASExt inp.ops (muC0 hv) (f2q2Pow inp.ops (muC0 hv) (muG hv) m.1)).snd := by
    rw [hpow, hpow]
    have hpow_inv : g1 ^ (invIdx m).1 = (g1 ^ m.1)⁻¹ := by
      dsimp only [invIdx]
      split_ifs with hm0
      · simp [hm0]
      · apply eq_inv_of_mul_eq_one_left
        rw [← pow_add, show inp.q + 1 - m.1 + m.1 = inp.q + 1 by omega, hq1]
    rw [hpow_inv, asExt_inv_of_norm_one hc₀ rfl (g1 ^ m.1) (hnm m.1)]
  have hstar_ite : ∀ P : Prop, [Decidable P] →
      (starRingEnd ℂ) (if P then (1 : ℂ) else 0) = if P then 1 else 0 := fun P _ => by
    split_ifs <;> simp
  have hα_inv' : (starRingEnd ℂ) α ^ m.1 = α ^ (invIdx m).1 := hα_inv
  simp only [Equiv.coe_fn_mk]
  rw [map_mul, map_mul, map_neg, map_intCast, map_pow, hα_inv', hstar_ite]
  simp only [hsnd_eq]

theorem eThetaVal_add_inv_eq_zero {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2] (α : ℂ)
    {r : F2qCarrier inp.ops} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    eThetaVal inp hv α hF (r⁻¹ + r) = 0 := by
  have hk0 : r⁻¹ + r ≠ 0 := fun h => by
    have h2 : r * (r⁻¹ + r) = 0 := by rw [h, mul_zero]
    rw [mul_add, mul_inv_cancel₀ hr0, ← sq] at h2
    have hsq : (r + 1) ^ 2 = 0 := by
      have h2f : (2 : F2qCarrier inp.ops) = 0 := by
        rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      calc (r + 1) ^ 2 = (1 + r ^ 2) + (2 : F2qCarrier inp.ops) * r := by ring
        _ = 0 + 0 * r := by rw [h2, h2f]
        _ = 0 := by simp
    exact hr1 (add_eq_zero_iff_eq_neg.1 (sq_eq_zero_iff.1 hsq) |>.trans (CharTwo.neg_eq 1))
  by_contra hne
  have htr := eVal_ne_zero_imp_tr hv hF α hk0 hne
  have hr1_ne : r + 1 ≠ 0 := fun h => hr1 (by
    calc r = (r + 1) + 1 := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 0 + 1 := by rw [h]
      _ = 1 := zero_add 1)
  let t : F2qCarrier inp.ops := r / (r + 1)
  have ht_eq : t ^ 2 + t = (r⁻¹ + r)⁻¹ := by
    have h1 : (r + 1) ^ 2 = r ^ 2 + 1 := by
      have h2f : (2 : F2qCarrier inp.ops) = 0 := by
        rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
      calc (r + 1) ^ 2 = r ^ 2 + 1 + (2 : F2qCarrier inp.ops) * r := by ring
        _ = r ^ 2 + 1 + 0 * r := by rw [h2f]
        _ = r ^ 2 + 1 := by simp
    have h1r : r ^ 2 + 1 ≠ 0 := by rw [← h1]; exact pow_ne_zero 2 hr1_ne
    have hinv_k : r⁻¹ + r = (r ^ 2 + 1) / r := by field_simp [hr0]; ring
    rw [hinv_k, inv_div]
    dsimp only [t]
    have h2f : (2 : F2qCarrier inp.ops) = 0 := by
      rw [← one_add_one_eq_two, CharTwo.add_self_eq_zero]
    calc (r / (r + 1)) ^ 2 + r / (r + 1)
        = (r ^ 2 + r * (r + 1)) / (r + 1) ^ 2 := by
            rw [div_pow]; field_simp [hr1_ne]
      _ = (r ^ 2 * 2 + r) / (r ^ 2 + 1) := by rw [h1]; ring_nf
      _ = r / (r ^ 2 + 1) := by rw [h2f]; simp
  have htr0 : asTrace (F2qCarrier inp.ops) (r⁻¹ + r)⁻¹ = 0 :=
    (asTrace_eq_zero_iff _).2 ⟨t, ht_eq⟩
  simp [charTwoSign, htr0] at htr

theorem eThetaCMat_row_sum {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    {α : ℂ} (hp₀ : (smallestOddPrimeDiv (inp.q + 1)).Prime)
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi (smallestOddPrimeDiv (inp.q + 1)))) = 0)
    (u : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    ∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length, eThetaCMat inp α u w = 0 := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hB : ∀ x, (∀ y, qs.B x y = 0) → x = 0 := fun x hx => by
    have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
    have h0 := hv.hB_nondeg x fun y => congrArg F2qCarrier.val ((hx y).trans hz)
    funext k; rw [congrFun h0 k, ← hz]; rfl
  have hQ0_V := valid_Q0_card hv hF
  dsimp only at hQ0_V
  rw [f2qCarrier_card] at hQ0_V
  have hdimV : Module.finrank (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) =
      2 * inp.m₀ := by simp
  have huQ : qs.Q (n1VecAt inp u) = 1 := (n1Equiv hv hF u).2
  have hentry : ∀ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
      eThetaCMat inp α u w =
        (if w = u then (inp.q : ℂ) ^ (inp.m₀ - 1) else 0) +
          eThetaVal inp hv α hF (qs.B (n1VecAt inp u) (n1VecAt inp w)) := fun w => by
    rw [buildEThetaInt_entry_eq hv hF hp₀ hα u w]
    by_cases hwu : w = u
    · subst hwu; simp [qs.B_self, eThetaVal_zero_eq]; ring
    · simp only [hwu, ite_false, Ne.symm hwu, zero_add]; rfl
  simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum_V : (∑ w : Fin (enumN1Vecs inp.ops inp.qMat).length,
      eThetaVal inp hv α hF (qs.B (n1VecAt inp u) (n1VecAt inp w))) =
      ∑ w : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1},
        eThetaVal inp hv α hF (qs.B (n1VecAt inp u) w.1) :=
    Fintype.sum_equiv (n1Equiv hv hF) _ _ fun _ => rfl
  rw [hsum_V]
  have hfib : (∑ w : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1},
      eThetaVal inp hv α hF (qs.B (n1VecAt inp u) w.1)) =
      ∑ k : F2qCarrier inp.ops,
        ((Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
          qs.Q v = 1 ∧ qs.B (n1VecAt inp u) v = k} : ℤ) : ℂ) *
          eThetaVal inp hv α hF k := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset {v : _ // qs.Q v = 1})
      (fun w => qs.B (n1VecAt inp u) w.1) (fun w => eThetaVal inp hv α hF (qs.B (n1VecAt inp u) w.1))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hconst : (∑ w ∈ Finset.univ.filter (fun w : {v : _ // qs.Q v = 1} =>
        qs.B (n1VecAt inp u) w.1 = k), eThetaVal inp hv α hF (qs.B (n1VecAt inp u) w.1)) =
        ((Finset.univ.filter (fun w : {v : _ // qs.Q v = 1} =>
          qs.B (n1VecAt inp u) w.1 = k)).card : ℂ) * eThetaVal inp hv α hF k := by
      rw [Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst, Nat.card_eq_fintype_card]
    congr 1
    have hcard_eq : (Finset.univ.filter (fun w : {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 1} =>
          qs.B (n1VecAt inp u) w.1 = k)).card =
        Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
          qs.Q v = 1 ∧ qs.B (n1VecAt inp u) v = k} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨v, hvQ⟩, hvB⟩ => ⟨v, hvQ, (Finset.mem_filter.1 hvB).2⟩
          invFun := fun ⟨v, hvQ, hvB⟩ => ⟨⟨v, hvQ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hvB⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _⟩ => rfl }
    exact_mod_cast hcard_eq
  rw [hfib]
  have hQ0_V' : (Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops // qs.Q v = 0} : ℤ) =
      (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (2 * inp.m₀ - 1) +
        inp.ε * ((Fintype.card (F2qCarrier inp.ops) : ℤ) - 1) *
          (Fintype.card (F2qCarrier inp.ops) : ℤ) ^ (inp.m₀ - 1) :=
    valid_Q0_card hv hF
  have hfib_eval : ∀ k : F2qCarrier inp.ops,
      ((Nat.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
        qs.Q v = 1 ∧ qs.B (n1VecAt inp u) v = k} : ℤ) : ℂ) * eThetaVal inp hv α hF k =
      ((inp.q : ℂ) ^ (2 * inp.m₀ - 2) - (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) *
        eThetaVal inp hv α hF k +
      (if k = 0 then ((inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1)) * eThetaVal inp hv α hF 0 else 0) := by
    intro k
    have hcard := card_N1_B_fiber qs hB (by have := hv.hm_ge2; omega) hdimV hQ0_V' huQ k
    rw [f2qCarrier_card] at hcard
    rw [hcard]
    by_cases hk : k = 0
    · subst hk; simp; ring
    · simp only [hk, ite_false, add_zero]
      by_cases he : eThetaVal inp hv α hF k = 0
      · simp [he]
      · have htr := eVal_ne_zero_imp_tr hv hF α hk he
        rw [htr]; push_cast; ring
  simp_rw [hfib_eval, Finset.sum_add_distrib, ← Finset.mul_sum, eVal_sum_eq_zero hv hF hp₀ hα,
    mul_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true, eThetaVal_zero_eq]
  have hε2 : (inp.ε : ℂ) ^ 2 = 1 := by rcases hv.hε with h | h <;> simp [h]
  calc (inp.q : ℂ) ^ (inp.m₀ - 1) + (inp.ε : ℂ) * (inp.q : ℂ) ^ (inp.m₀ - 1) * -(inp.ε : ℂ)
      = (inp.q : ℂ) ^ (inp.m₀ - 1) * (1 - (inp.ε : ℂ) ^ 2) := by ring
    _ = (inp.q : ℂ) ^ (inp.m₀ - 1) * (1 - 1) := by rw [hε2]
    _ = 0 := by ring

end EThetaProps

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

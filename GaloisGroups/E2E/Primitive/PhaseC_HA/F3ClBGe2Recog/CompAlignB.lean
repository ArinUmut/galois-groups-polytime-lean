import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompSetA
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompOrbOrth
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompField
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.CompAlignA

/-!
# Stage 2 Completeness Part 2B: `c2AlignSlicesFQ`
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

set_option maxHeartbeats 1000000 in
/-- Completeness of `c2AlignSlicesFQ`: aligns all `b` slices `basisSpaces` to `basisGroups0` up to
nonzero per-slice scalars `β : Fin b → K_Q` (`β 0 = 1`), returning an exact `ZMod p`-basis
`flatBasis` of `Fin e → ZMod p` and `rawTensor`. -/
lemma c2AlignSlicesFQ_complete {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hdQ : 1 ≤ dQ) (ha0 : 2 ≤ a₀) (hb : 2 ≤ b) (he_eq : e = a₀ * dQ * b)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {eV : (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) ≃ₗ[ZMod p] (Fin e → ZMod p)}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    {src0 : Fin n}
    (hvec : ∀ x, vecIdx x = eV (τ x - τ src0))
    (hidx : ∀ v, idxVec v = τ.symm (τ src0 + eV.symm v))
    {orb3 : List (List (Fin 3 ↪ Fin n))} {r0 : List (Fin n)} {basisSpaces : List (List (Fin n))}
    {basisGroups0 : List (List (Fin n))} {thresh : ℕ}
    {SA : Set (Fin a₀ → GaloisField p dQ)}
    {vBas : Fin a₀ → (Fin a₀ → GaloisField p dQ)} {wBas : Fin b → (Fin b → GaloisField p f₀)}
    (hSA_zero : (0 : Fin a₀ → GaloisField p dQ) ∉ SA)
    (hSA_smul : ∀ c : GaloisField p dQ, c ≠ 0 → ∀ v ∈ SA, c • v ∈ SA)
    (hvBas_ind : LinearIndependent (GaloisField p dQ) vBas)
    (hvBas_SA : ∀ i : Fin a₀, vBas i ∈ SA)
    (hwBas_ind : LinearIndependent (GaloisField p f₀) wBas)
    (hbs_len : basisSpaces.length = b)
    (hbs_mem : letI := alg; ∀ (m : Fin b) (y : Fin n),
      y ∈ basisSpaces.getD m.1 [] ↔ ∃ u : Fin a₀ → GaloisField p dQ, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] wBas m)
    (hr0_mem : letI := alg; ∀ y : Fin n, y ∈ r0 ↔ ∃ u ∈ SA, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] wBas ⟨0, by omega⟩)
    {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    (heF0_one : eF (Pi.single ⟨0, by omega⟩ 1) = 1)
    (hbg0_len : basisGroups0.length = a₀)
    (hbg0_sub : ∀ i : Fin a₀, (basisGroups0.getD i.1 []).length = dQ)
    (hbg0_spec : letI := alg; ∀ (i : Fin a₀) (j : Fin dQ),
      τ ((basisGroups0.getD i.1 []).getD j.1 src0) - τ src0 =
        (eF (Pi.single j 1) • vBas i) ⊗ₜ[GaloisField p f₀] wBas ⟨0, by omega⟩)
    (hsmallU : letI := alg; ∀ u ∈ SA,
      let su := τ.symm (τ src0 + u ⊗ₜ[GaloisField p f₀] wBas ⟨0, by omega⟩)
      (c2SmallOrbitUnion n orb3 src0 su thresh).Nodup ∧
      (c2SmallOrbitUnion n orb3 src0 su thresh).head? = some su ∧
      ∀ (m : Fin b) (y : Fin n),
        y ∈ (c2SmallOrbitUnion n orb3 src0 su thresh).filter (fun z => z != src0 && (basisSpaces.getD m.1 []).any (· == z)) ↔
          ∃ c : GaloisField p dQ, c ≠ 0 ∧ τ y - τ src0 = (c • u) ⊗ₜ[GaloisField p f₀] wBas m)
    (hsmallU_any : letI := alg; ∀ (u : Fin a₀ → GaloisField p dQ) (m : Fin b) (c : GaloisField p dQ),
      u ∈ SA → c ≠ 0 →
      let sz := τ.symm (τ src0 + (c • u) ⊗ₜ[GaloisField p f₀] wBas m)
      (c2SmallOrbitUnion n orb3 src0 sz thresh).Nodup ∧
      ∀ y : Fin n,
        y ∈ (c2SmallOrbitUnion n orb3 src0 sz thresh).filter (fun z => z != src0 && (basisSpaces.getD m.1 []).any (· == z)) ↔
          ∃ d : GaloisField p dQ, d ≠ 0 ∧ τ y - τ src0 = (d • u) ⊗ₜ[GaloisField p f₀] wBas m)
    (hex_orth2 : ∀ v₁ ∈ SA, ∀ v₂ ∈ SA, ∃ u ∈ SA, (∀ c : GaloisField p dQ, u ≠ c • v₁) ∧
      (∀ c : GaloisField p dQ, c ≠ 0 → c • v₁ + u ∈ SA) ∧
      (∀ c : GaloisField p dQ, c ≠ 0 → c • v₂ + u ∈ SA)) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    ∃ (flatBasis : List (Fin e → ZMod p))
      (rawTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
      (β : Fin b → K_Q),
      c2AlignSlicesFQ n p e dQ a₀ b vecIdx idxVec orb3 src0 r0 basisSpaces basisGroups0 thresh =
        some (flatBasis, rawTensor) ∧
      β ⟨0, by omega⟩ = 1 ∧ (∀ m : Fin b, β m ≠ 0) ∧
      (∀ x : Fin n, τ x - τ src0 =
        ∑ i : Fin a₀, ∑ m : Fin b, ((eF (rawTensor x i m) * β m) • vBas i) ⊗ₜ[K_q] wBas m) := by
  classical
  letI := alg
  let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
  let A := Fin a₀ → K_Q; let B := Fin b → K_q
  let α : Fin dQ → K_Q := fun j => eF (Pi.single j 1)
  let heLin : (Fin dQ → ZMod p) ≃ₗ[ZMod p] K_Q :=
    { toFun := fun x => eF x, invFun := eF.symm, left_inv := eF.left_inv, right_inv := eF.right_inv,
      map_add' := heAdd, map_smul' := fun c x => by change eF (fun k => c * x k) = c • eF x; rw [heSmul, Algebra.smul_def] }
  have hα_ind : LinearIndependent (ZMod p) α := by
    have h := ((Pi.basisFun (ZMod p) (Fin dQ)).map heLin).linearIndependent
    convert h using 1
    ext j
    rw [Module.Basis.map_apply, Pi.basisFun_apply]
    show eF (Pi.single j 1) = eF (Pi.single j 1)
    rfl
  have hα_nz : ∀ j : Fin dQ, α j ≠ 0 := hα_ind.ne_zero
  have heF_apply : ∀ cs : Fin dQ → ZMod p, eF cs = ∑ j : Fin dQ, cs j • α j := fun cs => by
    have h1 : cs = ∑ j : Fin dQ, cs j • Pi.single j (1 : ZMod p) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    calc eF cs = eF (∑ j : Fin dQ, cs j • Pi.single j (1 : ZMod p)) := congrArg eF h1
      _ = heLin (∑ j : Fin dQ, cs j • Pi.single j (1 : ZMod p)) := rfl
      _ = ∑ j : Fin dQ, cs j • α j := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => by
          rw [map_smul]
          rfl
  have hw_nz : ∀ m : Fin b, wBas m ≠ 0 := hwBas_ind.ne_zero
  let w₀ := wBas ⟨0, by omega⟩
  have hadd_idx : ∀ x y : Fin n, τ (idxVec (fun k => vecIdx x k + vecIdx y k)) - τ src0 =
      (τ x - τ src0) + (τ y - τ src0) := fun x y => by
    rw [hidx, Equiv.apply_symm_apply, add_sub_cancel_left]
    have hsum : (fun k => vecIdx x k + vecIdx y k) = eV ((τ x - τ src0) + (τ y - τ src0)) := by
      rw [map_add, ← hvec x, ← hvec y]; rfl
    rw [hsum, LinearEquiv.symm_apply_apply]
  have htmul_eq : ∀ (m : Fin b) (u₁ u₂ : A), u₁ ⊗ₜ[K_q] wBas m = u₂ ⊗ₜ[K_q] wBas m → u₁ = u₂ := fun m u₁ u₂ h =>
    sub_eq_zero.1 (by by_contra hne; exact c2_tmul_ne_zero hne (hw_nz m) (by rw [TensorProduct.sub_tmul, h, sub_self]))
  let b0Group := basisGroups0.getD 0 []
  let u0 := b0Group.getD 0 src0
  have hu0_eq : u0 = τ.symm (τ src0 + vBas ⟨0, by omega⟩ ⊗ₜ[K_q] w₀) := by
    apply τ.injective
    rw [Equiv.apply_symm_apply]
    have h1 := hbg0_spec ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [heF0_one, one_smul] at h1
    simpa [u0, b0Group, add_comm] using eq_add_of_sub_eq h1
  let w0Line := c2SmallOrbitUnion n orb3 src0 u0 thresh
  let isOrthR0 (grp : List (Fin n)) (uRef : Fin n) : Bool :=
    grp.all fun u => r0.any (· == idxVec (fun k => vecIdx u k + vecIdx uRef k))
  -- Core per-slice `alignFromAnchor` theorem (handles BOTH independent AND collinear `v_a, v_t` for ALL `Q ≥ 2`!)
  have halign_anchor : ∀ (m : Fin b) (βm : K_Q) (_hβm : βm ≠ 0)
      (anchor zAnchor : Fin n) (targetGroup : List (Fin n)) (v_a v_t : A) (γs : Fin dQ → K_Q),
      v_a ∈ SA → v_t ∈ SA → (∀ k, γs k ≠ 0) → γs ⟨0, by omega⟩ = 1 →
      τ anchor - τ src0 = v_a ⊗ₜ[K_q] w₀ →
      τ zAnchor - τ src0 = (βm • v_a) ⊗ₜ[K_q] wBas m →
      targetGroup.length = dQ →
      (∀ k : Fin dQ, τ (targetGroup.getD k.1 src0) - τ src0 = (γs k • v_t) ⊗ₜ[K_q] w₀) →
      let am := basisSpaces.getD m.1 []
      let alignFromAnchor (anchor zAnchor : Fin n) (targetGroup : List (Fin n)) : Option (List (Fin n)) :=
        let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
        if !(isOrthR0 targetGroup anchor) then none
        else targetGroup.mapM fun utk =>
          let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx utk k + vecIdx anchor k)) thresh).filter
            fun z => z != src0 && am.any (· == z)
          match wt.filter fun ztk => wTR.any (· == idxVec (fun k => vecIdx ztk k + vecIdx zAnchor k)) with
          | [ztk] => some ztk | _ => none
      -- (a) Whenever `alignFromAnchor` returns `some res`, `res` is exact!
      (∀ res, alignFromAnchor anchor zAnchor targetGroup = some res →
        res = (List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m)) ∧
      -- (b) Whenever `v_a, v_t` are `K_Q`-independent and `∀ k, γs k • v_t + v_a ∈ SA`, `alignFromAnchor` returns `some`!
      ((∀ c : K_Q, v_a ≠ c • v_t) → (∀ k : Fin dQ, γs k • v_t + v_a ∈ SA) →
        alignFromAnchor anchor zAnchor targetGroup =
          some ((List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m))) := by
    intro m βm hβm anchor zAnchor targetGroup v_a v_t γs hva hvt hγnz hγ0 hanc hzanc htg_len htg_spec am alignFromAnchor
    have hva_nz : v_a ≠ 0 := fun h0 => hSA_zero (h0 ▸ hva)
    have hvt_nz : v_t ≠ 0 := fun h0 => hSA_zero (h0 ▸ hvt)
    have htg0 : targetGroup.getD 0 src0 = τ.symm (τ src0 + v_t ⊗ₜ[K_q] w₀) := by
      apply τ.injective
      rw [Equiv.apply_symm_apply]
      have h1 := htg_spec ⟨0, by omega⟩
      rw [hγ0, one_smul] at h1
      simpa [add_comm] using eq_add_of_sub_eq h1
    obtain ⟨hwt_nd_raw, _, hwt_mem⟩ := hsmallU v_t hvt
    have hwt_nd : ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).Nodup := by
      rw [htg0]; exact hwt_nd_raw.filter _
    have hwt_iff : ∀ y : Fin n, y ∈ (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter
        (fun z => z != src0 && am.any (· == z)) ↔ ∃ c : K_Q, c ≠ 0 ∧ τ y - τ src0 = (c • v_t) ⊗ₜ[K_q] wBas m := by
      rw [htg0]; exact hwt_mem m
    have hind_case : (∀ c : K_Q, v_a ≠ c • v_t) → (∀ k : Fin dQ, γs k • v_t + v_a ∈ SA) →
        alignFromAnchor anchor zAnchor targetGroup =
          some ((List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m)) := by
      intro hind hall_SA
      have hlin2 : ∀ c₁ c₂ : K_Q, c₁ • v_t + c₂ • v_a = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
        by_cases hc₂ : c₂ = 0
        · rw [hc₂, zero_smul, add_zero] at h0; exact ⟨(smul_eq_zero.1 h0).resolve_right hvt_nz, hc₂⟩
        · exfalso; refine hind (-c₂⁻¹ * c₁) ?_
          have h1 : c₂ • v_a = -(c₁ • v_t) := eq_neg_of_add_eq_zero_right h0
          have h2 := congrArg (c₂⁻¹ • ·) h1; rw [inv_smul_smul₀ hc₂, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
          exact h2
      have horth_t : isOrthR0 targetGroup anchor = true := List.all_eq_true.2 fun u hu => by
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
        have hk' : k < dQ := htg_len ▸ hk
        refine List.any_eq_true.2 ⟨_, (hr0_mem _).2 ⟨γs ⟨k, hk'⟩ • v_t + v_a, hall_SA ⟨k, hk'⟩, ?_⟩, beq_self_eq_true _⟩
        rw [hadd_idx, ← List.getD_eq_getElem _ src0 hk, htg_spec ⟨k, hk'⟩, hanc, TensorProduct.add_tmul]
      have hflt : ∀ k : Fin dQ,
          let utk := targetGroup.getD k.1 src0
          let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
          let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter
            fun z => z != src0 && am.any (· == z)
          wt.filter (fun ztk => wTR.any (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))) =
            [τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m)] := fun k => by
        dsimp only
        let utk := targetGroup.getD k.1 src0
        have hsum_pt : idxVec (fun j => vecIdx utk j + vecIdx anchor j) =
            τ.symm (τ src0 + (γs k • v_t + v_a) ⊗ₜ[K_q] w₀) := by
          apply τ.injective
          rw [Equiv.apply_symm_apply]
          have h1 : τ (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) - τ src0 =
              (γs k • v_t + v_a) ⊗ₜ[K_q] w₀ := by
            rw [hadd_idx, htg_spec k, hanc, ← TensorProduct.add_tmul]
          simpa [add_comm] using eq_add_of_sub_eq h1
        have hwTR_iff := (hsmallU (γs k • v_t + v_a) (hall_SA k)).2.2 m
        let z0 := τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m)
        have hnd_f : (((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
            (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
              (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j)))).Nodup :=
          hwt_nd.filter _
        have hiff : ∀ z : Fin n, z ∈ ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
            (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
              (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))) ↔ z = z0 := fun z => by
          rw [List.mem_filter, List.any_eq_true]
          constructor
          · rintro ⟨hz_wt, ⟨y, hy_wTR, hyeq⟩⟩
            rw [beq_iff_eq.1 hyeq, hsum_pt] at hy_wTR
            obtain ⟨c, _, hc⟩ := (hwt_iff z).1 hz_wt
            obtain ⟨t, _, ht⟩ := (hwTR_iff _).1 hy_wTR
            rw [hadd_idx, hc, hzanc, ← TensorProduct.add_tmul] at ht
            have hvec_eq := htmul_eq m _ _ ht
            have hdiff : (c - t * γs k) • v_t + (βm - t) • v_a = 0 := by
              have h' := hvec_eq
              rw [smul_add, smul_smul] at h'
              rw [sub_smul, sub_smul]
              have := sub_eq_zero.2 h'
              abel_nf at this ⊢
              exact this
            obtain ⟨h1, h2⟩ := hlin2 _ _ hdiff
            have ht_eq : t = βm := (sub_eq_zero.1 h2).symm
            have hc_eq : c = βm * γs k := by rw [sub_eq_zero.1 h1, ht_eq]
            have hz : τ z - τ src0 = ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m := by
              rw [hc, hc_eq]
            exact τ.injective (by
              rw [Equiv.apply_symm_apply]
              simpa [add_comm] using eq_add_of_sub_eq hz)
          · rintro rfl
            refine ⟨(hwt_iff z0).2 ⟨βm * γs k, mul_ne_zero hβm (hγnz k), by simp [z0]⟩,
              ⟨_, by rw [hsum_pt]; exact (hwTR_iff _).2 ⟨βm, hβm, by
                rw [hadd_idx, hzanc]; simp [z0, K_q, w₀, smul_add, smul_smul, TensorProduct.add_tmul]⟩, beq_self_eq_true _⟩⟩
        cases hfl : ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
            (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
              (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))) with
        | nil => exact absurd ((hiff z0).2 rfl) (by rw [hfl]; simp)
        | cons a rest =>
          have ha : a = z0 := (hiff a).1 (by rw [hfl]; simp)
          subst ha
          cases rest with
          | nil => rfl
          | cons b _ => exfalso; have hb : b = z0 := (hiff b).1 (by rw [hfl]; simp); rw [hfl, hb] at hnd_f; simp at hnd_f
      dsimp only [alignFromAnchor]; rw [horth_t]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have htg_eq : targetGroup = (List.finRange dQ).map fun k => targetGroup.getD k.1 src0 :=
        List.ext_getElem (by simp [htg_len]) fun i hi _ => by
          rw [List.getElem_map, List.getElem_finRange]
          change targetGroup[i] = targetGroup.getD i src0
          rw [List.getD_eq_getElem _ src0 hi]
      conv_lhs => arg 2; rw [htg_eq]
      have hmapM : ∀ l : List (Fin dQ),
          ((l.map fun k => targetGroup.getD k.1 src0).mapM fun utk =>
            let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
            let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter
              fun z => z != src0 && am.any (· == z)
            match wt.filter fun ztk => wTR.any (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j)) with
            | [ztk] => some ztk | _ => none) =
          some (l.map fun k => τ.symm (τ src0 + ((βm * γs k) • v_t) ⊗ₜ[K_q] wBas m)) := fun l => by
        induction l with
        | nil => rfl
        | cons k ks ih => simp only [List.map_cons, List.mapM_cons, hflt k, Option.bind_some, ih, Option.pure_def, Option.map_some]; simp
      exact hmapM (List.finRange dQ)
    refine ⟨fun res hres => ?_, hind_case⟩
    -- Extract `∀ k, γs k • v_t + v_a ∈ SA` from `hres` (`isOrthR0 targetGroup anchor = true`)!
    have horth_ok : isOrthR0 targetGroup anchor = true := by
      dsimp only [alignFromAnchor] at hres; by_cases h : isOrthR0 targetGroup anchor = true; exact h; simp [h] at hres
    have hall_SA : ∀ k : Fin dQ, γs k • v_t + v_a ∈ SA := fun k => by
      have hk := List.all_eq_true.1 horth_ok (targetGroup.getD k.1 src0)
        (by rw [List.getD_eq_getElem _ _ (htg_len.symm ▸ k.2)]; exact List.getElem_mem _)
      obtain ⟨z, hz_r0, hzeq⟩ := List.any_eq_true.1 hk
      rw [beq_iff_eq.1 hzeq] at hz_r0
      obtain ⟨w, hw_SA, hw_eq⟩ := (hr0_mem _).1 hz_r0
      rw [hadd_idx, htg_spec k, hanc, ← TensorProduct.add_tmul] at hw_eq
      exact (htmul_eq ⟨0, by omega⟩ _ _ hw_eq) ▸ hw_SA
    by_cases hind : ∀ c : K_Q, v_a ≠ c • v_t
    · exact Option.some.inj (hres.symm.trans (hind_case hind hall_SA))
    · -- Collinear case `v_a = c • v_t` (`c ≠ 0`): ONLY possible when `|K_Q| = 3` and `c = 1`, where `res = [(βm • v_t) ⊗ w_m]`!
      push Not at hind; obtain ⟨c, hc_eq⟩ := hind
      have hc_nz : c ≠ 0 := fun h0 => hva_nz (by rw [hc_eq, h0, zero_smul])
      have hk0_SA : (1 + c) • v_t ∈ SA := by
        have h1 := hall_SA ⟨0, by omega⟩; rwa [hγ0, hc_eq, ← add_smul] at h1
      have h1c_nz : (1 : K_Q) + c ≠ 0 := fun h0 => hSA_zero (by rwa [h0, zero_smul] at hk0_SA)
      -- At `k = 0`, `wTR = wt = (K_Q^× • v_t) ⊗ w_m`, so `wt.filter` contains every `d ∈ K_Q \ {0, -(βm * c)}`!
      -- Hence `|wt.filter| = |K_Q| - 2`! Since `hres = some res`, `|wt.filter| = 1`, forcing `|K_Q| = 3`, `dQ = 1`, `c = 1`, and `d = βm`!
      haveI : Fintype K_Q := Fintype.ofFinite K_Q
      have hcardQ : Fintype.card K_Q = p ^ dQ := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p dQ (by omega)
      have htg_eq : targetGroup = (List.finRange dQ).map fun k => targetGroup.getD k.1 src0 :=
        List.ext_getElem (by simp [htg_len]) fun i hi _ => by
          rw [List.getElem_map, List.getElem_finRange]
          change targetGroup[i] = targetGroup.getD i src0
          rw [List.getD_eq_getElem _ src0 hi]
      dsimp only [alignFromAnchor] at hres; rw [horth_ok] at hres
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
      have hflt0_len : ∀ k : Fin dQ,
          let utk := targetGroup.getD k.1 src0
          let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
          let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter
            fun z => z != src0 && am.any (· == z)
          (wt.filter fun ztk => wTR.any (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))).length = p ^ dQ - 2 ∧
          ∀ z ∈ wt.filter (fun ztk => wTR.any (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))),
            ∃ d : K_Q, d ≠ 0 ∧ d + βm * c ≠ 0 ∧ τ z - τ src0 = (d • v_t) ⊗ₜ[K_q] wBas m := fun k => by
        let utk := targetGroup.getD k.1 src0
        have hkc_nz : γs k + c ≠ 0 := fun h0 => hSA_zero (by
          have h1 := hall_SA k; rwa [hc_eq, ← add_smul, h0, zero_smul] at h1)
        have hsum_pt : idxVec (fun j => vecIdx utk j + vecIdx anchor j) =
            τ.symm (τ src0 + ((γs k + c) • v_t) ⊗ₜ[K_q] w₀) := by
          apply τ.injective
          rw [Equiv.apply_symm_apply]
          have h1 : τ (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) - τ src0 =
              ((γs k + c) • v_t) ⊗ₜ[K_q] w₀ := by
            rw [hadd_idx, htg_spec k, hanc, hc_eq, ← TensorProduct.add_tmul, ← add_smul]
          simpa [add_comm] using eq_add_of_sub_eq h1
        have hwTR_iff : ∀ y : Fin n, y ∈ (c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter
            (fun z => z != src0 && am.any (· == z)) ↔ ∃ d : K_Q, d ≠ 0 ∧ τ y - τ src0 = (d • v_t) ⊗ₜ[K_q] wBas m := by
          intro y; rw [hsum_pt]
          have h1 := (hsmallU ((γs k + c) • v_t) (by have := hall_SA k; rwa [hc_eq, ← add_smul] at this)).2.2 m y
          rw [h1]; constructor
          · rintro ⟨d, hd, hy⟩; exact ⟨d * (γs k + c), mul_ne_zero hd hkc_nz, by rwa [smul_smul] at hy⟩
          · rintro ⟨d, hd, hy⟩; exact ⟨d * (γs k + c)⁻¹, mul_ne_zero hd (inv_ne_zero hkc_nz), by
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ hkc_nz, mul_one]; exact hy⟩
        have hiff : ∀ z : Fin n, z ∈ ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
            (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
              (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))) ↔
            ∃ d : K_Q, d ≠ 0 ∧ d + βm * c ≠ 0 ∧ τ z - τ src0 = (d • v_t) ⊗ₜ[K_q] wBas m := fun z => by
          rw [List.mem_filter, List.any_eq_true]
          constructor
          · rintro ⟨hz, ⟨y, hy, hyeq⟩⟩
            rw [beq_iff_eq.1 hyeq] at hy
            obtain ⟨d, hd, hdz⟩ := (hwt_iff z).1 hz
            obtain ⟨t, ht, hty⟩ := (hwTR_iff _).1 hy
            rw [hadd_idx, hdz, hzanc, hc_eq, smul_smul, ← TensorProduct.add_tmul, ← add_smul] at hty
            have heq := htmul_eq m _ _ hty
            have hd_eq : d + βm * c = t := sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, heq, sub_self])).resolve_right hvt_nz)
            exact ⟨d, hd, hd_eq.symm ▸ ht, hdz⟩
          · rintro ⟨d, hd, hdc, hdz⟩
            refine ⟨(hwt_iff z).2 ⟨d, hd, hdz⟩, ⟨_, (hwTR_iff _).2 ⟨d + βm * c, hdc, ?_⟩, beq_self_eq_true _⟩⟩
            rw [hadd_idx, hdz, hzanc, hc_eq, smul_smul, ← TensorProduct.add_tmul, ← add_smul]
        let S : Finset K_Q := (Finset.univ.erase 0).erase (-(βm * c))
        have hS_card : S.card = p ^ dQ - 2 := by
          have hne : -(βm * c) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hβm hc_nz)
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardQ]; omega
        let flt := ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
          (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx utk j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
            (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j)))
        let φ : S → {z : Fin n // z ∈ flt} := fun d =>
          ⟨τ.symm (τ src0 + (d.1 • v_t) ⊗ₜ[K_q] wBas m), (hiff _).2 ⟨d.1,
            (Finset.mem_erase.1 (Finset.mem_erase.1 d.2).2).1,
            fun h0 => (Finset.mem_erase.1 d.2).1 (eq_neg_of_add_eq_zero_left h0), by simp⟩⟩
        have hbij : Function.Bijective φ :=
          ⟨fun d₁ d₂ h => Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 (by
            have h1 := congrArg (fun q : {z // z ∈ flt} => τ q.1 - τ src0) h
            simp only [φ, Equiv.apply_symm_apply, add_sub_cancel_left] at h1
            rw [sub_smul, htmul_eq m _ _ h1, sub_self])).resolve_right hvt_nz)),
           fun ⟨z, hz⟩ => by
            obtain ⟨d, hd, hdc, hdz⟩ := (hiff z).1 hz
            exact ⟨⟨d, Finset.mem_erase.2 ⟨fun h => hdc (by rw [h, neg_add_cancel]), Finset.mem_erase.2 ⟨hd, Finset.mem_univ _⟩⟩⟩,
              Subtype.ext (τ.injective (by simp [φ, K_q, w₀, eq_add_of_sub_eq' hdz]))⟩⟩
        have hc := Fintype.card_of_bijective hbij
        rw [Fintype.card_of_subtype flt.toFinset (fun x => List.mem_toFinset)] at hc
        rw [Fintype.card_coe] at hc
        rw [List.card_toFinset, List.Nodup.dedup (hwt_nd.filter _)] at hc
        rw [hS_card] at hc
        exact ⟨hc.symm, fun z hz => (hiff z).1 hz⟩
      -- Extract `res.length = dQ` and `p ^ dQ - 2 = 1`, hence `p = 3 ∧ dQ = 1 ∧ c = 1`!
      have hres_k : ∀ k : Fin dQ,
          ∃ z : Fin n,
            ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter
              (fun ztk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx (targetGroup.getD k.1 src0) j + vecIdx anchor j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
                (· == idxVec (fun j => vecIdx ztk j + vecIdx zAnchor j))) = [z] ∧
            res.length = dQ ∧ res.getD k.1 src0 = z := by
        have hmapM_len : ∀ {α β : Type} (f : α → Option β) (l : List α) (out : List β),
            l.mapM f = some out → out.length = l.length ∧ ∀ (i : ℕ) (hi : i < l.length),
              ∃ (hi' : i < out.length), f (l[i]'hi) = some (out[i]'hi') := by
          intro α β f l; induction l with
          | nil => intro out h; cases h; exact ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
          | cons a as ih =>
            intro out h; simp only [List.mapM_cons] at h
            cases hfa : f a with
            | none => rw [hfa] at h; cases h
            | some b =>
              rw [hfa] at h; cases hrec : as.mapM f with
              | none => rw [hrec] at h; cases h
              | some bs =>
                rw [hrec] at h
                change some (b :: bs) = some out at h
                have hout : b :: bs = out := Option.some.inj h
                subst out; obtain ⟨hlen', hget'⟩ := ih bs hrec
                refine ⟨by simp [hlen'], fun i hi => ?_⟩
                cases i with
                | zero => exact ⟨by simp, by simpa using hfa⟩
                | succ j =>
                  have hbs_len : bs.length = as.length := by simpa using hlen'
                  have hi' : j < as.length := by simpa using hi
                  refine ⟨by simp; omega, ?_⟩
                  obtain ⟨_, hgetj⟩ := hget' j (by simp at hi; omega)
                  simpa using hgetj
        obtain ⟨hres_l, hres_g⟩ := hmapM_len _ targetGroup res hres
        intro k
        obtain ⟨hk_lt, hg⟩ := hres_g k.1 (htg_len.symm ▸ k.2)
        rw [← List.getD_eq_getElem _ src0 (htg_len.symm ▸ k.2)] at hg
        cases hfl : ((c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)).filter _ with
        | nil => rw [hfl] at hg; cases hg
        | cons z rest =>
          cases rest with
          | nil =>
            rw [hfl] at hg; obtain hzeq := Option.some.inj hg
            exact ⟨z, rfl, hres_l.trans htg_len, by rw [List.getD_eq_getElem _ _ (by omega), hzeq]⟩
          | cons _ _ => rw [hfl] at hg; cases hg
      obtain ⟨z0, hz0_fl, hres_len, hres0⟩ := hres_k ⟨0, by omega⟩
      have hlen1 := (hflt0_len ⟨0, by omega⟩).1
      rw [hz0_fl] at hlen1; simp only [List.length_singleton] at hlen1
      have hQ3 : p ^ dQ = 3 := by
        have hQ2 : 2 ≤ p ^ dQ := le_trans hp.out.two_le (Nat.le_self_pow (by omega) p)
        omega
      have hp3 : p = 3 ∧ dQ = 1 := by
        have hp2 := hp.out.two_le
        have hd1 : dQ = 1 := by
          by_contra hne
          have hd2 : 2 ≤ dQ := by omega
          have hge4 : 4 ≤ p ^ dQ := le_trans (by decide : 4 ≤ 2 ^ 2)
            ((Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) hd2))
          omega
        subst hd1; simp at hQ3; exact ⟨hQ3, rfl⟩
      -- Since `|K_Q| = 3`, `K_Q = {0, 1, -1}`! Since `c ≠ 0` and `1 + c ≠ 0`, `c = 1`, and the unique `d ∉ {0, -βm}` is `d = βm`!
      have hK3_eq : ∀ x : K_Q, x = 0 ∨ x = 1 ∨ x = -1 := fun x => by
        by_contra hall; push Not at hall
        have hne1 : (1 : K_Q) ≠ -1 := fun h => by
          have h2 : (2 : K_Q) = 0 := by linear_combination h
          have hch : CharP K_Q 3 := hp3.1 ▸ inferInstance
          have h3 : (3 : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff K_Q 3 2).1 (by simpa using h2)
          omega
        have h4 : 4 ≤ Fintype.card K_Q := by
          have hsub : ({0, 1, -1, x} : Finset K_Q) ⊆ Finset.univ := Finset.subset_univ _
          have hcard4 : ({0, 1, -1, x} : Finset K_Q).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hall.1, Ne.symm hall.2.1, Ne.symm hall.2.2]),
              Finset.card_insert_of_notMem (by simp [hne1, Ne.symm hall.2.1]),
              Finset.card_insert_of_notMem (by simp [Ne.symm hall.2.2]), Finset.card_singleton]
          exact hcard4 ▸ Finset.card_le_card hsub
        omega
      have hc1 : c = 1 := by
        rcases hK3_eq c with h | h | h
        · exact absurd h hc_nz
        · exact h
        · exact absurd (by rw [h, add_neg_cancel]) h1c_nz
      obtain ⟨d, hd_nz, hd_add, hdz⟩ := (hflt0_len ⟨0, by omega⟩).2 z0 (by rw [hz0_fl]; simp)
      rw [hc1, mul_one] at hd_add
      have hd_eq : d = βm := by
        rcases hK3_eq (d * βm⁻¹) with h | h | h
        · exact absurd ((mul_eq_zero.1 h).resolve_right (inv_ne_zero hβm)) hd_nz
        · have := congrArg (· * βm) h; rwa [mul_assoc, inv_mul_cancel₀ hβm, mul_one, one_mul] at this
        · exfalso; apply hd_add
          have := congrArg (· * βm) h; rw [mul_assoc, inv_mul_cancel₀ hβm, mul_one, neg_one_mul] at this
          rw [this, neg_add_cancel]
      refine List.ext_getElem (by simp [hres_len]) fun i hi _ => ?_
      have hi0 : i = 0 := by omega
      subst hi0
      rw [List.getElem_map, List.getElem_finRange, ← List.getD_eq_getElem _ src0 hi, hres0]
      simp only [Fin.cast]
      exact τ.injective (sub_left_inj.1 (by rw [hdz, hd_eq, show γs ⟨0, by omega⟩ = 1 from hγ0, mul_one]; simp))
  -- Now align every slice `m : Fin b`!
  have hslice_ex : ∀ m : Fin b, ∃ (βm : K_Q) (grp : List (List (Fin n))),
      (m.1 = 0 → βm = 1) ∧ βm ≠ 0 ∧
      grp = (List.finRange a₀).map (fun i => (List.finRange dQ).map fun k =>
        τ.symm (τ src0 + ((βm * α k) • vBas i) ⊗ₜ[K_q] wBas m)) ∧
      -- Exact match to `alignSlice m (basisSpaces.getD m.1 [])`!
      (if m.1 == 0 then some basisGroups0 else
        let am := basisSpaces.getD m.1 []
        (w0Line.filter fun z => z != src0 && am.any (· == z)).head?.bind fun z0 =>
          let alignFromAnchor (anchor zAnchor : Fin n) (targetGroup : List (Fin n)) : Option (List (Fin n)) :=
            let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
            if !(isOrthR0 targetGroup anchor) then none
            else targetGroup.mapM fun utk =>
              let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx utk k + vecIdx anchor k)) thresh).filter
                fun z => z != src0 && am.any (· == z)
              match wt.filter fun ztk => wTR.any (· == idxVec (fun k => vecIdx ztk k + vecIdx zAnchor k)) with
              | [ztk] => some ztk | _ => none
          let mkLineGroup (u : Fin n) : List (Fin n) :=
            (c2ExtractBasisZMod p e
              (((c2SmallOrbitUnion n orb3 src0 u thresh).filter fun z =>
                z != src0 && (basisSpaces.getD 0 []).any (· == z)).map vecIdx)).map idxVec
          let orthoRef? := r0.findSome? fun ur =>
            if w0Line.any (· == ur) || !(isOrthR0 b0Group ur) then none
            else
              let wR := (c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)
              let w0R := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                fun z => z != src0 && am.any (· == z)
              match wR.filter fun zr => w0R.any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k)) with
              | [zr] => some (ur, zr) | _ => none
          orthoRef?.bind fun (uRef, zRef) =>
            let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)
            let z0Group? := b0Group.mapM fun u0k =>
              if u0k == u0 then some z0
              else
                let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0k k + vecIdx uRef k)) thresh).filter
                  fun z => z != src0 && am.any (· == z)
                match wz0.filter fun zk => wKR.any (· == idxVec (fun k => vecIdx zk k + vecIdx zRef k)) with
                | [zk] => some zk | _ => none
            z0Group?.bind fun z0Group => (List.finRange a₀).mapM fun i =>
              if i.1 == 0 then some z0Group
              else
                let biGroup := basisGroups0.getD i.1 []
                match alignFromAnchor u0 z0 biGroup, alignFromAnchor uRef zRef biGroup with
                | some res, _ => some res
                | _, some res => some res
                | none, none => r0.findSome? fun uMid =>
                    if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                      let mGrp := mkLineGroup uMid
                      if mGrp.length != dQ then none
                      else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                        alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                    else none) = some grp := by
    intro m
    by_cases hm0 : m.1 = 0
    · have hmeq : m = ⟨0, by omega⟩ := Fin.ext hm0
      refine ⟨1, basisGroups0, fun _ => rfl, one_ne_zero, ?_, by simp [hm0]⟩
      refine List.ext_getElem (by simp [hbg0_len]) fun i hi _ => ?_
      rw [List.getElem_map, List.getElem_finRange]
      have hi' : i < a₀ := hbg0_len ▸ hi
      refine List.ext_getElem (by
        rw [← List.getD_eq_getElem _ [] hi]
        simpa using (hbg0_sub ⟨i, hi'⟩)) fun j hj _ => ?_
      rw [List.getElem_map, List.getElem_finRange]
      have hj' : j < dQ := by rw [← List.getD_eq_getElem _ [] hi] at hj; exact (hbg0_sub ⟨i, hi'⟩) ▸ hj
      have hspec := hbg0_spec ⟨i, hi'⟩ ⟨j, hj'⟩
      have hlist : basisGroups0[i]'hi = basisGroups0.getD i [] :=
        (List.getD_eq_getElem _ [] hi).symm
      have hval1 : (basisGroups0[i]'hi)[j]'hj = (basisGroups0.getD i [])[j]'(hlist ▸ hj) :=
        getElem_congr_coll hlist
      have hval2 : (basisGroups0.getD i [])[j]'(hlist ▸ hj) = (basisGroups0.getD i []).getD j src0 :=
        (List.getD_eq_getElem _ src0 (hlist ▸ hj)).symm
      rw [hval1.trans hval2]
      apply τ.injective
      rw [Equiv.apply_symm_apply]
      have h2 := eq_add_of_sub_eq hspec
      rw [add_comm] at h2
      simpa [α, hmeq, Fin.cast] using h2
    · set am := basisSpaces.getD m.1 []
      have hw0_iff := (hsmallU (vBas ⟨0, by omega⟩) (hvBas_SA ⟨0, by omega⟩)).2.2 m
      have hw0_ne : (w0Line.filter fun z => z != src0 && am.any (· == z)) ≠ [] := fun hemp => by
        have h1 : τ.symm (τ src0 + vBas ⟨0, by omega⟩ ⊗ₜ[K_q] wBas m) ∈
            w0Line.filter fun z => z != src0 && am.any (· == z) := by
          rw [show w0Line = c2SmallOrbitUnion n orb3 src0 u0 thresh from rfl, hu0_eq]
          exact (hw0_iff _).2 ⟨1, one_ne_zero, by simp [K_q, w₀]⟩
        rw [hemp] at h1; cases h1
      cases hh : (w0Line.filter fun z => z != src0 && am.any (· == z)).head? with
      | none => exact absurd (List.head?_eq_none_iff.1 hh) hw0_ne
      | some z0 =>
        have hz0_mem : z0 ∈ w0Line.filter fun z => z != src0 && am.any (· == z) := List.mem_of_head? hh
        rw [show w0Line = c2SmallOrbitUnion n orb3 src0 u0 thresh from rfl, hu0_eq] at hz0_mem
        obtain ⟨βm, hβm, hz0_eq⟩ := (hw0_iff z0).1 hz0_mem
        -- 1. `orthoRef?` succeeds and yields `(uRef, zRef)` with `zRef ↔ (βm • v_r) ⊗ w_m`!
        have hortho_spec : ∀ ur : Fin n, ur ∈ r0 →
            (w0Line.any (· == ur) || !(isOrthR0 b0Group ur)) = false →
            ∃ v_r ∈ SA, τ ur - τ src0 = v_r ⊗ₜ[K_q] w₀ ∧ (∀ c : K_Q, v_r ≠ c • vBas ⟨0, by omega⟩) ∧
              (∀ k : Fin dQ, α k • vBas ⟨0, by omega⟩ + v_r ∈ SA) ∧
              ((c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)).filter
                (fun zr => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                  fun z => z != src0 && am.any (· == z)).any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k))) =
                [τ.symm (τ src0 + (βm • v_r) ⊗ₜ[K_q] wBas m)] := by
          intro ur hur_r0 hcond
          rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
          obtain ⟨v_r, hvr_SA, hur_eq⟩ := (hr0_mem ur).1 hur_r0
          have hur_pt : ur = τ.symm (τ src0 + v_r ⊗ₜ[K_q] w₀) := τ.injective (by simp [K_q, w₀, eq_add_of_sub_eq' hur_eq])
          have hvr_not : ∀ c : K_Q, v_r ≠ c • vBas ⟨0, by omega⟩ := fun c hc => by
            have hc_nz : c ≠ 0 := fun h0 => hSA_zero (by rw [hc, h0, zero_smul] at hvr_SA; exact hvr_SA)
            have hin : ur ∈ w0Line := by
              have h1 := ((hsmallU (vBas ⟨0, by omega⟩) (hvBas_SA ⟨0, by omega⟩)).2.2 ⟨0, by omega⟩ ur).2
                ⟨c, hc_nz, by rw [hur_eq, hc]⟩
              rw [show w0Line = c2SmallOrbitUnion n orb3 src0 u0 thresh from rfl, hu0_eq]
              exact (List.mem_filter.1 h1).1
            have hany : w0Line.any (· == ur) = true := List.any_eq_true.2 ⟨ur, hin, beq_self_eq_true _⟩
            rw [hany] at hcond; exact Bool.false_ne_true hcond.1.symm
          have hall_SA : ∀ k : Fin dQ, α k • vBas ⟨0, by omega⟩ + v_r ∈ SA := fun k => by
            have hk := List.all_eq_true.1 hcond.2 (b0Group.getD k.1 src0)
              (by rw [List.getD_eq_getElem _ _ ((hbg0_sub ⟨0, by omega⟩).symm ▸ k.2)]; exact List.getElem_mem _)
            obtain ⟨z, hz, hzeq⟩ := List.any_eq_true.1 hk
            rw [beq_iff_eq.1 hzeq] at hz
            obtain ⟨w, hw_SA, hw_eq⟩ := (hr0_mem _).1 hz
            rw [hadd_idx, hbg0_spec ⟨0, by omega⟩ k, hur_eq, ← TensorProduct.add_tmul] at hw_eq
            exact (htmul_eq ⟨0, by omega⟩ _ _ hw_eq) ▸ hw_SA
          refine ⟨v_r, hvr_SA, hur_eq, hvr_not, hall_SA, ?_⟩
          have hsum_SA : vBas ⟨0, by omega⟩ + v_r ∈ SA := by simpa [α, heF0_one] using hall_SA ⟨0, by omega⟩
          have hsum_pt : idxVec (fun k => vecIdx u0 k + vecIdx ur k) =
              τ.symm (τ src0 + (vBas ⟨0, by omega⟩ + v_r) ⊗ₜ[K_q] w₀) := τ.injective (sub_left_inj.1 (by
            rw [hadd_idx, hu0_eq, hur_eq]; simp [K_q, w₀, TensorProduct.add_tmul]))
          obtain ⟨hwR_nd, _, hwR_iff⟩ := hsmallU v_r hvr_SA
          have hw0R_iff := (hsmallU (vBas ⟨0, by omega⟩ + v_r) hsum_SA).2.2 m
          let zr0 := τ.symm (τ src0 + (βm • v_r) ⊗ₜ[K_q] wBas m)
          have hnd_f : (((c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)).filter
              (fun zr => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter fun z => z != src0 && am.any (· == z)).any
                (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k)))).Nodup := by
            rw [hur_pt]; exact (hwR_nd.filter _).filter _
          have hlin2 : ∀ c₁ c₂ : K_Q, c₁ • vBas ⟨0, by omega⟩ + c₂ • v_r = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
            by_cases hc₂ : c₂ = 0
            · rw [hc₂, zero_smul, add_zero] at h0
              exact ⟨(smul_eq_zero.1 h0).resolve_right (fun h => hSA_zero (h ▸ hvBas_SA _)), hc₂⟩
            · exfalso; refine hvr_not (-c₂⁻¹ * c₁) ?_
              have h1 : c₂ • v_r = -(c₁ • vBas ⟨0, by omega⟩) := eq_neg_of_add_eq_zero_right h0
              have h2 := congrArg (c₂⁻¹ • ·) h1; rw [inv_smul_smul₀ hc₂, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
              exact h2
          have hiff : ∀ z : Fin n, z ∈ ((c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)).filter
              (fun zr => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                fun z => z != src0 && am.any (· == z)).any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k))) ↔ z = zr0 := fun z => by
            rw [List.mem_filter, List.any_eq_true]
            constructor
            · rintro ⟨hz, ⟨y, hy, hyeq⟩⟩
              rw [hur_pt] at hz; rw [beq_iff_eq.1 hyeq, hsum_pt] at hy
              obtain ⟨c, _, hcz⟩ := (hwR_iff m z).1 hz
              obtain ⟨t, _, hty⟩ := (hw0R_iff _).1 hy
              rw [hadd_idx, hz0_eq, hcz, ← TensorProduct.add_tmul] at hty
              have heq := htmul_eq m _ _ hty
              have hdiff : (βm - t) • vBas ⟨0, by omega⟩ + (c - t) • v_r = 0 := by
                have h' := heq
                rw [smul_add] at h'
                rw [sub_smul, sub_smul]
                have := sub_eq_zero.2 h'
                abel_nf at this ⊢
                exact this
              obtain ⟨h1, h2⟩ := hlin2 _ _ hdiff
              have hc_eq : c = βm := (sub_eq_zero.1 h2).trans (sub_eq_zero.1 h1).symm
              have hz : τ z - τ src0 = ((βm • v_r) ⊗ₜ[K_q] wBas m) := by rw [hcz, hc_eq]
              exact τ.injective (by
                rw [Equiv.apply_symm_apply]
                simpa [add_comm] using eq_add_of_sub_eq hz)
            · rintro rfl
              refine ⟨by rw [hur_pt]; exact (hwR_iff m zr0).2 ⟨βm, hβm, by simp [zr0, K_q, w₀]⟩,
                ⟨_, by rw [hsum_pt]; exact (hw0R_iff _).2 ⟨βm, hβm, by
                  rw [hadd_idx, hz0_eq]; simp [zr0, K_q, w₀, smul_add, TensorProduct.add_tmul]⟩, beq_self_eq_true _⟩⟩
          cases hfl : ((c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)).filter _ with
          | nil => exact absurd ((hiff zr0).2 rfl) (by rw [hfl]; simp)
          | cons a rest =>
            have ha : a = zr0 := (hiff a).1 (by rw [hfl]; simp); subst ha
            cases rest with
            | nil => rfl
            | cons b _ => exfalso; have hb : b = zr0 := (hiff b).1 (by rw [hfl]; simp); rw [hfl, hb] at hnd_f; simp at hnd_f
        have hortho_some : ∃ (uRef zRef : Fin n) (v_r : A),
            v_r ∈ SA ∧ τ uRef - τ src0 = v_r ⊗ₜ[K_q] w₀ ∧ (∀ c : K_Q, v_r ≠ c • vBas ⟨0, by omega⟩) ∧
            (∀ k : Fin dQ, α k • vBas ⟨0, by omega⟩ + v_r ∈ SA) ∧
            τ zRef - τ src0 = (βm • v_r) ⊗ₜ[K_q] wBas m ∧
            (r0.findSome? fun ur =>
              if w0Line.any (· == ur) || !(isOrthR0 b0Group ur) then none
              else
                let wR := (c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && am.any (· == z)
                let w0R := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                  fun z => z != src0 && am.any (· == z)
                match wR.filter fun zr => w0R.any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k)) with
                | [zr] => some (ur, zr) | _ => none) = some (uRef, zRef) := by
          obtain ⟨vr_w, hvrw_SA, hvrw_not, hvrw_sum, _⟩ := hex_orth2 (vBas ⟨0, by omega⟩) (hvBas_SA _) (vBas ⟨0, by omega⟩) (hvBas_SA _)
          let ur_w := τ.symm (τ src0 + vr_w ⊗ₜ[K_q] w₀)
          have hurw_r0 : ur_w ∈ r0 := (hr0_mem _).2 ⟨vr_w, hvrw_SA, by simp [ur_w, K_q, w₀]⟩
          have hcond_w : (w0Line.any (· == ur_w) || !(isOrthR0 b0Group ur_w)) = false := by
            rw [Bool.or_eq_false_iff, Bool.not_eq_false']
            refine ⟨Bool.eq_false_iff.2 fun h => ?_, List.all_eq_true.2 fun u hu => ?_⟩
            · obtain ⟨y, hy, hye⟩ := List.any_eq_true.1 h; rw [beq_iff_eq.1 hye] at hy
              have hmem : ur_w ∈ (c2SmallOrbitUnion n orb3 src0 u0 thresh).filter (fun z => z != src0 && (basisSpaces.getD 0 []).any (· == z)) :=
                List.mem_filter.2 ⟨hy, by
                  have hne : ur_w ≠ src0 := fun h0 => hSA_zero (by
                    have := congrArg (fun q => τ q - τ src0) h0; simp [ur_w, K_q, w₀] at this
                    exact (htmul_eq ⟨0, by omega⟩ vr_w 0 (by rw [TensorProduct.zero_tmul]; exact this)) ▸ hvrw_SA)
                  simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
                  exact ⟨hne, ur_w, (hbs_mem ⟨0, by omega⟩ ur_w).2 ⟨vr_w, by simp [ur_w, K_q, w₀]⟩, rfl⟩⟩
              rw [hu0_eq] at hmem
              obtain ⟨c, _, hc⟩ := ((hsmallU (vBas ⟨0, by omega⟩) (hvBas_SA _)).2.2 ⟨0, by omega⟩ ur_w).1 hmem
              simp only [ur_w, Equiv.apply_symm_apply, add_sub_cancel_left] at hc
              exact hvrw_not c (htmul_eq ⟨0, by omega⟩ _ _ hc)
            · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
              have hk' : k < dQ := (hbg0_sub ⟨0, by omega⟩) ▸ hk
              refine List.any_eq_true.2 ⟨_, (hr0_mem _).2 ⟨α ⟨k, hk'⟩ • vBas ⟨0, by omega⟩ + vr_w, hvrw_sum _ (hα_nz _), ?_⟩, beq_self_eq_true _⟩
              rw [hadd_idx, ← List.getD_eq_getElem _ src0 hk, hbg0_spec ⟨0, by omega⟩ ⟨k, hk'⟩]; simp [ur_w, α, K_q, w₀, TensorProduct.add_tmul]
          obtain ⟨_, _, _, _, _, hflt_w⟩ := hortho_spec ur_w hurw_r0 hcond_w
          cases hfs : r0.findSome? fun ur => if w0Line.any (· == ur) || !(isOrthR0 b0Group ur) then none else _ with
          | none =>
            have h1 := List.findSome?_eq_none_iff.1 hfs ur_w hurw_r0
            simp only [hcond_w, Bool.false_eq_true, ↓reduceIte, hflt_w] at h1; cases h1
          | some pr =>
            obtain ⟨ur, hur_r0, hstep⟩ := List.exists_of_findSome?_eq_some hfs
            by_cases hc : (w0Line.any (· == ur) || !(isOrthR0 b0Group ur)) = true
            · simp [hc] at hstep
            · have hcf : (w0Line.any (· == ur) || !(isOrthR0 b0Group ur)) = false := Bool.eq_false_iff.2 hc
              obtain ⟨v_r, hvr_SA, hur_eq, hvr_not, hall_SA, hflt⟩ := hortho_spec ur hur_r0 hcf
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, hflt] at hstep
              obtain rfl := Option.some.inj hstep
              exact ⟨ur, τ.symm (τ src0 + (βm • v_r) ⊗ₜ[K_q] wBas m), v_r, hvr_SA, hur_eq, hvr_not, hall_SA, by simp, rfl⟩
        obtain ⟨uRef, zRef, v_r, hvr_SA, huRef_eq, hvr_not, hvr_sum0, hzRef_eq, hortho_eq⟩ := hortho_some
        -- 2. `z0Group?` succeeds and returns `z0Group[k] ↔ (βm * α k • vBas 0) ⊗ w_m`!
        let z0GroupExp : List (Fin n) := (List.finRange dQ).map fun k =>
          τ.symm (τ src0 + ((βm * α k) • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m)
        have hz0Group_eq : (b0Group.mapM fun u0k =>
            if u0k == u0 then some z0
            else
              let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)
              let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0k k + vecIdx uRef k)) thresh).filter
                fun z => z != src0 && am.any (· == z)
              match wz0.filter fun zk => wKR.any (· == idxVec (fun k => vecIdx zk k + vecIdx zRef k)) with
              | [zk] => some zk | _ => none) = some z0GroupExp := by
          have hz0_pt : z0 = τ.symm (τ src0 + (βm • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m) :=
            τ.injective (by simp [K_q, w₀, eq_add_of_sub_eq' hz0_eq])
          obtain ⟨hwz0_nd, hwz0_iff⟩ := hsmallU_any (vBas ⟨0, by omega⟩) m βm (hvBas_SA _) hβm
          have hlin2 : ∀ c₁ c₂ : K_Q, c₁ • vBas ⟨0, by omega⟩ + c₂ • v_r = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
            by_cases hc₂ : c₂ = 0
            · rw [hc₂, zero_smul, add_zero] at h0
              exact ⟨(smul_eq_zero.1 h0).resolve_right (fun h => hSA_zero (h ▸ hvBas_SA _)), hc₂⟩
            · exfalso; refine hvr_not (-c₂⁻¹ * c₁) ?_
              have h1 : c₂ • v_r = -(c₁ • vBas ⟨0, by omega⟩) := eq_neg_of_add_eq_zero_right h0
              have h2 := congrArg (c₂⁻¹ • ·) h1; rw [inv_smul_smul₀ hc₂, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
              exact h2
          have hb0_eq : b0Group = (List.finRange dQ).map fun k => b0Group.getD k.1 src0 := by
            have hb0_len' : b0Group.length = dQ := hbg0_sub ⟨0, by omega⟩
            refine List.ext_getElem (by simpa [hb0_len']) fun i hi _ => ?_
            rw [List.getElem_map, List.getElem_finRange]
            change b0Group[i] = b0Group.getD i src0
            rw [List.getD_eq_getElem _ src0 hi]
          have hstep : ∀ k : Fin dQ,
              (let u0k := b0Group.getD k.1 src0
               if u0k == u0 then some z0
               else
                 let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)
                 let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx u0k j + vecIdx uRef j)) thresh).filter
                   fun z => z != src0 && am.any (· == z)
                 match wz0.filter fun zk => wKR.any (· == idxVec (fun j => vecIdx zk j + vecIdx zRef j)) with
                 | [zk] => some zk | _ => none) =
              some (τ.symm (τ src0 + ((βm * α k) • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m)) := fun k => by
            dsimp only
            by_cases hku : b0Group.getD k.1 src0 = u0
            · simp only [hku, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
              have hαk1 : α k = 1 := by
                have h1 := hbg0_spec ⟨0, by omega⟩ k; rw [show b0Group.getD k.1 src0 = u0 from hku, hu0_eq] at h1
                simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at h1
                have heq := htmul_eq ⟨0, by omega⟩ _ _ h1
                exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, heq.symm, sub_self])).resolve_right
                  (fun h => hSA_zero (h ▸ hvBas_SA _)))
              rw [hαk1, mul_one, hz0_pt]
            · simp only [beq_eq_false_iff_ne.2 hku, Bool.false_eq_true, ↓reduceIte]
              have hsum_pt : idxVec (fun j => vecIdx (b0Group.getD k.1 src0) j + vecIdx uRef j) =
                  τ.symm (τ src0 + (α k • vBas ⟨0, by omega⟩ + v_r) ⊗ₜ[K_q] w₀) := by
                apply τ.injective
                rw [Equiv.apply_symm_apply]
                have h1 : τ (idxVec (fun j => vecIdx (b0Group.getD k.1 src0) j + vecIdx uRef j)) - τ src0 =
                    (α k • vBas ⟨0, by omega⟩ + v_r) ⊗ₜ[K_q] w₀ := by
                  rw [hadd_idx, hbg0_spec ⟨0, by omega⟩ k, huRef_eq, ← TensorProduct.add_tmul]
                simpa [add_comm] using eq_add_of_sub_eq h1
              have hwKR_iff := (hsmallU (α k • vBas ⟨0, by omega⟩ + v_r) (hvr_sum0 k)).2.2 m
              let zk0 := τ.symm (τ src0 + ((βm * α k) • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m)
              have hnd_f : (((c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)).filter
                  (fun zk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx (b0Group.getD k.1 src0) j + vecIdx uRef j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
                    (· == idxVec (fun j => vecIdx zk j + vecIdx zRef j)))).Nodup := by
                rw [hz0_pt]; exact (hwz0_nd.filter _).filter _
              have hiff : ∀ z : Fin n, z ∈ ((c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)).filter
                  (fun zk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx (b0Group.getD k.1 src0) j + vecIdx uRef j)) thresh).filter
                    fun z => z != src0 && am.any (· == z)).any (· == idxVec (fun j => vecIdx zk j + vecIdx zRef j))) ↔ z = zk0 := fun z => by
                rw [List.mem_filter, List.any_eq_true]
                constructor
                · rintro ⟨hz, ⟨y, hy, hyeq⟩⟩
                  rw [hz0_pt] at hz; rw [beq_iff_eq.1 hyeq, hsum_pt] at hy
                  obtain ⟨d, _, hdz⟩ := (hwz0_iff z).1 hz
                  obtain ⟨t, _, hty⟩ := (hwKR_iff _).1 hy
                  rw [hadd_idx, hdz, hzRef_eq, ← TensorProduct.add_tmul] at hty
                  have heq := htmul_eq m _ _ hty
                  have hdiff : (d - t * α k) • vBas ⟨0, by omega⟩ + (βm - t) • v_r = 0 := by
                    have h' := heq
                    rw [smul_add, smul_smul] at h'
                    rw [sub_smul, sub_smul]
                    have := sub_eq_zero.2 h'
                    abel_nf at this ⊢
                    exact this
                  obtain ⟨h1, h2⟩ := hlin2 _ _ hdiff
                  have hd_eq : d = βm * α k := by rw [sub_eq_zero.1 h1, (sub_eq_zero.1 h2).symm]
                  have hzk : τ z - τ src0 = ((βm * α k) • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m := by
                    rw [hdz, hd_eq]
                  exact τ.injective (by
                    rw [Equiv.apply_symm_apply]
                    simpa [add_comm] using eq_add_of_sub_eq hzk)
                · rintro rfl
                  refine ⟨by rw [hz0_pt]; exact (hwz0_iff zk0).2 ⟨βm * α k, mul_ne_zero hβm (hα_nz k), by simp [zk0, K_q, w₀]⟩,
                    ⟨_, by rw [hsum_pt]; exact (hwKR_iff _).2 ⟨βm, hβm, by
                      rw [hadd_idx, hzRef_eq]; simp [zk0, K_q, w₀, smul_add, smul_smul, TensorProduct.add_tmul]⟩, beq_self_eq_true _⟩⟩
              cases hfl : ((c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)).filter
                  (fun zk => ((c2SmallOrbitUnion n orb3 src0 (idxVec (fun j => vecIdx (b0Group.getD k.1 src0) j + vecIdx uRef j)) thresh).filter fun z => z != src0 && am.any (· == z)).any
                    (· == idxVec (fun j => vecIdx zk j + vecIdx zRef j))) with
              | nil => exact absurd ((hiff zk0).2 rfl) (by rw [hfl]; simp)
              | cons a rest =>
                have ha : a = zk0 := (hiff a).1 (by rw [hfl]; simp); subst ha
                cases rest with
                | nil => rfl
                | cons b _ => exfalso; have hb : b = zk0 := (hiff b).1 (by rw [hfl]; simp); rw [hfl, hb] at hnd_f; simp at hnd_f
          conv_lhs => arg 2; rw [hb0_eq]
          have hmapM : ∀ l : List (Fin dQ), ((l.map fun k => b0Group.getD k.1 src0).mapM fun u0k =>
              if u0k == u0 then some z0
              else
                let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && am.any (· == z)
                let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0k k + vecIdx uRef k)) thresh).filter
                  fun z => z != src0 && am.any (· == z)
                match wz0.filter fun zk => wKR.any (· == idxVec (fun k => vecIdx zk k + vecIdx zRef k)) with
                | [zk] => some zk | _ => none) =
              some (l.map fun k => τ.symm (τ src0 + ((βm * α k) • vBas ⟨0, by omega⟩) ⊗ₜ[K_q] wBas m)) := fun l => by
            induction l with
            | nil => rfl
            | cons k ks ih => simp only [List.map_cons, List.mapM_cons, hstep k, Option.bind_some, ih, Option.pure_def, Option.map_some]; simp
          exact hmapM (List.finRange dQ)
        -- 3. For every `i : Fin a₀` (`i ≠ 0`), the 3-way fallback returns exact `((βm * α k) • vBas i) ⊗ w_m`!
        let alignFromAnchor (anchor zAnchor : Fin n) (targetGroup : List (Fin n)) : Option (List (Fin n)) :=
          let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z => z != src0 && am.any (· == z)
          if !(isOrthR0 targetGroup anchor) then none
          else targetGroup.mapM fun utk =>
            let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx utk k + vecIdx anchor k)) thresh).filter
              fun z => z != src0 && am.any (· == z)
            match wt.filter fun ztk => wTR.any (· == idxVec (fun k => vecIdx ztk k + vecIdx zAnchor k)) with
            | [ztk] => some ztk | _ => none
        let mkLineGroup (u : Fin n) : List (Fin n) :=
          (c2ExtractBasisZMod p e
            (((c2SmallOrbitUnion n orb3 src0 u thresh).filter fun z =>
              z != src0 && (basisSpaces.getD 0 []).any (· == z)).map vecIdx)).map idxVec
        have hstep_i : ∀ i : Fin a₀,
            (if i.1 == 0 then some z0GroupExp
             else
               let biGroup := basisGroups0.getD i.1 []
               match alignFromAnchor u0 z0 biGroup, alignFromAnchor uRef zRef biGroup with
               | some res, _ => some res
               | _, some res => some res
               | none, none => r0.findSome? fun uMid =>
                   if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                     let mGrp := mkLineGroup uMid
                     if mGrp.length != dQ then none
                     else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                       alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                   else none) =
            some ((List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * α k) • vBas i) ⊗ₜ[K_q] wBas m)) := fun i => by
          by_cases hi0 : i.1 = 0
          · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0; simp [hi0, hieq, z0GroupExp]
          · simp only [beq_eq_false_iff_ne.2 hi0, Bool.false_eq_true, ↓reduceIte]
            set biGroup := basisGroups0.getD i.1 []
            have ha1 := (halign_anchor m βm hβm u0 z0 biGroup (vBas ⟨0, by omega⟩) (vBas i) α
              (hvBas_SA _) (hvBas_SA i) hα_nz heF0_one (by simp [hu0_eq]) hz0_eq (hbg0_sub i) (hbg0_spec i)).1
            have ha2 := (halign_anchor m βm hβm uRef zRef biGroup v_r (vBas i) α
              hvr_SA (hvBas_SA i) hα_nz heF0_one huRef_eq hzRef_eq (hbg0_sub i) (hbg0_spec i)).1
            cases h1 : alignFromAnchor u0 z0 biGroup with
            | some res => exact congrArg some (ha1 res h1)
            | none =>
              cases h2 : alignFromAnchor uRef zRef biGroup with
              | some res => exact congrArg some (ha2 res h2)
              | none =>
                -- Two-part proof of `r0.findSome?`:
                -- (A) Any `uMid` chosen by `findSome?` yields `some` matching exact `((βm * α k) • vBas i) ⊗ wBas m`;
                -- (B) The witness `uMid_w` from `hex_orth2 (vBas 0) (vBas i)` guarantees `findSome?` is NOT `none`!
                have hmid_build : ∀ uMid : Fin n, uMid ∈ r0 →
                    (!(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid) = true →
                    ∃ (v_m : A) (γm : Fin dQ → K_Q),
                      v_m ∈ SA ∧ τ uMid - τ src0 = v_m ⊗ₜ[K_q] w₀ ∧ (∀ c : K_Q, v_m ≠ c • vBas ⟨0, by omega⟩) ∧
                      (mkLineGroup uMid).length = dQ ∧ (mkLineGroup uMid).getD 0 src0 = uMid ∧
                      (∀ k, γm k ≠ 0) ∧ γm ⟨0, by omega⟩ = 1 ∧
                      ∀ k : Fin dQ, τ ((mkLineGroup uMid).getD k.1 src0) - τ src0 = (γm k • v_m) ⊗ₜ[K_q] w₀ := by
                  intro uMid hum_r0 hgd
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
                  obtain ⟨v_m, hvm_SA, hum_eq⟩ := (hr0_mem uMid).1 hum_r0
                  have hvm_nz : v_m ≠ 0 := fun h0 => hSA_zero (h0 ▸ hvm_SA)
                  have hum_pt : uMid = τ.symm (τ src0 + v_m ⊗ₜ[K_q] w₀) := τ.injective (by simp [K_q, w₀, eq_add_of_sub_eq' hum_eq])
                  have hvm_not0 : ∀ c : K_Q, v_m ≠ c • vBas ⟨0, by omega⟩ := fun c hc => by
                    have hc_nz : c ≠ 0 := fun h0 => hvm_nz (by rw [hc, h0, zero_smul])
                    have hin : uMid ∈ w0Line := by
                      have h1 := ((hsmallU (vBas ⟨0, by omega⟩) (hvBas_SA _)).2.2 ⟨0, by omega⟩ uMid).2 ⟨c, hc_nz, by rw [hum_eq, hc]⟩
                      rw [show w0Line = c2SmallOrbitUnion n orb3 src0 u0 thresh from rfl, hu0_eq]
                      exact (List.mem_filter.1 h1).1
                    have hany : w0Line.any (· == uMid) = true := List.any_eq_true.2 ⟨uMid, hin, beq_self_eq_true _⟩
                    rw [hany] at hgd; exact Bool.false_ne_true hgd.1.1.symm
                  let fltM := (c2SmallOrbitUnion n orb3 src0 uMid thresh).filter fun z =>
                    z != src0 && (basisSpaces.getD 0 []).any (· == z)
                  obtain ⟨_, hhead_m, hflt_m_iff⟩ := hsmallU v_m hvm_SA
                  have hfltM_head : fltM.head? = some uMid := by
                    have h1 : uMid ∈ c2SmallOrbitUnion n orb3 src0 uMid thresh := List.mem_of_head? (hum_pt ▸ hhead_m)
                    have hne0 : uMid ≠ src0 := fun h0 => hvm_nz (htmul_eq ⟨0, by omega⟩ _ _ (by rw [← hum_eq, h0, sub_self, TensorProduct.zero_tmul]))
                    have hin0 : uMid ∈ basisSpaces.getD 0 [] := (hbs_mem ⟨0, by omega⟩ uMid).2 ⟨v_m, hum_eq⟩
                    have hpred : (uMid != src0 && (basisSpaces[0]?.getD []).any (· == uMid)) = true := by
                      simp only [List.getD_eq_getElem?_getD, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]; exact ⟨hne0, uMid, hin0, rfl⟩
                    cases hsu : c2SmallOrbitUnion n orb3 src0 uMid thresh with
                    | nil => rw [hsu] at h1; cases h1
                    | cons hd tl =>
                      have hdeq : hd = uMid := Option.some.inj (by have := hum_pt ▸ hhead_m; rw [hsu] at this; exact this)
                      subst hd
                      simp [fltM, hsu, hpred, List.getD_eq_getElem?_getD]
                  let lineM : K_Q →ₗ[ZMod p] (Fin e → ZMod p) :=
                    { toFun := fun c => eV ((c • v_m) ⊗ₜ[K_q] w₀)
                      map_add' := fun c₁ c₂ => by rw [add_smul, TensorProduct.add_tmul, map_add]
                      map_smul' := fun r c => by
                        have h1 : r • c = algebraMap (ZMod p) K_Q r * c := Algebra.smul_def r c
                        rw [h1, mul_smul, ← TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul K_Q r,
                          map_smul, RingHom.id_apply] }
                  have hlineM_inj : Function.Injective lineM := fun c₁ c₂ h => sub_eq_zero.1 (by
                    by_contra hne; exact c2_tmul_ne_zero (smul_ne_zero hne hvm_nz) (hw_nz ⟨0, by omega⟩)
                      (by rw [sub_smul, TensorProduct.sub_tmul, eV.injective h, sub_self]))
                  have hfltM_span : Submodule.span (ZMod p) {v | v ∈ fltM.map vecIdx} = LinearMap.range lineM := by
                    refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (by
                      rintro _ ⟨c, rfl⟩
                      by_cases hc0 : c = 0
                      · rw [hc0, map_zero]; exact Submodule.zero_mem _
                      · refine Submodule.subset_span (List.mem_map.2 ⟨τ.symm (τ src0 + (c • v_m) ⊗ₜ[K_q] w₀), ?_, ?_⟩)
                        · change _ ∈ (c2SmallOrbitUnion n orb3 src0 uMid thresh).filter _
                          rw [hum_pt]; exact (hflt_m_iff ⟨0, by omega⟩ _).2 ⟨c, hc0, by simp [K_q, w₀]⟩
                        · dsimp only [lineM]
                          simp only [LinearMap.coe_mk, AddHom.coe_mk]
                          simp only [hvec, Equiv.apply_symm_apply, add_sub_cancel_left])
                    rcases List.mem_map.1 hv with ⟨y, hy, rfl⟩
                    change y ∈ (c2SmallOrbitUnion n orb3 src0 uMid thresh).filter _ at hy; rw [hum_pt] at hy
                    obtain ⟨c, _, hc⟩ := (hflt_m_iff ⟨0, by omega⟩ y).1 hy
                    exact ⟨c, by simp [lineM, hvec, hc, K_q, w₀]⟩
                  obtain ⟨hbM_sub, _, _, hbM_len_raw, hbM_head_fn⟩ := c2ExtractBasisZMod_spec (fltM.map vecIdx)
                  have hmGrp_len : (mkLineGroup uMid).length = dQ := by
                    simp only [mkLineGroup, List.length_map]
                    rw [hbM_len_raw, hfltM_span, LinearMap.finrank_range_of_inj hlineM_inj, c2_finrank_zmod_galoisField hdQ]
                  have hvm_vec_nz : vecIdx uMid ≠ 0 := fun h0 => hvm_nz (htmul_eq ⟨0, by omega⟩ v_m 0 (by
                    rw [TensorProduct.zero_tmul]
                    exact eV.injective (by
                      have h1 : v_m ⊗ₜ[K_q] w₀ = τ uMid - τ src0 := hum_eq.symm
                      rw [h1, ← hvec uMid, h0, map_zero])))
                  have hmGrp_head : (mkLineGroup uMid).getD 0 src0 = uMid := by
                    cases hfl : fltM with
                    | nil => rw [hfl] at hfltM_head; cases hfltM_head
                    | cons x xs =>
                      have hx : x = uMid := by
                        have h' := hfltM_head
                        rw [hfl] at h'
                        simpa using h'
                      subst x
                      have hh := hbM_head_fn (vecIdx uMid) (xs.map vecIdx) (by simp [hfl]) hvm_vec_nz
                      cases hB : c2ExtractBasisZMod p e (fltM.map vecIdx) with
                      | nil => rw [hB] at hh; cases hh
                      | cons b0 bs =>
                        rw [hB] at hh
                        have hb0 : b0 = vecIdx uMid := Option.some.inj hh
                        subst b0
                        simp only [mkLineGroup]
                        rw [hB]
                        simp only [List.map_cons, List.getD_cons_zero]
                        rw [hidx, hvec, LinearEquiv.symm_apply_apply, add_sub_cancel, Equiv.symm_apply_apply]
                  have hγ_ex : ∀ k : Fin dQ, ∃ c : K_Q, c ≠ 0 ∧
                      τ ((mkLineGroup uMid).getD k.1 src0) - τ src0 = (c • v_m) ⊗ₜ[K_q] w₀ := fun k => by
                    have hk_lt : k.1 < (c2ExtractBasisZMod p e (fltM.map vecIdx)).length := by
                      have h1 : k.1 < (mkLineGroup uMid).length := by rw [hmGrp_len]; exact k.2
                      simpa only [mkLineGroup, List.length_map] using h1
                    have hmem := hbM_sub _ (List.getElem_mem hk_lt)
                    rcases List.mem_map.1 hmem with ⟨y, hy, hy_eq⟩
                    change y ∈ (c2SmallOrbitUnion n orb3 src0 uMid thresh).filter _ at hy; rw [hum_pt] at hy
                    obtain ⟨c, hc0, hcy⟩ := (hflt_m_iff ⟨0, by omega⟩ y).1 hy
                    refine ⟨c, hc0, ?_⟩
                    rw [List.getD_eq_getElem _ _ (by simpa only [mkLineGroup, List.length_map] using hk_lt), List.getElem_map, ← hy_eq, hidx, hvec]
                    simpa [Equiv.apply_symm_apply] using hcy
                  let γm : Fin dQ → K_Q := fun k => if k.1 = 0 then 1 else (hγ_ex k).choose
                  refine ⟨v_m, γm, hvm_SA, hum_eq, hvm_not0, hmGrp_len, hmGrp_head,
                    fun k => by dsimp only [γm]; split_ifs; exact one_ne_zero; exact (hγ_ex k).choose_spec.1,
                    by dsimp only [γm]; simp, fun k => by
                      dsimp only [γm]; split_ifs with hk0
                      · rw [hk0, hmGrp_head, one_smul]; exact hum_eq
                      · exact (hγ_ex k).choose_spec.2⟩
                -- Witness from `hex_orth2 (vBas 0) (vBas i)` ensures `r0.findSome?` returns `some`!
                have hfind_ex : ∃ res, (r0.findSome? fun uMid =>
                    if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                      let mGrp := mkLineGroup uMid
                      if mGrp.length != dQ then none
                      else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                        alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                    else none) = some res := by
                  obtain ⟨vm_w, hvmw_SA, hvmw_not0, hvmw_sum0, hvmw_sumi⟩ :=
                    hex_orth2 (vBas ⟨0, by omega⟩) (hvBas_SA _) (vBas i) (hvBas_SA i)
                  let um_w := τ.symm (τ src0 + vm_w ⊗ₜ[K_q] w₀)
                  have humw_r0 : um_w ∈ r0 := (hr0_mem _).2 ⟨vm_w, hvmw_SA, by simp [um_w, K_q, w₀]⟩
                  have hgd_w : (!(w0Line.any (· == um_w)) && isOrthR0 b0Group um_w && isOrthR0 biGroup um_w) = true := by
                    simp only [Bool.and_eq_true, Bool.not_eq_true']
                    refine ⟨⟨Bool.eq_false_iff.2 fun h => ?_, List.all_eq_true.2 fun u hu => ?_⟩,
                      List.all_eq_true.2 fun u hu => ?_⟩
                    · obtain ⟨y, hy, hye⟩ := List.any_eq_true.1 h; rw [beq_iff_eq.1 hye] at hy
                      have hmem : um_w ∈ (c2SmallOrbitUnion n orb3 src0 u0 thresh).filter (fun z => z != src0 && (basisSpaces.getD 0 []).any (· == z)) :=
                        List.mem_filter.2 ⟨hy, by
                          have hne : um_w ≠ src0 := fun h0 => hSA_zero (by
                            have := congrArg (fun q => τ q - τ src0) h0; simp [um_w, K_q, w₀] at this
                            exact (htmul_eq ⟨0, by omega⟩ vm_w 0 (by rw [TensorProduct.zero_tmul]; exact this)) ▸ hvmw_SA)
                          simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq]
                          exact ⟨hne, um_w, (hbs_mem ⟨0, by omega⟩ um_w).2 ⟨vm_w, by simp [um_w, K_q, w₀]⟩, rfl⟩⟩
                      rw [hu0_eq] at hmem
                      obtain ⟨c, _, hc⟩ := ((hsmallU (vBas ⟨0, by omega⟩) (hvBas_SA _)).2.2 ⟨0, by omega⟩ um_w).1 hmem
                      simp only [um_w, Equiv.apply_symm_apply, add_sub_cancel_left] at hc
                      exact hvmw_not0 c (htmul_eq ⟨0, by omega⟩ _ _ hc)
                    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
                      have hk' : k < dQ := (hbg0_sub ⟨0, by omega⟩) ▸ hk
                      refine List.any_eq_true.2 ⟨_, (hr0_mem _).2 ⟨α ⟨k, hk'⟩ • vBas ⟨0, by omega⟩ + vm_w, hvmw_sum0 _ (hα_nz _), ?_⟩, beq_self_eq_true _⟩
                      rw [hadd_idx, ← List.getD_eq_getElem _ src0 hk, hbg0_spec ⟨0, by omega⟩ ⟨k, hk'⟩]; simp [um_w, α, K_q, w₀, TensorProduct.add_tmul]
                    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hu
                      have hk' : k < dQ := (hbg0_sub i) ▸ hk
                      refine List.any_eq_true.2 ⟨_, (hr0_mem _).2 ⟨α ⟨k, hk'⟩ • vBas i + vm_w, hvmw_sumi _ (hα_nz _), ?_⟩, beq_self_eq_true _⟩
                      rw [hadd_idx, ← List.getD_eq_getElem _ src0 hk, hbg0_spec i ⟨k, hk'⟩]; simp [um_w, α, K_q, w₀, TensorProduct.add_tmul]
                  obtain ⟨vm', γm', hvm'_SA, humw_eq, _, hmGrp_len, _, hγm'_nz, hγm'_0, hγm'_spec⟩ := hmid_build um_w humw_r0 hgd_w
                  have hvm'_eq : vm' = vm_w := htmul_eq ⟨0, by omega⟩ _ _ (by simpa [um_w] using humw_eq.symm)
                  subst hvm'_eq
                  -- Check `alignFromAnchor u0 z0 (mkLineGroup um_w)` succeeds (`γm' k • vm' + vBas 0 ∈ SA` because `SA` is `K_Q^×`-closed?
                  -- Wait: `γm' k • vm' + vBas 0 = γm' k • ((γm' k)⁻¹ • vBas 0 + vm')`! And `c • vBas 0 + vm' ∈ SA` for ALL `c ≠ 0`!
                  -- Wait: we only need `hSA_smul` (already true for all 4 types) — let's prove it directly if `c • v ∈ SA` is passed, OR note `hsmallU` ALREADY implies `SA`? No, pass `(hSA_smul : ∀ c : K_Q, c ≠ 0 → ∀ v ∈ SA, c • v ∈ SA)`!)
                  --Wait: we can pass `hSA_smul` as a clean 1-line hypothesis to `c2AlignSlicesFQ_complete`!
                  have hstep1_SA : ∀ k : Fin dQ, γm' k • vm' + vBas ⟨0, by omega⟩ ∈ SA := fun k => by
                    have h1 := hvmw_sum0 (γm' k)⁻¹ (inv_ne_zero (hγm'_nz k))
                    have h2 : γm' k • ((γm' k)⁻¹ • vBas ⟨0, by omega⟩ + vm') = γm' k • vm' + vBas ⟨0, by omega⟩ := by
                      rw [smul_add, smul_smul, mul_inv_cancel₀ (hγm'_nz k), one_smul, add_comm]
                    rw [← h2]; exact hSA_smul (γm' k) (hγm'_nz k) _ h1
                  have hal1 := (halign_anchor m βm hβm u0 z0 (mkLineGroup um_w) (vBas ⟨0, by omega⟩) vm' γm'
                    (hvBas_SA _) hvm'_SA hγm'_nz hγm'_0 (by simp [hu0_eq]) hz0_eq hmGrp_len hγm'_spec).2
                    (fun c hc => hvmw_not0 c⁻¹ (by
                      have hc0 : c ≠ 0 := fun h0 => hSA_zero (by rw [h0, zero_smul] at hc; exact hc ▸ hvBas_SA _)
                      have := congrArg (c⁻¹ • ·) hc.symm; rwa [inv_smul_smul₀ hc0] at this)) hstep1_SA
                  have hzM0 : (((List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * γm' k) • vm') ⊗ₜ[K_q] wBas m)).getD 0 src0) =
                      τ.symm (τ src0 + (βm • vm') ⊗ₜ[K_q] wBas m) := by
                    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_finRange]
                    simp [hγm'_0, K_q, w₀]
                  have hvm'_noti : ∀ c : K_Q, vm' ≠ c • vBas i := fun c hc => by
                    by_cases hc0 : c = 0
                    · exact hSA_zero (by rw [hc0, zero_smul] at hc; exact hc ▸ hvm'_SA)
                    · have h1 := hvmw_sumi (-c) (neg_ne_zero.2 hc0)
                      rw [hc, neg_smul, neg_add_cancel] at h1; exact hSA_zero h1
                  have hal2 := (halign_anchor m βm hβm um_w (τ.symm (τ src0 + (βm • vm') ⊗ₜ[K_q] wBas m)) biGroup vm' (vBas i) α
                    hvm'_SA (hvBas_SA i) hα_nz heF0_one humw_eq (by simp) (hbg0_sub i) (hbg0_spec i)).2
                    hvm'_noti (fun k => hvmw_sumi (α k) (hα_nz k))
                  cases hfs : r0.findSome? fun uMid =>
                      if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                        let mGrp := mkLineGroup uMid
                        if mGrp.length != dQ then none
                        else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                          alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                      else none with
                  | some res => exact ⟨res, rfl⟩
                  | none =>
                    exfalso
                    have h1 := List.findSome?_eq_none_iff.1 hfs um_w humw_r0
                    dsimp only [alignFromAnchor, am] at h1
                    simp only [hgd_w, ↓reduceIte, hmGrp_len, bne_self_eq_false, Bool.false_eq_true, hal1,
                      Option.bind_some, hzM0, hal2] at h1
                    cases h1
                obtain ⟨res, hfs_eq⟩ := hfind_ex
                rw [hfs_eq]; congr 1
                obtain ⟨uMid, hum_r0, hstep⟩ := List.exists_of_findSome?_eq_some hfs_eq
                by_cases hgd : (!(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid) = true
                · obtain ⟨v_m, γm, hvm_SA, hum_eq, _, hmGrp_len, _, hγm_nz, hγm_0, hγm_spec⟩ := hmid_build uMid hum_r0 hgd
                  simp only [hgd, ↓reduceIte, hmGrp_len, bne_self_eq_false, Bool.false_eq_true] at hstep
                  cases ha_m : alignFromAnchor u0 z0 (mkLineGroup uMid) with
                  | none => rw [ha_m] at hstep; cases hstep
                  | some zMGrp =>
                    rw [ha_m, Option.bind_some] at hstep
                    have hzM_eq := (halign_anchor m βm hβm u0 z0 (mkLineGroup uMid) (vBas ⟨0, by omega⟩) v_m γm
                      (hvBas_SA _) hvm_SA hγm_nz hγm_0 (by simp [hu0_eq]) hz0_eq hmGrp_len hγm_spec).1 zMGrp ha_m
                    have hzM0_eq : τ (zMGrp.getD 0 src0) - τ src0 = (βm • v_m) ⊗ₜ[K_q] wBas m := by
                      rw [hzM_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_finRange]
                      simp [hγm_0, K_q, w₀]
                    simp only [Option.some.injEq]
                    exact (halign_anchor m βm hβm uMid (zMGrp.getD 0 src0) biGroup v_m (vBas i) α
                      hvm_SA (hvBas_SA i) hα_nz heF0_one hum_eq hzM0_eq (hbg0_sub i) (hbg0_spec i)).1 res hstep
                · simp [hgd] at hstep
        -- Assemble `alignSlice m`!
        let grpM := (List.finRange a₀).map fun i => (List.finRange dQ).map fun k =>
          τ.symm (τ src0 + ((βm * α k) • vBas i) ⊗ₜ[K_q] wBas m)
        refine ⟨βm, grpM, fun h => absurd h hm0, hβm, rfl, ?_⟩
        simp only [beq_eq_false_iff_ne.2 hm0, Bool.false_eq_true, ↓reduceIte]
        rw [hh, Option.bind_some, hortho_eq, Option.bind_some, hz0Group_eq, Option.bind_some]
        have hmapM_a0 : ∀ l : List (Fin a₀),
            (l.mapM fun i =>
              if i.1 == 0 then some z0GroupExp
              else
                let biGroup := basisGroups0.getD i.1 []
                match alignFromAnchor u0 z0 biGroup, alignFromAnchor uRef zRef biGroup with
                | some res, _ => some res
                | _, some res => some res
                | none, none => r0.findSome? fun uMid =>
                    if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                      let mGrp := mkLineGroup uMid
                      if mGrp.length != dQ then none
                      else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                        alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                    else none) =
            some (l.map fun i => (List.finRange dQ).map fun k => τ.symm (τ src0 + ((βm * α k) • vBas i) ⊗ₜ[K_q] wBas m)) := fun l => by
          induction l with
          | nil => rfl
          | cons i is ih => simp only [List.mapM_cons, hstep_i i, Option.bind_some, ih, Option.pure_def, Option.map_some, List.map_cons]; simp
        exact hmapM_a0 (List.finRange a₀)
  -- Collect `β : Fin b → K_Q` and `groupsAll` across all `m : Fin b`!
  let β : Fin b → K_Q := fun m => (hslice_ex m).choose
  let grpOf : Fin b → List (List (Fin n)) := fun m => (hslice_ex m).choose_spec.choose
  have hβ0 : β ⟨0, by omega⟩ = 1 := (hslice_ex ⟨0, by omega⟩).choose_spec.choose_spec.1 rfl
  have hβ_nz : ∀ m : Fin b, β m ≠ 0 := fun m => (hslice_ex m).choose_spec.choose_spec.2.1
  have hgrp_eq : ∀ m : Fin b, grpOf m = (List.finRange a₀).map (fun i => (List.finRange dQ).map fun k =>
      τ.symm (τ src0 + ((β m * α k) • vBas i) ⊗ₜ[K_q] wBas m)) := fun m => (hslice_ex m).choose_spec.choose_spec.2.2.1
  have halign_m : ∀ m : Fin b, _ = some (grpOf m) := fun m => (hslice_ex m).choose_spec.choose_spec.2.2.2
  let groupsAll : List (List (List (Fin n))) := (List.finRange b).map grpOf
  let flatBasis : List (Fin e → ZMod p) := (groupsAll.flatMap fun g => g.flatMap id).map vecIdx
  -- Exact indexing of `flatBasis`: index `m * (a₀ * dQ) + i * dQ + k` is `eV (((β m * α k) • vBas i) ⊗ wBas m)`!
  have hflat_len : flatBasis.length = a₀ * dQ * b := by
    have hinner : ∀ m : Fin b, ((grpOf m).flatMap id).length = a₀ * dQ := fun m => by
      rw [hgrp_eq m]
      have haux : ∀ l : List (Fin a₀), ((l.map fun i => (List.finRange dQ).map fun k =>
          τ.symm (τ src0 + ((β m * α k) • vBas i) ⊗ₜ[K_q] wBas m)).flatMap id).length = l.length * dQ := fun l => by
        induction l with
        | nil => simp
        | cons i is ih =>
          rw [List.map_cons, List.flatMap_cons, List.length_append, ih, id_eq, List.length_map, List.length_finRange]
          rw [List.length_cons]
          ring
      simpa [List.length_finRange] using haux (List.finRange a₀)
    have houter : ∀ l : List (Fin b), (l.flatMap fun m => (grpOf m).flatMap id).length = l.length * (a₀ * dQ) := fun l => by
      induction l with
      | nil => simp
      | cons m ms ih =>
        rw [List.flatMap_cons, List.length_append, ih, hinner m]
        simp
        ring
    simp only [flatBasis, groupsAll, List.length_map, List.flatMap_map]
    rw [houter (List.finRange b), List.length_finRange, mul_comm]
  have hflat_get : ∀ (m : Fin b) (i : Fin a₀) (k : Fin dQ),
      flatBasis.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 =
        eV (((β m * α k) • vBas i) ⊗ₜ[K_q] wBas m) := fun m i k => by
    have hidx_lt : m.1 * (a₀ * dQ) + i.1 * dQ + k.1 < flatBasis.length := by
      rw [hflat_len]
      have h1 : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
      nlinarith [m.2]
    rw [List.getD_eq_getElem _ _ hidx_lt]
    have hinner_len : ∀ m' : Fin b, ((grpOf m').flatMap id).length = a₀ * dQ := fun m' => by
      rw [hgrp_eq m']
      have haux : ∀ l : List (Fin a₀), ((l.map fun i => (List.finRange dQ).map fun k =>
          τ.symm (τ src0 + ((β m' * α k) • vBas i) ⊗ₜ[K_q] wBas m')).flatMap id).length = l.length * dQ := fun l => by
        induction l with
        | nil => simp
        | cons i is ih =>
          rw [List.map_cons, List.flatMap_cons, List.length_append, ih, id_eq, List.length_map, List.length_finRange]
          rw [List.length_cons]
          ring
      simpa [List.length_finRange] using haux (List.finRange a₀)
    have hflat_get_pt : ∀ (l : List (Fin b)) (idx : ℕ) (hidx : idx < l.length * (a₀ * dQ)),
        (l.flatMap fun m' => (grpOf m').flatMap id)[idx]'(by
          have : ∀ l' : List (Fin b), (l'.flatMap fun m' => (grpOf m').flatMap id).length = l'.length * (a₀ * dQ) := fun l' => by
            induction l' with
            | nil => simp
            | cons x xs ih =>
              rw [List.flatMap_cons, List.length_append, ih, hinner_len x]
              simp
              ring
          rw [this]; exact hidx) =
          let m' := l[idx / (a₀ * dQ)]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
          let rem := idx % (a₀ * dQ)
          τ.symm (τ src0 + ((β m' * α ⟨rem % dQ, Nat.mod_lt _ (by omega)⟩) •
            vBas ⟨rem / dQ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (by nlinarith))⟩) ⊗ₜ[K_q] wBas m') := fun l => by
      induction l with
      | nil => intro _ h; simp at h
      | cons x xs ih =>
        intro idx hidx; simp only [List.flatMap_cons]
        by_cases hl : idx < a₀ * dQ
        · rw [List.getElem_append_left (by rw [hinner_len x]; exact hl)]
          have hdiv0 : idx / (a₀ * dQ) = 0 := Nat.div_eq_of_lt hl
          have hmod0 : idx % (a₀ * dQ) = idx := Nat.mod_eq_of_lt hl
          simp only [hdiv0, List.getElem_cons_zero, hmod0]
          have haux2 : ∀ (la : List (Fin a₀)) (j : ℕ) (hj : j < la.length * dQ),
              ((la.map fun i' => (List.finRange dQ).map fun k' =>
                τ.symm (τ src0 + ((β x * α k') • vBas i') ⊗ₜ[K_q] wBas x)).flatMap id)[j]'(by
                have : ∀ l' : List (Fin a₀), ((l'.map fun i' => (List.finRange dQ).map fun k' =>
                    τ.symm (τ src0 + ((β x * α k') • vBas i') ⊗ₜ[K_q] wBas x)).flatMap id).length = l'.length * dQ := fun l' => by
                  induction l' with
                  | nil => simp
                  | cons i' is' ih' =>
                    rw [List.map_cons, List.flatMap_cons, List.length_append, ih', id_eq, List.length_map, List.length_finRange]
                    rw [List.length_cons]
                    ring
                rw [this]; exact hj) =
                τ.symm (τ src0 + ((β x * α ⟨j % dQ, Nat.mod_lt _ (by omega)⟩) •
                  vBas (la[j / dQ]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])))) ⊗ₜ[K_q] wBas x) := fun la => by
            induction la with
            | nil => intro _ h; simp at h
            | cons a' as' ih2 =>
              intro j hj; simp only [List.map_cons, List.flatMap_cons, id_eq]
              by_cases hjd : j < dQ
              · rw [List.getElem_append_left (by simp [hjd]), List.getElem_map, List.getElem_finRange]
                simp [Nat.div_eq_of_lt hjd, Nat.mod_eq_of_lt hjd]
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange]
                rw [ih2 (j - dQ) (by simp only [List.length_cons, Nat.succ_mul] at hj; omega)]
                have hm' : (j - dQ) % dQ = j % dQ := by conv_rhs => rw [show j = (j - dQ) + dQ by omega]; rw [Nat.add_mod_right]
                have hd' : j / dQ = (j - dQ) / dQ + 1 := by conv_lhs => rw [show j = (j - dQ) + dQ by omega]; rw [Nat.add_div_right _ (by omega)]
                simp [hm', hd']
          have h1 := haux2 (List.finRange a₀) idx (by simp [hl])
          simpa [hgrp_eq x] using h1
        · rw [List.getElem_append_right (by rw [hinner_len x]; omega)]
          simp only [hinner_len x]
          rw [ih (idx - a₀ * dQ) (by simp only [List.length_cons, Nat.succ_mul] at hidx; omega)]
          have hm' : (idx - a₀ * dQ) % (a₀ * dQ) = idx % (a₀ * dQ) := by
            conv_rhs => rw [show idx = (idx - a₀ * dQ) + a₀ * dQ by omega]; rw [Nat.add_mod_right]
          have hd' : idx / (a₀ * dQ) = (idx - a₀ * dQ) / (a₀ * dQ) + 1 := by
            conv_lhs => rw [show idx = (idx - a₀ * dQ) + a₀ * dQ by omega]; rw [Nat.add_div_right _ (by nlinarith)]
          simp [hm', hd']
    have hidx_pos : 0 < a₀ * dQ := by nlinarith
    have hrem : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
    have hdiv1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) / (a₀ * dQ) = m.1 := by
      rw [add_assoc, Nat.mul_comm m.1 (a₀ * dQ), Nat.mul_add_div hidx_pos, Nat.div_eq_of_lt hrem, add_zero]
    have hmod1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) % (a₀ * dQ) = i.1 * dQ + k.1 := by
      rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
    have hdiv2 : (i.1 * dQ + k.1) / dQ = i.1 := by rw [add_comm (i.1 * dQ) k.1, Nat.add_mul_div_right k.1 i.1 (by omega), Nat.div_eq_of_lt k.2, zero_add]
    have hmod2 : (i.1 * dQ + k.1) % dQ = k.1 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
    have h1 := hflat_get_pt (List.finRange b) (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) (by
      rw [List.length_finRange]
      rw [show b * (a₀ * dQ) = flatBasis.length by rw [hflat_len]; ring]
      exact hidx_lt)
    simp only [flatBasis, groupsAll, List.getElem_map, List.flatMap_map]
    rw [h1]; simp [hvec, hdiv1, hmod1, hdiv2, hmod2]
  -- `flatBasis` is a `ZMod p`-basis of `Fin e → ZMod p`!
  have hflat_lin : ∀ cs : Fin flatBasis.length → ZMod p,
      (fun col => ∑ idx : Fin flatBasis.length, cs idx * (flatBasis.getD idx.1 0) col) = 0 → cs = 0 := by
    intro cs h0
    let eTrip : (Fin b × Fin a₀ × Fin dQ) ≃ Fin flatBasis.length :=
      { toFun := fun ⟨m, i, k⟩ => ⟨m.1 * (a₀ * dQ) + i.1 * dQ + k.1, by
          rw [hflat_len]
          have h1 : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
          have h2 : 0 < a₀ * dQ := by nlinarith [ha0, hdQ]
          nlinarith [m.2, h1, h2]⟩
        invFun := fun idx =>
          have h1 : idx.1 < b * (a₀ * dQ) := by rw [mul_comm, ← hflat_len]; exact idx.2
          (⟨idx.1 / (a₀ * dQ), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
           ⟨(idx.1 % (a₀ * dQ)) / dQ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (by nlinarith))⟩,
           ⟨(idx.1 % (a₀ * dQ)) % dQ, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨m, i, k⟩ => by
          have hrem : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
          have hd1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) / (a₀ * dQ) = m.1 := by rw [add_assoc, Nat.mul_comm m.1 (a₀ * dQ), Nat.mul_add_div (by nlinarith [ha0, hdQ]), Nat.div_eq_of_lt hrem, add_zero]
          have hm1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) % (a₀ * dQ) = i.1 * dQ + k.1 := by rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
          refine Prod.ext (Fin.ext hd1) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · dsimp only
            rw [hm1, add_comm (i.1 * dQ) k.1, Nat.add_mul_div_right k.1 i.1 (by omega), Nat.div_eq_of_lt k.2, zero_add]
          · dsimp only
            rw [hm1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
        right_inv := fun idx => Fin.ext (by
          have h1 := Nat.div_add_mod idx.1 (a₀ * dQ)
          have h2 := Nat.div_add_mod (idx.1 % (a₀ * dQ)) dQ
          linarith) }
    have hten0 : (∑ m : Fin b, (∑ i : Fin a₀, (∑ k : Fin dQ, cs (eTrip (m, i, k)) • (β m * α k)) • vBas i) ⊗ₜ[K_q] wBas m) = 0 := by
      apply eV.injective; rw [map_zero, ← h0]
      rw [map_sum]
      have hm_eq : ∀ m : Fin b, eV ((∑ i : Fin a₀, (∑ k : Fin dQ, cs (eTrip (m, i, k)) • (β m * α k)) • vBas i) ⊗ₜ[K_q] wBas m) =
          ∑ i : Fin a₀, ∑ k : Fin dQ, cs (eTrip (m, i, k)) • flatBasis.getD (eTrip (m, i, k)).1 0 := fun m => by
        rw [TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_smul, TensorProduct.sum_tmul, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsm : (cs (eTrip (m, i, k)) • (β m * α k)) • vBas i = cs (eTrip (m, i, k)) • ((β m * α k) • vBas i) := by
          exact smul_assoc _ _ _
        have hidx : (eTrip (m, i, k)).1 = m.1 * (a₀ * dQ) + i.1 * dQ + k.1 := rfl
        rw [hsm, ← TensorProduct.smul_tmul', map_smul, hidx, hflat_get m i k]
      simp_rw [hm_eq]
      funext col; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Equiv.sum_comp eTrip]
      simp_rw [Fintype.sum_prod_type]
    have hcoeff0 : (fun m : Fin b => ∑ i : Fin a₀, (∑ k : Fin dQ, cs (eTrip (m, i, k)) • (β m * α k)) • vBas i) = 0 := by
      apply c2_tensor_sum_unique hwBas_ind (u₂ := 0)
      rw [hten0]
      exact (Finset.sum_eq_zero fun m _ => TensorProduct.zero_tmul _ _).symm
    funext idx
    obtain ⟨⟨m, i, k⟩, rfl⟩ := eTrip.surjective idx
    have hi0 := (Fintype.linearIndependent_iff.1 hvBas_ind) _ (congrFun hcoeff0 m) i
    have hβ_sum : β m * (∑ k' : Fin dQ, cs (eTrip (m, i, k')) • α k') = 0 := by
      rw [Finset.mul_sum]; convert hi0 using 1; exact Finset.sum_congr rfl fun k' _ => by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
    have hα0 := (mul_eq_zero.1 hβ_sum).resolve_left (hβ_nz m)
    exact (Fintype.linearIndependent_iff.1 hα_ind) _ hα0 k
  have hflat_ind : LinearIndependent (ZMod p) (fun idx : Fin flatBasis.length => flatBasis[idx.1]'idx.2) := by
    rw [Fintype.linearIndependent_iff]; intro cs hsum
    have hsum' : (fun col => ∑ idx : Fin flatBasis.length, cs idx * (flatBasis.getD idx.1 0) col) = 0 := by
      rw [← hsum]
      funext col
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro idx _
      rw [List.getD_eq_getElem _ _ idx.2]
    exact fun idx => congrFun (hflat_lin cs hsum') idx
  have hflat_rk : c2RankZMod p e flatBasis = e := by
    rw [c2RankZMod_eq_finrank_span]
    have hrng : Set.range (fun idx : Fin flatBasis.length => flatBasis[idx.1]'idx.2) = {v | v ∈ flatBasis} := by
      ext w; constructor
      · rintro ⟨idx, rfl⟩; exact List.getElem_mem idx.2
      · intro hw; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨idx, hidx⟩, rfl⟩
    have h1 := finrank_span_eq_card hflat_ind; rw [hrng, Fintype.card_fin, hflat_len, ← he_eq] at h1; exact h1
  have hflat_top : Submodule.span (ZMod p) {v | v ∈ flatBasis} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [← c2RankZMod_eq_finrank_span, hflat_rk, Module.finrank_fin_fun])
  -- Every `x : Fin n` has `c2CoordsInBasisZMod p e flatBasis (vecIdx x) = some cs` giving exact `rawTensor`!
  have hcoords_all : ∀ x : Fin n, ∃ cs : List (ZMod p), c2CoordsInBasisZMod p e flatBasis (vecIdx x) = some cs ∧
      τ x - τ src0 = ∑ i : Fin a₀, ∑ m : Fin b,
        ((eF (fun k => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0) * β m) • vBas i) ⊗ₜ[K_q] wBas m := fun x => by
    have hin : vecIdx x ∈ Submodule.span (ZMod p) (Set.range fun idx : Fin flatBasis.length => flatBasis[idx.1]'idx.2) := by
      have hrng : Set.range (fun idx : Fin flatBasis.length => flatBasis[idx.1]'idx.2) = {v | v ∈ flatBasis} := by
        ext w; constructor
        · rintro ⟨idx, rfl⟩; exact List.getElem_mem idx.2
        · intro hw; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨idx, hidx⟩, rfl⟩
      rw [hrng, hflat_top]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hin
    obtain ⟨cs0, hcs0⟩ := hin
    obtain ⟨csL, hcsL⟩ := Option.isSome_iff_exists.1 ((c2CoordsInBasisZMod_spec flatBasis hflat_lin (vecIdx x)).2
      ⟨cs0, by
        have hcs0' : (fun col => ∑ idx : Fin flatBasis.length, cs0 idx * (flatBasis.getD idx.1 0) col) = vecIdx x := by
          rw [← hcs0]
          funext col
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          apply Finset.sum_congr rfl
          intro idx _
          rw [List.getD_eq_getElem _ _ idx.2]
        exact hcs0'.symm⟩)
    obtain ⟨_, hcs_eq⟩ := (c2CoordsInBasisZMod_spec flatBasis hflat_lin (vecIdx x)).1 csL hcsL
    refine ⟨csL, hcsL, eV.injective ?_⟩
    rw [← hvec x, hcs_eq, map_sum]
    let eTrip : (Fin b × Fin a₀ × Fin dQ) ≃ Fin flatBasis.length :=
      { toFun := fun ⟨m, i, k⟩ => ⟨m.1 * (a₀ * dQ) + i.1 * dQ + k.1, by
          rw [hflat_len]
          have h1 : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
          have h2 : 0 < a₀ * dQ := by nlinarith [ha0, hdQ]
          nlinarith [m.2, h1, h2]⟩
        invFun := fun idx =>
          have h1 : idx.1 < b * (a₀ * dQ) := by rw [mul_comm, ← hflat_len]; exact idx.2
          (⟨idx.1 / (a₀ * dQ), Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
           ⟨(idx.1 % (a₀ * dQ)) / dQ, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (by nlinarith))⟩,
           ⟨(idx.1 % (a₀ * dQ)) % dQ, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨m, i, k⟩ => by
          have hrem : i.1 * dQ + k.1 < a₀ * dQ := by nlinarith [i.2, k.2]
          have hd1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) / (a₀ * dQ) = m.1 := by rw [add_assoc, Nat.mul_comm m.1 (a₀ * dQ), Nat.mul_add_div (by nlinarith [ha0, hdQ]), Nat.div_eq_of_lt hrem, add_zero]
          have hm1 : (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) % (a₀ * dQ) = i.1 * dQ + k.1 := by rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
          refine Prod.ext (Fin.ext hd1) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
          · dsimp only
            rw [hm1, add_comm (i.1 * dQ) k.1, Nat.add_mul_div_right k.1 i.1 (by omega), Nat.div_eq_of_lt k.2, zero_add]
          · dsimp only
            rw [hm1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.2]
        right_inv := fun idx => Fin.ext (by
          have h1 := Nat.div_add_mod idx.1 (a₀ * dQ)
          have h2 := Nat.div_add_mod (idx.1 % (a₀ * dQ)) dQ
          linarith) }
    have hi_eq : ∀ i : Fin a₀, eV (∑ m : Fin b, ((eF (fun k => csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0) * β m) • vBas i) ⊗ₜ[K_q] wBas m) =
        ∑ m : Fin b, ∑ k : Fin dQ, csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 •
          flatBasis.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 := fun i => by
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [heF_apply, Finset.sum_mul, Finset.sum_smul, TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsm : ((csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • α k) * β m) • vBas i =
          csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • ((β m * α k) • vBas i) := by
        have h1 : (csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • α k) * β m =
            csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • (β m * α k) := by
          calc (csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • α k) * β m
              = csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • (α k * β m) := by
                rw [Algebra.smul_def, mul_assoc, ← Algebra.smul_def]
            _ = csL.getD (m.1 * (a₀ * dQ) + i.1 * dQ + k.1) 0 • (β m * α k) := by
                rw [mul_comm (α k) (β m)]
        rw [h1]
        exact smul_assoc _ _ _
      rw [hsm, ← TensorProduct.smul_tmul', map_smul, hflat_get m i k]
    simp_rw [hi_eq]; rw [Finset.sum_comm]
    funext col; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Equiv.sum_comp eTrip]
    simp_rw [Fintype.sum_prod_type]
    rfl
  -- Assemble `c2AlignSlicesFQ = some (flatBasis, rawTensor)`!
  let rawTensor (x : Fin n) : Fin a₀ → Fin b → Fin dQ → ZMod p :=
    match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
    | none => fun _ _ _ => 0
    | some cs => fun i m j => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + j.1) 0
  refine ⟨flatBasis, rawTensor, β, ?_, hβ0, hβ_nz, fun x => ?_⟩
  · unfold c2AlignSlicesFQ; dsimp only
    rw [hbs_len, bne_self_eq_false, if_neg Bool.false_ne_true]
    have hmapIdx_eq : basisSpaces.mapIdx (fun m am => (m, am)) = (List.finRange b).map fun m => (m.1, basisSpaces.getD m.1 []) :=
      List.ext_getElem (by simp [hbs_len]) fun i hi _ => by
        rw [List.getElem_mapIdx, List.getElem_map, List.getElem_finRange]
        congr 1
        exact (List.getD_eq_getElem _ [] (by simpa using hi)).symm
    let f : ℕ × List (Fin n) → Option (List (List (Fin n))) := fun pr =>
      if pr.1 == 0 then some basisGroups0
      else
        (w0Line.filter fun z => z != src0 && pr.2.any (· == z)).head?.bind fun z0 =>
          let alignFromAnchor (anchor : Fin n) (zAnchor : Fin n) (targetGroup : List (Fin n)) : Option (List (Fin n)) :=
            let wt := (c2SmallOrbitUnion n orb3 src0 (targetGroup.getD 0 src0) thresh).filter fun z =>
              z != src0 && pr.2.any (· == z)
            if !(isOrthR0 targetGroup anchor) then none
            else targetGroup.mapM fun utk =>
              let wTR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx utk k + vecIdx anchor k)) thresh).filter
                fun z => z != src0 && pr.2.any (· == z)
              match wt.filter fun ztk => wTR.any (· == idxVec (fun k => vecIdx ztk k + vecIdx zAnchor k)) with
              | [ztk] => some ztk
              | _ => none
          let mkLineGroup (u : Fin n) : List (Fin n) :=
            (c2ExtractBasisZMod p e
              (((c2SmallOrbitUnion n orb3 src0 u thresh).filter fun z =>
                z != src0 && (basisSpaces.getD 0 []).any (· == z)).map vecIdx)).map idxVec
          let orthoRef? := r0.findSome? fun ur =>
            if w0Line.any (· == ur) || !(isOrthR0 b0Group ur) then none
            else
              let wR := (c2SmallOrbitUnion n orb3 src0 ur thresh).filter fun z => z != src0 && pr.2.any (· == z)
              let w0R := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0 k + vecIdx ur k)) thresh).filter
                fun z => z != src0 && pr.2.any (· == z)
              match wR.filter fun zr => w0R.any (· == idxVec (fun k => vecIdx z0 k + vecIdx zr k)) with
              | [zr] => some (ur, zr)
              | _ => none
          orthoRef?.bind fun (uRef, zRef) =>
            let wz0 := (c2SmallOrbitUnion n orb3 src0 z0 thresh).filter fun z => z != src0 && pr.2.any (· == z)
            let z0Group? := b0Group.mapM fun u0k =>
              if u0k == u0 then some z0
              else
                let wKR := (c2SmallOrbitUnion n orb3 src0 (idxVec (fun k => vecIdx u0k k + vecIdx uRef k)) thresh).filter
                  fun z => z != src0 && pr.2.any (· == z)
                match wz0.filter fun zk => wKR.any (· == idxVec (fun k => vecIdx zk k + vecIdx zRef k)) with
                | [zk] => some zk
                | _ => none
            z0Group?.bind fun z0Group => (List.finRange a₀).mapM fun i =>
              if i.1 == 0 then some z0Group
              else
                let biGroup := basisGroups0.getD i.1 []
                match alignFromAnchor u0 z0 biGroup, alignFromAnchor uRef zRef biGroup with
                | some res, _ => some res
                | _, some res => some res
                | none, none => r0.findSome? fun uMid =>
                    if !(w0Line.any (· == uMid)) && isOrthR0 b0Group uMid && isOrthR0 biGroup uMid then
                      let mGrp := mkLineGroup uMid
                      if mGrp.length != dQ then none
                      else (alignFromAnchor u0 z0 mGrp).bind fun zMGrp =>
                        alignFromAnchor uMid (zMGrp.getD 0 src0) biGroup
                    else none
    have hf : ∀ m : Fin b, f (m.1, basisSpaces.getD m.1 []) = some (grpOf m) := fun m => by
      dsimp only [f]
      exact halign_m m
    have haux : ∀ l : List (Fin b), ((l.map fun m => (m.1, basisSpaces.getD m.1 [])).mapM f) = some (l.map grpOf) := by
      intro l
      induction l with
      | nil => rfl
      | cons m ms ih =>
        simp only [List.map_cons, List.mapM_cons, hf m, Option.bind_some, ih, Option.pure_def, Option.map_some]; simp
    rw [hmapIdx_eq]
    split
    · rename_i hnone
      have h := haux (List.finRange b)
      simp only [f, w0Line, b0Group, u0, isOrthR0] at h
      have hcontra : some (List.map grpOf (List.finRange b)) = none := h.symm.trans hnone
      cases hcontra
    · rename_i g hsome
      have h := haux (List.finRange b)
      simp only [f, w0Line, b0Group, u0, isOrthR0] at h
      have hg : g = List.map grpOf (List.finRange b) := by
        have hsome' : some (List.map grpOf (List.finRange b)) = some g := h.symm.trans hsome
        exact (Option.some.inj hsome').symm
      subst g
      change (if flatBasis.length != a₀ * dQ * b || flatBasis.length != e || c2RankZMod p e flatBasis != e then none else _) = _
      have hcond : (flatBasis.length != a₀ * dQ * b || flatBasis.length != e || c2RankZMod p e flatBasis != e) = false := by
        rw [hflat_len]
        rw [← he_eq]
        rw [hflat_rk]
        simp only [bne_self_eq_false, Bool.or_self]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hall_some : (((List.finRange n).map fun x => c2CoordsInBasisZMod p e flatBasis (vecIdx x)).all Option.isSome) = true :=
        List.all_eq_true.2 fun o ho => by
          rcases List.mem_map.1 ho with ⟨x, -, rfl⟩
          obtain ⟨cs, hcs, _⟩ := hcoords_all x; simp [hcs]
      have hall_some_unf :
          (List.map (fun x => c2CoordsInBasisZMod p e
            (List.map vecIdx (List.flatMap (fun g => List.flatMap id g) (List.map grpOf (List.finRange b))))
            (vecIdx x)) (List.finRange n)).all Option.isSome = true := hall_some
      split
      · rename_i hbad
        rw [hall_some_unf] at hbad
        exact (Bool.false_ne_true hbad).elim
      · change some (flatBasis, rawTensor) = some (flatBasis, rawTensor)
        rfl
  · obtain ⟨cs, hcs, hxeq⟩ := hcoords_all x
    simpa [rawTensor, hcs] using hxeq

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

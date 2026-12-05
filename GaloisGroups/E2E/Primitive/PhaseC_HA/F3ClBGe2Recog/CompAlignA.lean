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

/-!
# Stage 2 Completeness Part 2: `c2AlignFQSpaceA` and `c2AlignSlicesFQ`

Proves:
1. `c2AlignFQSpaceA_complete`: greedy extension of `bPts0` to an aligned `𝔽_Q`-basis `vBas : Fin a₀ → A`
   of `A₀(0) = src0 + A ⊗ w₀` with exact coordinate extraction `coordsA`.
2. `c2AlignSlicesFQ_complete`: alignment of all `b` slices `basisSpaces = [A₀(0), …, A_{b-1}(0)]`
   to `basisGroups0` up to per-slice nonzero scalars `β : Fin b → 𝔽_Q^×` (`β 0 = 1`), yielding
   exact `𝔽_p`-basis `flatBasis` and `rawTensor`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

lemma c2_finrank_zmod_galoisField {p dQ : ℕ} [hp : Fact p.Prime] (hdQ : 1 ≤ dQ) :
    Module.finrank (ZMod p) (GaloisField p dQ) = dQ := by
  haveI : Fintype (GaloisField p dQ) := Fintype.ofFinite _
  have hcard := Module.natCard_eq_pow_finrank (K := ZMod p) (V := GaloisField p dQ)
  rw [GaloisField.card p dQ (by omega), Nat.card_eq_fintype_card, ZMod.card] at hcard
  exact (Nat.pow_right_injective hp.out.two_le hcard).symm

set_option maxHeartbeats 1000000 in
/-- Completeness of `c2AlignFQSpaceA`: recovers `a₀` aligned `𝔽_Q`-lines forming a `K_Q`-basis
`vBas : Fin a₀ → A` (`vBas i ∈ SA`, `vBas 0 = v₁`) and exact `coordsA` on `a0`. -/
lemma c2AlignFQSpaceA_complete {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hdQ : 1 ≤ dQ) (ha0 : 1 ≤ a₀) (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {τ : Fin n ≃ (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀))}
    {eV : (letI := alg; TensorProduct (GaloisField p f₀)
      (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)) ≃ₗ[ZMod p] (Fin e → ZMod p)}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    {src0 : Fin n}
    (hvec : ∀ x, vecIdx x = eV (τ x - τ src0))
    (hidx : ∀ v, idxVec v = τ.symm (τ src0 + eV.symm v))
    {orb3 : List (List (Fin 3 ↪ Fin n))} {r0 a0 : List (Fin n)} {thresh : ℕ}
    {SA : Set (Fin a₀ → GaloisField p dQ)} {w₀ : Fin b → GaloisField p f₀}
    (hSA_zero : (0 : Fin a₀ → GaloisField p dQ) ∉ SA) (hw₀ : w₀ ≠ 0)
    (ha0_mem : letI := alg; ∀ y : Fin n, y ∈ a0 ↔ ∃ u : Fin a₀ → GaloisField p dQ, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] w₀)
    (hr0_mem : letI := alg; ∀ y : Fin n, y ∈ r0 ↔ ∃ u ∈ SA, τ y - τ src0 = u ⊗ₜ[GaloisField p f₀] w₀)
    {F : C2FQFieldData p dQ} {bPts0 : List (Fin n)} {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heSmul : ∀ (c : ZMod p) x, eF (fun k => c * x k) = algebraMap (ZMod p) (GaloisField p dQ) c * eF x)
    {v₁ : Fin a₀ → GaloisField p dQ} (hv₁_SA : v₁ ∈ SA)
    (hb0_len : bPts0.length = dQ)
    (heF0_one : eF (Pi.single ⟨0, by omega⟩ 1) = 1)
    (hb0_spec : letI := alg; ∀ j : Fin dQ,
      τ (bPts0.getD j.1 src0) - τ src0 = (eF (Pi.single j 1) • v₁) ⊗ₜ[GaloisField p f₀] w₀)
    (hsmall : letI := alg; ∀ u ∈ SA,
      let su := τ.symm (τ src0 + u ⊗ₜ[GaloisField p f₀] w₀)
      let line := (src0 :: (c2SmallOrbitUnion n orb3 src0 su thresh).filter fun z => a0.any (· == z)).eraseDups
      line.Nodup ∧ line.length = p ^ dQ ∧
      ∀ y : Fin n, y ∈ line ↔ ∃ c : GaloisField p dQ, τ y - τ src0 = (c • u) ⊗ₜ[GaloisField p f₀] w₀)
    (hex_next : ∀ {r : ℕ} (_hr1 : 1 ≤ r) (_hrlt : r < a₀) (vBas : Fin r → (Fin a₀ → GaloisField p dQ)),
      LinearIndependent (GaloisField p dQ) vBas → (∀ i, vBas i ∈ SA) →
      ∃ (i : Fin r) (u : Fin a₀ → GaloisField p dQ), u ∈ SA ∧
        u ∉ Submodule.span (GaloisField p dQ) (Set.range vBas) ∧
        ∀ c : GaloisField p dQ, c ≠ 0 → c • vBas i + u ∈ SA) :
    letI := alg
    let K_q := GaloisField p f₀; let K_Q := GaloisField p dQ
    let A := Fin a₀ → K_Q
    ∃ (basisGroups : List (List (Fin n))) (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
      (vBas : Fin a₀ → A),
      c2AlignFQSpaceA n p e dQ a₀ F vecIdx idxVec orb3 src0 r0 a0 bPts0 thresh = some (basisGroups, coordsA) ∧
      LinearIndependent K_Q vBas ∧ (∀ i : Fin a₀, vBas i ∈ SA) ∧ vBas ⟨0, by omega⟩ = v₁ ∧
      basisGroups.length = a₀ ∧
      (∀ i : Fin a₀, (basisGroups.getD i.1 []).length = dQ) ∧
      (∀ (i : Fin a₀) (j : Fin dQ),
        τ ((basisGroups.getD i.1 []).getD j.1 src0) - τ src0 = (eF (Pi.single j 1) • vBas i) ⊗ₜ[K_q] w₀) ∧
      (∀ x : Fin n, ∀ u : A, τ x - τ src0 = u ⊗ₜ[K_q] w₀ →
        u = ∑ i : Fin a₀, eF (coordsA x i) • vBas i) := by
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
  have hα_top : Submodule.span (ZMod p) (Set.range α) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hα_ind, Fintype.card_fin, c2_finrank_zmod_galoisField hdQ])
  have hadd_idx : ∀ x y : Fin n, τ (idxVec (fun k => vecIdx x k + vecIdx y k)) - τ src0 =
      (τ x - τ src0) + (τ y - τ src0) := fun x y => by
    rw [hidx, Equiv.apply_symm_apply, add_sub_cancel_left]
    have hsum : (fun k => vecIdx x k + vecIdx y k) = eV ((τ x - τ src0) + (τ y - τ src0)) := by
      rw [map_add, ← hvec x, ← hvec y]; rfl
    rw [hsum, LinearEquiv.symm_apply_apply]
  let sliceMap : A →ₗ[ZMod p] (Fin e → ZMod p) :=
    { toFun := fun u => eV (u ⊗ₜ[K_q] w₀)
      map_add' := fun u₁ u₂ => by rw [TensorProduct.add_tmul, map_add]
      map_smul' := fun r u => by rw [← TensorProduct.smul_tmul', map_smul, RingHom.id_apply] }
  have hslice_inj : Function.Injective sliceMap := fun u₁ u₂ h => sub_eq_zero.1 (by
    by_contra hne
    have h1 : (u₁ - u₂) ⊗ₜ[K_q] w₀ = 0 := by rw [TensorProduct.sub_tmul, eV.injective h, sub_self]
    exact c2_tmul_ne_zero hne hw₀ h1)
  let smallLine (x : Fin n) :=
    (src0 :: (c2SmallOrbitUnion n orb3 src0 x thresh).filter fun u => a0.any (· == u)).eraseDups
  let alignTo (bPtsI : List (Fin n)) (uNew : Fin n) : Option (List (Fin n)) :=
    if !(bPtsI.all fun b => r0.any (· == idxVec (fun k => vecIdx b k + vecIdx uNew k))) then none
    else
      let wNewPts := smallLine uNew
      let sumLine0 := smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))
      if wNewPts.length != p ^ dQ || sumLine0.length != p ^ dQ then none
      else bPtsI.mapM fun bi =>
        match wNewPts.filter fun y => sumLine0.any (· == idxVec (fun k => vecIdx bi k + vecIdx y k)) with
        | [y] => some y
        | _ => none
  -- Exact behavior of `alignTo` whenever `v_a, v_n ∈ SA` are `K_Q`-independent!
  have halign_spec : ∀ (bPtsI : List (Fin n)) (v_a v_n : A),
      v_a ∈ SA → v_n ∈ SA → (∀ c : K_Q, v_n ≠ c • v_a) →
      bPtsI.length = dQ →
      (∀ j : Fin dQ, τ (bPtsI.getD j.1 src0) - τ src0 = (α j • v_a) ⊗ₜ[K_q] w₀) →
      let uNew := τ.symm (τ src0 + v_n ⊗ₜ[K_q] w₀)
      (∀ j : Fin dQ, α j • v_a + v_n ∈ SA) →
      alignTo bPtsI uNew = some ((List.finRange dQ).map fun j => τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀)) := by
    intro bPtsI v_a v_n hva hvn hind hlen hbI uNew hall_SA
    have hva_nz : v_a ≠ 0 := fun h0 => hSA_zero (h0 ▸ hva)
    have hvn_nz : v_n ≠ 0 := fun h0 => hSA_zero (h0 ▸ hvn)
    have hlin2 : ∀ c₁ c₂ : K_Q, c₁ • v_a + c₂ • v_n = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h0 => by
      by_cases hc₂ : c₂ = 0
      · rw [hc₂, zero_smul, add_zero] at h0; exact ⟨(smul_eq_zero.1 h0).resolve_right hva_nz, hc₂⟩
      · exfalso; refine hind (-c₂⁻¹ * c₁) ?_
        have h1 : c₂ • v_n = -(c₁ • v_a) := eq_neg_of_add_eq_zero_right h0
        have h2 := congrArg (c₂⁻¹ • ·) h1; rw [inv_smul_smul₀ hc₂, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
        exact h2
    have hall_r0 : (bPtsI.all fun b => r0.any (· == idxVec (fun k => vecIdx b k + vecIdx uNew k))) = true :=
      List.all_eq_true.2 fun b hb => by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
        have hj' : j < dQ := hlen ▸ hj
        refine List.any_eq_true.2 ⟨idxVec (fun k => vecIdx (bPtsI[j]'hj) k + vecIdx uNew k), ?_, beq_self_eq_true _⟩
        refine (hr0_mem _).2 ⟨α ⟨j, hj'⟩ • v_a + v_n, hall_SA ⟨j, hj'⟩, ?_⟩
        rw [hadd_idx, ← List.getD_eq_getElem _ src0 hj, hbI ⟨j, hj'⟩]
        simp [uNew, TensorProduct.add_tmul, K_q]
    obtain ⟨hwN_nd, hwN_len, hwN_mem⟩ := hsmall v_n hvn
    have hs0_eq : idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k) =
        τ.symm (τ src0 + (v_a + v_n) ⊗ₜ[K_q] w₀) := τ.injective (sub_left_inj.1 (by
      rw [hadd_idx, hbI ⟨0, by omega⟩, show α ⟨0, by omega⟩ = 1 from heF0_one, one_smul]
      simp [uNew, TensorProduct.add_tmul]))
    have hsum0_SA : v_a + v_n ∈ SA := by simpa [α, heF0_one] using hall_SA ⟨0, by omega⟩
    obtain ⟨hs0_nd, hs0_len, hs0_mem⟩ := hs0_eq ▸ hsmall (v_a + v_n) hsum0_SA
    have hflt : ∀ j : Fin dQ,
        (smallLine uNew).filter (fun y => (smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))).any
          (· == idxVec (fun k => vecIdx (bPtsI.getD j.1 src0) k + vecIdx y k))) =
          [τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀)] := fun j => by
      let y0 := τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀)
      have hnd : ((smallLine uNew).filter (fun y =>
          (smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))).any
            (fun x => x == idxVec (fun k => vecIdx (bPtsI.getD j.1 src0) k + vecIdx y k)))).Nodup :=
        hwN_nd.filter _
      have hiff : ∀ y : Fin n, y ∈ (smallLine uNew).filter (fun y => (smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))).any
          (· == idxVec (fun k => vecIdx (bPtsI.getD j.1 src0) k + vecIdx y k))) ↔ y = y0 := fun y => by
        rw [List.mem_filter, List.any_eq_true]
        constructor
        · rintro ⟨hyN, ⟨z, hz0, hzeq⟩⟩
          rw [beq_iff_eq.1 hzeq] at hz0
          obtain ⟨d, hd⟩ := (hwN_mem y).1 hyN
          obtain ⟨t, ht⟩ := (hs0_mem _).1 hz0
          rw [hadd_idx, hbI j, hd] at ht
          have hdiff : ((α j - t) • v_a + (d - t) • v_n) ⊗ₜ[K_q] w₀ = 0 := by
            rw [TensorProduct.add_tmul, sub_smul, sub_smul, TensorProduct.sub_tmul, TensorProduct.sub_tmul]
            have h1 : (t • (v_a + v_n)) ⊗ₜ[K_q] w₀ = (t • v_a) ⊗ₜ[K_q] w₀ + (t • v_n) ⊗ₜ[K_q] w₀ := by
              rw [smul_add, TensorProduct.add_tmul]
            rw [h1] at ht
            have hthis := sub_eq_zero.2 ht
            simp only [K_q] at hthis ⊢
            abel_nf at hthis ⊢
            exact hthis
          obtain ⟨h1, h2⟩ := hlin2 _ _ (by by_contra hne; exact c2_tmul_ne_zero hne hw₀ hdiff)
          have hd_eq : d = α j := (sub_eq_zero.1 h2).trans (sub_eq_zero.1 h1).symm
          apply τ.injective
          simp only [y0, Equiv.apply_symm_apply]
          rw [← hd_eq]
          exact eq_add_of_sub_eq' hd
        · rintro rfl
          refine ⟨(hwN_mem y0).2 ⟨α j, by simp [y0, K_q]⟩, ⟨_, (hs0_mem _).2 ⟨α j, ?_⟩, beq_self_eq_true _⟩⟩
          rw [hadd_idx, hbI j]; simp [y0, smul_add, TensorProduct.add_tmul, K_q]
      set l : List (Fin n) := (smallLine uNew).filter (fun (y : Fin n) =>
        (smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))).any
          (fun (x : Fin n) => x == idxVec (fun k => vecIdx (bPtsI.getD j.1 src0) k + vecIdx y k))) with hl
      have hmem_l : y0 ∈ l := by rw [hl]; exact (hiff y0).2 rfl
      have hsub_l : ∀ z ∈ l, z = y0 := fun z hz => (hiff z).1 (by rwa [hl] at hz)
      have hnd_l : l.Nodup := by rw [hl]; exact hnd
      change l = [y0]
      have hlen_pos : 0 < l.length := List.length_pos_iff_exists_mem.2 ⟨y0, hmem_l⟩
      have hlen_le : l.length ≤ 1 := by
        by_contra hle
        have h2 : 2 ≤ l.length := by omega
        let i : Fin l.length := ⟨0, by omega⟩
        let j : Fin l.length := ⟨1, by omega⟩
        have hij : i ≠ j := by
          intro heq
          have := congrArg Fin.val heq
          simp [i, j] at this
        have helem : l[i.1]'i.2 = l[j.1]'j.2 := by
          rw [hsub_l _ (List.getElem_mem i.2), hsub_l _ (List.getElem_mem j.2)]
        exact hij (Fin.ext ((hnd_l.getElem_inj_iff).1 helem))
      have hlen : l.length = 1 := by omega
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
      have hay : a = y0 := by
        have hamem : a ∈ l := by rw [ha]; exact List.mem_singleton_self a
        exact hsub_l a hamem
      rw [ha, hay]
    have hbI_eq : bPtsI = (List.finRange dQ).map fun j => bPtsI.getD j.1 src0 :=
      List.ext_getElem (by simp [hlen]) fun i hi _ => by simp [List.getElem?_eq_getElem hi]
    dsimp only [alignTo]; rw [hall_r0]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hwN_len, hs0_len]; simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hzero : ((List.finRange dQ).map fun j => bPtsI.getD j.1 src0).getD 0 src0 = bPtsI.getD 0 src0 := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_finRange]; omega)]
      simp [List.getElem_map, List.getElem_finRange]
    conv_lhs => rw [hbI_eq]
    rw [hzero]
    have hmapM : ∀ l : List (Fin dQ),
        ((l.map fun j => bPtsI.getD j.1 src0).mapM fun bi =>
          match (smallLine uNew).filter fun y => (smallLine (idxVec (fun k => vecIdx (bPtsI.getD 0 src0) k + vecIdx uNew k))).any
            (· == idxVec (fun k => vecIdx bi k + vecIdx y k)) with
          | [y] => some y | _ => none) =
        some (l.map fun j => τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀)) := fun l => by
      induction l with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.mapM_cons, hflt j, ih, Option.pure_def, Option.map_some]
        simp
    exact hmapM (List.finRange dQ)
  -- Helper: `ZMod p`-dimension of `sliceMap '' (span K_Q (range vBas))` equals `r * dQ`
  have hspan_zmod : ∀ {r : ℕ} (vBas : Fin r → A), LinearIndependent K_Q vBas →
      let flatPts : List (Fin e → ZMod p) := (List.finRange r).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)
      LinearIndependent (ZMod p) (fun k : Fin flatPts.length => flatPts[k.1]'k.2) ∧
      flatPts.length = r * dQ ∧
      Submodule.span (ZMod p) {v | v ∈ flatPts} = Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas)).restrictScalars (ZMod p)) := by
    intro r vBas hvInd flatPts
    have hlen : flatPts.length = r * dQ := by
      have haux : ∀ l : List (Fin r), (l.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)).length = l.length * dQ := fun l => by
        induction l with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, add_comm]
      simpa [flatPts, List.length_finRange] using haux (List.finRange r)
    have hget : ∀ (k : Fin flatPts.length),
        flatPts[k.1]'k.2 = sliceMap (α ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩ • vBas ⟨k.1 / dQ, by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ r]; omega)⟩) := by
      intro k
      have haux : ∀ (l : List (Fin r)) (idx : ℕ) (hidx : idx < l.length * dQ),
          (l.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i))[idx]'(by
            have : ∀ l' : List (Fin r), (l'.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)).length = l'.length * dQ := fun l' => by
              induction l' with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, add_comm]
            rw [this]; exact hidx) =
            sliceMap (α ⟨idx % dQ, Nat.mod_lt _ (by omega)⟩ • vBas (l[idx / dQ]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])))) := fun l => by
        induction l with
        | nil => intro idx hidx; simp at hidx
        | cons x xs ih =>
          intro idx hidx
          simp only [List.flatMap_cons]
          by_cases hlt : idx < dQ
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
            have hdiv : idx / dQ = 0 := Nat.div_eq_of_lt hlt
            have hmod : idx % dQ = idx := Nat.mod_eq_of_lt hlt
            simp [hdiv, hmod]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange]
            have hsub : idx - dQ < xs.length * dQ := by simp only [List.length_cons, Nat.succ_mul] at hidx; omega
            rw [ih (idx - dQ) hsub]
            have hmod : (idx - dQ) % dQ = idx % dQ := by
              have h1 := Nat.sub_mod_eq_zero_of_mod_eq (rfl : idx % dQ = idx % dQ)
              conv_rhs => rw [show idx = (idx - dQ) + dQ by omega]
              rw [Nat.add_mod_right]
            have hdiv : idx / dQ = (idx - dQ) / dQ + 1 := by
              conv_lhs => rw [show idx = (idx - dQ) + dQ by omega]
              rw [Nat.add_div_right _ (by omega)]
            simp [hmod, hdiv]
      simpa [flatPts] using haux (List.finRange r) k.1 (by
        have hk : k.1 < r * dQ := by omega
        simpa using hk)
    have hind : LinearIndependent (ZMod p) (fun k : Fin flatPts.length => flatPts[k.1]'k.2) := by
      rw [Fintype.linearIndependent_iff]; intro cs hsum
      let cK : Fin r → K_Q := fun i => ∑ j : Fin dQ, cs ⟨i.1 * dQ + j.1, by rw [hlen]; nlinarith [i.2, j.2]⟩ • α j
      have hsum_eq : sliceMap (∑ i : Fin r, cK i • vBas i) = 0 := by
        rw [map_sum, ← hsum]
        have h1 : ∀ i : Fin r, sliceMap (cK i • vBas i) =
            ∑ j : Fin dQ, cs ⟨i.1 * dQ + j.1, by rw [hlen]; nlinarith [i.2, j.2]⟩ •
              flatPts[i.1 * dQ + j.1]'(by rw [hlen]; nlinarith [i.2, j.2]) := fun i => by
          dsimp only [cK]; rw [Finset.sum_smul, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hidx_lt : i.1 * dQ + j.1 < flatPts.length := by rw [hlen]; nlinarith [i.2, j.2]
          have hget' : flatPts[i.1 * dQ + j.1]'hidx_lt = sliceMap (α j • vBas i) := by
            rw [hget ⟨i.1 * dQ + j.1, hidx_lt⟩]
            congr 2
            · congr 1; apply Fin.ext
              change (↑i * dQ + ↑j) % dQ = ↑j
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
            · congr 1; apply Fin.ext
              change (↑i * dQ + ↑j) / dQ = ↑i
              rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega), Nat.div_eq_of_lt j.2, zero_add]
          rw [hget']
          have hsm : (cs ⟨i.1 * dQ + j.1, hidx_lt⟩ • α j) • vBas i =
              cs ⟨i.1 * dQ + j.1, hidx_lt⟩ • (α j • vBas i) := by
            exact smul_assoc _ _ _
          rw [hsm, map_smul]
        simp_rw [h1]
        let ePair : (Fin r × Fin dQ) ≃ Fin flatPts.length :=
          { toFun := fun pr => ⟨pr.1.1 * dQ + pr.2.1, by rw [hlen]; nlinarith [pr.1.2, pr.2.2]⟩
            invFun := fun k => (⟨k.1 / dQ, by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ r]; omega)⟩,
              ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩)
            left_inv := fun ⟨i, j⟩ => Prod.ext
              (Fin.ext (by dsimp only; rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega), Nat.div_eq_of_lt j.2, zero_add]))
              (Fin.ext (by dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]))
            right_inv := fun k => Fin.ext (by
              dsimp only
              change (k.1 / dQ) * dQ + k.1 % dQ = k.1
              have h := Nat.div_add_mod k.1 dQ
              rw [mul_comm (k.1 / dQ) dQ]
              omega) }
        rw [← Finset.sum_product', ← Equiv.sum_comp ePair]; rfl
      have hK0 := (Fintype.linearIndependent_iff.1 hvInd) cK (hslice_inj (hsum_eq.trans (map_zero sliceMap).symm))
      intro k
      have hi_lt : k.1 / dQ < r := by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ r]; omega)
      have hc0 := (Fintype.linearIndependent_iff.1 hα_ind) _ (hK0 ⟨k.1 / dQ, hi_lt⟩) ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩
      have heqk : (⟨(k.1 / dQ) * dQ + k.1 % dQ, by
          have h := Nat.div_add_mod k.1 dQ
          rw [mul_comm (k.1 / dQ) dQ]
          omega⟩ : Fin flatPts.length) = k :=
        Fin.ext (by
          change (k.1 / dQ) * dQ + k.1 % dQ = k.1
          have h := Nat.div_add_mod k.1 dQ
          rw [mul_comm (k.1 / dQ) dQ]
          omega)
      exact heqk ▸ hc0
    have hsp : Submodule.span (ZMod p) {v | v ∈ flatPts} =
        Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas)).restrictScalars (ZMod p)) := by
      refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (by
        rintro _ ⟨u, hu, rfl⟩
        change u ∈ Submodule.span K_Q (Set.range vBas) at hu
        rw [Submodule.mem_span_range_iff_exists_fun K_Q] at hu
        obtain ⟨c, rfl⟩ := hu
        rw [map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        have hci : c i = ∑ j : Fin dQ, (eF.symm (c i) j) • α j := by rw [← heF_apply, eF.apply_symm_apply]
        have hstep : sliceMap (c i • vBas i) =
            sliceMap ((∑ j : Fin dQ, (eF.symm (c i) j) • α j) • vBas i) :=
          congrArg (fun z => sliceMap (z • vBas i)) hci
        rw [hstep, Finset.sum_smul, map_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        have hsm : ((eF.symm (c i) j) • α j) • vBas i = (eF.symm (c i) j) • (α j • vBas i) := by
          exact smul_assoc _ _ _
        rw [hsm, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_flatMap.2
          ⟨i, List.mem_finRange i, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩)))
      rcases List.mem_flatMap.1 hv with ⟨i, -, hj⟩
      rcases List.mem_map.1 hj with ⟨j, -, rfl⟩
      change sliceMap (α j • vBas i) ∈
        Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas)).restrictScalars (ZMod p))
      have hmem : α j • vBas i ∈ (Submodule.span K_Q (Set.range vBas)).restrictScalars (ZMod p) :=
        Submodule.smul_mem (p := Submodule.span K_Q (Set.range vBas)) _ (Submodule.subset_span ⟨i, rfl⟩)
      exact Submodule.mem_map_of_mem hmem
    exact ⟨hind, hlen, hsp⟩
  -- Greedy induction on `c2AlignFQSpaceA.build`
  let GoodG (acc : List (List (Fin n))) (spanVecs : List (Fin e → ZMod p)) (vBas : Fin acc.length → A) : Prop :=
    1 ≤ acc.length ∧ acc.length ≤ a₀ ∧ LinearIndependent K_Q vBas ∧
    (∀ i : Fin acc.length, vBas i ∈ SA) ∧ (∀ (h : 0 < acc.length), vBas ⟨0, h⟩ = v₁) ∧
    (∀ i : Fin acc.length, (acc[i.1]'i.2).length = dQ ∧
      ∀ j : Fin dQ, τ ((acc[i.1]'i.2).getD j.1 src0) - τ src0 = (α j • vBas i) ⊗ₜ[K_q] w₀) ∧
    spanVecs.length = acc.length * dQ ∧
    Submodule.span (ZMod p) {v | v ∈ spanVecs} =
      Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas)).restrictScalars (ZMod p))
  have hbuild : ∀ (fuel : ℕ) (acc : List (List (Fin n))) (spanVecs : List (Fin e → ZMod p))
      (vBas : Fin acc.length → A),
      a₀ - acc.length ≤ fuel → GoodG acc spanVecs vBas →
      ∃ (res : List (List (Fin n))) (vEnd : Fin a₀ → A),
        c2AlignFQSpaceA.build n p e dQ a₀ vecIdx r0 alignTo fuel acc spanVecs = res ∧
        res.length = a₀ ∧ LinearIndependent K_Q vEnd ∧ (∀ i, vEnd i ∈ SA) ∧ vEnd ⟨0, by omega⟩ = v₁ ∧
        ∀ i : Fin a₀, (res.getD i.1 []).length = dQ ∧
          ∀ j : Fin dQ, τ ((res.getD i.1 []).getD j.1 src0) - τ src0 = (α j • vEnd i) ⊗ₜ[K_q] w₀ := by
    intro fuel; induction fuel with
    | zero =>
      intro acc spanVecs vBas hfuel ⟨_, hle, hvInd, hvSA, hv0, hacc, _, _⟩
      have heq : acc.length = a₀ := by omega
      refine ⟨acc, fun i => vBas ⟨i.1, heq.symm ▸ i.2⟩, rfl, heq,
        hvInd.comp (finCongr heq.symm) (finCongr heq.symm).injective,
        fun i => hvSA _, hv0 _, fun i => ?_⟩
      have hi : i.1 < acc.length := heq.symm ▸ i.2
      rw [List.getD_eq_getElem _ _ hi]
      exact hacc ⟨i.1, hi⟩
    | succ fuel ih =>
      intro acc spanVecs vBas hfuel ⟨hge1, hle, hvInd, hvSA, hv0, hacc, hsp_len, hsp_eq⟩
      by_cases heq : acc.length = a₀
      · refine ⟨acc, fun i => vBas ⟨i.1, heq.symm ▸ i.2⟩, ?_, heq,
          hvInd.comp (finCongr heq.symm) (finCongr heq.symm).injective,
          fun i => hvSA _, hv0 _, fun i => ?_⟩
        · unfold c2AlignFQSpaceA.build; simp [heq]
        · have hi : i.1 < acc.length := heq.symm ▸ i.2
          rw [List.getD_eq_getElem _ _ hi]
          exact hacc ⟨i.1, hi⟩
      · have hlt : acc.length < a₀ := by omega
        -- `spanVecs` has `finrank = acc.length * dQ = spanVecs.length`!
        obtain ⟨hfl_ind, hfl_len, hfl_sp⟩ := hspan_zmod vBas hvInd
        have hsp_dim : Module.finrank (ZMod p) (Submodule.span (ZMod p) {v | v ∈ spanVecs}) = spanVecs.length := by
          rw [hsp_eq, ← hfl_sp, hsp_len, ← hfl_len]
          let flatPts' : List (Fin e → ZMod p) :=
            (List.finRange acc.length).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)
          have hfl_ind' : LinearIndependent (ZMod p) (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) := hfl_ind
          have hrng : Set.range (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) = {v | v ∈ flatPts'} := by
            ext w; constructor
            · rintro ⟨k, rfl⟩; exact List.getElem_mem k.2
            · intro hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨k, hk⟩, rfl⟩
          have h1 := finrank_span_eq_card hfl_ind'; rw [hrng, Fintype.card_fin] at h1; exact h1
        -- Witness from `hex_next` proves `r0Out.findSome?` returns `some (bNew, bNewVecs)`!
        have hr0Out_iff : ∀ u : Fin n, u ∈ r0.filter (fun u => c2RankZMod p e (spanVecs ++ [vecIdx u]) == spanVecs.length + 1) ↔
            ∃ v ∈ SA, τ u - τ src0 = v ⊗ₜ[K_q] w₀ ∧ v ∉ Submodule.span K_Q (Set.range vBas) := fun u => by
          rw [List.mem_filter, beq_iff_eq, c2RankZMod_eq_finrank_span]
          have hset : {w | w ∈ spanVecs ++ [vecIdx u]} = insert (vecIdx u) {w | w ∈ spanVecs} := by ext; simp [or_comm]
          rw [hset]
          constructor
          · rintro ⟨hu_r0, hrk⟩
            obtain ⟨v, hv_SA, huv⟩ := (hr0_mem u).1 hu_r0
            refine ⟨v, hv_SA, huv, fun hv_in => ?_⟩
            have hvu : vecIdx u ∈ Submodule.span (ZMod p) {w | w ∈ spanVecs} := by
              rw [hsp_eq]; exact ⟨v, hv_in, by simp [sliceMap, hvec, huv, K_q]⟩
            rw [Submodule.span_insert_eq_span hvu, hsp_dim] at hrk; omega
          · rintro ⟨v, hv_SA, huv, hv_not⟩
            refine ⟨(hr0_mem u).2 ⟨v, hv_SA, huv⟩, ?_⟩
            have hvu_not : vecIdx u ∉ Submodule.span (ZMod p) {w | w ∈ spanVecs} := fun hin => by
              rw [hsp_eq] at hin; rcases hin with ⟨v', hv', heq'⟩
              have hv_eq : v' = v := by
                apply hslice_inj
                rw [heq']
                simp [sliceMap, hvec, huv, K_q]
              exact hv_not (hv_eq ▸ hv')
            have hsp_lt : Submodule.span (ZMod p) {w | w ∈ spanVecs} <
                Submodule.span (ZMod p) (insert (vecIdx u) {w | w ∈ spanVecs}) :=
              lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun h =>
                hvu_not (h ▸ Submodule.subset_span (Set.mem_insert _ _))
            have hgt := Submodule.finrank_lt_finrank_of_lt hsp_lt
            have hle1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (insert (vecIdx u) {w | w ∈ spanVecs})) ≤
                spanVecs.length + 1 := by
              rw [Submodule.span_insert]
              have h1 := Submodule.finrank_sup_add_finrank_inf_eq
                (Submodule.span (ZMod p) {vecIdx u}) (Submodule.span (ZMod p) {w | w ∈ spanVecs})
              have h2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {vecIdx u}) ≤ 1 := by
                have h := finrank_span_le_card (R := ZMod p) ({vecIdx u} : Set (Fin e → ZMod p))
                simpa using h
              omega
            omega
        set r0Out := r0.filter fun u => c2RankZMod p e (spanVecs ++ [vecIdx u]) == spanVecs.length + 1 with hr0Out
        have hfind_some : ∃ (u : Fin n) (bPtsI bNew : List (Fin n)),
            u ∈ r0Out ∧ bPtsI ∈ acc ∧ alignTo bPtsI u = some bNew ∧
            (r0Out.findSome? fun u => acc.findSome? fun bPtsI => (alignTo bPtsI u).map fun bNew => (bNew, bNew.map vecIdx)) =
              some (bNew, bNew.map vecIdx) := by
          obtain ⟨i0, u0, hu0_SA, hu0_not, hu0_sum⟩ := hex_next hge1 hlt vBas hvInd hvSA
          let pt0 := τ.symm (τ src0 + u0 ⊗ₜ[K_q] w₀)
          have hpt0_out : pt0 ∈ r0Out := (hr0Out_iff pt0).2 ⟨u0, hu0_SA, by simp [pt0], hu0_not⟩
          have hbI_mem : acc[i0.1]'i0.2 ∈ acc := List.getElem_mem i0.2
          have hal_w := halign_spec (acc[i0.1]'i0.2) (vBas i0) u0 (hvSA i0) hu0_SA
            (fun c hc => hu0_not (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨i0, rfl⟩)))
            (hacc i0).1 (hacc i0).2 (fun j => hu0_sum (α j) (hα_nz j))
          cases hfs : r0Out.findSome? fun u => acc.findSome? fun bPtsI => (alignTo bPtsI u).map fun bNew => (bNew, bNew.map vecIdx) with
          | none =>
            exfalso
            have h1 := List.findSome?_eq_none_iff.1 hfs pt0 hpt0_out
            have h2 := List.findSome?_eq_none_iff.1 h1 (acc[i0.1]'i0.2) hbI_mem
            rw [hal_w] at h2; simp at h2
          | some pr =>
            obtain ⟨u, hu_out, hinner⟩ := List.exists_of_findSome?_eq_some hfs
            obtain ⟨bPtsI, hbI_in, hal⟩ := List.exists_of_findSome?_eq_some hinner
            cases ha : alignTo bPtsI u with
            | none => rw [ha] at hal; cases hal
            | some bNew =>
              rw [ha] at hal; obtain rfl := Option.some.inj hal
              exact ⟨u, bPtsI, bNew, hu_out, hbI_in, ha, rfl⟩
        obtain ⟨u, bPtsI, bNew, hu_out, hbI_in, hal_eq, hfs_eq⟩ := hfind_some
        obtain ⟨v_n, hv_n_SA, hu_eq, hv_n_not⟩ := (hr0Out_iff u).1 hu_out
        obtain ⟨i_b, hi_b, rfl⟩ := List.mem_iff_getElem.1 hbI_in
        have hu_pt : u = τ.symm (τ src0 + v_n ⊗ₜ[K_q] w₀) := τ.injective (by simp [eq_add_of_sub_eq' hu_eq])
        -- Extract `∀ j, α j • vBas i_b + v_n ∈ SA` from `hal_eq = some bNew`!
        have hall_SA : ∀ j : Fin dQ, α j • vBas ⟨i_b, hi_b⟩ + v_n ∈ SA := fun j => by
          dsimp only [alignTo] at hal_eq
          by_cases hall : ((acc[i_b]'hi_b).all fun b => r0.any (· == idxVec (fun k => vecIdx b k + vecIdx u k))) = true
          · have hbj := List.all_eq_true.1 hall ((acc[i_b]'hi_b).getD j.1 src0)
              (by rw [List.getD_eq_getElem _ _ ((hacc ⟨i_b, hi_b⟩).1.symm ▸ j.2)]; exact List.getElem_mem _)
            obtain ⟨z, hz_r0, hzeq⟩ := List.any_eq_true.1 hbj
            rw [beq_iff_eq.1 hzeq] at hz_r0
            obtain ⟨w, hw_SA, hw_eq⟩ := (hr0_mem _).1 hz_r0
            rw [hadd_idx, (hacc ⟨i_b, hi_b⟩).2 j, hu_eq] at hw_eq
            have hweq : w = α j • vBas ⟨i_b, hi_b⟩ + v_n := sub_eq_zero.1 (by
              by_contra hne
              have h0 : (w - (α j • vBas ⟨i_b, hi_b⟩ + v_n)) ⊗ₜ[K_q] w₀ = 0 := by
                rw [TensorProduct.sub_tmul, TensorProduct.add_tmul, ← hw_eq, sub_self]
              exact c2_tmul_ne_zero hne hw₀ h0)
            exact hweq ▸ hw_SA
          · simp [hall] at hal_eq
        have hbNew_eq : bNew = (List.finRange dQ).map fun j => τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀) := by
          have h1 := halign_spec (acc[i_b]'hi_b) (vBas ⟨i_b, hi_b⟩) v_n (hvSA _) hv_n_SA
            (fun c hc => hv_n_not (hc ▸ Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨i_b, hi_b⟩, rfl⟩)))
            (hacc ⟨i_b, hi_b⟩).1 (hacc ⟨i_b, hi_b⟩).2 hall_SA
          rw [← hu_pt, hal_eq] at h1; exact Option.some.inj h1
        -- Extend `vBas` to `vBas' : Fin (acc ++ [bNew]).length → A`
        let vBas' : Fin (acc ++ [bNew]).length → A := fun i =>
          if hi : i.1 < acc.length then vBas ⟨i.1, hi⟩ else v_n
        have hvInd' : LinearIndependent K_Q vBas' := by
          rw [Fintype.linearIndependent_iff]; intro cs hsum
          have hlen_app : (acc ++ [bNew]).length = acc.length + 1 := by simp
          let e0 : Fin (acc.length + 1) ≃ Fin (acc ++ [bNew]).length := finCongr hlen_app.symm
          rw [← Equiv.sum_comp e0, Fin.sum_univ_castSucc] at hsum
          have hsplit : (∑ i : Fin acc.length, cs (e0 i.castSucc) • vBas i) + cs (e0 (Fin.last acc.length)) • v_n = 0 := by
            rw [show (∑ i : Fin acc.length, cs (e0 i.castSucc) • vBas' (e0 i.castSucc)) =
                ∑ i : Fin acc.length, cs (e0 i.castSucc) • vBas i from
              Finset.sum_congr rfl fun i _ => by simp [vBas', e0, i.2],
              show cs (e0 (Fin.last acc.length)) • vBas' (e0 (Fin.last acc.length)) =
                cs (e0 (Fin.last acc.length)) • v_n from by
              have hlast : (e0 (Fin.last acc.length)).1 = acc.length := by simp [e0]
              simp [vBas', hlast]] at hsum
            exact hsum
          have hlast0 : cs (e0 (Fin.last acc.length)) = 0 := by
            by_contra hnz; apply hv_n_not
            have h1 : cs (e0 (Fin.last acc.length)) • v_n = -(∑ i : Fin acc.length, cs (e0 i.castSucc) • vBas i) :=
              eq_neg_of_add_eq_zero_right hsplit
            have h2 := congrArg ((cs (e0 (Fin.last acc.length)))⁻¹ • ·) h1
            rw [inv_smul_smul₀ hnz] at h2; rw [h2]
            exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
          rw [hlast0, zero_smul, add_zero] at hsplit
          have hprev0 := (Fintype.linearIndependent_iff.1 hvInd) (fun i => cs (e0 i.castSucc)) hsplit
          intro i
          by_cases hi : i.1 < acc.length
          · exact (show e0 ⟨i.1, by omega⟩ = i from Fin.ext rfl) ▸ hprev0 ⟨i.1, hi⟩
          · have hieq : i.1 = acc.length := by have := i.2; simp at this; omega
            exact (show e0 (Fin.last acc.length) = i from Fin.ext hieq.symm) ▸ hlast0
        -- Show `nextSpan := c2ExtractBasisZMod p e (spanVecs ++ bNew.map vecIdx)` has exact length and span!
        have hnext_sp : Submodule.span (ZMod p) {v | v ∈ spanVecs ++ bNew.map vecIdx} =
            Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas')).restrictScalars (ZMod p)) := by
          have hset : {v | v ∈ spanVecs ++ bNew.map vecIdx} = {v | v ∈ spanVecs} ∪ {v | v ∈ bNew.map vecIdx} := by
            ext; simp
          rw [hset, Submodule.span_union, hsp_eq]
          have hbNew_sp : Submodule.span (ZMod p) {v | v ∈ bNew.map vecIdx} =
              Submodule.map sliceMap ((Submodule.span K_Q {v_n}).restrictScalars (ZMod p)) := by
            refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (by
              rintro _ ⟨u', hu', rfl⟩
              rcases Submodule.mem_span_singleton.1 hu' with ⟨c, rfl⟩
              have hc : c = ∑ j : Fin dQ, eF.symm c j • α j := by rw [← heF_apply, eF.apply_symm_apply]
              have hstep : sliceMap (c • v_n) =
                  sliceMap ((∑ j : Fin dQ, eF.symm c j • α j) • v_n) :=
                congrArg (fun z => sliceMap (z • v_n)) hc
              rw [hstep, Finset.sum_smul, map_sum]
              refine Submodule.sum_mem _ fun j _ => ?_
              have hsm : (eF.symm c j • α j) • v_n = eF.symm c j • (α j • v_n) := by
                exact smul_assoc _ _ _
              rw [hsm, map_smul]
              exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_map.2
                ⟨τ.symm (τ src0 + (α j • v_n) ⊗ₜ[K_q] w₀),
                 by rw [hbNew_eq]; exact List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩,
                 by simp [sliceMap, hvec]⟩)))
            rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
            rw [hbNew_eq] at hx; rcases List.mem_map.1 hx with ⟨j, -, rfl⟩
            exact ⟨α j • v_n, Submodule.smul_mem _ _ (Submodule.subset_span rfl), by simp [sliceMap, hvec]⟩
          rw [hbNew_sp, ← Submodule.map_sup]
          congr 1
          rw [show Submodule.restrictScalars (ZMod p) (Submodule.span K_Q (Set.range vBas)) ⊔
                Submodule.restrictScalars (ZMod p) (K_Q ∙ v_n) =
              Submodule.restrictScalars (ZMod p) (Submodule.span K_Q (Set.range vBas) ⊔ K_Q ∙ v_n) from
            (Submodule.restrictScalars_sup (ZMod p) (Submodule.span K_Q (Set.range vBas)) (K_Q ∙ v_n)).symm]
          have hsup : Submodule.span K_Q (Set.range vBas) ⊔ K_Q ∙ v_n = Submodule.span K_Q (Set.range vBas') := by
            rw [show (K_Q ∙ v_n) = Submodule.span K_Q {v_n} from rfl, ← Submodule.span_union]
            congr 1
            ext w; simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
            constructor
            · rintro (⟨i, rfl⟩ | rfl)
              · exact ⟨⟨i.1, by simp⟩, by simp [vBas', i.2]⟩
              · exact ⟨⟨acc.length, by simp⟩, by simp [vBas']⟩
            · rintro ⟨i, rfl⟩
              by_cases hi : i.1 < acc.length
              · left; exact ⟨⟨i.1, hi⟩, by simp [vBas', hi]⟩
              · right; simp [vBas', hi]
          rw [hsup]
        set nextSpan := c2ExtractBasisZMod p e (spanVecs ++ bNew.map vecIdx)
        obtain ⟨_, _, hns_sp, hns_len, _⟩ := c2ExtractBasisZMod_spec (spanVecs ++ bNew.map vecIdx)
        obtain ⟨hfl'_ind, hfl'_len, hfl'_sp⟩ := hspan_zmod vBas' hvInd'
        have hnext_len : nextSpan.length = spanVecs.length + dQ := by
          rw [hns_len, hnext_sp, ← hfl'_sp]
          let flatPts' : List (Fin e → ZMod p) :=
            (List.finRange (acc ++ [bNew]).length).flatMap fun i =>
              (List.finRange dQ).map fun j => sliceMap (α j • vBas' i)
          have hfl_ind' : LinearIndependent (ZMod p) (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) := hfl'_ind
          have hrng : Set.range (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) = {v | v ∈ flatPts'} := by
            ext w; constructor
            · rintro ⟨k, rfl⟩; exact List.getElem_mem k.2
            · intro hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨k, hk⟩, rfl⟩
          have h1 := finrank_span_eq_card hfl_ind'; rw [hrng, Fintype.card_fin, hfl'_len] at h1
          simp only [List.length_append, List.length_singleton, Nat.succ_mul] at h1
          rw [h1, hsp_len]
        have hgood' : GoodG (acc ++ [bNew]) nextSpan vBas' :=
          ⟨by simp, by simp; omega, hvInd',
           fun i => by dsimp only [vBas']; split_ifs with hi; exact hvSA ⟨i.1, hi⟩; exact hv_n_SA,
           by
             intro h
             have h0 : (0 : ℕ) < acc.length := by omega
             simpa [vBas', h0] using hv0 h0,
           fun i => by
             by_cases hi : i.1 < acc.length
             · simpa [List.getElem_append_left hi, vBas', hi] using hacc ⟨i.1, hi⟩
             · have hieq : i.1 = acc.length := by have := i.2; simp at this; omega
               have hlast : (acc ++ [bNew])[i.1]'(by simp [i.2, hieq]) = bNew := by
                 rw [List.getElem_append_right (as := acc) (bs := [bNew]) (i := i.1) (le_of_eq hieq.symm)]
                 simp [hieq]
               have hvi : vBas' i = v_n := by simp [vBas', hieq]
               refine ⟨?_, ?_⟩
               · rw [hlast, hbNew_eq]; simp [List.length_map]
               · intro j
                 rw [hlast, hbNew_eq]
                 simp [List.getD_eq_getElem, List.getElem_finRange, hvi],
           by rw [hnext_len, hsp_len]; simp [Nat.succ_mul],
           hns_sp.trans hnext_sp⟩
        obtain ⟨res, vEnd, hres_eq, hres_len, hvEnd_ind, hvEnd_SA, hvEnd_0, hres_spec⟩ :=
          ih (acc ++ [bNew]) nextSpan vBas' (by simp; omega) hgood'
        refine ⟨res, vEnd, ?_, hres_len, hvEnd_ind, hvEnd_SA, hvEnd_0, hres_spec⟩
        unfold c2AlignFQSpaceA.build
        rw [if_neg (by simp [beq_iff_eq, heq])]
        dsimp only
        rw [← hr0Out]
        rw [hfs_eq]
        dsimp only
        change (if (c2ExtractBasisZMod p e (spanVecs ++ bNew.map vecIdx)).length == spanVecs.length + dQ then _ else acc) = res
        rw [show c2ExtractBasisZMod p e (spanVecs ++ bNew.map vecIdx) = nextSpan from rfl, hnext_len, beq_self_eq_true, if_pos rfl]
        exact hres_eq
  -- Invoke `hbuild` from `fuel = a₀, acc = [bPts0], spanVecs = bPts0.map vecIdx`!
  let vBas0 : Fin [bPts0].length → A := fun _ => v₁
  have hvInd0 : LinearIndependent K_Q vBas0 := by
    rw [Fintype.linearIndependent_iff]; intro cs hsum i
    have hi1 : i.1 < 1 := by simpa using i.2
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by show i.1 = 0; omega)
    subst hi; simp at hsum
    exact hsum.resolve_right (fun h0 => hSA_zero (h0 ▸ hv₁_SA))
  have hsp0 : Submodule.span (ZMod p) {v | v ∈ bPts0.map vecIdx} =
      Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas0)).restrictScalars (ZMod p)) := by
    refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) (by
      rintro _ ⟨u, hu, rfl⟩
      have hrng : Set.range vBas0 = {v₁} := by ext w; simp [vBas0, eq_comm]
      change u ∈ Submodule.span K_Q (Set.range vBas0) at hu
      rw [hrng, Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      have hc : c = ∑ j : Fin dQ, eF.symm c j • α j := by rw [← heF_apply, eF.apply_symm_apply]
      have hstep : sliceMap (c • v₁) =
          sliceMap ((∑ j : Fin dQ, eF.symm c j • α j) • v₁) :=
        congrArg (fun z => sliceMap (z • v₁)) hc
      rw [hstep, Finset.sum_smul, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hsm : (eF.symm c j • α j) • v₁ = eF.symm c j • (α j • v₁) := by
        exact smul_assoc _ _ _
      rw [hsm, map_smul]
      have hmem : sliceMap (α j • v₁) ∈ Submodule.span (ZMod p) {v | v ∈ bPts0.map vecIdx} := by
        refine Submodule.subset_span ((List.mem_map (f := vecIdx) (b := sliceMap (α j • v₁))).2 ⟨?_, ?_, ?_⟩)
        · exact bPts0.getD j.1 src0
        · rw [List.getD_eq_getElem _ _ (hb0_len.symm ▸ j.2)]
          exact List.getElem_mem _
        · rw [hvec, hb0_spec j]
          rfl
      exact Submodule.smul_mem _ _ hmem)
    rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    have hj' : j < dQ := hb0_len ▸ hj
    change vecIdx bPts0[j] ∈ Submodule.map sliceMap ((Submodule.span K_Q (Set.range vBas0)).restrictScalars (ZMod p))
    rw [Submodule.mem_map]
    refine ⟨α ⟨j, hj'⟩ • v₁, ?_, ?_⟩
    · exact Submodule.smul_mem (p := Submodule.span K_Q (Set.range vBas0)) _
        (Submodule.subset_span ⟨⟨0, by simp⟩, rfl⟩)
    · rw [← List.getD_eq_getElem _ src0 hj, hvec, hb0_spec ⟨j, hj'⟩]
      rfl
  obtain ⟨basisGroups, vBas, hbg_eq, hbg_len, hvBas_ind, hvBas_SA, hvBas_0, hbg_spec⟩ :=
    hbuild a₀ [bPts0] (bPts0.map vecIdx) vBas0 (by simp)
      ⟨by simp, by simp; omega, hvInd0, fun _ => hv₁_SA, fun _ => rfl,
       fun i => by
         have hi1 : i.1 < 1 := by simpa using i.2
         have hi : i = ⟨0, by simp⟩ := Fin.ext (by show i.1 = 0; omega)
         subst hi; exact ⟨hb0_len, hb0_spec⟩,
       by simp [hb0_len], hsp0⟩
  -- Analyze `flatVecs` and `coordsA`!
  set flatVecs := (basisGroups.flatMap id).map vecIdx
  obtain ⟨hfl_ind, hfl_len, hfl_sp⟩ := hspan_zmod vBas hvBas_ind
  have hflat_eq : flatVecs = (List.finRange a₀).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i) := by
    have hbg_map : basisGroups = (List.finRange a₀).map fun i => basisGroups[i.1]'(hbg_len.symm ▸ i.2) :=
      List.ext_getElem (by simp [hbg_len]) fun i hi _ => by
        rw [List.getElem_map, List.getElem_finRange]
        congr 1
    have hstep : ∀ i : Fin a₀, (basisGroups[i.1]'(hbg_len.symm ▸ i.2)).map vecIdx =
        (List.finRange dQ).map fun j => sliceMap (α j • vBas i) := fun i =>
      List.ext_getElem (by
        rw [show basisGroups[i.1]'(hbg_len.symm ▸ i.2) = basisGroups.getD i.1 [] from
          (List.getD_eq_getElem _ [] (hbg_len.symm ▸ i.2)).symm]
        simpa using (hbg_spec i).1) fun j hj hj' => by
        rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
        simp only [sliceMap, LinearMap.coe_mk, AddHom.coe_mk, hvec]
        have hlist : basisGroups[i.1]'(hbg_len.symm ▸ i.2) = basisGroups.getD i.1 [] :=
          (List.getD_eq_getElem _ [] (hbg_len.symm ▸ i.2)).symm
        rw [getElem_congr_coll hlist]
        rw [← List.getD_eq_getElem _ src0 (by rw [(hbg_spec i).1]; simpa using hj')]
        rw [(hbg_spec i).2 ⟨j, by simpa using hj'⟩]
        rfl
    rw [show flatVecs = (basisGroups.flatMap id).map vecIdx from rfl, hbg_map, List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    simpa using hstep i
  have hflat_len : flatVecs.length = a₀ * dQ := by rw [hflat_eq, hfl_len]
  have hflat_lin : ∀ cs : Fin flatVecs.length → ZMod p,
      (fun col => ∑ k : Fin flatVecs.length, cs k * (flatVecs.getD k.1 0) col) = 0 → cs = 0 := fun cs h0 => by
    have hind' : LinearIndependent (ZMod p) (fun k : Fin flatVecs.length => flatVecs[k.1]'k.2) := by
      rw [hflat_eq]; exact hfl_ind
    exact funext fun k => (Fintype.linearIndependent_iff.1 hind') cs (funext fun col => by
      have hc := congrFun h0 col
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.getD_eq_getElem?_getD] using hc) k
  have hflat_rk : c2RankZMod p e flatVecs = a₀ * dQ := by
    rw [c2RankZMod_eq_finrank_span, hflat_eq]
    let flatPts' : List (Fin e → ZMod p) :=
      (List.finRange a₀).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)
    have hfl_ind' : LinearIndependent (ZMod p) (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) := hfl_ind
    have hrng : Set.range (fun k : Fin flatPts'.length => flatPts'[k.1]'k.2) = {v | v ∈ flatPts'} := by
      ext w; constructor
      · rintro ⟨k, rfl⟩; exact List.getElem_mem k.2
      · intro hw; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hw; exact ⟨⟨k, hk⟩, rfl⟩
    have h1 := finrank_span_eq_card hfl_ind'; rw [hrng, Fintype.card_fin, hfl_len] at h1; exact h1
  have hvBas_top : Submodule.span K_Q (Set.range vBas) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hvBas_ind, Fintype.card_fin, Module.finrank_fin_fun])
  let basA : Module.Basis (Fin a₀) K_Q A := Module.Basis.mk hvBas_ind hvBas_top.ge
  have hcoords_of_slice : ∀ (x : Fin n) (u : A), τ x - τ src0 = u ⊗ₜ[K_q] w₀ →
      ∃ cs : List (ZMod p), c2CoordsInBasisZMod p e flatVecs (vecIdx x) = some cs ∧
        u = ∑ i : Fin a₀, eF (fun j => cs.getD (i.1 * dQ + j.1) 0) • vBas i := fun x u hxu => by
    have hin : ∃ cs : Fin flatVecs.length → ZMod p,
        vecIdx x = fun col => ∑ k : Fin flatVecs.length, cs k * (flatVecs.getD k.1 0) col := by
      let cA := basA.repr u
      refine ⟨fun k => eF.symm (cA ⟨k.1 / dQ, by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ a₀]; omega)⟩)
        ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩, ?_⟩
      have hu_exp : u = ∑ i : Fin a₀, cA i • vBas i := by
        simpa [basA, Module.Basis.coe_mk, cA] using (basA.sum_repr u).symm
      have hvx : vecIdx x = sliceMap u := by simp [sliceMap, hvec, hxu]
      rw [hvx, hu_exp, map_sum]
      have h1 : ∀ i : Fin a₀, sliceMap (cA i • vBas i) =
          ∑ j : Fin dQ, eF.symm (cA i) j • flatVecs.getD (i.1 * dQ + j.1) 0 := fun i => by
        have hci : cA i = ∑ j : Fin dQ, eF.symm (cA i) j • α j := by rw [← heF_apply, eF.apply_symm_apply]
        conv_lhs => rw [hci]
        rw [Finset.sum_smul, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsm : (eF.symm (cA i) j • α j) • vBas i = eF.symm (cA i) j • (α j • vBas i) := by
          exact smul_assoc _ _ _
        rw [hsm, map_smul]; congr 1
        have hlt_ij : i.1 * dQ + j.1 < flatVecs.length := by rw [hflat_len]; nlinarith [i.2, j.2]
        rw [List.getD_eq_getElem _ _ hlt_ij]
        have hget_f : flatVecs[i.1 * dQ + j.1]'hlt_ij = sliceMap (α j • vBas i) := by
          have haux : ∀ (l : List (Fin a₀)) (idx : ℕ) (hidx : idx < l.length * dQ),
              (l.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i))[idx]'(by
                have : ∀ l' : List (Fin a₀), (l'.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)).length = l'.length * dQ := fun l' => by
                  induction l' with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, add_comm]
                rw [this]; exact hidx) =
                sliceMap (α ⟨idx % dQ, Nat.mod_lt _ (by omega)⟩ • vBas (l[idx / dQ]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])))) := fun l => by
            induction l with
            | nil => intro _ h; simp at h
            | cons a' as' ih' =>
              intro idx hidx; simp only [List.flatMap_cons]
              by_cases hl : idx < dQ
              · rw [List.getElem_append_left (by simp [hl]), List.getElem_map, List.getElem_finRange]
                simp [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_finRange]
                rw [ih' (idx - dQ) (by simp only [List.length_cons, Nat.succ_mul] at hidx; omega)]
                have hm : (idx - dQ) % dQ = idx % dQ := by conv_rhs => rw [show idx = (idx - dQ) + dQ by omega]; rw [Nat.add_mod_right]
                have hd : idx / dQ = (idx - dQ) / dQ + 1 := by conv_lhs => rw [show idx = (idx - dQ) + dQ by omega]; rw [Nat.add_div_right _ (by omega)]
                simp [hm, hd]
          have h2 := haux (List.finRange a₀) (i.1 * dQ + j.1) (by simp; nlinarith [i.2, j.2])
          have hm : (i.1 * dQ + j.1) % dQ = j.1 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
          have hd : (i.1 * dQ + j.1) / dQ = i.1 := by rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega), Nat.div_eq_of_lt j.2, zero_add]
          have h3 : flatVecs[i.1 * dQ + j.1]'hlt_ij = ((List.finRange a₀).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i))[i.1 * dQ + j.1]'(by rw [← hflat_eq]; exact hlt_ij) := by
            congr 1
          rw [h3, h2]; simp [hm, hd]
        exact hget_f.symm
      simp_rw [h1]
      let ePair : (Fin a₀ × Fin dQ) ≃ Fin flatVecs.length :=
        { toFun := fun pr => ⟨pr.1.1 * dQ + pr.2.1, by rw [hflat_len]; nlinarith [pr.1.2, pr.2.2]⟩
          invFun := fun k => (⟨k.1 / dQ, by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ a₀]; omega)⟩,
            ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩)
          left_inv := fun ⟨i, j⟩ => Prod.ext
            (Fin.ext (by
              dsimp only
              rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega),
                Nat.div_eq_of_lt j.2, zero_add]))
            (Fin.ext (by
              dsimp only
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]))
          right_inv := fun k => Fin.ext (by
            dsimp only
            have h := Nat.div_add_mod k.1 dQ
            rw [mul_comm (k.1 / dQ) dQ]
            omega) }
      funext col; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_product', Finset.univ_product_univ]
      refine Fintype.sum_equiv ePair _ _ fun pr => ?_
      rcases pr with ⟨i, j⟩
      have hm : (i.1 * dQ + j.1) % dQ = j.1 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hd : (i.1 * dQ + j.1) / dQ = i.1 := by
        rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega),
          Nat.div_eq_of_lt j.2, zero_add]
      dsimp only [ePair]
      simp only [Equiv.coe_fn_mk]
      simp only [hm, hd]
    obtain ⟨csL, hcsL⟩ := Option.isSome_iff_exists.1 ((c2CoordsInBasisZMod_spec flatVecs hflat_lin _).2 hin)
    obtain ⟨_, hcs_eq⟩ := (c2CoordsInBasisZMod_spec flatVecs hflat_lin _).1 csL hcsL
    refine ⟨csL, hcsL, hslice_inj ?_⟩
    rw [show sliceMap u = vecIdx x by simp [sliceMap, hvec, hxu], hcs_eq]
    rw [map_sum]
    have h1 : ∀ i : Fin a₀, sliceMap (eF (fun j => csL.getD (i.1 * dQ + j.1) 0) • vBas i) =
        ∑ j : Fin dQ, csL.getD (i.1 * dQ + j.1) 0 • flatVecs.getD (i.1 * dQ + j.1) 0 := fun i => by
      rw [heF_apply, Finset.sum_smul, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsm : (csL.getD (i.1 * dQ + j.1) 0 • α j) • vBas i = csL.getD (i.1 * dQ + j.1) 0 • (α j • vBas i) := by
        exact smul_assoc _ _ _
      rw [hsm, map_smul]; congr 1
      have hlt_ij : i.1 * dQ + j.1 < flatVecs.length := by rw [hflat_len]; nlinarith [i.2, j.2]
      rw [List.getD_eq_getElem _ _ hlt_ij]
      have haux : ∀ (l : List (Fin a₀)) (idx : ℕ) (hidx : idx < l.length * dQ),
          (l.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i))[idx]'(by
            have : ∀ l' : List (Fin a₀), (l'.flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i)).length = l'.length * dQ := fun l' => by
              induction l' with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, add_comm]
            rw [this]; exact hidx) =
            sliceMap (α ⟨idx % dQ, Nat.mod_lt _ (by omega)⟩ • vBas (l[idx / dQ]'(Nat.div_lt_of_lt_mul (by rwa [mul_comm])))) := fun l => by
        induction l with
        | nil => intro _ h; simp at h
        | cons a' as' ih' =>
          intro idx hidx; simp only [List.flatMap_cons]
          by_cases hl : idx < dQ
          · rw [List.getElem_append_left (by simp [hl]), List.getElem_map, List.getElem_finRange]
            simp [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange]
            rw [ih' (idx - dQ) (by simp only [List.length_cons, Nat.succ_mul] at hidx; omega)]
            have hm : (idx - dQ) % dQ = idx % dQ := by conv_rhs => rw [show idx = (idx - dQ) + dQ by omega]; rw [Nat.add_mod_right]
            have hd : idx / dQ = (idx - dQ) / dQ + 1 := by conv_lhs => rw [show idx = (idx - dQ) + dQ by omega]; rw [Nat.add_div_right _ (by omega)]
            simp [hm, hd]
      have h2 := haux (List.finRange a₀) (i.1 * dQ + j.1) (by simp; nlinarith [i.2, j.2])
      have hm : (i.1 * dQ + j.1) % dQ = j.1 := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
      have hd : (i.1 * dQ + j.1) / dQ = i.1 := by rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega), Nat.div_eq_of_lt j.2, zero_add]
      have h3 : flatVecs[i.1 * dQ + j.1]'hlt_ij = ((List.finRange a₀).flatMap fun i => (List.finRange dQ).map fun j => sliceMap (α j • vBas i))[i.1 * dQ + j.1]'(by rw [← hflat_eq]; exact hlt_ij) := by
        congr 1
      rw [h3, h2]; simp [hm, hd]
    simp_rw [h1]
    let ePair : (Fin a₀ × Fin dQ) ≃ Fin flatVecs.length :=
      { toFun := fun pr => ⟨pr.1.1 * dQ + pr.2.1, by rw [hflat_len]; nlinarith [pr.1.2, pr.2.2]⟩
        invFun := fun k => (⟨k.1 / dQ, by exact Nat.div_lt_of_lt_mul (by rw [mul_comm dQ a₀]; omega)⟩,
          ⟨k.1 % dQ, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨i, j⟩ => Prod.ext
          (Fin.ext (by
            dsimp only
            rw [add_comm (i.1 * dQ) j.1, Nat.add_mul_div_right j.1 i.1 (by omega),
              Nat.div_eq_of_lt j.2, zero_add]))
          (Fin.ext (by
            dsimp only
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]))
        right_inv := fun k => Fin.ext (by
          dsimp only
          change (k.1 / dQ) * dQ + k.1 % dQ = k.1
          have h := Nat.div_add_mod k.1 dQ
          rw [mul_comm (k.1 / dQ) dQ]
          omega) }
    funext col; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    refine (Fintype.sum_equiv ePair _ _ fun pr => ?_).symm
    rcases pr with ⟨i, j⟩
    rfl
  let toCoords (x : Fin n) :=
    (c2CoordsInBasisZMod p e flatVecs (vecIdx x)).map
      fun cs (i : Fin a₀) (j : Fin dQ) => cs.getD (i.1 * dQ + j.1) 0
  have hall_some : (a0.all fun x => (toCoords x).isSome) = true := List.all_eq_true.2 fun x hx => by
    obtain ⟨u, hu⟩ := (ha0_mem x).1 hx
    obtain ⟨cs, hcs, _⟩ := hcoords_of_slice x u hu
    simp [toCoords, hcs]
  refine ⟨basisGroups, fun x => (toCoords x).getD (fun _ _ => 0), vBas, ?_, hvBas_ind, hvBas_SA, hvBas_0, hbg_len,
    fun i => (hbg_spec i).1,
    fun i j => (hbg_spec i).2 j,
    fun x u hxu => by
      obtain ⟨cs, hcs, hu_eq⟩ := hcoords_of_slice x u hxu
      simpa [toCoords, hcs] using hu_eq⟩
  unfold c2AlignFQSpaceA
  change (let bg := c2AlignFQSpaceA.build n p e dQ a₀ vecIdx r0 alignTo a₀ [bPts0] (bPts0.map vecIdx);
          let fv := (bg.flatMap id).map vecIdx;
          if bg.length != a₀ || fv.length != a₀ * dQ || c2RankZMod p e fv != a₀ * dQ then none
          else
            let tc := fun x => Option.map (fun cs (i : Fin a₀) (j : Fin dQ) => cs.getD (i.1 * dQ + j.1) 0)
              (c2CoordsInBasisZMod p e fv (vecIdx x));
            if a0.all (fun x => (tc x).isSome) then some (bg, fun x => (tc x).getD (fun _ _ => 0)) else none) = _
  rw [hbg_eq]
  change (if basisGroups.length != a₀ || flatVecs.length != a₀ * dQ || c2RankZMod p e flatVecs != a₀ * dQ then none else _) = _
  rw [hbg_len, hflat_len, hflat_rk]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (if a0.all (fun x => (toCoords x).isSome) then some (basisGroups, fun x => (toCoords x).getD (fun _ _ => 0)) else none) = _
  rw [hall_some]; rfl

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

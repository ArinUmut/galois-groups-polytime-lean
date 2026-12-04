import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds

/-!
# Completeness of Projective Dimension & Coordinatization (`findDimFromPG?`, `coordinatizePG?`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarCoordComplete`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4PolarCoordComplete

/-! ## 1. `findDimFromPG?` & `coordinatizePG?` Completeness -/

/-- When `2 ≤ q`, `9 ≤ d`, and `N * (q - 1) = q ^ d - 1`, `findDimFromPG? q N = some d`. -/
theorem findDimFromPG?_complete {q d N : ℕ} (hq : 2 ≤ q) (hd9 : 9 ≤ d)
    (hN : N * (q - 1) = q ^ d - 1) : findDimFromPG? q N = some d := by
  have hN4 : 4 ≤ N := by
    have hq4 : 4 * q ≤ q ^ d := by
      have : 4 ≤ q ^ (d - 1) :=
        (show 4 ≤ 2 ^ 8 by norm_num).trans ((Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 8 ≤ d - 1)).trans
          (Nat.pow_le_pow_left hq _))
      calc 4 * q ≤ q ^ (d - 1) * q := Nat.mul_le_mul_right _ this
        _ = q ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
    have hmul : 4 * (q - 1) ≤ N * (q - 1) := by omega
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  unfold findDimFromPG?
  rw [ite_eq_right (by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)]
  have hgo : ∀ (k fuel : ℕ), 1 ≤ k → k ≤ d → d - k < fuel →
      findDimFromPG?.go q N k (q ^ k) fuel = some d := by
    intro k fuel
    induction fuel generalizing k with
    | zero => intro _ _ hlt; omega
    | succ f ih =>
      intro hk hkd hlt
      unfold findDimFromPG?.go
      by_cases heq : k = d
      · subst heq; simp only [hN, beq_self_eq_true, ↓reduceIte, hd9]
      · have hlt_kd : k < d := by omega
        have hpow_lt : q ^ k < q ^ d := Nat.pow_lt_pow_right (by omega) hlt_kd
        have h1 : (q ^ k - 1 == N * (q - 1)) = false := by
          rw [beq_eq_false_iff_ne, hN]; have := Nat.one_le_pow k q (by omega); omega
        have h2 : ¬ N * (q - 1) < q ^ k - 1 := by
          rw [hN]; have := Nat.one_le_pow k q (by omega); omega
        simp only [h1, Bool.false_eq_true, h2, ↓reduceIte, ← pow_succ]
        exact ih (k + 1) (by omega) (by omega) (by omega)
  have hdN : d - 1 < N + 2 := by
    have h1 : d ≤ q ^ (d - 1) := by
      have h2d : d ≤ 2 ^ (d - 1) := by
        clear * - hd9
        induction d, hd9 using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
            rw [← two_mul, ← pow_succ', show m - 1 + 1 = m by omega]
          rw [Nat.add_sub_cancel]; omega
      exact h2d.trans (Nat.pow_le_pow_left hq _)
    have hmul : d * (q - 1) ≤ N * (q - 1) := by
      rw [hN]
      have : q ^ (d - 1) * (q - 1) ≤ q ^ d - 1 := by
        zify [show 1 ≤ q by omega, show 1 ≤ q ^ d by exact Nat.one_le_pow d q (by omega)]
        have hp : (q : ℤ) ^ (d - 1) * q = (q : ℤ) ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
        have hge : 1 ≤ (q : ℤ) ^ (d - 1) := by exact_mod_cast Nat.one_le_pow (d - 1) q (by omega)
        nlinarith
      exact (Nat.mul_le_mul_right (q - 1) h1).trans this
    have : d ≤ N := Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  simpa [pow_one] using hgo 1 (N + 2) le_rfl (by omega) hdN

/-- Completeness of `coordinatizePG?`: if `(Fin N, linePG)` is line-isomorphic to `PG(d - 1, q)`
(`q = p ^ e`, `3 ≤ d`), then `coordinatizePG? q d linePG = some (ops, coord)` with a ring
isomorphism `eF : FFCarrier q ops ≃+* GaloisField p e` and linear equivalence `g : V ≃ₗ[K] V`
relating `coord x` to `g.symm (ψ x).rep` up to scalar. -/
theorem coordinatizePG?_complete {p e q d N : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hq : p ^ e = q)
    (hd3 : 3 ≤ d) {linePG : Fin N → Fin N → Fin N → Bool}
    (ψ : Fin N ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hψ : ∀ x y z : Fin N, linePG x y z = true ↔ OnLine (ψ x) (ψ y) (ψ z)) :
    ∃ (ops : PhaseC_HA.FFOps q) (coord : Fin N → Fin d → Fin q)
      (hOps : PhaseC_HA.checkFieldOps q ops = true),
      let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
      ∃ (eF : PhaseC_HA.FFCarrier q ops ≃+* GaloisField p e)
        (g : (Fin d → GaloisField p e) ≃ₗ[GaloisField p e] (Fin d → GaloisField p e)),
        coordinatizePG? q d linePG = some (ops, coord) ∧
        verifyProjCoordsB ops linePG coord = true ∧
        ∀ x : Fin N, ∃ c : (GaloisField p e)ˣ,
          (fun k => eF ⟨coord x k⟩) = (c : GaloisField p e) • g.symm (ψ x).rep := by
  classical
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega), hq]
  have hq2 : 2 ≤ q := by
    rw [← hq]; exact le_trans (Fact.out : p.Prime).two_le
      (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have hN_ne : N ≠ 0 := by
    intro h0
    let _ : Fintype (ℙ K (Fin d → K)) := Fintype.ofFinite _
    have hcard := Fintype.card_congr ψ; rw [Fintype.card_fin, h0] at hcard
    have hne : Nonempty (ℙ K (Fin d → K)) :=
      ⟨Projectivization.mk K (Pi.single (⟨0, by omega⟩ : Fin d) (1 : K) : Fin d → K)
        (fun h => one_ne_zero (by have h1 := congrFun h ⟨0, by omega⟩; simp only [Pi.single_eq_same] at h1; exact h1))⟩
    exact absurd hcard.symm (ne_of_gt Fintype.card_pos)
  have : NeZero N := ⟨hN_ne⟩
  let kd := d - 3
  have hkd : kd + 3 = d := by omega
  let castVec : (Fin d → K) ≃ₗ[K] (Fin (kd + 3) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hkd)
  let castProj : ℙ K (Fin d → K) ≃ ℙ K (Fin (kd + 3) → K) :=
    { toFun := Projectivization.map castVec.toLinearMap castVec.injective
      invFun := Projectivization.map castVec.symm.toLinearMap castVec.symm.injective
      left_inv := fun P => by induction P using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]
      right_inv := fun P => by induction P using Projectivization.ind with | h v hv => simp [Projectivization.map_mk] }
  let ψ0 : Fin N ≃ ℙ K (Fin (kd + 3) → K) := ψ.trans castProj
  have hψ0 : Geometry.IsLineIso (Geometry.LR linePG) OnLine ψ0 := by
    intro x y z _
    change linePG x y z = true ↔ OnLine (castProj (ψ x)) (castProj (ψ y)) (castProj (ψ z))
    rw [hψ x y z, ← Projectivization.mk_rep (ψ x), ← Projectivization.mk_rep (ψ y), ← Projectivization.mk_rep (ψ z)]
    change OnLine (Projectivization.mk K (ψ x).rep _) (Projectivization.mk K (ψ y).rep _) (Projectivization.mk K (ψ z).rep _) ↔
      OnLine (Projectivization.mk K (castVec (ψ x).rep) _) (Projectivization.mk K (castVec (ψ y).rep) _) (Projectivization.mk K (castVec (ψ z).rep) _)
    rw [onLine_mk_iff, onLine_mk_iff]
    exact ⟨fun ⟨s, t, hst⟩ => ⟨s, t, by rw [← map_smul, ← map_smul, ← map_add, hst]⟩,
      fun ⟨s, t, hst⟩ => ⟨s, t, castVec.injective (by rw [map_add, map_smul, map_smul, hst])⟩⟩
  let F := Geometry.gFrame linePG kd
  have hfr : Geometry.IsFrame (Geometry.LR linePG) F.e F.u := Geometry.isFrame_greedy linePG hψ0
  have hyf : Geometry.ThirdPts (Geometry.LR linePG) F.e F.yf := Geometry.thirdPts_yfC linePG hψ0
  obtain ⟨ψ', hψ', ⟨g0, hg0⟩, hE, hU, hadd_vs, hmul_vs, hcoord⟩ :=
    Geometry.coord_complete ψ0 hψ0 hfr hyf
  let τ : K → Fin N := fun t => ψ'.symm (Geometry.stdP K kd t)
  have hτB : ∀ t, Geometry.OnBase (Geometry.LR linePG) F.e (τ t) := fun t =>
    (Geometry.onBase_iff hψ' hE _).2 ⟨t, rfl⟩
  have hτinj : Function.Injective τ := fun s t h => Geometry.stdP_injective (ψ'.symm.injective h)
  let σ : Fin N → K := fun z => if h : ∃ t, z = τ t then h.choose else 0
  have hστ : ∀ t, σ (τ t) = t := fun t => by
    have h : ∃ t', τ t = τ t' := ⟨t, rfl⟩
    simp only [σ, h, ↓reduceDIte]; exact hτinj h.choose_spec.symm
  have hσ_inj : ∀ s t, Geometry.OnBase (Geometry.LR linePG) F.e s →
      Geometry.OnBase (Geometry.LR linePG) F.e t → σ s = σ t → s = t := by
    intro s t hs ht hst
    obtain ⟨a, rfl⟩ := (Geometry.onBase_iff hψ' hE s).1 hs
    obtain ⟨b, rfl⟩ := (Geometry.onBase_iff hψ' hE t).1 ht
    rw [hστ, hστ] at hst; rw [hst]
  have he0_τ : F.e (Geometry.i0 kd) = τ 0 := by
    apply ψ'.injective; rw [hE]; simp only [τ, Equiv.apply_symm_apply]; exact Geometry.stdE0
  have hu1_τ : F.u (Geometry.i1 kd) = τ 1 := by
    apply ψ'.injective; rw [hU]; simp only [τ, Equiv.apply_symm_apply]
    unfold Geometry.stdU Geometry.stdP Geometry.pt; congr 1
    simp [Geometry.vec, Geometry.ev, (Geometry.i01 kd).symm]
  have hD : Geometry.PData linePG F σ ψ' :=
    { base := fun x i => by
        obtain ⟨c, -, -, hci⟩ := hcoord x
        rw [Geometry.cvec, Geometry.coordWithC_eq, hci]; exact hτB (c i)
      closed := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.addP, Geometry.vsAddC_eq, Geometry.mulP, Geometry.vsMulC_eq, hadd_vs, hmul_vs]
        exact ⟨hτB _, hτB _⟩
      add := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.addP, Geometry.vsAddC_eq, hadd_vs, hστ, hστ, hστ]
      mul := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.mulP, Geometry.vsMulC_eq, hmul_vs, hστ, hστ, hστ]
      zero := by show σ (F.e (Geometry.i0 kd)) = 0; rw [he0_τ, hστ]
      zeroB := by show Geometry.OnBase (Geometry.LR linePG) F.e (F.e (Geometry.i0 kd)); rw [he0_τ]; exact hτB 0
      one := by show σ (F.u (Geometry.i1 kd)) = 1; rw [hu1_τ, hστ]
      oneB := by show Geometry.OnBase (Geometry.LR linePG) F.e (F.u (Geometry.i1 kd)); rw [hu1_τ]; exact hτB 1
      inj := hσ_inj
      surj := fun c => ⟨τ c, hτB c, hστ c⟩
      coord := fun x => by
        obtain ⟨c, hc, hcx, hci⟩ := hcoord x
        have hsv : Geometry.sv σ (Geometry.cvec linePG F x) = c := by
          funext i; show σ (Geometry.coordWithC linePG F.e F.u F.yf x i) = c i
          rw [Geometry.coordWithC_eq, hci, hστ]
        refine ⟨by rw [hsv]; exact hc, ?_⟩
        rw [← hcx]; exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul, hsv]⟩ }
  set base := Geometry.baseList linePG F
  have hbase_nd : base.Nodup := (List.nodup_finRange N).filter _
  have hbase_mem : ∀ z, z ∈ base ↔ Geometry.OnBase (Geometry.LR linePG) F.e z := fun z =>
    Geometry.mem_baseList linePG F
  have hlen : base.length = q := by
    have hbij : Function.Bijective (fun a : Fin base.length => σ (base[a.1]'a.2)) :=
      ⟨fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hbase_nd).1
        (hD.inj _ _ ((hbase_mem _).1 (List.getElem_mem a.2)) ((hbase_mem _).1 (List.getElem_mem b.2)) hab)),
       fun c => by
        obtain ⟨s, hsB, hsc⟩ := hD.surj c
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hbase_mem s).2 hsB)
        exact ⟨⟨idx, hidx⟩, by simp only [hget, hsc]⟩⟩
    have := Fintype.card_of_bijective hbij; rw [Fintype.card_fin, hcardK] at this; exact this
  let toQ : Fin N → Fin q := fun z =>
    let idx := base.idxOf z
    if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
  let fromQ : Fin q → Fin N := fun a => base[a.1]'(hlen ▸ a.2)
  let eK : Fin q → K := fun a => σ (fromQ a)
  have hfromQ_B : ∀ a : Fin q, Geometry.OnBase (Geometry.LR linePG) F.e (fromQ a) := fun a =>
    (hbase_mem _).1 (List.getElem_mem _)
  have heK_inj : Function.Injective eK := fun a b hab =>
    Fin.ext ((List.Nodup.getElem_inj_iff hbase_nd).1 (hD.inj _ _ (hfromQ_B a) (hfromQ_B b) hab))
  have heK_surj : Function.Surjective eK := fun c => by
    obtain ⟨s, hsB, hsc⟩ := hD.surj c
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hbase_mem s).2 hsB)
    exact ⟨⟨idx, hlen ▸ hidx⟩, by simp only [eK, fromQ, hget, hsc]⟩
  have htoQ_spec : ∀ z : Fin N, Geometry.OnBase (Geometry.LR linePG) F.e z → eK (toQ z) = σ z := fun z hz => by
    have hmem : z ∈ base := (hbase_mem z).2 hz
    have hlt : base.idxOf z < q := hlen ▸ List.idxOf_lt_length_of_mem hmem
    simp only [eK, toQ, hlt, ↓reduceDIte, fromQ, List.getElem_idxOf]
  let zeroQ := toQ (Geometry.zeroP F)
  let oneQ := toQ (Geometry.oneP F)
  let addQ : Fin q → Fin q → Fin q := fun a b => toQ (Geometry.addP linePG F (fromQ a) (fromQ b))
  let mulQ : Fin q → Fin q → Fin q := fun a b => toQ (Geometry.mulP linePG F (fromQ a) (fromQ b))
  let negQ : Fin q → Fin q := fun a => ((List.finRange q).find? fun b => addQ a b == zeroQ).getD zeroQ
  let invQ : Fin q → Fin q := fun a =>
    if a == zeroQ then zeroQ else ((List.finRange q).find? fun b => mulQ a b == oneQ).getD zeroQ
  let ops : PhaseC_HA.FFOps q := ⟨zeroQ, oneQ, addQ, negQ, mulQ, invQ⟩
  let coord : Fin N → Fin d → Fin q := fun x k => toQ (Geometry.cvec linePG F x ⟨k.1, by omega⟩)
  have he0 : eK ops.zero = 0 := (htoQ_spec _ hD.zeroB).trans hD.zero
  have he1 : eK ops.one = 1 := (htoQ_spec _ hD.oneB).trans hD.one
  have heAdd : ∀ a b, eK (ops.add a b) = eK a + eK b := fun a b =>
    (htoQ_spec _ (hD.closed _ _ (hfromQ_B a) (hfromQ_B b)).1).trans (hD.add _ _ (hfromQ_B a) (hfromQ_B b))
  have heMul : ∀ a b, eK (ops.mul a b) = eK a * eK b := fun a b =>
    (htoQ_spec _ (hD.closed _ _ (hfromQ_B a) (hfromQ_B b)).2).trans (hD.mul _ _ (hfromQ_B a) (hfromQ_B b))
  have heNeg : ∀ a, eK (ops.neg a) = -eK a := fun a => by
    obtain ⟨b0, hb0⟩ := heK_surj (-eK a)
    have hsat : (addQ a b0 == zeroQ) = true := beq_iff_eq.2 (heK_inj (by rw [heAdd, hb0, add_neg_cancel, he0]))
    cases hfd : (List.finRange q).find? (fun b => addQ a b == zeroQ) with
    | none => exact absurd hsat (by have := List.find?_eq_none.1 hfd b0 (List.mem_finRange b0); simp [this])
    | some b =>
      have hb : addQ a b = zeroQ := by simpa using List.find?_some hfd
      change eK (((List.finRange q).find? fun b => addQ a b == zeroQ).getD zeroQ) = -eK a
      rw [hfd, Option.getD_some]
      exact eq_neg_of_add_eq_zero_right (by rw [← heAdd]; change eK (addQ a b) = 0; rw [hb]; exact he0)
  have heInv : ∀ a, a ≠ ops.zero → eK (ops.inv a) = (eK a)⁻¹ := fun a ha => by
    have haK : eK a ≠ 0 := fun h0 => ha (heK_inj (h0.trans he0.symm))
    obtain ⟨b0, hb0⟩ := heK_surj (eK a)⁻¹
    have hsat : (mulQ a b0 == oneQ) = true := beq_iff_eq.2 (heK_inj (by rw [heMul, hb0, mul_inv_cancel₀ haK, he1]))
    cases hfd : (List.finRange q).find? (fun b => mulQ a b == oneQ) with
    | none => exact absurd hsat (by have := List.find?_eq_none.1 hfd b0 (List.mem_finRange b0); simp [this])
    | some b =>
      have hb : mulQ a b = oneQ := by simpa using List.find?_some hfd
      have ha' : a ≠ zeroQ := ha
      change eK (if a == zeroQ then zeroQ else ((List.finRange q).find? fun b => mulQ a b == oneQ).getD zeroQ) = (eK a)⁻¹
      rw [ite_eq_right (by simp [ha']), hfd, Option.getD_some]
      exact eq_inv_of_mul_eq_one_right (by rw [← heMul]; change eK (mulQ a b) = 1; rw [hb]; exact he1)
  have hOps : PhaseC_HA.checkFieldOps q ops = true :=
    PhaseC_HA.checkFieldOps_of_equiv ops eK heK_inj he0 he1 heAdd heNeg heMul heInv
  let _ : Field (PhaseC_HA.FFCarrier q ops) := ops.toField hOps
  let fHom : PhaseC_HA.FFCarrier q ops →+* K :=
    { toFun := fun a => eK a.val
      map_one' := he1, map_mul' := fun a b => heMul a.val b.val
      map_zero' := he0, map_add' := fun a b => heAdd a.val b.val }
  let eF : PhaseC_HA.FFCarrier q ops ≃+* K :=
    RingEquiv.ofBijective fHom
      ⟨fun a b h => PhaseC_HA.FFCarrier.ext (heK_inj h),
       fun c => let ⟨a, ha⟩ := heK_surj c; ⟨⟨a⟩, ha⟩⟩
  have hcoord_eq : ∀ x (k : Fin d), eK (coord x k) = Geometry.sv σ (Geometry.cvec linePG F x) ⟨k.1, by omega⟩ :=
    fun x k => htoQ_spec _ (hD.base x ⟨k.1, by omega⟩)
  have hvec_ne : ∀ x : Fin N, ∃ k : Fin d, coord x k ≠ ops.zero := fun x => by
    obtain ⟨hc, -⟩ := hD.coord x
    by_contra hall; push Not at hall; apply hc; funext j
    have h1 := hcoord_eq x ⟨j.1, by omega⟩; rw [hall ⟨j.1, by omega⟩, he0] at h1; exact h1.symm
  have hcollin_iff : ∀ (u v : Fin d → Fin q), (∃ k, u k ≠ ops.zero) →
      (collinOps ops u v = true ↔ ∃ c : Kˣ, (fun k => eK (v k)) = (c : K) • (fun k => eK (u k))) := by
    intro u v ⟨k0, hk0⟩; unfold collinOps
    cases hfd : (List.finRange d).find? (fun i => u i != ops.zero) with
    | none => exfalso; have := List.find?_eq_none.1 hfd k0 (List.mem_finRange k0); simp [hk0] at this
    | some i0 =>
      have hi0 : u i0 ≠ ops.zero := by simpa using List.find?_some hfd
      have hi0K : eK (u i0) ≠ 0 := fun h0 => hi0 (heK_inj (h0.trans he0.symm))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hv0, hall⟩
        have hv0K : eK (v i0) ≠ 0 := fun h0 => hv0 (heK_inj (h0.trans he0.symm))
        refine ⟨Units.mk0 (eK (v i0) / eK (u i0)) (div_ne_zero hv0K hi0K), funext fun k => ?_⟩
        have hk := congrArg eK (hall k); rw [heMul, heMul] at hk
        simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0]; field_simp [hi0K]; linear_combination -hk
      · rintro ⟨c, hc⟩
        have hvi0 : eK (v i0) = (c : K) * eK (u i0) := congrFun hc i0
        refine ⟨fun h0 => mul_ne_zero c.ne_zero hi0K (by rw [← hvi0, h0, he0]), fun k => heK_inj ?_⟩
        rw [heMul, heMul, hvi0, congrFun hc k]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hv_mk : ∀ x : Fin N, ∃ hc : (fun k : Fin (kd + 3) => eK (coord x ⟨k.1, by omega⟩)) ≠ 0,
      ψ' x = Projectivization.mk K _ hc := fun x => by
    obtain ⟨hc, hψx⟩ := hD.coord x
    have heq : (fun k : Fin (kd + 3) => eK (coord x ⟨k.1, by omega⟩)) = Geometry.sv σ (Geometry.cvec linePG F x) :=
      funext fun k => hcoord_eq x ⟨k.1, by omega⟩
    exact ⟨heq.symm ▸ hc, by simpa [heq] using hψx⟩
  have hN_card : N * (q - 1) = q ^ d - 1 := by
    have hmul := card_projectivization_mul_g4 K d; rw [hcardK] at hmul
    have hN_eq : N = Nat.card (ℙ K (Fin d → K)) := by
      rw [← Nat.card_congr ψ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hN_eq]; exact hmul
  have hv_ok : verifyProjCoordsB ops linePG coord = true := by
    unfold verifyProjCoordsB
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      List.any_eq_true, true_and, bne_iff_ne, ne_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨hq2, hd3⟩, hN_card⟩, hOps⟩, hvec_ne⟩, fun x y => ?_⟩, fun x y z => ?_⟩
    · apply Bool.eq_iff_iff.2
      rw [hcollin_iff _ _ (hvec_ne x), beq_iff_eq]
      obtain ⟨hcx, hψx⟩ := hv_mk x; obtain ⟨hcy, hψy⟩ := hv_mk y
      constructor
      · rintro ⟨c, hc⟩; apply ψ'.injective; rw [hψx, hψy]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c⁻¹, funext fun k => by
          have := congrFun hc ⟨k.1, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def] at this ⊢
          rw [this, ← mul_assoc, Units.inv_mul, one_mul]⟩
      · rintro rfl; exact ⟨1, by simp⟩
    · apply Bool.eq_iff_iff.2
      have hline_ψ' : linePG x y z = true ↔ OnLine (ψ' x) (ψ' y) (ψ' z) := by
        by_cases hxy : x = y
        · subst hxy
          have h1 := hψ x x z
          have h2 : OnLine (ψ x) (ψ x) (ψ z) ↔ ψ z = ψ x := by
            constructor
            · intro h; rw [← Projectivization.mk_rep (ψ x), ← Projectivization.mk_rep (ψ z), onLine_mk_iff] at h
              obtain ⟨s, t, hst⟩ := h
              have hst' : (s + t) • (ψ x).rep = (ψ z).rep := by rw [add_smul]; exact hst
              have hnz : s + t ≠ 0 := fun h0 => (ψ z).rep_ne_zero (by rw [← hst', h0, zero_smul])
              rw [← Projectivization.mk_rep (ψ z), ← Projectivization.mk_rep (ψ x)]
              exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 (s + t) hnz, hst'⟩
            · rintro h; rw [h]; exact onLine_left _ _
          have h3 : OnLine (ψ' x) (ψ' x) (ψ' z) ↔ ψ' z = ψ' x := by
            constructor
            · intro h; rw [← Projectivization.mk_rep (ψ' x), ← Projectivization.mk_rep (ψ' z), onLine_mk_iff] at h
              obtain ⟨s, t, hst⟩ := h
              have hst' : (s + t) • (ψ' x).rep = (ψ' z).rep := by rw [add_smul]; exact hst
              have hnz : s + t ≠ 0 := fun h0 => (ψ' z).rep_ne_zero (by rw [← hst', h0, zero_smul])
              rw [← Projectivization.mk_rep (ψ' z), ← Projectivization.mk_rep (ψ' x)]
              exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 (s + t) hnz, hst'⟩
            · rintro h; rw [h]; exact onLine_left _ _
          rw [h1, h2, h3]; exact ⟨fun h => by rw [ψ.injective h], fun h => by rw [ψ'.injective h]⟩
        · exact hψ' x y z hxy
      rw [hline_ψ']
      obtain ⟨hcx, hψx⟩ := hv_mk x; obtain ⟨hcy, hψy⟩ := hv_mk y; obtain ⟨hcz, hψz⟩ := hv_mk z
      rw [hψx, hψy, hψz, onLine_mk_iff]
      unfold onLineOps
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        hcollin_iff _ _ (hvec_ne z)]
      constructor
      · rintro ⟨s, t, hst⟩
        by_cases hs0 : s = 0
        · rw [hs0, zero_smul, zero_add] at hst
          have ht0 : t ≠ 0 := fun h0 => hcz (by rw [← hst, h0, zero_smul])
          left; right; refine ⟨Units.mk0 t⁻¹ (inv_ne_zero ht0), funext fun k => ?_⟩
          have hk := congrFun hst ⟨k.1, by omega⟩
          simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0] at hk ⊢
          rw [← hk, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
        · by_cases ht0 : t = 0
          · rw [ht0, zero_smul, add_zero] at hst
            left; left; refine ⟨Units.mk0 s⁻¹ (inv_ne_zero hs0), funext fun k => ?_⟩
            have hk := congrFun hst ⟨k.1, by omega⟩
            simp only [Pi.smul_apply, smul_eq_mul, Units.val_mk0] at hk ⊢
            rw [← hk, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
          · right
            obtain ⟨tq, htq⟩ := heK_surj (t / s)
            refine ⟨tq, Units.mk0 s⁻¹ (inv_ne_zero hs0), funext fun k => ?_⟩
            have hk : s * eK (coord x k) + t * eK (coord y k) = eK (coord z k) := by
              have h0 := congrFun hst ⟨k.1, by omega⟩
              simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h0
            simp only [heAdd, heMul, htq, Pi.smul_apply, smul_eq_mul, Units.val_mk0]
            rw [← hk]; field_simp [hs0]
      · rintro ((⟨c, hc⟩ | ⟨c, hc⟩) | ⟨tq, c, hc⟩)
        · refine ⟨(c : K)⁻¹, 0, funext fun k => ?_⟩
          have hk := congrFun hc ⟨k.1, by omega⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at hk ⊢
          rw [hk, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
        · refine ⟨0, (c : K)⁻¹, funext fun k => ?_⟩
          have hk := congrFun hc ⟨k.1, by omega⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add] at hk ⊢
          rw [hk, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
        · refine ⟨(c : K)⁻¹, (c : K)⁻¹ * eK tq, funext fun k => ?_⟩
          have hk := congrFun hc ⟨k.1, by omega⟩
          simp only [heAdd, heMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
          have h1 : (c : K)⁻¹ * (eK (coord x ⟨k.1, by omega⟩) + eK tq * eK (coord y ⟨k.1, by omega⟩)) =
              eK (coord z ⟨k.1, by omega⟩) := by rw [hk, ← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
          linear_combination h1
  -- Linear equivalence `g : (Fin d → K) ≃ₗ[K] (Fin d → K)` from `castVec` and `g0`.
  let g : (Fin d → K) ≃ₗ[K] (Fin d → K) := castVec.trans (g0.trans castVec.symm)
  refine ⟨ops, coord, hOps, eF, g, ?_, hv_ok, fun x => ?_⟩
  · unfold coordinatizePG?
    rw [dite_eq_right hN_ne, dite_eq_right (by omega), dite_eq_right (by omega)]
    dsimp only
    rw [dite_eq_left hlen]
    change (if verifyProjCoordsB ops linePG coord = true then some (ops, coord) else none) = some (ops, coord)
    rw [ite_eq_left hv_ok]
  · obtain ⟨hcx, hψx⟩ := hv_mk x
    have hψ'x : ψ' x = Projectivization.mk K (g0.symm (castVec (ψ x).rep))
        (g0.symm.map_ne_zero_iff.2 (castVec.map_ne_zero_iff.2 (ψ x).rep_ne_zero)) := by
      rw [hg0]; change (Geometry.projPerm g0).symm (castProj (ψ x)) = _
      conv_lhs => rw [← Projectivization.mk_rep (ψ x)]
      rfl
    rw [hψx] at hψ'x
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hψ'x
    refine ⟨c, funext fun k => ?_⟩
    have hk := congrFun hc ⟨k.1, by omega⟩
    have hgsym : g.symm (ψ x).rep k = g0.symm (castVec (ψ x).rep) ⟨k.1, by omega⟩ := rfl
    change eK (coord x k) = (c : K) * g.symm (ψ x).rep k
    rw [hgsym, ← hk]; rfl


/-- Shared line-size helper for `PG(d - 1, q)` (`q = p^e`). -/
theorem line_size_PG {p e d N : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hN2 : 2 ≤ N)
    {linePG : Fin N → Fin N → Fin N → Bool}
    (ιPG : Fin N ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hline : ∀ x y z : Fin N, linePG x y z = true ↔ OnLine (ιPG x) (ιPG y) (ιPG z)) :
    ((List.finRange N).filter (linePG ⟨0, by omega⟩ ⟨1, by omega⟩)).length - 1 = p ^ e := by
  classical
  let K := GaloisField p e; let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  let u := (ιPG ⟨0, by omega⟩).rep; let v := (ιPG ⟨1, by omega⟩).rep
  have hne : ιPG ⟨0, by omega⟩ ≠ ιPG ⟨1, by omega⟩ := fun h => by
    have := ιPG.injective h; simp [Fin.ext_iff] at this
  have hli : ∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    by_contra h; push Not at h
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at hab; exact h ha ((smul_eq_zero.1 hab).resolve_right (ιPG ⟨1, by omega⟩).rep_ne_zero)
    · have hb : b ≠ 0 := fun h0 => by
        rw [h0, zero_smul, add_zero] at hab
        exact ha ((smul_eq_zero.1 hab).resolve_right (ιPG ⟨0, by omega⟩).rep_ne_zero)
      apply hne; rw [← Projectivization.mk_rep (ιPG ⟨0, by omega⟩), ← Projectivization.mk_rep (ιPG ⟨1, by omega⟩)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 (-b / a) (div_ne_zero (neg_ne_zero.2 hb) ha), by
        rw [Units.smul_def, Units.val_mk0, div_eq_inv_mul, mul_smul, neg_smul]
        have h1 : a • u = -(b • v) := eq_neg_of_add_eq_zero_left hab
        change a⁻¹ • -(b • v) = u
        rw [← h1, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩
  let L := (List.finRange N).filter (linePG ⟨0, by omega⟩ ⟨1, by omega⟩)
  have hnd : L.Nodup := (List.nodup_finRange N).filter _
  let φL : Option K → Fin N := fun o =>
    match o with
    | none => ⟨1, by omega⟩
    | some t => ιPG.symm (Projectivization.mk K (u + t • v) (fun h0 => one_ne_zero (hli 1 t (by simpa using h0)).1))
  have hφL_inj : Function.Injective φL := fun o1 o2 ho => by
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some t =>
        have h1 := congrArg ιPG ho; simp only [φL, Equiv.apply_symm_apply] at h1
        rw [← Projectivization.mk_rep (ιPG ⟨1, by omega⟩)] at h1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
        have hc' : (c : K) • (u + t • v) = v := by simpa [Units.smul_def] using hc
        rw [smul_add, smul_smul] at hc'
        have hzero : (c : K) • u + ((c : K) * t - 1) • v = 0 := by
          rw [sub_smul, one_smul]
          calc (c : K) • u + (((c : K) * t) • v - v) = ((c : K) • u + ((c : K) * t) • v) - v := by abel
            _ = v - v := by rw [hc']
            _ = 0 := sub_self v
        exact absurd (hli c ((c : K) * t - 1) hzero).1 c.ne_zero
    | some t1 =>
      cases o2 with
      | none =>
        have h1 := congrArg ιPG ho; simp only [φL, Equiv.apply_symm_apply] at h1
        rw [← Projectivization.mk_rep (ιPG ⟨1, by omega⟩)] at h1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1.symm
        have hc' : (c : K) • (u + t1 • v) = v := by simpa [Units.smul_def] using hc
        rw [smul_add, smul_smul] at hc'
        have hzero : (c : K) • u + ((c : K) * t1 - 1) • v = 0 := by
          rw [sub_smul, one_smul]
          calc (c : K) • u + (((c : K) * t1) • v - v) = ((c : K) • u + ((c : K) * t1) • v) - v := by abel
            _ = v - v := by rw [hc']
            _ = 0 := sub_self v
        exact absurd (hli c ((c : K) * t1 - 1) hzero).1 c.ne_zero
      | some t2 =>
        have h1 := congrArg ιPG ho; simp only [φL, Equiv.apply_symm_apply] at h1
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 h1
        have hc' : (c : K) • (u + t2 • v) = u + t1 • v := by simpa [Units.smul_def] using hc
        rw [smul_add, smul_smul] at hc'
        have hzero : ((c : K) - 1) • u + ((c : K) * t2 - t1) • v = 0 := by
          rw [sub_smul, sub_smul, one_smul]
          have hsub : ((c : K) • u + ((c : K) * t2) • v) - (u + t1 • v) = 0 := sub_eq_zero.2 hc'
          rw [← hsub]; abel
        have h0 := hli ((c : K) - 1) ((c : K) * t2 - t1) hzero
        have hc1 : (c : K) = 1 := sub_eq_zero.1 h0.1
        have h2 := h0.2; rw [hc1, one_mul, sub_eq_zero] at h2; rw [h2]
  have hφL_mem : ∀ o, φL o ∈ L := fun o => by
    simp only [L, List.mem_filter, List.mem_finRange, true_and, hline]
    cases o with
    | none => exact onLine_right _ _
    | some t =>
      simp only [φL, Equiv.apply_symm_apply]
      rw [← Projectivization.mk_rep (ιPG ⟨0, by omega⟩), ← Projectivization.mk_rep (ιPG ⟨1, by omega⟩), onLine_mk_iff]
      exact ⟨1, t, by simp [u, v]⟩
  have hφL_surj : ∀ z ∈ L, ∃ o, φL o = z := fun z hz => by
    have hon := (hline _ _ z).1 (List.mem_filter.1 hz).2
    rw [← Projectivization.mk_rep (ιPG ⟨0, by omega⟩), ← Projectivization.mk_rep (ιPG ⟨1, by omega⟩),
      ← Projectivization.mk_rep (ιPG z), onLine_mk_iff] at hon
    obtain ⟨a, b, hab⟩ := hon
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at hab
      have hb : b ≠ 0 := fun h0 => (ιPG z).rep_ne_zero (by rw [← hab, h0, zero_smul])
      refine ⟨none, ιPG.injective ?_⟩
      rw [← Projectivization.mk_rep (ιPG ⟨1, by omega⟩), ← Projectivization.mk_rep (ιPG z)]
      exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 b hb, hab⟩).symm
    · refine ⟨some (b / a), ιPG.injective ?_⟩
      simp only [φL, Equiv.apply_symm_apply]; rw [← Projectivization.mk_rep (ιPG z)]
      exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 a ha, by
        rw [Units.smul_def, Units.val_mk0, smul_add, smul_smul, mul_div_cancel₀ _ ha]; exact hab⟩).symm
  have hcard : L.length = p ^ e + 1 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hbij : Option K ≃ {z // z ∈ L.toFinset} :=
      Equiv.ofBijective (fun o => ⟨φL o, List.mem_toFinset.2 (hφL_mem o)⟩)
        ⟨fun a b h => hφL_inj (congrArg Subtype.val h),
         fun ⟨z, hz⟩ => let ⟨o, ho⟩ := hφL_surj z (List.mem_toFinset.1 hz); ⟨o, Subtype.ext ho⟩⟩
    rw [← Fintype.card_coe L.toFinset, ← Fintype.card_congr hbij, Fintype.card_option, hcardK]
  change L.length - 1 = p ^ e; omega


end G4PolarCoordComplete

end GaloisGroups.E2E.Primitive

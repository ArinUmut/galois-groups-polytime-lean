import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.GeomForm

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Transvection Action and `S`-Parity
(`OuterShared.Orth2fKSN.GeomScheme`)

This module derives the transvection action and Dickson-sign properties on `S` directly from
`ValidOrth2fQuad inp`:

1. `transvF2q_eq`: exact correspondence between `transvF2q` and `qs.transv w`.
2. `ValidOrth2fQuad.transvAct_proj`, `ValidOrth2fQuad.transvAct_invol`, and
   `ValidOrth2fQuad.checkTransvInv_true`: projective equivalence of `buildTransvActFromTable`
   with `qs.transv w` and involutivity (`checkTransvInv = true`).
3. `ValidOrth2fQuad.transvPerm` and `ValidOrth2fQuad.transvPerm_sign`: fixed-point count
   `(q^{2m₀ - 2} - 1) / (q - 1)` and even permutation parity on `S` (`sign = 1`) whenever
   `3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q)`.
-/

set_option autoImplicit false

open scoped BigOperators Classical
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

theorem f2q_zero_def' {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h) :
    (0 : F2qCarrier ops) = ⟨ops.zero⟩ := by subst hF; rfl

theorem f2q_add_def' {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (a b : Fin q) :
    (F2qCarrier.mk a : F2qCarrier ops) + ⟨b⟩ = ⟨ops.add a b⟩ := by subst hF; rfl

theorem f2q_mul_def' {q : ℕ} {ops : F2qOps q} (h : checkF2qOps ops = true)
    [instF : Field (F2qCarrier ops)] (hF : instF = F2qOps.toField ops h)
    (a b : Fin q) :
    (F2qCarrier.mk a : F2qCarrier ops) * ⟨b⟩ = ⟨ops.mul a b⟩ := by subst hF; rfl

/-! ## 1. Transvection Action, Involutivity, and `S`-Parity -/

section TransvectionAction

theorem transvF2q_eq {n q : ℕ} {ops : F2qOps q} {qMat : Fin n → Fin n → Fin q}
    (h : checkF2qOps ops = true) [instF : Field (F2qCarrier ops)]
    (hF : instF = F2qOps.toField ops h) [CharP (F2qCarrier ops) 2]
    (w v : Fin n → Fin q) (hw : evalQuadF2q ops qMat w = ops.one) :
    let qs := toChar2QuadSpace ops qMat h hF
    (fun i => (⟨transvF2q ops qMat w v i⟩ : F2qCarrier ops)) =
      qs.transv (fun i => ⟨w i⟩) ((toChar2QuadSpace_Q_eq_one_iff h hF w).2 hw)
        (fun i => ⟨v i⟩) := by
  intro qs
  funext i
  rw [qs.transv_apply]
  have hB : qs.B (fun i => ⟨v i⟩) (fun i => ⟨w i⟩) = ⟨evalPolarF2q ops qMat v w⟩ := by
    subst hF; rfl
  change (F2qCarrier.mk (ops.add (v i) (ops.mul (evalPolarF2q ops qMat v w) (w i))) : F2qCarrier ops) =
    ⟨v i⟩ + qs.B (fun i => ⟨v i⟩) (fun i => ⟨w i⟩) * ⟨w i⟩
  rw [hB, f2q_mul_def' h hF, f2q_add_def' h hF]

/-- Uniqueness of projective representative in `inp.sReps`. -/
theorem ValidOrth2fQuad.sRep_unique_of_projEqB {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (i j : Fin inp.sReps.length) {v : Fin (2 * inp.m₀) → Fin inp.q}
    (hi : projEqB inp.ops inp.sReps[i] v = true)
    (hj : projEqB inp.ops inp.sReps[j] v = true) : i = j := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  obtain ⟨ci, hci, hsi⟩ := (projEqB_iff hv.hops rfl inp.sReps[i] v).1 hi
  obtain ⟨cj, hcj, hsj⟩ := (projEqB_iff hv.hops rfl inp.sReps[j] v).1 hj
  have hij : projEqB inp.ops inp.sReps[i] inp.sReps[j] = true := by
    rw [projEqB_iff hv.hops rfl]
    refine ⟨ci * cj⁻¹, mul_ne_zero hci (inv_ne_zero hcj), ?_⟩
    rw [hsi, hsj, smul_smul, mul_assoc, inv_mul_cancel₀ hcj, mul_one]
  by_contra hne
  have hf := hv.hsReps_pair_nonprop i j hne
  rw [hij] at hf
  simp at hf

/-- Uniqueness of `(i, c)` when `c • sReps[i] = d • sReps[j]`. -/
theorem ValidOrth2fQuad.sRep_unique_of_smul {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    (i j : Fin inp.sReps.length) (c d : F2qCarrier inp.ops) (hc : c ≠ 0) (hd : d ≠ 0)
    (hcd : c • (fun k => (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)) =
      d • (fun k => (⟨inp.sReps[j] k⟩ : F2qCarrier inp.ops))) :
    i = j ∧ c = d := by
  have hz := f2q_zero_def' hv.hops hF
  have hij_prop : projEqB inp.ops inp.sReps[i] inp.sReps[j] = true := by
    rw [projEqB_iff hv.hops hF]
    refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_⟩
    have hcalc : (fun k => (⟨inp.sReps[i] k⟩ : F2qCarrier inp.ops)) =
        (c⁻¹ * d) • (fun k => ⟨inp.sReps[j] k⟩) := by
      rw [← smul_smul, ← hcd, smul_smul, inv_mul_cancel₀ hc, one_smul]
    convert hcalc
  have hij : i = j := by
    by_contra hne
    have hf := hv.hsReps_pair_nonprop i j hne
    rw [hij_prop] at hf
    simp at hf
  subst hij
  refine ⟨rfl, ?_⟩
  obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[i] (List.getElem_mem i.2)
  have hk0' : (⟨inp.sReps[i] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun h0 =>
    hk0 (congrArg F2qCarrier.val (h0.trans hz))
  have hck := congrFun hcd k0
  simp only [Pi.smul_apply, smul_eq_mul] at hck
  exact mul_right_cancel₀ hk0' hck

/-- Sign of an involution equals `(-1) ^ (support.card / 2)`. -/
private theorem perm_sign_of_invol {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hσ : ∀ x, σ (σ x) = x) :
    2 ∣ σ.support.card ∧ (σ.sign : ℤ) = (-1 : ℤ) ^ (σ.support.card / 2) := by
  have hgen : ∀ (k : ℕ) (π : Equiv.Perm α), (∀ x, π (π x) = x) → π.support.card = k →
      2 ∣ k ∧ (π.sign : ℤ) = (-1 : ℤ) ^ (k / 2) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro π hπ hk
      by_cases h1 : π = 1
      · subst h1
        simp only [Equiv.Perm.support_one, Finset.card_empty] at hk
        subst hk
        simp
      · have hne : π.support.Nonempty := by
          by_contra h0
          rw [Finset.not_nonempty_iff_eq_empty, Equiv.Perm.support_eq_empty_iff] at h0
          exact h1 h0
        obtain ⟨x, hx⟩ := hne
        have hpx : π x ≠ x := Equiv.Perm.mem_support.1 hx
        let sw := Equiv.swap x (π x)
        let π' := sw * π
        have hπ'_x : π' x = x := by simp [π', sw]
        have hπ'_px : π' (π x) = π x := by simp [π', sw, hπ x]
        have hπ'_other : ∀ y, y ≠ x → y ≠ π x → π' y = π y := fun y hy1 hy2 => by
          have hy3 : π y ≠ x := fun h => hy2 (by rw [← h, hπ])
          have hy4 : π y ≠ π x := fun h => hy1 (by rw [← hπ y, h, hπ])
          exact Equiv.swap_apply_of_ne_of_ne hy3 hy4
        have hπ'_invol : ∀ y, π' (π' y) = y := fun y => by
          by_cases hy1 : y = x
          · rw [hy1, hπ'_x, hπ'_x]
          · by_cases hy2 : y = π x
            · rw [hy2, hπ'_px, hπ'_px]
            · have hpy1 : π y ≠ x := fun h => hy2 (by rw [← h, hπ])
              have hpy2 : π y ≠ π x := fun h => hy1 (by rw [← hπ y, h, hπ])
              rw [hπ'_other y hy1 hy2, hπ'_other (π y) hpy1 hpy2, hπ]
        have hsupp_eq : π.support = insert x (insert (π x) π'.support) := by
          ext y
          simp only [Finset.mem_insert, Equiv.Perm.mem_support]
          by_cases hy1 : y = x
          · subst hy1; simp [hpx]
          · by_cases hy2 : y = π x
            · subst hy2; simp [hπ x, hpx.symm]
            · simp [hy1, hy2, hπ'_other y hy1 hy2]
        have hx_not : x ∉ insert (π x) π'.support := by
          simp [hpx.symm, Equiv.Perm.mem_support, hπ'_x]
        have hpx_not : π x ∉ π'.support := by
          simp [Equiv.Perm.mem_support, hπ'_px]
        have hcard_split : π.support.card = π'.support.card + 2 := by
          rw [hsupp_eq, Finset.card_insert_of_notMem hx_not,
            Finset.card_insert_of_notMem hpx_not]
        have hk_lt : π'.support.card < k := by omega
        obtain ⟨hdvd', hsign'⟩ := ih π'.support.card hk_lt π' hπ'_invol rfl
        have hk_eq : k = π'.support.card + 2 := by omega
        refine ⟨by rw [hk_eq]; obtain ⟨m, hm⟩ := hdvd'; exact ⟨m + 1, by omega⟩, ?_⟩
        have hmul : π = sw * π' := by
          rw [← mul_assoc]; simp [sw]
        have hsw_sign : (sw.sign : ℤ) = -1 := by
          rw [Equiv.Perm.sign_swap hpx.symm]; rfl
        have hπ_sign : (π.sign : ℤ) = (sw.sign : ℤ) * (π'.sign : ℤ) := by
          conv_lhs => rw [hmul]
          simp [Equiv.Perm.sign_mul]
        rw [hπ_sign, hsw_sign, hsign', hk_eq, show (π'.support.card + 2) / 2 = π'.support.card / 2 + 1 by omega,
          pow_succ]
        ring
  exact hgen σ.support.card σ hσ rfl

/-- Exact projective correspondence of `buildTransvActFromTable` on `ValidOrth2fQuad`. -/
theorem ValidOrth2fQuad.transvAct_proj {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    let S := inp.sReps.length
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
      fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
    let transvAct := buildTransvActFromTable (N₁ := n1Vecs.length) S
      (buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn)
    ∀ (w : Fin n1Vecs.length) (s : Fin S),
      projEqB inp.ops (inp.sReps[transvAct w s])
        (transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s]) = true := by
  intro S n1Vecs sRepsFn transvAct w s
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops rfl
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hw_mem : n1Vecs[w] ∈ enumN1Vecs inp.ops inp.qMat := List.getElem_mem w.2
  have hwQ1 : evalQuadF2q inp.ops inp.qMat n1Vecs[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 hw_mem
  let wVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨n1Vecs[w] i⟩
  have hwQ : qs.Q wVec = 1 := (toChar2QuadSpace_Q_eq_one_iff hv.hops rfl _).2 hwQ1
  let sVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨inp.sReps[s] i⟩
  have hs_nz_vec : sVec ≠ 0 := fun h0 => by
    obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
    have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = (0 : F2qCarrier inp.ops) := congrFun h0 k0
    rw [hz] at hk0'
    exact hk0 (congrArg F2qCarrier.val hk0')
  have hs_Q0 : qs.Q sVec = 0 :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).2
      (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2))
  let tw := qs.transv wVec hwQ
  have htw_Q0 : qs.Q (tw sVec) = 0 := by rw [qs.transv_preserves_Q, hs_Q0]
  have htw_nz : ∃ i, transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s] i ≠ inp.ops.zero := by
    have htw_vec_nz : tw sVec ≠ 0 := fun h0 => by
      have hback := qs.transv_involution wVec hwQ sVec
      have h0' : tw (tw sVec) = 0 := by rw [h0, map_zero]
      rw [hback] at h0'
      exact hs_nz_vec h0'
    by_contra h0; push Not at h0
    apply htw_vec_nz
    funext i
    have hi := congrFun (transvF2q_eq hv.hops rfl n1Vecs[w] inp.sReps[s] hwQ1) i
    rw [← hi, h0 i, ← hz]
    rfl
  have htw_Q0_fin : evalQuadF2q inp.ops inp.qMat
      (transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s]) = inp.ops.zero := by
    rw [← toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl]
    rw [transvF2q_eq hv.hops rfl n1Vecs[w] inp.sReps[s] hwQ1]
    exact htw_Q0
  obtain ⟨t_rep, ht_mem, ht_eq⟩ := hv.hsReps_complete _ htw_nz htw_Q0_fin
  obtain ⟨t, ht_lt, ht_get⟩ := List.mem_iff_getElem.1 ht_mem
  have hfn : transvAct w s = buildTransvAct inp.ops inp.qMat n1Vecs sRepsFn w s :=
    buildTransvActFromTable_eq inp.ops inp.qMat n1Vecs sRepsFn w s
  have hget : ∀ a b : Fin inp.sReps.length, a = b → inp.sReps[a] = inp.sReps[b] := fun _ _ h => by
    subst h; rfl
  rw [hget _ _ hfn]
  have hw_getD : n1Vecs.getD w.1 (fun _ => inp.ops.zero) = n1Vecs[w] :=
    List.getD_eq_getElem _ _ w.2
  have hs_getD : ∀ u : Fin S, sRepsFn u = inp.sReps[u] := fun u =>
    List.getD_eq_getElem _ _ u.2
  have hex : ∃ u : Fin S, projEqB inp.ops (sRepsFn u)
      (transvF2q inp.ops inp.qMat (n1Vecs.getD w.1 (fun _ => inp.ops.zero)) (sRepsFn s)) = true :=
    ⟨⟨t, ht_lt⟩, by
      rw [hs_getD ⟨t, ht_lt⟩, hs_getD s, hw_getD]
      change projEqB inp.ops inp.sReps[t] _ = true
      rw [ht_get]
      exact ht_eq⟩
  have hspec := buildTransvAct_proj_spec inp.ops hex
  simpa only [hw_getD, hs_getD] using hspec

/-- On `ValidOrth2fQuad`, `transvAct w` is an involution for every `w` (`checkTransvInv = true`). -/
theorem ValidOrth2fQuad.transvAct_invol {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    let S := inp.sReps.length
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
      fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
    let transvAct := buildTransvActFromTable (N₁ := n1Vecs.length) S
      (buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn)
    ∀ w s, transvAct w (transvAct w s) = s := by
  intro S n1Vecs sRepsFn transvAct w s
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  have hw_mem : n1Vecs[w] ∈ enumN1Vecs inp.ops inp.qMat := List.getElem_mem w.2
  have hwQ1 : evalQuadF2q inp.ops inp.qMat n1Vecs[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 hw_mem
  let wVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨n1Vecs[w] i⟩
  have hwQ : qs.Q wVec = 1 := (toChar2QuadSpace_Q_eq_one_iff hv.hops rfl _).2 hwQ1
  let s1 := transvAct w s
  let s2 := transvAct w s1
  have h1 := hv.transvAct_proj w s
  have h2 := hv.transvAct_proj w s1
  obtain ⟨c1, hc1, hvec1⟩ := (projEqB_iff hv.hops rfl _ _).1 h1
  obtain ⟨c2, hc2, hvec2⟩ := (projEqB_iff hv.hops rfl _ _).1 h2
  have hs2_eq : (fun i => (⟨inp.sReps[s2] i⟩ : F2qCarrier inp.ops)) =
      (c2 * c1) • (fun i => ⟨inp.sReps[s] i⟩) := by
    have htw1 : (fun i => (⟨transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s1] i⟩ : F2qCarrier inp.ops)) =
        qs.transv wVec hwQ (fun i => ⟨inp.sReps[s1] i⟩) :=
      transvF2q_eq hv.hops rfl n1Vecs[w] inp.sReps[s1] hwQ1
    have htw0 : (fun i => (⟨transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s] i⟩ : F2qCarrier inp.ops)) =
        qs.transv wVec hwQ (fun i => ⟨inp.sReps[s] i⟩) :=
      transvF2q_eq hv.hops rfl n1Vecs[w] inp.sReps[s] hwQ1
    exact calc (fun i => (⟨inp.sReps[s2] i⟩ : F2qCarrier inp.ops))
        = c2 • qs.transv wVec hwQ (fun i => ⟨inp.sReps[s1] i⟩) := by rw [← htw1]; exact hvec2
      _ = c2 • qs.transv wVec hwQ (c1 • qs.transv wVec hwQ (fun i => ⟨inp.sReps[s] i⟩)) := by
          rw [← htw0, hvec1]
      _ = (c2 * c1) • (qs.transv wVec hwQ (qs.transv wVec hwQ (fun i => ⟨inp.sReps[s] i⟩))) := by
          rw [map_smul, smul_smul]
      _ = (c2 * c1) • (fun i => ⟨inp.sReps[s] i⟩) :=
          congrArg ((c2 * c1) • ·) (qs.transv_involution wVec hwQ _)
  have hs2_proj : projEqB inp.ops inp.sReps[s2] inp.sReps[s] = true := by
    rw [projEqB_iff hv.hops rfl]
    exact ⟨c2 * c1, mul_ne_zero hc2 hc1, hs2_eq⟩
  exact hv.sRep_unique_of_projEqB s2 s hs2_proj (projEqB_refl inp.ops inp.sReps[s])

theorem ValidOrth2fQuad.checkTransvInv_true {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp) :
    let S := inp.sReps.length
    let n1Vecs := enumN1Vecs inp.ops inp.qMat
    let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
      fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
    let transvAct := buildTransvActFromTable (N₁ := n1Vecs.length) S
      (buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn)
    checkTransvInv (N₁ := n1Vecs.length) (S := S) transvAct = true :=
  (checkTransvInv_iff _).2 hv.transvAct_invol

/-- Permutation on `Fin S` induced by the transvection `t_w`. -/
def ValidOrth2fQuad.transvPerm {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) : Equiv.Perm (Fin inp.sReps.length) :=
  let S := inp.sReps.length
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
    fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
  let f := buildTransvActFromTable (N₁ := n1Vecs.length) S
    (buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn) w
  { toFun := f
    invFun := f
    left_inv := hv.transvAct_invol w
    right_inv := hv.transvAct_invol w }

/-- Fixed points of `transvPerm w` are exactly the isotropic lines `B(s, w) = 0`. -/
private theorem transvPerm_fix_iff {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) (s : Fin inp.sReps.length) :
    hv.transvPerm w s = s ↔
      evalPolarF2q inp.ops inp.qMat inp.sReps[s] (enumN1Vecs inp.ops inp.qMat)[w] = inp.ops.zero := by
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  have hwQ1 : evalQuadF2q inp.ops inp.qMat n1Vecs[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w.2)
  let wVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨n1Vecs[w] i⟩
  have hwQ : qs.Q wVec = 1 := (toChar2QuadSpace_Q_eq_one_iff hv.hops hF _).2 hwQ1
  constructor
  · intro hfix
    have hproj := hv.transvAct_proj w s
    have hs_eq : inp.sReps[hv.transvPerm w s] = inp.sReps[s] := congrArg (fun u => inp.sReps[u]) hfix
    have hproj' : projEqB inp.ops inp.sReps[s]
        (transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s]) = true := by
      have h' : projEqB inp.ops inp.sReps[hv.transvPerm w s]
          (transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s]) = true := hproj
      rwa [hs_eq] at h'
    obtain ⟨c, hc, hce⟩ := (projEqB_iff hv.hops hF _ _).1 hproj'
    let sVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨inp.sReps[s] i⟩
    have htw' : (fun i => (⟨transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s] i⟩ : F2qCarrier inp.ops)) =
        sVec + qs.B sVec wVec • wVec :=
      (transvF2q_eq hv.hops hF n1Vecs[w] inp.sReps[s] hwQ1).trans (qs.transv_apply wVec hwQ sVec)
    have hceq : sVec = c • (sVec + qs.B sVec wVec • wVec) := by
      rw [← htw']; exact hce
    have hQ1_eq : qs.Q sVec = 0 :=
      (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).2
        (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2))
    have hB_s : qs.B sVec wVec = 0 := by
      by_contra hBne
      have hc_inv : c⁻¹ • sVec = sVec + qs.B sVec wVec • wVec := by
        conv_lhs => rw [hceq, smul_smul, inv_mul_cancel₀ hc, one_smul]
      have hlin_dep : (c⁻¹ - 1) • sVec = qs.B sVec wVec • wVec := by
        rw [sub_smul, one_smul, hc_inv, add_sub_cancel_left]
      have hQ_eq := congrArg qs.Q hlin_dep
      rw [qs.Q_smul, qs.Q_smul, hQ1_eq, mul_zero, hwQ, mul_one] at hQ_eq
      exact hBne (sq_eq_zero_iff.1 hQ_eq.symm)
    exact (toChar2QuadSpace_B_eq_zero_iff hv.hops hF inp.sReps[s] n1Vecs[w]).1 hB_s
  · intro hB0
    have hB0' : qs.B (fun i => ⟨inp.sReps[s] i⟩) wVec = 0 :=
      (toChar2QuadSpace_B_eq_zero_iff hv.hops hF _ _).2 hB0
    have htw : transvF2q inp.ops inp.qMat n1Vecs[w] inp.sReps[s] = inp.sReps[s] := by
      funext i
      have hi := congrFun (transvF2q_eq hv.hops hF n1Vecs[w] inp.sReps[s] hwQ1) i
      rw [qs.transv_apply, hB0', zero_smul, add_zero] at hi
      exact congrArg F2qCarrier.val hi
    have hproj := hv.transvAct_proj w s
    rw [htw] at hproj
    exact hv.sRep_unique_of_projEqB _ s hproj (projEqB_refl inp.ops inp.sReps[s])

/-- Number of nonzero singular vectors orthogonal to a norm-one vector `wVec` is `q^(2m₀-2) - 1`. -/
private theorem s_perp_nz_card {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (wVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops)
    (hwQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q wVec = 1) :
    let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops hF
    Fintype.card {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
      v ≠ 0 ∧ qs.Q v = 0 ∧ qs.B wVec v = 0} = inp.q ^ (2 * inp.m₀ - 2) - 1 := by
  intro qs
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hB_nondeg : ∀ u, (∀ v, qs.B u v = 0) → u = 0 := fun u hu => by
    have h0 := hv.hB_nondeg u fun v => congrArg F2qCarrier.val ((hu v).trans hz)
    funext i; rw [congrFun h0 i, ← hz]; rfl
  have hw_ne : wVec ≠ 0 := fun h0 => by
    have h1 := hwQ; rw [h0] at h1
    have hq0 : qs.Q (0 : Fin (2 * inp.m₀) → F2qCarrier inp.ops) = 0 := by simpa using qs.Q_smul 0 0
    rw [hq0] at h1; exact zero_ne_one h1
  have hw_not_all : ¬ ∀ v, qs.B wVec v = 0 := fun h => hw_ne (hB_nondeg wVec h)
  push Not at hw_not_all
  obtain ⟨g0, hg0⟩ := hw_not_all
  let g1 : Fin (2 * inp.m₀) → F2qCarrier inp.ops := (qs.B wVec g0)⁻¹ • g0
  have hwg1 : qs.B wVec g1 = 1 := by rw [qs.B_smul_right, inv_mul_cancel₀ hg0]
  let V'_sub : Submodule (F2qCarrier inp.ops) (Fin (2 * inp.m₀) → F2qCarrier inp.ops) :=
    { carrier := {v | qs.B wVec v = 0 ∧ qs.B g1 v = 0}
      zero_mem' := ⟨by simpa using qs.B_smul_right 0 wVec 0, by simpa using qs.B_smul_right 0 g1 0⟩
      add_mem' := fun hx hy => ⟨by rw [qs.B_add_right, hx.1, hy.1, add_zero],
        by rw [qs.B_add_right, hx.2, hy.2, add_zero]⟩
      smul_mem' := fun a x hx => ⟨by rw [qs.B_smul_right, hx.1, mul_zero],
        by rw [qs.B_smul_right, hx.2, mul_zero]⟩ }
  let splitW : (Fin (2 * inp.m₀) → F2qCarrier inp.ops) ≃ₗ[F2qCarrier inp.ops]
      (F2qCarrier inp.ops × F2qCarrier inp.ops) × V'_sub :=
    { toFun := fun v => ((qs.B g1 v, qs.B wVec v),
        ⟨v + qs.B g1 v • wVec + qs.B wVec v • g1,
          ⟨by rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
              qs.B_self, mul_zero, hwg1, mul_one, add_zero, CharTwo.add_self_eq_zero],
           by rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
              qs.B_symm g1 wVec, hwg1, mul_one, qs.B_self, mul_zero, add_zero,
              CharTwo.add_self_eq_zero]⟩⟩)
      invFun := fun p => p.1.1 • wVec + p.1.2 • g1 + p.2.1
      map_add' := fun u v => by
        refine Prod.ext (Prod.ext (qs.B_add_right _ _ _) (qs.B_add_right _ _ _)) (Subtype.ext ?_)
        simp only [Prod.snd_add, Submodule.coe_add, qs.B_add_right, add_smul]
        abel
      map_smul' := fun a v => by
        refine Prod.ext (Prod.ext (qs.B_smul_right _ _ _) (qs.B_smul_right _ _ _)) (Subtype.ext ?_)
        simp only [RingHom.id_apply, Prod.smul_snd, SetLike.val_smul, qs.B_smul_right, smul_add, smul_smul]
      left_inv := fun v => by
        change qs.B g1 v • wVec + qs.B wVec v • g1 + (v + qs.B g1 v • wVec + qs.B wVec v • g1) = v
        calc qs.B g1 v • wVec + qs.B wVec v • g1 + (v + qs.B g1 v • wVec + qs.B wVec v • g1)
            = v + (qs.B g1 v • wVec + qs.B g1 v • wVec) + (qs.B wVec v • g1 + qs.B wVec v • g1) := by abel
          _ = v + (qs.B g1 v + qs.B g1 v) • wVec + (qs.B wVec v + qs.B wVec v) • g1 := by
              rw [← add_smul, ← add_smul]
          _ = v := by
              rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_smul, zero_smul, add_zero, add_zero]
      right_inv := fun p => by
        rcases p with ⟨⟨a, b⟩, ⟨v', hv'⟩⟩
        have hv'w : qs.B wVec v' = 0 := hv'.1
        have hv'g : qs.B g1 v' = 0 := hv'.2
        have hBg : qs.B g1 (a • wVec + b • g1 + v') = a := by
          rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
            qs.B_symm g1 wVec, hwg1, qs.B_self, hv'g]
          simp
        have hBw : qs.B wVec (a • wVec + b • g1 + v') = b := by
          rw [qs.B_add_right, qs.B_add_right, qs.B_smul_right, qs.B_smul_right,
            qs.B_self, hwg1, hv'w]
          simp
        refine Prod.ext (Prod.ext hBg hBw) (Subtype.ext ?_)
        simp only [hBg, hBw]
        calc a • wVec + b • g1 + v' + a • wVec + b • g1
            = v' + (a • wVec + a • wVec) + (b • g1 + b • g1) := by abel
          _ = v' + (a + a) • wVec + (b + b) • g1 := by rw [← add_smul, ← add_smul]
          _ = v' := by
              rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_smul, zero_smul, add_zero, add_zero] }
  have hV'_dim : Module.finrank (F2qCarrier inp.ops) V'_sub = 2 * inp.m₀ - 2 := by
    have hcard := LinearEquiv.finrank_eq splitW
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at hcard
    omega
  have hV'_card : Fintype.card V'_sub = inp.q ^ (2 * inp.m₀ - 2) := by
    have := Module.card_eq_pow_finrank (K := F2qCarrier inp.ops) (V := V'_sub)
    rw [f2qCarrier_card, hV'_dim] at this
    exact this
  let S_perp_nz := {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
    v ≠ 0 ∧ qs.Q v = 0 ∧ qs.B wVec v = 0}
  have hS_perp_bij : S_perp_nz ≃ {v' : V'_sub // v' ≠ 0} :=
    { toFun := fun ⟨v, hv_ne, hvQ, hvB⟩ => ⟨(splitW v).2, fun hv0 => by
        have hv_eq : v = (splitW v).1.1 • wVec + (splitW v).1.2 • g1 + (splitW v).2.1 :=
          (splitW.left_inv v).symm
        have hb0 : (splitW v).1.2 = 0 := hvB
        rw [hv0, ZeroMemClass.coe_zero, add_zero, hb0, zero_smul, add_zero] at hv_eq
        rw [hv_eq, qs.Q_smul, hwQ, mul_one] at hvQ
        have ha0 : (splitW v).1.1 = 0 := sq_eq_zero_iff.1 hvQ
        rw [ha0, zero_smul] at hv_eq
        exact hv_ne hv_eq⟩
      invFun := fun ⟨v', hv'_ne⟩ =>
        let hex := (sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs.Q v'.1)
        let a := Classical.choose hex
        have ha : a ^ 2 = qs.Q v'.1 := Classical.choose_spec hex
        ⟨a • wVec + v'.1,
          fun h0 => hv'_ne (Subtype.ext (by
            have hsp : splitW (a • wVec + v'.1) = splitW 0 := by rw [h0]
            have h0' : (splitW (a • wVec + v'.1)).2 = 0 := by rw [hsp, map_zero]; rfl
            have hv'1 : (splitW (a • wVec + v'.1)).2 = v' := by
              have hrv := splitW.right_inv ((a, 0), v')
              have hrv2 : (splitW (a • wVec + (0 : F2qCarrier inp.ops) • g1 + v'.1)).2 = v' :=
                congrArg Prod.snd hrv
              simpa using hrv2
            exact congrArg Subtype.val (hv'1.symm.trans h0'))),
          by
            have hv'w : qs.B wVec v'.1 = 0 := v'.2.1
            rw [qs.polar, qs.Q_smul, hwQ, mul_one, qs.B_smul_left, hv'w, mul_zero, add_zero,
              ha, CharTwo.add_self_eq_zero],
          by rw [qs.B_add_right, qs.B_smul_right, qs.B_self, mul_zero, zero_add, v'.2.1]⟩
      left_inv := fun ⟨v, hv_ne, hvQ, hvB⟩ => Subtype.ext (by
        dsimp only
        have hv_eq : v = (splitW v).1.1 • wVec + (splitW v).1.2 • g1 + (splitW v).2.1 :=
          (splitW.left_inv v).symm
        have hb0 : (splitW v).1.2 = 0 := hvB
        rw [hb0, zero_smul, add_zero] at hv_eq
        have hQ_calc : qs.Q ((splitW v).1.1 • wVec + (splitW v).2.1) =
            (splitW v).1.1 ^ 2 + qs.Q (splitW v).2.1 := by
          rw [qs.polar, qs.Q_smul, hwQ, mul_one, qs.B_smul_left, (splitW v).2.2.1, mul_zero, add_zero]
        rw [← hv_eq, hvQ] at hQ_calc
        have ha_sq : (splitW v).1.1 ^ 2 = qs.Q (splitW v).2.1 := by
          have := congrArg (· + qs.Q (splitW v).2.1) hQ_calc.symm
          simpa [add_assoc, CharTwo.add_self_eq_zero] using this
        have ha_eq : Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs.Q (splitW v).2.1)) =
            (splitW v).1.1 := by
          apply (sq_bijective_char2 (F := F2qCarrier inp.ops)).1
          exact (Classical.choose_spec ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 _)).trans ha_sq.symm
        rw [ha_eq]
        exact hv_eq.symm)
      right_inv := fun ⟨v', hv'_ne⟩ => Subtype.ext (Subtype.ext (by
        dsimp only
        let a := Classical.choose ((sq_bijective_char2 (F := F2qCarrier inp.ops)).2 (qs.Q v'.1))
        have hrv := congrArg (fun p : (F2qCarrier inp.ops × F2qCarrier inp.ops) × V'_sub => p.2.1)
          (splitW.right_inv ((a, 0), v'))
        have h0g : a • wVec + v'.1 = a • wVec + (0 : F2qCarrier inp.ops) • g1 + v'.1 := by
          rw [zero_smul, add_zero]
        rw [h0g]
        exact hrv)) }
  rw [Fintype.card_congr hS_perp_bij]
  have hcomp := Fintype.card_subtype_compl (fun v' : V'_sub => v' = 0)
  simp only [hV'_card] at hcomp
  exact hcomp

noncomputable def sRepCoeffOfProjEqB {q n : ℕ} {ops : F2qOps q}
    (h : checkF2qOps ops = true) [instF : Field (F2qCarrier ops)]
    (hF : instF = F2qOps.toField ops h)
    (u : Fin n → Fin q) (v : Fin n → F2qCarrier ops)
    (huv : projEqB ops u (fun k => (v k).val) = true) :
    {c : F2qCarrier ops // c ≠ 0 ∧ v = c • (fun k => ⟨u k⟩)} :=
  have hex : ∃ c : F2qCarrier ops, c ≠ 0 ∧ v = c • (fun k => ⟨u k⟩) := by
    obtain ⟨c, hc, hce⟩ := (projEqB_iff h hF u (fun k => (v k).val)).1 huv
    refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
    have hce' : (fun k => (⟨u k⟩ : F2qCarrier ops)) = c • v := hce
    rw [hce', smul_smul, inv_mul_cancel₀ hc, one_smul]
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

noncomputable def findSRepForVec {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    [instF : Field (F2qCarrier inp.ops)] (hF : instF = F2qOps.toField inp.ops hv.hops)
    [CharP (F2qCarrier inp.ops) 2]
    (v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) (hv_ne : v ≠ 0)
    (hvQ : (toChar2QuadSpace inp.ops inp.qMat hv.hops hF).Q v = 0) :
    {s : Fin inp.sReps.length // projEqB inp.ops inp.sReps[s] (fun k => (v k).val) = true} :=
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops hF
  have hv_nz : ∃ i, (v i).val ≠ inp.ops.zero := by
    by_contra h0; push Not at h0
    exact hv_ne (funext fun i => F2qCarrier.ext ((h0 i).trans (congrArg F2qCarrier.val hz.symm)))
  have hv_Q0 : evalQuadF2q inp.ops inp.qMat (fun i => (v i).val) = inp.ops.zero :=
    (toChar2QuadSpace_Q_eq_zero_iff hv.hops hF _).1 hvQ
  have hex : ∃ s : Fin inp.sReps.length,
      projEqB inp.ops inp.sReps[s] (fun i => (v i).val) = true := by
    obtain ⟨rep, hmem, heq⟩ := hv.hsReps_complete _ hv_nz hv_Q0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨i, hi⟩, heq⟩
  ⟨Classical.choose hex, Classical.choose_spec hex⟩

private theorem fixIdx_card_mul {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    Fintype.card {s : Fin inp.sReps.length // hv.transvPerm w s = s} * (inp.q - 1) =
      inp.q ^ (2 * inp.m₀ - 2) - 1 := by
  let _instF : Field (F2qCarrier inp.ops) := F2qOps.toField inp.ops hv.hops
  have _instC : CharP (F2qCarrier inp.ops) 2 := f2qCarrier_charP inp.ops hv.hops rfl
  let qs := toChar2QuadSpace inp.ops inp.qMat hv.hops rfl
  have hz : (0 : F2qCarrier inp.ops) = ⟨inp.ops.zero⟩ := f2q_zero_def' hv.hops rfl
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  have hwQ1 : evalQuadF2q inp.ops inp.qMat n1Vecs[w] = inp.ops.one :=
    (mem_enumN1Vecs_iff inp.ops hq_pos).1 (List.getElem_mem w.2)
  let wVec : Fin (2 * inp.m₀) → F2qCarrier inp.ops := fun i => ⟨n1Vecs[w] i⟩
  have hwQ : qs.Q wVec = 1 := (toChar2QuadSpace_Q_eq_one_iff hv.hops rfl _).2 hwQ1
  have hS_perp_nz_card := s_perp_nz_card hv rfl wVec hwQ
  let FixIdx := {s : Fin inp.sReps.length // hv.transvPerm w s = s}
  let nzC := {c : F2qCarrier inp.ops // c ≠ 0}
  have hfix_iff := fun s => transvPerm_fix_iff hv rfl w s
  have hfix_of_smul : ∀ (v : Fin (2 * inp.m₀) → F2qCarrier inp.ops) (s : Fin inp.sReps.length),
      qs.B wVec v = 0 → projEqB inp.ops inp.sReps[s] (fun k => (v k).val) = true →
      hv.transvPerm w s = s := fun v s hvB hs_eq => by
    rw [hfix_iff]
    obtain ⟨c, _, hc_smul⟩ := (projEqB_iff hv.hops rfl _ _).1 hs_eq
    rw [← toChar2QuadSpace_B_eq_zero_iff hv.hops rfl]
    change qs.B (fun k => ⟨inp.sReps[s] k⟩) wVec = 0
    have hvs : (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops)) = c • v := hc_smul
    rw [hvs, qs.B_smul_left, qs.B_symm v wVec, hvB, mul_zero]
  let S_perp_nz := {v : Fin (2 * inp.m₀) → F2qCarrier inp.ops //
    v ≠ 0 ∧ qs.Q v = 0 ∧ qs.B wVec v = 0}
  have hfix_bij : S_perp_nz ≃ FixIdx × nzC :=
    { toFun := fun x =>
        let sr := findSRepForVec hv rfl x.1 x.2.1 x.2.2.1
        let hc := sRepCoeffOfProjEqB hv.hops rfl inp.sReps[sr.1] x.1 sr.2
        (⟨sr.1, hfix_of_smul x.1 sr.1 x.2.2.2 sr.2⟩, ⟨hc.1, hc.2.1⟩)
      invFun := fun ⟨⟨s, hs_fix⟩, ⟨c, hc⟩⟩ =>
        ⟨c • (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops)),
         fun h0 => by
           obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
           have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun hz0 =>
             hk0 (congrArg F2qCarrier.val (hz0.trans hz))
           have hck := congrFun h0 k0
           change c * (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = 0 at hck
           exact hk0' ((mul_eq_zero.1 hck).resolve_left hc),
         by
           rw [qs.Q_smul, (toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).2
             (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2)), mul_zero],
         by
           have hBs := (hfix_iff s).1 hs_fix
           have hBs' : qs.B (fun k => ⟨inp.sReps[s] k⟩) wVec = 0 :=
             (toChar2QuadSpace_B_eq_zero_iff hv.hops rfl _ _).2 hBs
           rw [qs.B_symm, qs.B_smul_left, hBs', mul_zero]⟩
      left_inv := fun ⟨v, hv_ne, hvQ, hvB⟩ => Subtype.ext (by
        dsimp only
        let sr := findSRepForVec hv rfl v hv_ne hvQ
        exact (sRepCoeffOfProjEqB hv.hops rfl inp.sReps[sr.1] v sr.2).2.2.symm)
      right_inv := fun ⟨⟨s, hs_fix⟩, ⟨c, hc⟩⟩ => by
        dsimp only
        let v : Fin (2 * inp.m₀) → F2qCarrier inp.ops :=
          c • (fun k => (⟨inp.sReps[s] k⟩ : F2qCarrier inp.ops))
        have hv_ne : v ≠ 0 := fun h0 => by
          obtain ⟨k0, hk0⟩ := hv.hsReps_mem_nonzero inp.sReps[s] (List.getElem_mem s.2)
          have hk0' : (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) ≠ 0 := fun hz0 =>
            hk0 (congrArg F2qCarrier.val (hz0.trans hz))
          have hck := congrFun h0 k0
          change c * (⟨inp.sReps[s] k0⟩ : F2qCarrier inp.ops) = 0 at hck
          exact hk0' ((mul_eq_zero.1 hck).resolve_left hc)
        have hvQ : qs.Q v = 0 := by
          rw [qs.Q_smul, (toChar2QuadSpace_Q_eq_zero_iff hv.hops rfl _).2
            (hv.hsReps_mem_sing inp.sReps[s] (List.getElem_mem s.2)), mul_zero]
        let sr := findSRepForVec hv rfl v hv_ne hvQ
        let hc1 := sRepCoeffOfProjEqB hv.hops rfl inp.sReps[sr.1] v sr.2
        have hv_val : (fun k => (⟨(v k).val⟩ : F2qCarrier inp.ops)) =
            c • (fun k => ⟨inp.sReps[s] k⟩) := rfl
        have hcd := hv.sRep_unique_of_smul rfl sr.1 s hc1.1 c hc1.2.1 hc (hc1.2.2.symm.trans hv_val)
        exact Prod.ext (Subtype.ext hcd.1) (Subtype.ext hcd.2) }
  rw [← hS_perp_nz_card, Fintype.card_congr hfix_bij, Fintype.card_prod]
  congr 1
  have := Fintype.card_subtype_compl (fun c : F2qCarrier inp.ops => c = 0)
  simp [nzC, f2qCarrier_card]

/-- Fixed-point count of `t_w` on `S` yields even permutation parity (`sign = 1`) whenever
`3 ≤ m₀ ∨ (m₀ = 2 ∧ 4 ∣ q)`. -/
theorem ValidOrth2fQuad.transvPerm_sign {inp : Orth2fGeomInput} (hv : ValidOrth2fQuad inp)
    (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ 4 ∣ inp.q))
    (w : Fin (enumN1Vecs inp.ops inp.qMat).length) :
    (hv.transvPerm w).sign = 1 := by
  have hq_pos : 0 < inp.q := by have := hv.hq_ge2; omega
  let FixIdx := {s : Fin inp.sReps.length // hv.transvPerm w s = s}
  have hfix_mul : Fintype.card FixIdx * (inp.q - 1) = inp.q ^ (2 * inp.m₀ - 2) - 1 :=
    fixIdx_card_mul hv w
  have hS_len := hv.sReps_length_eq
  have hS_mul := orthSCard_mul_sub_one inp.m₀ inp.q inp.ε hv.hε (by have := hv.hm_ge2; omega) hv.hq_ge2
  have hS_mul' : (inp.sReps.length : ℤ) * ((inp.q : ℤ) - 1) =
      ((inp.q : ℤ) ^ inp.m₀ - inp.ε) * ((inp.q : ℤ) ^ (inp.m₀ - 1) + inp.ε) := by
    rw [hS_len]; exact hS_mul
  have hfix_mulZ : (Fintype.card FixIdx : ℤ) * ((inp.q : ℤ) - 1) = (inp.q : ℤ) ^ (2 * inp.m₀ - 2) - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) hfix_mul
    have hq1 : 1 ≤ inp.q := by have := hv.hq_ge2; omega
    have hpow1 : 1 ≤ inp.q ^ (2 * inp.m₀ - 2) := Nat.one_le_pow _ _ hq_pos
    rwa [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h
  have hε2 : inp.ε ^ 2 = 1 := by rcases hv.hε with h | h <;> simp [h]
  have hmoved_mul : ((inp.sReps.length - Fintype.card FixIdx : ℤ)) * ((inp.q : ℤ) - 1) =
      ((inp.q : ℤ) ^ (inp.m₀ - 1) * ((inp.q : ℤ) ^ (inp.m₀ - 1) + inp.ε)) * ((inp.q : ℤ) - 1) := by
    have h1 : (inp.q : ℤ) ^ inp.m₀ = (inp.q : ℤ) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
      rw [← pow_succ']; congr 1; have := hv.hm_ge2; omega
    have h2 : (inp.q : ℤ) ^ (2 * inp.m₀ - 2) = (inp.q : ℤ) ^ (inp.m₀ - 1) * (inp.q : ℤ) ^ (inp.m₀ - 1) := by
      rw [← pow_add]; congr 1; have := hv.hm_ge2; omega
    rw [sub_mul, hS_mul', hfix_mulZ, h1, h2]
    linear_combination -hε2
  have hq1_ne : (inp.q : ℤ) - 1 ≠ 0 := by have := hv.hq_ge2; omega
  have hmoved : (inp.sReps.length : ℤ) - (Fintype.card FixIdx : ℤ) =
      (inp.q : ℤ) ^ (inp.m₀ - 1) * ((inp.q : ℤ) ^ (inp.m₀ - 1) + inp.ε) :=
    mul_right_cancel₀ hq1_ne hmoved_mul
  have hdvd4 : (4 : ℤ) ∣ ((inp.sReps.length : ℤ) - (Fintype.card FixIdx : ℤ)) := by
    rw [hmoved]
    exact transvection_on_S_even_cycles inp.ε hv.hε hv.hq_even hm
  have hπ_invol : ∀ s, (hv.transvPerm w) ((hv.transvPerm w) s) = s := hv.transvAct_invol w
  have hsupport : (hv.transvPerm w).support.card = inp.sReps.length - Fintype.card FixIdx := by
    have hcomp : ({s : Fin inp.sReps.length // ¬ hv.transvPerm w s = s}) ≃
        (hv.transvPerm w).support :=
      { toFun := fun ⟨s, hs⟩ => ⟨s, Equiv.Perm.mem_support.2 hs⟩
        invFun := fun ⟨s, hs⟩ => ⟨s, Equiv.Perm.mem_support.1 hs⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_coe (hv.transvPerm w).support, ← Fintype.card_congr hcomp]
    simp [FixIdx]
  have hle : Fintype.card FixIdx ≤ inp.sReps.length := by
    simpa [Fintype.card_fin] using Fintype.card_subtype_le
      (fun s : Fin inp.sReps.length => hv.transvPerm w s = s)
  have hsupp_div4 : 4 ∣ (hv.transvPerm w).support.card := by
    rw [hsupport]
    have : ((inp.sReps.length - Fintype.card FixIdx : ℕ) : ℤ) =
        (inp.sReps.length : ℤ) - (Fintype.card FixIdx : ℤ) := Nat.cast_sub hle
    exact Int.ofNat_dvd.1 (by rw [this]; exact hdvd4)
  obtain ⟨_, hsign⟩ := perm_sign_of_invol (hv.transvPerm w) hπ_invol
  have hdiv2_even : Even ((hv.transvPerm w).support.card / 2) := by
    obtain ⟨k, hk⟩ := hsupp_div4
    exact ⟨k, by omega⟩
  have hsign1 : ((hv.transvPerm w).sign : ℤ) = 1 := by
    rw [hsign, Even.neg_one_pow hdiv2_even]
  exact Units.ext hsign1

end TransvectionAction

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

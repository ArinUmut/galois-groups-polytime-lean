import Mathlib
import GaloisGroups.E2E.Primitive.Omega2fSLP.RyserPSL
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogSoundLift
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower

/-!
# Family `G3` Coset Transversal, Sign & Cross-Ratio Separation (`PhaseD_AS.G3Flag.OuterSep`)

Proves:
1. Exact coset transversal properties of `g3Cosets m` for `T ⊴ A`:
   `g3Cosets_mem_A`, `one_mem_g3Cosets`, `g3Cosets_cover`, `g3Cosets_uniq`.
2. Sign invariants on `PG(d - 1, q)` when `gcd(d, q - 1) = 2`:
   `psl_sign_eq_one_of_odd_char`, `diag_sign_eq_neg_one` (using `Omega2fSLP.pgl_sgn_diag_neg_one`),
   and `vandermonde_relabel_sign`.
3. Cross-ratio orbit separation for Frobenius powers (`2 ≤ e`):
   `isCrossRatioB_iff`, `crossRatio4Tuples_perm_GL`, `crossRatio4Tuples_frob_ne`.
4. `g3BaseSLPs_inv` (for all `t ∈ T` and all `x : Fin n → ℂ`) and `g3BaseSLPs_sep`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso OnBase FrameC gFrame baseList addP mulP
  zeroP oneP cvec sv PData i0 transvList)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section OuterSep

/-! ## 1. Coset Transversal `g3Cosets` for `T ⊴ A` -/

/-- Index decoding for `g3Cosets m`: every element has the form `γ^b * frob^j * diag^i`. -/
theorem g3Cosets_decode {n : ℕ} (m : G3Model n) (idx : Fin (g3Cosets m).length) :
    let g := Nat.gcd (m.kd + 3) (m.q - 1)
    ∃ (i : Fin g) (j : Fin m.e) (b : Bool),
      (g3Cosets m).get idx = (if b then m.γPerm else 1) * m.frobGen ^ j.1 * m.diagGen ^ i.1 ∧
      idx.1 = (i.1 * m.e + j.1) * 2 + (if b then 1 else 0) := by
  intro g
  have hlen : (g3Cosets m).length = 2 * m.e * g := length_g3Cosets m
  have hgpos : 0 < g := by
    by_contra h0; push Not at h0
    have : g = 0 := by omega
    rw [this, mul_zero] at hlen; have := idx.2; omega
  have hepos : 0 < m.e := by
    by_contra h0; push Not at h0
    have : m.e = 0 := by omega
    rw [this, mul_zero, zero_mul] at hlen; have := idx.2; omega
  let q2 : ℕ := idx.1 / 2
  let r2 : ℕ := idx.1 % 2
  let iVal : ℕ := q2 / m.e
  let jVal : ℕ := q2 % m.e
  have hq2_lt : q2 < m.e * g := by
    have hidx : idx.1 < 2 * m.e * g := hlen ▸ idx.2
    have hdiv : q2 * 2 ≤ idx.1 := by dsimp [q2]; rw [mul_comm]; exact Nat.mul_div_le idx.1 2
    nlinarith
  have hi_lt : iVal < g := by
    have : iVal * m.e ≤ q2 := Nat.div_mul_le_self q2 m.e
    by_contra hge; push Not at hge
    have : g * m.e ≤ iVal * m.e := Nat.mul_le_mul_right m.e hge
    have : m.e * g = g * m.e := mul_comm _ _
    omega
  have hj_lt : jVal < m.e := Nat.mod_lt q2 hepos
  let b : Bool := decide (r2 = 1)
  have hidx_eq : idx.1 = (iVal * m.e + jVal) * 2 + (if b then 1 else 0) := by
    have h1 : q2 = iVal * m.e + jVal := by
      have := Nat.div_add_mod q2 m.e; rw [mul_comm] at this; exact this.symm
    have h2 : idx.1 = q2 * 2 + r2 := by
      have := Nat.div_add_mod idx.1 2; rw [mul_comm] at this; exact this.symm
    have hr2 : r2 = 0 ∨ r2 = 1 := by omega
    rcases hr2 with h | h <;> simp [b, h, h2, h1]
  refine ⟨⟨iVal, hi_lt⟩, ⟨jVal, hj_lt⟩, b, ?_, hidx_eq⟩
  -- Verify `getElem` of nested `flatMap` over `finRange`!
  have hfm : ∀ (A : ℕ) (f : Fin A → List (Perm (Fin n))) (L : ℕ)
      (hL : ∀ x, (f x).length = L) (k : ℕ) (hk : k < A * L),
      ((List.finRange A).flatMap f)[k]'(by
        rw [List.length_flatMap, List.map_congr_left (fun x _ => hL x),
          List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; exact hk) =
      (f ⟨k / L, by
        have hLpos : 0 < L := by by_contra h0; simp [show L = 0 by omega] at hk
        exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩)[k % L]'(by
        rw [hL]; exact Nat.mod_lt k (by by_contra h0; simp [show L = 0 by omega] at hk)) := by
    intro A f L hL k hk
    have hLpos : 0 < L := by by_contra h0; simp [show L = 0 by omega] at hk
    induction A generalizing k with
    | zero => simp at hk
    | succ A ih =>
      have hcoll : (List.finRange (A + 1)).flatMap f = f 0 ++ ((List.finRange A).map Fin.succ).flatMap f := by
        rw [List.finRange_succ, List.flatMap_cons]
      have hlen_c : (f 0 ++ ((List.finRange A).map Fin.succ).flatMap f).length = (A + 1) * L := by
        rw [← hcoll, List.length_flatMap, List.map_congr_left (fun x _ => hL x),
          List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
      have hstep0 : ((List.finRange (A + 1)).flatMap f)[k]'(by
          rw [List.length_flatMap, List.map_congr_left (fun x _ => hL x),
            List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; exact hk) =
          (f 0 ++ ((List.finRange A).map Fin.succ).flatMap f)[k]'(by rw [hlen_c]; exact hk) := by
        have hopt : ((List.finRange (A + 1)).flatMap f)[k]? = (f 0 ++ ((List.finRange A).map Fin.succ).flatMap f)[k]? :=
          congrArg (·[k]?) hcoll
        rw [List.getElem?_eq_getElem (by rw [List.length_flatMap, List.map_congr_left (fun x _ => hL x),
            List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; exact hk),
          List.getElem?_eq_getElem (by rw [hlen_c]; exact hk)] at hopt
        exact Option.some.inj hopt
      rw [hstep0]
      by_cases hlt : k < L
      · rw [List.getElem_append_left (by rw [hL]; exact hlt)]
        have hdiv : k / L = 0 := Nat.div_eq_of_lt hlt
        have hmod : k % L = k := Nat.mod_eq_of_lt hlt
        have hfi : (⟨k / L, by exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin (A + 1)) = 0 := Fin.ext hdiv
        simp only [hfi, hmod]
      · rw [List.getElem_append_right (by rw [hL]; omega)]
        have hlt' : k - L < A * L := by
          have : (A + 1) * L = A * L + L := by ring
          omega
        have hmap : ((List.finRange A).map Fin.succ).flatMap f = (List.finRange A).flatMap (fun x => f x.succ) := by
          rw [List.flatMap_map]
        have hstep : (((List.finRange A).map Fin.succ).flatMap f)[k - (f 0).length]'(by
            rw [hL, hmap, List.length_flatMap, List.map_congr_left (fun x _ => hL x.succ),
              List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; exact hlt') =
            ((List.finRange A).flatMap (fun x => f x.succ))[k - L]'(by
            rw [List.length_flatMap, List.map_congr_left (fun x _ => hL x.succ),
              List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]; exact hlt') := by
          simp only [hL, hmap]
        rw [hstep, ih (fun x => f x.succ) (fun x => hL x.succ) (k - L) hlt']
        have hdiv : k / L = (k - L) / L + 1 := by
          have h1 : k = (k - L) + L := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [h1]
          exact Nat.add_div_right (k - L) hLpos
        have hmod : k % L = (k - L) % L := by
          have h1 : k = (k - L) + L := (Nat.sub_add_cancel (by omega)).symm
          conv_lhs => rw [h1]
          exact Nat.add_mod_right (k - L) L
        have hfi : (⟨k / L, by exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ : Fin (A + 1)) =
            Fin.succ ⟨(k - L) / L, by exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ := Fin.ext hdiv
        simp only [hfi, hmod]
  have hget : (g3Cosets m).get idx = (g3Cosets m)[idx.1]'idx.2 := List.get_eq_getElem
  rw [hget]; unfold g3Cosets
  have h1 := hfm g (fun i => (List.finRange m.e).flatMap fun j =>
      [m.frobGen ^ j.1 * m.diagGen ^ i.1, m.γPerm * m.frobGen ^ j.1 * m.diagGen ^ i.1]) (m.e * 2)
    (fun i => by simp [List.map_const', List.sum_replicate])
    idx.1 (by have hidx : idx.1 < 2 * m.e * g := hlen ▸ idx.2; nlinarith)
  have h2 := hfm m.e (fun j => [m.frobGen ^ j.1 * m.diagGen ^ iVal, m.γPerm * m.frobGen ^ j.1 * m.diagGen ^ iVal])
    2 (fun _ => rfl) (idx.1 % (m.e * 2)) (Nat.mod_lt _ (by positivity))
  have hdiv_i : idx.1 / (m.e * 2) = iVal := by
    dsimp only [iVal, q2]; rw [mul_comm, Nat.div_div_eq_div_mul]
  have hmod_j : (idx.1 % (m.e * 2)) / 2 = jVal := by
    have h1' : idx.1 % (m.e * 2) = jVal * 2 + r2 := by
      have : idx.1 = iVal * (m.e * 2) + (jVal * 2 + r2) := by
        have ha := Nat.div_add_mod q2 m.e; have hb := Nat.div_add_mod idx.1 2
        dsimp only [iVal, jVal, q2, r2] at ha hb ⊢; nlinarith
      conv_lhs => rw [this]
      rw [Nat.mul_add_mod_of_lt]
      have : r2 < 2 := Nat.mod_lt idx.1 (by norm_num)
      nlinarith
    rw [h1']; have : r2 < 2 := Nat.mod_lt idx.1 (by norm_num); omega
  have hmod_r : (idx.1 % (m.e * 2)) % 2 = r2 := by
    dsimp only [r2]; exact Nat.mod_mod_of_dvd idx.1 (dvd_mul_left 2 m.e)
  rw [h1]
  dsimp only; simp only [hdiv_i]
  rw [h2]
  dsimp only; simp only [hmod_j, hmod_r]
  have hr2 : r2 = 0 ∨ r2 = 1 := by omega
  rcases hr2 with hr | hr <;> simp [b, hr]

theorem g3Cosets_mem_A {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (idx : Fin (g3Cosets m).length) :
    (g3Cosets m).get idx ∈ genGroup m.aGens := by
  obtain ⟨i, j, b, heq, -⟩ := g3Cosets_decode m idx
  rw [heq]
  refine (genGroup m.aGens).mul_mem ((genGroup m.aGens).mul_mem ?_
    ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j.1))
    ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) i.1)
  cases b
  · exact (genGroup m.aGens).one_mem
  · exact V.hγ_mem

theorem one_mem_g3Cosets {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    (1 : Perm (Fin f.natDegree)) ∈ g3Cosets m := by
  have hgpos : 0 < Nat.gcd (m.kd + 3) (m.q - 1) := Nat.gcd_pos_of_pos_left _ (by omega)
  unfold g3Cosets
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons]
  refine ⟨⟨0, hgpos⟩, ⟨0, V.he⟩, Or.inl ?_⟩
  simp

private theorem dotInc_dualGammaL_sep {K : Type*} [Field K] {d : ℕ} [NeZero d]
    (h : GammaL K (Fin d → K)) (P Q : ℙ K (Fin d → K)) :
    dotInc (projHom K (Fin d → K) h P) (projHom K (Fin d → K) (dualGammaL h) Q) ↔ dotInc P Q := by
  refine Projectivization.ind (fun u hu => Projectivization.ind (fun v hv => ?_) Q) P
  change dotInc (Projectivization.mk K ((h : Perm _) u) (GammaL_apply_ne_zero h hu))
    (Projectivization.mk K ((dualGammaL h : Perm _) v) (GammaL_apply_ne_zero (dualGammaL h) hv)) ↔
    dotInc (Projectivization.mk K u hu) (Projectivization.mk K v hv)
  rw [dotInc_mk_iff, dotInc_mk_iff, dotBilin_dualGammaL]
  exact map_eq_zero_iff (gammaSigma K (Fin d → K) h) (RingEquiv.injective _)

private theorem det_smulOfUnit_fin {K : Type*} [Field K] {d : ℕ} (a : Kˣ) :
    LinearEquiv.det (LinearEquiv.smulOfUnit (M := Fin d → K) a) = a ^ d := by
  apply Units.ext
  rw [LinearEquiv.coe_det, Units.val_pow_eq_pow_val]
  change LinearMap.det ((a : K) • LinearMap.id (R := K) (M := Fin d → K)) = (a : K) ^ d
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

/-- Helper: action of `frobGen ^ j * diagGen ^ i` on `PG ⊔ PG^*`. -/
theorem frob_diag_act {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    {u : (GaloisField m.p m.e)ˣ} (hu : (u : GaloisField m.p m.e) = σ m.gPrim) (j i : ℕ) :
    let _ : NeZero (m.kd + 3) := ⟨by omega⟩
    let K := GaloisField m.p m.e
    let hF : GammaL K (Fin (m.kd + 3) → K) := ⟨coordAut (m.kd + 3) (Geometry.frobAut K m.p), coordAut_mem _ _⟩
    let hD : GammaL K (Fin (m.kd + 3) → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
    (∀ P, permOnSubsetFamily m.B_all (m.frobGen ^ j * m.diagGen ^ i) (inl2M m.M P) =
      inl2M m.M (ι.symm (projHom K _ (hF ^ j * hD ^ i) (ι P)))) ∧
    (∀ Q, permOnSubsetFamily m.B_all (m.frobGen ^ j * m.diagGen ^ i) (inr2M m.M Q) =
      inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (hF ^ j * hD ^ i)) (ιStar Q)))) := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let hF : GammaL K (Fin (m.kd + 3) → K) := ⟨coordAut (m.kd + 3) (Geometry.frobAut K m.p), coordAut_mem _ _⟩
  let hD : GammaL K (Fin (m.kd + 3) → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
  have hmulA : ∀ x ∈ genGroup m.aGens, ∀ y ∈ genGroup m.aGens,
      permOnSubsetFamily m.B_all (x * y) = permOnSubsetFamily m.B_all x * permOnSubsetFamily m.B_all y := by
    intro x hx y hy; ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
    dsimp only
    have h1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem hx hy) idx
    have h2 := permOnSubsetFamily_apply V.hA_sub hy idx
    have h3 := permOnSubsetFamily_apply V.hA_sub hx (permOnSubsetFamily m.B_all y idx)
    rw [← h1, show (m.B_all idx).toFinset.map (x * y).toEmbedding =
      ((m.B_all idx).toFinset.map y.toEmbedding).map x.toEmbedding by rw [Finset.map_map]; rfl, h2, h3]; rfl
  have honeA : permOnSubsetFamily m.B_all 1 = 1 := Equiv.ext fun idx => V.hA_sub.1 (by
    dsimp only; rw [← permOnSubsetFamily_apply V.hA_sub (genGroup m.aGens).one_mem idx]
    ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Perm.one_apply, exists_eq_right])
  have hfA := V.hAp_le_A V.hfrob_mem
  have hdA := V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)
  have hpow : ∀ (x : Perm (Fin f.natDegree)) (hx : x ∈ genGroup m.aGens)
      (h : GammaL K (Fin (m.kd + 3) → K)),
      (∀ P, permOnSubsetFamily m.B_all x (inl2M m.M P) = inl2M m.M (ι.symm (projHom K _ h (ι P)))) →
      (∀ Q, permOnSubsetFamily m.B_all x (inr2M m.M Q) = inr2M m.M (ιStar.symm (projHom K _ (dualGammaL h) (ιStar Q)))) →
      ∀ k : ℕ,
      (∀ P, permOnSubsetFamily m.B_all (x ^ k) (inl2M m.M P) = inl2M m.M (ι.symm (projHom K _ (h ^ k) (ι P)))) ∧
      (∀ Q, permOnSubsetFamily m.B_all (x ^ k) (inr2M m.M Q) = inr2M m.M (ιStar.symm (projHom K _ (dualGammaL (h ^ k)) (ιStar Q)))) := by
    intro x hx h hP hQ k; induction k with
    | zero => exact ⟨fun P => by simp [honeA], fun Q => by simp [honeA, dualGammaL_one]⟩
    | succ k ih =>
      rw [pow_succ, hmulA _ ((genGroup m.aGens).pow_mem hx k) _ hx, pow_succ]
      exact ⟨fun P => by rw [Perm.mul_apply, hP, ih.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply],
        fun Q => by rw [Perm.mul_apply, hQ, ih.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩
  have hFj := hpow m.frobGen hfA hF V.hfrob_act.1 V.hfrob_act.2 j
  have hDi := hpow m.diagGen hdA hD (V.hdiag_act u hu).1 (V.hdiag_act u hu).2 i
  rw [hmulA _ ((genGroup m.aGens).pow_mem hfA j) _ ((genGroup m.aGens).pow_mem hdA i)]
  exact ⟨fun P => by rw [Perm.mul_apply, hDi.1, hFj.1, map_mul, Perm.mul_apply, Equiv.apply_symm_apply],
    fun Q => by rw [Perm.mul_apply, hDi.2, hFj.2, dualGammaL_mul', map_mul, Perm.mul_apply, Equiv.apply_symm_apply]⟩

theorem g3Cosets_cover {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ a ∈ genGroup m.aGens, ∀ idx : Fin (g3Cosets m).length,
      ∃ idx' : Fin (g3Cosets m).length, ∃ t ∈ genGroup m.tGens,
        a * (g3Cosets m).get idx = (g3Cosets m).get idx' * t := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let _ : Fintype K := Fintype.ofFinite K
  let d := m.kd + 3
  let g := Nat.gcd d (m.q - 1)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u, hu, huGen⟩ := V.hPrim
  have hord_u : orderOf u = m.q - 1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers huGen
    rw [Nat.card_units, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq] at this; exact this
  -- First show ANY `x ∈ genGroup m.aGens` writes as `(g3Cosets m).get idx' * t` (`t ∈ T`)!
  have hcover_one : ∀ x ∈ genGroup m.aGens, ∃ idx' : Fin (g3Cosets m).length, ∃ t ∈ genGroup m.tGens,
      x = (g3Cosets m).get idx' * t := by
    -- Helper for `x ∈ A⁺`: write `x = frob^j * diag^i * t` with `j < e, i < g, t ∈ T`!
    have hAp_cov : ∀ y ∈ genGroup m.aPlusGens, ∃ (i : Fin g) (j : Fin m.e) (t : Perm (Fin f.natDegree)),
        t ∈ genGroup m.tGens ∧ y = m.frobGen ^ j.1 * m.diagGen ^ i.1 * t := by
      intro y hy
      obtain ⟨j, z, hj, hz, rfl⟩ := g3_Aplus_factor_frob_Z V hy
      obtain ⟨h, hhGL, hzP, hzQ⟩ := V.hZ_GL z hz
      obtain ⟨L, hL⟩ := hhGL
      -- Write `det L = u ^ r`, divide `r = q0 * g + i` (`i < g`), absorb `u^(q0 * g)` into scalar `c^d`!
      obtain ⟨kZ, hkZ⟩ := Subgroup.mem_zpowers_iff.1 (huGen (LinearEquiv.det L))
      have hq2 : 2 ≤ m.q := by
        have := Fintype.one_lt_card (α := K)
        rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq] at this; omega
      let r : ℕ := (kZ % ((m.q - 1 : ℕ) : ℤ)).toNat
      have hur : u ^ r = LinearEquiv.det L := by
        rw [← hkZ, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg kZ (by omega)), ← hord_u]
        exact zpow_mod_orderOf u kZ
      let q0 : ℕ := r / g
      let iVal : ℕ := r % g
      have hi_lt : iVal < g := Nat.mod_lt r hgpos
      -- Bézout: `g = aZ * d + bZ * (q - 1)` ⇒ `(u ^ aZ) ^ d = u ^ g`!
      have hbez : (g : ℤ) = (d : ℤ) * Nat.gcdA d (m.q - 1) + ((m.q - 1 : ℕ) : ℤ) * Nat.gcdB d (m.q - 1) :=
        Nat.gcd_eq_gcd_ab d (m.q - 1)
      let c : Kˣ := u ^ (Nat.gcdA d (m.q - 1) * (q0 : ℤ))
      have hcd : c ^ d = u ^ (q0 * g) := by
        rw [← zpow_natCast, ← zpow_natCast]
        change (u ^ (Nat.gcdA d (m.q - 1) * (q0 : ℤ))) ^ (d : ℤ) = _
        rw [← zpow_mul]
        have hmul_eq : Nat.gcdA d (m.q - 1) * (q0 : ℤ) * (d : ℤ) =
            ((q0 * g : ℕ) : ℤ) - ((m.q - 1 : ℕ) : ℤ) * (Nat.gcdB d (m.q - 1) * (q0 : ℤ)) := by
          push_cast [hbez]; ring
        rw [hmul_eq, zpow_sub, zpow_mul, zpow_natCast, zpow_natCast, ← hord_u, pow_orderOf_eq_one, one_zpow, inv_one, mul_one]
      let hD : GammaL K (Fin d → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
      have hhD_eq : (hD : Perm (Fin d → K)) = linearToPerm K _ (diag0Lin (i0 m.kd) u) := by
        ext v l
        change Geometry.dgLin (i0 m.kd) u v l = (diag0Lin (i0 m.kd) u) v l
        rw [Geometry.dgLin_apply]; unfold diag0Lin
        by_cases hl : l = i0 m.kd <;> simp [hl]
      let sLin : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
        (diag0Lin (i0 m.kd) u)⁻¹ ^ iVal * (LinearEquiv.smulOfUnit c⁻¹ * L)
      have hsDet : LinearEquiv.det sLin = 1 := by
        dsimp only [sLin]
        rw [map_mul, map_mul, map_pow, map_inv, det_diag0Lin, det_smulOfUnit_fin,
          inv_pow, inv_pow, hcd, ← hur]
        have hr_eq : r = q0 * g + iVal := by
          have := Nat.div_add_mod r g; rw [mul_comm] at this; exact this.symm
        rw [hr_eq, pow_add]; group
      let hs : GammaL K (Fin d → K) := ⟨linearToPerm K _ sLin, GLV_le_GammaL K _ ⟨sLin, rfl⟩⟩
      have hsSL : (hs : Perm _) ∈ SLV K _ := ⟨sLin, hsDet, rfl⟩
      have hproj_eq : projHom K _ (hD ^ iVal * hs) = projHom K _ h := by
        have heq_g : hD ^ iVal * hs = scalarHom K (Fin d → K) c⁻¹ * h := by
          apply Subtype.ext; apply Equiv.ext; intro v
          rw [Subgroup.coe_mul, Subgroup.coe_pow, Subgroup.coe_mul]
          change ((hD : Perm (Fin d → K)) ^ iVal * linearToPerm K _ sLin) v =
            (((scalarHom K (Fin d → K) c⁻¹ : GammaL K (Fin d → K)) : Perm (Fin d → K)) * (h : Perm (Fin d → K))) v
          rw [hhD_eq, ← map_pow, ← map_mul, ← hL]
          have hmul_lin : (diag0Lin (i0 m.kd) u) ^ iVal * sLin = LinearEquiv.smulOfUnit c⁻¹ * L := by
            dsimp only [sLin]; rw [inv_pow, ← mul_assoc, mul_inv_cancel, one_mul]
          rw [hmul_lin]; rfl
        rw [heq_g, map_mul, projHom_scalarHom, one_mul]
      obtain ⟨t, ht, htP, htQ⟩ := V.hPSL_surj hs hsSL
      have hDi_act := frob_diag_act V hu 0 iVal
      simp only [pow_zero, one_mul] at hDi_act
      have hmulA : permOnSubsetFamily m.B_all (m.diagGen ^ iVal * t) =
          permOnSubsetFamily m.B_all (m.diagGen ^ iVal) * permOnSubsetFamily m.B_all t := by
        ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
        dsimp only
        have hdA := (genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) iVal
        have htA := V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))
        have h1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem hdA htA) idx
        have h2 := permOnSubsetFamily_apply V.hA_sub htA idx
        have h3 := permOnSubsetFamily_apply V.hA_sub hdA (permOnSubsetFamily m.B_all t idx)
        rw [← h1, show (m.B_all idx).toFinset.map (m.diagGen ^ iVal * t).toEmbedding =
          ((m.B_all idx).toFinset.map t.toEmbedding).map (m.diagGen ^ iVal).toEmbedding by rw [Finset.map_map]; rfl,
          h2, h3]; rfl
      have hz_eq : z = m.diagGen ^ iVal * t := V.hAct_inj z (V.hAp_le_A (V.hZ_le_Ap hz)) _
        ((genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) iVal)
          (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht)))) (by
        ext idx; by_cases hlt : idx.1 < m.M
        · have he : idx = inl2M m.M ⟨idx.1, hlt⟩ := Fin.ext rfl
          rw [he, hzP, hmulA, Perm.mul_apply, htP, hDi_act.1, Equiv.apply_symm_apply, ← Perm.mul_apply,
            ← map_mul, hproj_eq]
        · have he : idx = inr2M m.M ⟨idx.1 - m.M, by omega⟩ := Fin.ext (by dsimp [inr2M]; omega)
          rw [he, hzQ, hmulA, Perm.mul_apply, htQ, hDi_act.2, Equiv.apply_symm_apply, ← Perm.mul_apply,
            ← map_mul, ← dualGammaL_mul']
          congr 2; apply ιStar.injective; apply dotInc_ext_right; intro X
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          conv_lhs => rw [← (projHom K _ h).apply_symm_apply X]
          rw [dotInc_dualGammaL_sep, ← hproj_eq]
          conv_rhs => rw [← (projHom K _ (hD ^ iVal * hs)).apply_symm_apply X]
          rw [dotInc_dualGammaL_sep])
      exact ⟨⟨iVal, hi_lt⟩, ⟨j, hj⟩, t, ht, by rw [hz_eq, mul_assoc]⟩
    intro x hx
    have hidx_of : ∀ (i : Fin g) (j : Fin m.e) (b : Bool),
        ∃ idx' : Fin (g3Cosets m).length,
          (g3Cosets m).get idx' = (if b then m.γPerm else 1) * m.frobGen ^ j.1 * m.diagGen ^ i.1 := by
      intro i j b
      have hpos_idx : (i.1 * m.e + j.1) * 2 + (if b then 1 else 0) < (g3Cosets m).length := by
        rw [length_g3Cosets]
        have h1 : i.1 * m.e + j.1 < g * m.e := by
          have : i.1 + 1 ≤ g := i.2; nlinarith [j.2]
        have h2 : (if b then 1 else 0) < 2 := by cases b <;> norm_num
        nlinarith [mul_comm m.e g]
      let idx' : Fin (g3Cosets m).length := ⟨(i.1 * m.e + j.1) * 2 + (if b then 1 else 0), hpos_idx⟩
      obtain ⟨i', j', b', hget, heq_val⟩ := g3Cosets_decode m idx'
      have hsame : i' = i ∧ j' = j ∧ b' = b := by
        have hval : (i.1 * m.e + j.1) * 2 + (if b then 1 else 0) =
            (i'.1 * m.e + j'.1) * 2 + (if b' then 1 else 0) := heq_val
        have hb : b' = b := by cases b <;> cases b' <;> simp_all <;> omega
        subst hb
        have hq : i.1 * m.e + j.1 = i'.1 * m.e + j'.1 := by omega
        have hi : i'.1 = i.1 := by
          have h1 : (i.1 * m.e + j.1) / m.e = i.1 := by rw [mul_comm i.1 m.e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.2, add_zero]
          have h2 : (i'.1 * m.e + j'.1) / m.e = i'.1 := by rw [mul_comm i'.1 m.e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j'.2, add_zero]
          rw [← h2, ← hq, h1]
        have hj : j'.1 = j.1 := by rw [hi] at hq; omega
        exact ⟨Fin.ext hi, Fin.ext hj, rfl⟩
      rcases hsame with ⟨rfl, rfl, rfl⟩
      exact ⟨idx', hget⟩
    rcases g3_mem_A_cases V hx with hAp | ⟨y, hy, rfl⟩
    · obtain ⟨i, j, t, ht, rfl⟩ := hAp_cov x hAp
      obtain ⟨idx', hidx'⟩ := hidx_of i j false
      exact ⟨idx', t, ht, by rw [hidx']; simp⟩
    · obtain ⟨i, j, t, ht, rfl⟩ := hAp_cov y hy
      obtain ⟨idx', hidx'⟩ := hidx_of i j true
      exact ⟨idx', t, ht, by rw [hidx']; simp [mul_assoc]⟩
  intro a ha idx
  exact hcover_one (a * (g3Cosets m).get idx) ((genGroup m.aGens).mul_mem ha (g3Cosets_mem_A V idx))

theorem g3Cosets_uniq {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar) :
    ∀ idx₁ idx₂ : Fin (g3Cosets m).length, ∀ t ∈ genGroup m.tGens,
      (g3Cosets m).get idx₁ = (g3Cosets m).get idx₂ * t → idx₁ = idx₂ := by
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype Kˣ := Fintype.ofFinite Kˣ
  let d := m.kd + 3
  let g := Nat.gcd d (m.q - 1)
  obtain ⟨u, hu, huGen⟩ := V.hPrim
  have hord_u : orderOf u = m.q - 1 := by
    have := orderOf_eq_card_of_forall_mem_zpowers huGen
    rw [Nat.card_units, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq] at this; exact this
  intro idx₁ idx₂ t ht heq
  obtain ⟨i₁, j₁, b₁, h1, hval1⟩ := g3Cosets_decode m idx₁
  obtain ⟨i₂, j₂, b₂, h2, hval2⟩ := g3Cosets_decode m idx₂
  rw [h1, h2] at heq
  have hfd1 := frob_diag_act V hu j₁.1 i₁.1
  have hfd2 := frob_diag_act V hu j₂.1 i₂.1
  obtain ⟨ht', ht'SL, ht'P, -⟩ := V.hT_SL t ht
  -- 1. Comparing side-swapping on `inl2M 0` forces `b₁ = b₂`!
  have hb : b₁ = b₂ := by
    have hmulA : ∀ x ∈ genGroup m.aGens, ∀ y ∈ genGroup m.aGens,
        permOnSubsetFamily m.B_all (x * y) = permOnSubsetFamily m.B_all x * permOnSubsetFamily m.B_all y := by
      intro x hx y hy; ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
      dsimp only
      have ha1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem hx hy) idx
      have ha2 := permOnSubsetFamily_apply V.hA_sub hy idx
      have ha3 := permOnSubsetFamily_apply V.hA_sub hx (permOnSubsetFamily m.B_all y idx)
      rw [← ha1, show (m.B_all idx).toFinset.map (x * y).toEmbedding =
        ((m.B_all idx).toFinset.map y.toEmbedding).map x.toEmbedding by rw [Finset.map_map]; rfl, ha2, ha3]; rfl
    have hp1 : ∀ (b : Bool) (j i : ℕ) (P : Fin m.M),
        ((permOnSubsetFamily m.B_all ((if b then m.γPerm else 1) * (m.frobGen ^ j * m.diagGen ^ i)) (inl2M m.M P)).1 < m.M) ↔ b = false := by
      intro b j i P
      have hfd := frob_diag_act V hu j i
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, hfd.1, iff_true]; dsimp [inl2M]; exact Fin.is_lt _
      · simp only [↓reduceIte]
        rw [hmulA _ V.hγ_mem _ ((genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j)
          ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) i)),
          Perm.mul_apply, hfd.1, V.hγ_act.1]
        simp [inr2M]
    have hEqA := congrArg (fun π => (permOnSubsetFamily m.B_all π (inl2M m.M ⟨0, m.hM⟩)).1 < m.M) heq
    have hL : ((permOnSubsetFamily m.B_all ((if b₁ then m.γPerm else 1) * m.frobGen ^ j₁.1 * m.diagGen ^ i₁.1)
        (inl2M m.M ⟨0, m.hM⟩)).1 < m.M) ↔ b₁ = false := by
      rw [mul_assoc]; exact hp1 b₁ j₁.1 i₁.1 ⟨0, m.hM⟩
    have hR : ((permOnSubsetFamily m.B_all ((if b₂ then m.γPerm else 1) * m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t)
        (inl2M m.M ⟨0, m.hM⟩)).1 < m.M) ↔ b₂ = false := by
      have hb2_mem : (if b₂ then m.γPerm else 1) ∈ genGroup m.aGens := by
        cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact (genGroup m.aGens).one_mem
        · simp only [↓reduceIte]; exact V.hγ_mem
      have hfdA := (genGroup m.aGens).mul_mem hb2_mem
        ((genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j₂.1)
          ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) i₂.1))
      rw [show (if b₂ then m.γPerm else 1) * m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t =
        ((if b₂ then m.γPerm else 1) * (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1)) * t by group,
        hmulA _ hfdA _ (V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))), Perm.mul_apply, ht'P]
      exact hp1 b₂ j₂.1 i₂.1 _
    rw [hL, hR] at hEqA
    cases b₁ <;> cases b₂ <;> simp_all
  subst hb
  -- 2. Cancel `γ^{b₁}`, equate `projHom`s, apply `ker_projHom_eq_scalars`!
  have heq' : m.frobGen ^ j₁.1 * m.diagGen ^ i₁.1 = m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t := by
    have : (if b₁ then m.γPerm else 1) * (m.frobGen ^ j₁.1 * m.diagGen ^ i₁.1) =
        (if b₁ then m.γPerm else 1) * (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t) := by
      simpa [mul_assoc] using heq
    exact mul_left_cancel this
  let hF : GammaL K (Fin d → K) := ⟨coordAut d (Geometry.frobAut K m.p), coordAut_mem _ _⟩
  let hD : GammaL K (Fin d → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
  have hproj : projHom K _ (hF ^ j₁.1 * hD ^ i₁.1) = projHom K _ (hF ^ j₂.1 * hD ^ i₂.1 * ht') := by
    apply Equiv.ext; intro X; obtain ⟨P, rfl⟩ := ι.surjective X
    have hmulA : permOnSubsetFamily m.B_all (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t) =
        permOnSubsetFamily m.B_all (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1) * permOnSubsetFamily m.B_all t := by
      ext idx; refine congrArg Fin.val (V.hA_sub.1 ?_)
      dsimp only
      have hfdA := (genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j₂.1)
        ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) i₂.1)
      have htA := V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))
      have ha1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem hfdA htA) idx
      have ha2 := permOnSubsetFamily_apply V.hA_sub htA idx
      have ha3 := permOnSubsetFamily_apply V.hA_sub hfdA (permOnSubsetFamily m.B_all t idx)
      rw [← ha1, show (m.B_all idx).toFinset.map (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1 * t).toEmbedding =
        ((m.B_all idx).toFinset.map t.toEmbedding).map (m.frobGen ^ j₂.1 * m.diagGen ^ i₂.1).toEmbedding by rw [Finset.map_map]; rfl,
        ha2, ha3]; rfl
    have hpt := congrArg (fun π => permOnSubsetFamily m.B_all π (inl2M m.M P)) heq'
    rw [hfd1.1 P, hmulA, Perm.mul_apply, ht'P, hfd2.1, Equiv.apply_symm_apply] at hpt
    have hval := congrArg Fin.val hpt; dsimp [inl2M] at hval
    have hι := ι.symm.injective (Fin.ext hval)
    conv_rhs => rw [map_mul, Perm.mul_apply]
    exact hι
  have hker : projHom K _ ((hF ^ j₂.1 * hD ^ i₂.1 * ht')⁻¹ * (hF ^ j₁.1 * hD ^ i₁.1)) = 1 := by
    rw [map_mul, map_inv, hproj, inv_mul_cancel]
  obtain ⟨c, hc⟩ := ker_projHom_eq_scalars (by omega : 2 ≤ d) _ hker
  have hg_eq : hF ^ j₁.1 * hD ^ i₁.1 = hF ^ j₂.1 * hD ^ i₂.1 * ht' * scalarHom K (Fin d → K) c := by
    calc hF ^ j₁.1 * hD ^ i₁.1 = (hF ^ j₂.1 * hD ^ i₂.1 * ht') * ((hF ^ j₂.1 * hD ^ i₂.1 * ht')⁻¹ * (hF ^ j₁.1 * hD ^ i₁.1)) := by group
      _ = hF ^ j₂.1 * hD ^ i₂.1 * ht' * scalarHom K (Fin d → K) c := by rw [hc]
  -- 3. Comparing `gammaSigma` forces `j₁ = j₂`!
  have hσF : gammaSigma K _ hF = Geometry.frobAut K m.p := by
    ext x; have h1 := congrFun (gammaSigma_spec hF x (Pi.single 0 (1 : K))) 0
    simp only [hF, coordAut, Equiv.coe_fn_mk, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      map_one, mul_one] at h1; exact h1.symm
  have hσD : gammaSigma K _ hD = 1 := by
    rw [← MonoidHom.mem_ker, ker_gammaSigma]
    refine ⟨diag0Lin (i0 m.kd) u, ?_⟩
    ext v l
    change (diag0Lin (i0 m.kd) u) v l = Geometry.dgLin (i0 m.kd) u v l
    rw [Geometry.dgLin_apply]; unfold diag0Lin
    by_cases hl : l = i0 m.kd <;> simp [hl]
  have hσt : gammaSigma K (Fin d → K) ht' = 1 := by
    rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact SLV_le_GLV K _ ht'SL
  have hσc : gammaSigma K (Fin d → K) (scalarHom K (Fin d → K) c) = 1 := by
    rw [← MonoidHom.mem_ker, ker_gammaSigma]; exact scalarHom_mem_GLV c
  have hj : j₁ = j₂ := by
    have hσ := congrArg (gammaSigma K (Fin d → K)) hg_eq
    simp only [map_mul, map_pow, hσF, hσD, hσt, hσc, one_pow, mul_one] at hσ
    have hfn : ∀ k : ℕ, ((Geometry.frobAut K m.p) ^ k) (u : K) = (u : K) ^ (m.p ^ k) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', pow_mul]
        change Geometry.frobAut K m.p (((Geometry.frobAut K m.p) ^ k) (u : K)) = _
        rw [ih, Geometry.frobAut_apply, ← pow_mul, ← pow_mul, mul_comm]
    have hu_eq : (u : K) ^ (m.p ^ j₁.1) = (u : K) ^ (m.p ^ j₂.1) := by
      rw [← hfn j₁.1, ← hfn j₂.1, hσ]
    have hj_val : j₁.1 = j₂.1 := by
      clear h1 h2 hval1 hval2 heq heq' hfd1 hfd2 hproj hker hc hg_eq hσ hfn
      wlog hle : j₁.1 ≤ j₂.1 generalizing j₁ j₂
      · exact (this j₂ j₁ hu_eq.symm (by omega)).symm
      by_contra hne
      have hlt : j₁.1 < j₂.1 := by omega
      have hpow_diff : u ^ (m.p ^ j₂.1 - m.p ^ j₁.1) = 1 := by
        apply Units.ext
        have h1 : (u : K) ^ (m.p ^ j₂.1 - m.p ^ j₁.1) * (u : K) ^ (m.p ^ j₁.1) = 1 * (u : K) ^ (m.p ^ j₁.1) := by
          rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (Fact.out : m.p.Prime).pos hle), hu_eq, one_mul]
        exact mul_right_cancel₀ (pow_ne_zero (m.p ^ j₁.1) u.ne_zero) (by simpa using h1)
      have hdvd : m.p ^ m.e - 1 ∣ m.p ^ j₂.1 - m.p ^ j₁.1 := by
        rw [V.hq, ← hord_u]; exact orderOf_dvd_of_pow_eq_one hpow_diff
      have hpos : 0 < m.p ^ j₂.1 - m.p ^ j₁.1 := by
        have := Nat.pow_lt_pow_right (Fact.out : m.p.Prime).one_lt hlt; omega
      have hlt2 : m.p ^ j₂.1 < m.p ^ m.e := Nat.pow_lt_pow_right (Fact.out : m.p.Prime).one_lt j₂.2
      have hge1 : 1 ≤ m.p ^ j₁.1 := Nat.one_le_pow j₁.1 m.p (Fact.out : m.p.Prime).pos
      have hle2 := Nat.le_of_dvd hpos hdvd; omega
    exact Fin.ext hj_val
  subst hj
  -- 4. Cancel `hF ^ j₁`, take `det` in `GLV`, force `i₁ = i₂`!
  have hD_eq : hD ^ i₁.1 = hD ^ i₂.1 * ht' * scalarHom K (Fin d → K) c := by
    have : hF ^ j₁.1 * hD ^ i₁.1 = hF ^ j₁.1 * (hD ^ i₂.1 * ht' * scalarHom K (Fin d → K) c) := by
      simpa [mul_assoc] using hg_eq
    exact mul_left_cancel this
  obtain ⟨Lt, hLt_det, hLt_eq⟩ := ht'SL
  have hhD_eq : (hD : Perm (Fin d → K)) = linearToPerm K _ (diag0Lin (i0 m.kd) u) := by
    ext v l
    change Geometry.dgLin (i0 m.kd) u v l = (diag0Lin (i0 m.kd) u) v l
    rw [Geometry.dgLin_apply]; unfold diag0Lin
    by_cases hl : l = i0 m.kd <;> simp [hl]
  have hlin_eq : (diag0Lin (i0 m.kd) u) ^ i₁.1 =
      (diag0Lin (i0 m.kd) u) ^ i₂.1 * Lt * LinearEquiv.smulOfUnit c := by
    apply linearToPerm_injective K _
    have h := congrArg (fun x : GammaL K (Fin d → K) => (x : Perm (Fin d → K))) hD_eq
    simp only [Subgroup.coe_mul, Subgroup.coe_pow] at h
    rw [map_mul, map_mul, map_pow, map_pow, ← hhD_eq, hLt_eq]
    exact h
  have hdet_eq : u ^ i₁.1 = u ^ i₂.1 * c ^ d := by
    have h := congrArg LinearEquiv.det hlin_eq
    rw [map_mul, map_mul, map_pow, map_pow, det_diag0Lin, det_smulOfUnit_fin] at h
    have hLt1 : LinearEquiv.det Lt = 1 := hLt_det
    rw [hLt1, mul_one] at h; exact h
  have hi : i₁ = i₂ := by
    have hi_val : i₁.1 = i₂.1 := by
      clear h1 h2 hval1 hval2 heq heq' hfd1 hfd2 hproj hker hc hg_eq hD_eq hlin_eq hσc
      wlog hle : i₂.1 ≤ i₁.1 generalizing i₁ i₂ c
      · have hinv : u ^ i₂.1 = u ^ i₁.1 * (c⁻¹) ^ d := by
          rw [hdet_eq, mul_assoc, ← mul_pow, mul_inv_cancel, one_pow, mul_one]
        exact (this i₂ i₁ c⁻¹ hinv (by omega)).symm
      have hdiff : u ^ (i₁.1 - i₂.1) = c ^ d := by
        apply mul_left_cancel (a := u ^ i₂.1)
        rw [← pow_add, Nat.add_sub_cancel' hle, hdet_eq]
      have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (m.q - 1)
      have hg_dvd_q : g ∣ m.q - 1 := Nat.gcd_dvd_right d (m.q - 1)
      have hpow_qg : (u ^ (i₁.1 - i₂.1)) ^ ((m.q - 1) / g) = 1 := by
        rw [hdiff, ← pow_mul]
        have hmul : d * ((m.q - 1) / g) = (d / g) * (m.q - 1) := by
          obtain ⟨a, ha⟩ := hg_dvd_d; obtain ⟨b, hb⟩ := hg_dvd_q
          have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
          rw [ha, hb, Nat.mul_div_cancel_left _ hgpos, Nat.mul_div_cancel_left _ hgpos]; ring
        rw [hmul, mul_comm, pow_mul]
        have hcard_u : Fintype.card Kˣ = m.q - 1 := by
          rw [← Nat.card_eq_fintype_card, Nat.card_units, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq]
        rw [← hcard_u, pow_card_eq_one, one_pow]
      rw [← pow_mul] at hpow_qg
      set k := i₁.1 - i₂.1
      have hdvd : m.q - 1 ∣ k * ((m.q - 1) / g) := by
        have h0 := orderOf_dvd_of_pow_eq_one hpow_qg
        rwa [hord_u] at h0
      have hg_dvd : g ∣ k := by
        obtain ⟨b, hb⟩ := hg_dvd_q
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
        have hbpos : 0 < b := by
          have hq2 : 2 ≤ m.q := by
            have := Fintype.one_lt_card (α := K)
            rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq] at this; omega
          by_contra h0; simp [show b = 0 by omega] at hb; omega
        have hdiv : (m.q - 1) / g = b := by rw [hb, Nat.mul_div_cancel_left _ hgpos]
        rw [hdiv] at hdvd
        have hdvd' : g * b ∣ k * b := hb ▸ hdvd
        exact (Nat.mul_dvd_mul_iff_right hbpos).1 hdvd'
      by_contra hne
      have hkpos : 0 < k := by omega
      have hle_k := Nat.le_of_dvd hkpos hg_dvd
      have hi1_lt : i₁.1 < g := i₁.2; omega
    exact Fin.ext hi_val
  subst hi
  exact Fin.ext (hval1.trans hval2.symm)

/-! ## 2. Sign Invariants (`PSL` even, `diagGen` odd, Vandermonde sign) -/

/-- When `p` is odd, every element of `PSL_d(q)` acts as an even permutation on `PG(d - 1, q)`. -/
theorem psl_sign_eq_one_of_odd_char {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (hodd : Odd m.p) {t : Perm (Fin f.natDegree)} (ht : t ∈ genGroup m.tGens) :
    ∀ π : Perm (Fin m.M),
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all t (inl2M m.M P) = inl2M m.M (π P)) →
      Perm.sign π = 1 := by
  let _ : NeZero m.M := ⟨Nat.ne_of_gt m.hM⟩
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  intro π hπ
  obtain ⟨h, hhSL, htP, -⟩ := V.hT_SL t ht
  have hπ_eq : π = ι.symm.permCongr (projHom K _ h) := by
    ext P
    have h1 := congrArg Fin.val ((hπ P).symm.trans (htP P))
    simpa [inl2M, Equiv.permCongr_apply] using h1
  have hmem : π ∈ genGroup (transvList m.linePG m.F) := by
    rw [Geometry.genGroup_transvList V.hPData, mem_tr, hπ_eq, Equiv.symm_symm]
    rw [show Equiv.permCongr ι (ι.symm.permCongr (projHom K _ h)) = projHom K _ h by ext x; simp]
    rw [PSL_eq_map]; exact ⟨h, hhSL, rfl⟩
  refine Subgroup.closure_induction (p := fun x _ => Perm.sign x = 1)
    (fun x hx => ?_) (map_one Perm.sign)
    (fun x y _ _ ihx ihy => by rw [map_mul, ihx, ihy, mul_one])
    (fun x _ ihx => by rw [map_inv, ihx, inv_one]) hmem
  -- Every generator `permV (opElem i j a)` has `x ^ p = 1`, so `(Perm.sign x) ^ p = 1`, hence `= 1`!
  obtain ⟨i, j, hij, a, haB, rfl⟩ := Geometry.mem_transvList.1 hx
  have ha := (Geometry.mem_baseList m.linePG m.F).1 haB
  rw [Geometry.permV_elem V.hPData hij ha]
  let gT : GammaL K (Fin (m.kd + 3) → K) := ⟨elemTransv K (m.kd + 3) hij (σ a), Geometry.elemTransv_mem_Gamma hij _⟩
  have hgTp : gT ^ m.p = 1 := by
    apply Subtype.ext; apply Equiv.ext; intro v
    have hpow : ∀ k : ℕ, ((gT : Perm _) ^ k) v = v + ((k : K) * (σ a) * v j) • Pi.single i (1 : K) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih]
        change elemTransv K (m.kd + 3) hij (σ a)
          (v + ((k : K) * σ a * v j) • (Pi.single i (1 : K) : Fin (m.kd + 3) → K)) = _
        rw [elemTransv_apply]
        ext l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm, mul_zero, add_zero]
        push_cast; ring
    change ((gT : Perm _) ^ m.p) v = v
    rw [hpow m.p, CharP.cast_eq_zero, zero_mul, zero_mul, zero_smul, add_zero]
  have hxp : (ι.symm.permCongr (projHom K _ gT)) ^ m.p = 1 := by
    change (permCongrHom ι.symm (projHom K _ gT)) ^ m.p = 1
    rw [← map_pow, ← map_pow, hgTp, map_one, map_one]
  have hsp : (Perm.sign (ι.symm.permCongr (projHom K _ gT))) ^ m.p = 1 := by
    rw [← map_pow, hxp, map_one]
  rcases Int.units_eq_one_or (Perm.sign (ι.symm.permCongr (projHom K _ gT))) with h1 | hm1
  · exact h1
  · rw [hm1] at hsp
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_add, pow_mul] at hsp
    norm_num at hsp

/-- Sign of `Equiv.prodCongr 1 σ` on `A × B` equals `(Perm.sign σ) ^ Fintype.card A`. -/
private theorem sign_prodCongr_one_left {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (σ : Perm B) :
    Perm.sign (Equiv.prodCongr (Equiv.refl A) σ) = (Perm.sign σ) ^ Fintype.card A := by
  let atA (a : A) : Perm (A × B) :=
    { toFun := fun p => if p.1 = a then (p.1, σ p.2) else p
      invFun := fun p => if p.1 = a then (p.1, σ⁻¹ p.2) else p
      left_inv := fun p => by
        by_cases h : p.1 = a
        · simp only [h, ↓reduceIte]; exact Prod.ext h.symm (by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply])
        · simp [h]
      right_inv := fun p => by
        by_cases h : p.1 = a
        · simp only [h, ↓reduceIte]; exact Prod.ext h.symm (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply])
        · simp [h] }
  have hsign_atA : ∀ a : A, Perm.sign (atA a) = Perm.sign σ := fun a => by
    let e : (A × B) ≃ B ⊕ ({x : A // x ≠ a} × B) :=
      { toFun := fun p => if h : p.1 = a then Sum.inl p.2 else Sum.inr (⟨p.1, h⟩, p.2)
        invFun := fun s => match s with | Sum.inl b => (a, b) | Sum.inr (x, b) => (x.1, b)
        left_inv := fun p => by
          by_cases h : p.1 = a
          · simp only [h, ↓reduceDIte]; exact Prod.ext h.symm rfl
          · simp [h]
        right_inv := fun s => by cases s with | inl b => simp | inr xb => simp [xb.1.2] }
    have hconj : e.permCongr (atA a) = Equiv.sumCongr σ (Equiv.refl _) := by
      ext s; cases s with
      | inl b => simp [e, atA]
      | inr xb => simp [e, atA, xb.1.2]
    rw [← Perm.sign_permCongr e, hconj, Perm.sign_sumCongr, Perm.sign_refl, mul_one]
  -- Induct over `s : Finset A`: applying `atA a` for each `a ∈ s` gives `if p.1 ∈ s then (p.1, σ p.2) else p`!
  have hind : ∀ s : Finset A, ∃ τ : Perm (A × B),
      (∀ p : A × B, τ p = if p.1 ∈ s then (p.1, σ p.2) else p) ∧
      Perm.sign τ = (Perm.sign σ) ^ s.card := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨1, fun p => by simp, by simp⟩
    | insert a s ha ih =>
      obtain ⟨τ, hτ, hsτ⟩ := ih
      refine ⟨atA a * τ, fun p => ?_, ?_⟩
      · rw [Perm.mul_apply, hτ]
        by_cases hpa : p.1 = a
        · subst hpa; simp [atA, ha]
        · by_cases hps : p.1 ∈ s <;> simp [atA, hpa, hps]
      · rw [map_mul, hsign_atA a, hsτ, Finset.card_insert_of_notMem ha, pow_succ']
  obtain ⟨τ, hτ, hsτ⟩ := hind Finset.univ
  have hEq : Equiv.prodCongr (Equiv.refl A) σ = τ := Equiv.ext fun ⟨a, b⟩ => by
    rw [hτ (a, b)]; simp
  rw [hEq, hsτ]; rfl

open Classical in
/-- When `Even (kd + 3)` and `Odd q` (`q ≥ 3`), `diagGen` (`dgPerm (i0 kd) u`) has sign `-1` on `PG`. -/
theorem diag_sign_eq_neg_one {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {kd q : ℕ} [Fintype (ℙ K (Fin (kd + 3) → K))]
    (hcard : Fintype.card K = q) (hde : Even (kd + 3)) (hq : Odd q) (hq3 : 3 ≤ q)
    {u : Kˣ} (huGen : ∀ x : Kˣ, x ∈ Subgroup.zpowers u) :
    let hD : GammaL K (Fin (kd + 3) → K) := ⟨Geometry.dgPerm (i0 kd) u, Geometry.dgPerm_mem_Gamma (i0 kd) u⟩
    Perm.sign (projHom K (Fin (kd + 3) → K) hD) = -1 := by
  let _ : NeZero (kd + 3) := ⟨by omega⟩
  let hD : GammaL K (Fin (kd + 3) → K) := ⟨Geometry.dgPerm (i0 kd) u, Geometry.dgPerm_mem_Gamma (i0 kd) u⟩
  let A := ℙ K (Fin (kd + 2) → K)
  let _ : Fintype A := Fintype.ofFinite A
  let _ : DecidableEq A := Classical.decEq A
  let e0 : Fin (kd + 3) → K := Pi.single (0 : Fin (kd + 3)) 1
  have he0 : e0 ≠ 0 := fun h => one_ne_zero (α := K) (by simpa [e0] using congrFun h 0)
  -- Explicit bijection `ℙ(K^{kd+3}) ≃ (Unit ⊕ ℙ(K^{kd+2})) ⊕ (ℙ(K^{kd+2}) × Kˣ)`!
  have hcons_ne : ∀ (a : K) (w : Fin (kd + 2) → K), (a ≠ 0 ∨ w ≠ 0) → (Fin.cons a w : Fin (kd + 3) → K) ≠ 0 := by
    intro a w haw h0
    rcases haw with ha | hw
    · exact ha (by simpa using congrFun h0 0)
    · exact hw (funext fun j => by simpa using congrFun h0 j.succ)
  let toSum : ℙ K (Fin (kd + 3) → K) → (Unit ⊕ A) ⊕ (A × Kˣ) := fun P =>
    if ht : Fin.tail P.rep = 0 then Sum.inl (Sum.inl ())
    else if h0 : P.rep 0 = 0 then Sum.inl (Sum.inr (Projectivization.mk K (Fin.tail P.rep) ht))
    else
      let w : Fin (kd + 2) → K := (P.rep 0)⁻¹ • Fin.tail P.rep
      have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero h0) ht
      let Q : A := Projectivization.mk K w hw
      have hrep := Projectivization.mk_eq_mk_iff K w Q.rep hw Q.rep_ne_zero |>.1 (Projectivization.mk_rep Q).symm
      Sum.inr (Q, Classical.choose hrep)
  let fromSum : (Unit ⊕ A) ⊕ (A × Kˣ) → ℙ K (Fin (kd + 3) → K) := fun s =>
    match s with
    | Sum.inl (Sum.inl ()) => Projectivization.mk K e0 he0
    | Sum.inl (Sum.inr Q) => Projectivization.mk K (Fin.cons 0 Q.rep) (hcons_ne 0 Q.rep (Or.inr Q.rep_ne_zero))
    | Sum.inr (Q, c) => Projectivization.mk K (Fin.cons 1 ((c : K) • Q.rep)) (hcons_ne 1 _ (Or.inl one_ne_zero))
  have hfrom_inj : Function.Injective fromSum := by
    intro s₁ s₂ h
    rcases s₁ with (⟨⟩ | Q₁) | ⟨Q₁, c₁⟩ <;> rcases s₂ with (⟨⟩ | Q₂) | ⟨Q₂, c₂⟩
    · rfl
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h; have := congrFun hc 0; simp [e0] at this
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h
      exact absurd (funext fun j => by have := congrFun hc j.succ; simpa [e0, Units.smul_def] using this) Q₂.rep_ne_zero
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h; have := congrFun hc 0; simp [e0, Units.smul_def] at this
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h
      have hQ : Q₁ = Q₂ := by
        rw [← Projectivization.mk_rep Q₁, ← Projectivization.mk_rep Q₂, Projectivization.mk_eq_mk_iff]
        exact ⟨c, funext fun j => by simpa using congrFun hc j.succ⟩
      rw [hQ]
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h; have := congrFun hc 0; simp [Units.smul_def] at this
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h
      exact absurd (funext fun j => by have := congrFun hc j.succ; simpa [e0] using this.symm) Q₁.rep_ne_zero
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h; have := congrFun hc 0; simp at this
    · simp only [fromSum, Projectivization.mk_eq_mk_iff] at h
      obtain ⟨c, hc⟩ := h
      have hc1 : c = 1 := Units.ext (by have := congrFun hc 0; simpa [Units.smul_def] using this)
      subst hc1; simp only [one_smul] at hc
      have htail : (c₂ : K) • Q₂.rep = (c₁ : K) • Q₁.rep := funext fun j => by simpa using congrFun hc j.succ
      have hQ : Q₁ = Q₂ := by
        rw [← Projectivization.mk_rep Q₁, ← Projectivization.mk_rep Q₂, Projectivization.mk_eq_mk_iff]
        exact ⟨c₁⁻¹ * c₂, by
          rw [Units.smul_def, Units.val_mul, mul_smul, htail, ← mul_smul, ← Units.val_mul,
            inv_mul_cancel, Units.val_one, one_smul]⟩
      subst hQ
      have hc12 : c₁ = c₂ := Units.ext (by
        have hsub : ((c₂ : K) - (c₁ : K)) • Q₁.rep = 0 := by rw [sub_smul, htail, sub_self]
        exact (sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right Q₁.rep_ne_zero)).symm)
      rw [hc12]
  have hfrom_surj : Function.Surjective fromSum := fun P => by
    by_cases ht : Fin.tail P.rep = 0
    · refine ⟨Sum.inl (Sum.inl ()), ?_⟩
      rw [← Projectivization.mk_rep P]; simp only [fromSum, Projectivization.mk_eq_mk_iff]
      have h0 : P.rep 0 ≠ 0 := fun h0 => P.rep_ne_zero (funext fun i => by
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact congrFun ht j)
      exact ⟨(Units.mk0 (P.rep 0) h0)⁻¹, funext fun i => by
        cases i using Fin.cases with
        | zero => simp [e0, Units.smul_def, h0]
        | succ j =>
          have hj : P.rep j.succ = 0 := congrFun ht j
          simp [e0, hj]⟩
    · by_cases h0 : P.rep 0 = 0
      · refine ⟨Sum.inl (Sum.inr (Projectivization.mk K (Fin.tail P.rep) ht)), ?_⟩
        conv_rhs => rw [← Projectivization.mk_rep P]
        simp only [fromSum, Projectivization.mk_eq_mk_iff]
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Fin.tail P.rep) _ ht _).1
          (Projectivization.mk_rep (Projectivization.mk K (Fin.tail P.rep) ht)).symm
        exact ⟨c⁻¹, funext fun i => by
          cases i using Fin.cases with
          | zero => simp [h0]
          | succ j =>
            have hj := congrFun hc j; simp only [Fin.cons_succ, Units.smul_def, Pi.smul_apply, smul_eq_mul] at hj ⊢
            rw [show P.rep j.succ = Fin.tail P.rep j from rfl, ← hj, ← mul_assoc, ← Units.val_mul,
              inv_mul_cancel, Units.val_one, one_mul]⟩
      · let w : Fin (kd + 2) → K := (P.rep 0)⁻¹ • Fin.tail P.rep
        have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero h0) ht
        let Q : A := Projectivization.mk K w hw
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K w Q.rep hw Q.rep_ne_zero).1 (Projectivization.mk_rep Q).symm
        refine ⟨Sum.inr (Q, c), ?_⟩
        rw [← Projectivization.mk_rep P]; simp only [fromSum, Projectivization.mk_eq_mk_iff]
        exact ⟨(Units.mk0 (P.rep 0) h0)⁻¹, funext fun i => by
          cases i using Fin.cases with
          | zero => simp [Units.smul_def, h0]
          | succ j =>
            have hj := congrFun hc j; simp only [Fin.cons_succ, Units.smul_def, Pi.smul_apply, smul_eq_mul, w, Fin.tail] at hj ⊢
            exact hj.symm⟩
  have hfrom_bij : Function.Bijective fromSum := ⟨hfrom_inj, hfrom_surj⟩
  let e : ((Unit ⊕ A) ⊕ (A × Kˣ)) ≃ ℙ K (Fin (kd + 3) → K) := Equiv.ofBijective fromSum hfrom_bij
  -- `projHom hD` conjugated by `e.symm` equals `sumCongr 1 (prodCongr 1 (mulLeft u⁻¹))`!
  have hconj : e.symm.permCongr (projHom K (Fin (kd + 3) → K) hD) =
      Equiv.sumCongr (Equiv.refl (Unit ⊕ A)) (Equiv.prodCongr (Equiv.refl A) (Equiv.mulLeft u⁻¹)) := by
    apply Equiv.ext; intro s; apply e.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, e, Equiv.ofBijective_apply]
    rcases s with (⟨⟩ | Q) | ⟨Q, c⟩
    · simp only [fromSum, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      change projPerm hD _ = _
      rw [projPerm_mk hD _ he0 (GammaL_apply_ne_zero hD he0), Projectivization.mk_eq_mk_iff]
      refine ⟨u, funext fun i => ?_⟩
      change (u : K) * e0 i = Geometry.dgLin (i0 kd) u e0 i
      rw [Geometry.dgLin_apply]
      cases i using Fin.cases with
      | zero => simp [i0, e0]
      | succ j =>
        have hj0 : j.succ ≠ i0 kd := fun h => by have := congrArg Fin.val h; simp [i0] at this
        simp [hj0, e0]
    · simp only [fromSum, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      change projPerm hD _ = _
      have hQ0 : (Fin.cons 0 Q.rep : Fin (kd + 3) → K) ≠ 0 := hcons_ne 0 Q.rep (Or.inr Q.rep_ne_zero)
      rw [projPerm_mk hD _ hQ0 (GammaL_apply_ne_zero hD hQ0), Projectivization.mk_eq_mk_iff]
      refine ⟨1, funext fun i => ?_⟩
      change (1 : K) * (Fin.cons 0 Q.rep : Fin (kd + 3) → K) i = Geometry.dgLin (i0 kd) u (Fin.cons 0 Q.rep) i
      rw [Geometry.dgLin_apply]
      cases i using Fin.cases with
      | zero => simp [i0]
      | succ j =>
        have hj0 : j.succ ≠ i0 kd := fun h => by have := congrArg Fin.val h; simp [i0] at this
        simp [hj0]
    · simp only [fromSum, Equiv.sumCongr_apply, Sum.map_inr, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply, Equiv.coe_mulLeft]
      change projPerm hD _ = _
      have hQc : (Fin.cons 1 ((c : K) • Q.rep) : Fin (kd + 3) → K) ≠ 0 :=
        hcons_ne 1 ((c : K) • Q.rep) (Or.inl one_ne_zero)
      rw [projPerm_mk hD _ hQc (GammaL_apply_ne_zero hD hQc), Projectivization.mk_eq_mk_iff]
      refine ⟨u, funext fun i => ?_⟩
      change (u : K) * (Fin.cons 1 (((u⁻¹ * c : Kˣ) : K) • Q.rep) : Fin (kd + 3) → K) i =
        Geometry.dgLin (i0 kd) u (Fin.cons 1 ((c : K) • Q.rep)) i
      rw [Geometry.dgLin_apply]
      cases i using Fin.cases with
      | zero => simp [i0]
      | succ j =>
        have hj0 : j.succ ≠ i0 kd := fun h => by have := congrArg Fin.val h; simp [i0] at this
        simp [hj0, ← mul_assoc]
  dsimp only
  rw [← Perm.sign_permCongr e.symm, hconj, Perm.sign_sumCongr, Perm.sign_refl, one_mul,
    sign_prodCongr_one_left]
  -- Compute `Perm.sign (Equiv.mulLeft u⁻¹) = -1` (since `u⁻¹` generates `Kˣ` of even order `q - 1`)!
  have hcard_u : Fintype.card Kˣ = q - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hord_uinv : orderOf u⁻¹ = q - 1 := by
    rw [orderOf_inv, orderOf_eq_card_of_forall_mem_zpowers huGen, Nat.card_eq_fintype_card, hcard_u]
  let eU : Fin (q - 1) ≃ Kˣ := Equiv.ofBijective (fun k : Fin (q - 1) => u⁻¹ ^ k.1) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b hab => Fin.ext (by
      wlog hle : a.1 ≤ b.1 generalizing a b
      · exact (this b a hab.symm (by omega)).symm
      by_contra hne
      have hdiff : u⁻¹ ^ (b.1 - a.1) = 1 := by
        apply mul_left_cancel (a := u⁻¹ ^ a.1); rw [← pow_add, Nat.add_sub_cancel' hle, mul_one]; exact hab.symm
      have hdvd := orderOf_dvd_of_pow_eq_one hdiff
      rw [hord_uinv] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega), by rw [Fintype.card_fin, hcard_u]⟩)
  have hrot : eU.symm.permCongr (Equiv.mulLeft u⁻¹) = finRotate (q - 1) := by
    apply Equiv.ext; intro k; apply eU.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, eU, Equiv.ofBijective_apply,
      Equiv.coe_mulLeft]
    have hfr_val : ∀ (m : ℕ) (_ : 0 < m) (x : Fin m),
        (finRotate m x).1 = if x.1 + 1 < m then x.1 + 1 else 0 := by
      intro m hm x
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [coe_finRotate]
      by_cases hlt : x.1 + 1 < n + 1
      · have hne : x ≠ Fin.last n := fun h => by
          have := congrArg Fin.val h; simp [Fin.last] at this; omega
        simp [hlt, hne]
      · have heq : x = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
        simp [heq]
    have hfr_k := hfr_val (q - 1) (by omega) k
    by_cases hlast : k.1 + 1 < q - 1
    · rw [hfr_k, ite_eq_left hlast, pow_succ']
    · have hkeq : k.1 + 1 = q - 1 := by omega
      rw [hfr_k, ite_eq_right hlast, pow_zero, ← pow_succ', hkeq, ← hord_uinv, pow_orderOf_eq_one]
  have hsign_uinv : Perm.sign (Equiv.mulLeft u⁻¹) = -1 := by
    rw [← Perm.sign_permCongr eU.symm, hrot, sign_finRotate]
    have hq2 : q - 1 = (q - 2) + 1 := by omega
    rw [hq2, Nat.add_sub_cancel]
    obtain ⟨m, hm⟩ := hq
    have hodd2 : Odd (q - 2) := ⟨m - 1, by omega⟩
    obtain ⟨r, hr⟩ := hodd2
    rw [hr, pow_add, pow_mul]; norm_num
  -- Finally `Fintype.card A = ∑ j ∈ Finset.range (kd + 2), q ^ j` is odd by `pgl_sgn_diag_neg_one`!
  have hcardA : Fintype.card A = ∑ j ∈ Finset.range (kd + 2), q ^ j := by
    rw [← Nat.card_eq_fintype_card, card_PG_eq_qBinom, hcard, qBinom_one_eq_sum]
  have hoddA : Odd (Fintype.card A) := by
    rw [hcardA]
    exact (Omega2fSLP.pgl_sgn_diag_neg_one (d := kd + 3) (q := q) (by omega) hde hq hq3).1
  rw [hsign_uinv]
  obtain ⟨r, hr⟩ := hoddA
  rw [hr, pow_add, pow_mul]; norm_num

/-- Vandermonde sign identity for `∏_{P < Q} (z (π P) - z (π Q))`. -/
theorem vandermonde_relabel_sign {M : ℕ} (z : Fin M → ℂ) (π : Perm (Fin M)) :
    (∏ P : Fin M, ∏ Q ∈ Finset.Ioi P, (z (π P) - z (π Q))) =
      (Perm.sign π : ℂ) * (∏ P : Fin M, ∏ Q ∈ Finset.Ioi P, (z P - z Q)) := by
  have hneg : ∀ w : Fin M → ℂ,
      (∏ P : Fin M, ∏ Q ∈ Finset.Ioi P, (w P - w Q)) =
        (-1 : ℂ) ^ (∑ P : Fin M, (Finset.Ioi P).card) * (Matrix.vandermonde w).det := fun w => by
    rw [Matrix.det_vandermonde, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun Q _ => by ring
  change (∏ P : Fin M, ∏ Q ∈ Finset.Ioi P, ((z ∘ π) P - (z ∘ π) Q)) = _
  rw [hneg (z ∘ π), hneg z]
  have hdet : (Matrix.vandermonde (z ∘ π)).det = (Perm.sign π : ℂ) * (Matrix.vandermonde z).det := by
    have hsub : Matrix.vandermonde (z ∘ π) = (Matrix.vandermonde z).submatrix π id := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [hsub, Matrix.det_permute]
  rw [hdet]; ring

end OuterSep

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.RecogDefs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterQRHFreeSLPs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterTower
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterSep
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.OuterCrossRatio

/-!
# Family `G3` Base SLP Invariance & Coset Separation (`PhaseD_AS.G3Flag.OuterSepMain`)

Proves:
* `vandermonde_tuple_sep`: Vandermonde separation of arbitrary `k`-tuple coefficients on an
  injective vector `z : Fin M → ℂ`.
* `g3BaseSLPs_inv`: every `P ∈ g3BaseSLPs m c₀` is `T`-invariant at every `x : Fin n → ℂ`.
* `g3BaseSLPs_sep`: when `gcd(d, q - 1) ≤ 2` and `c₀` separates `B_all`, `g3BaseSLPs m c₀`
  separates every distinct pair of coset representatives in `g3Cosets m`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core
open GaloisGroups.E2E.Geometry (tr mem_tr LR IsLineIso OnBase FrameC gFrame baseList addP mulP
  zeroP oneP cvec sv PData i0 transvList)
open scoped LinearAlgebra.Projectivization Matrix

noncomputable section OuterSepMain

/-! ## 1. Vandermonde Separation Helpers -/

/-- If `z : Fin M → ℂ` is injective and `∑ j, (z j)^r * w j = 0` for all `r : Fin M`, then `w = 0`. -/
theorem vandermonde_mulVec_eq_zero {M : ℕ} {z : Fin M → ℂ} (hz : Function.Injective z)
    (w : Fin M → ℂ) (hw : ∀ r : Fin M, ∑ j : Fin M, (z j) ^ r.1 * w j = 0) :
    w = 0 := by
  let V : Matrix (Fin M) (Fin M) ℂ := (Matrix.vandermonde z).transpose
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hij : i < j := Finset.mem_Ioi.1 hj
    exact sub_ne_zero.2 (hz.ne (ne_of_gt hij))
  have hmul : V.mulVec w = 0 := by
    funext r
    simpa [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] using hw r
  have hsmul : V.det • w = 0 := by
    have h1 : (V.adjugate * V).mulVec w = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact h1
  exact (smul_eq_zero.1 hsmul).resolve_left hdet

/-- Multi-index Vandermonde separation: if `z : Fin M → ℂ` is injective and a coefficient function
`c : (Fin k → Fin M) → ℂ` has zero pairing with every monomial `∏ t, (z (u t))^(e t)`, then `c = 0`. -/
private theorem g3_vandermonde_tuple_sep {M : ℕ} {z : Fin M → ℂ} (hz : Function.Injective z) :
    ∀ {k : ℕ} (c : (Fin k → Fin M) → ℂ),
      (∀ e : Fin k → Fin M, ∑ u : Fin k → Fin M, c u * ∏ t : Fin k, (z (u t)) ^ (e t).1 = 0) →
      ∀ u, c u = 0
  | 0, c, hc, u => by
    have h0 := hc Fin.elim0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h0
    have hu : u = Fin.elim0 := funext fun t => t.elim0
    have hsum : (∑ v : Fin 0 → Fin M, c v) = c Fin.elim0 := by
      rw [Finset.sum_eq_single Fin.elim0]
      · intro v _ hv; exact absurd (_root_.funext fun t : Fin 0 => t.elim0) hv
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hu, ← hsum]; exact h0
  | k + 1, c, hc, u => by
    let eSplit : (Fin (k + 1) → Fin M) ≃ Fin M × (Fin k → Fin M) :=
      { toFun := fun v => (v 0, Fin.tail v)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => Fin.cons_self_tail v
        right_inv := fun p => Prod.ext rfl (funext fun t => rfl) }
    have htail : ∀ (e' : Fin k → Fin M) (a : Fin M),
        ∑ u' : Fin k → Fin M, c (Fin.cons a u') * ∏ t : Fin k, (z (u' t)) ^ (e' t).1 = 0 := by
      intro e'
      let w : Fin M → ℂ := fun a =>
        ∑ u' : Fin k → Fin M, c (Fin.cons a u') * ∏ t : Fin k, (z (u' t)) ^ (e' t).1
      have hw0 : w = 0 := vandermonde_mulVec_eq_zero hz w fun e0 => by
        have h1 := hc (Fin.cons e0 e')
        rw [← Equiv.sum_comp eSplit.symm] at h1
        rw [Fintype.sum_prod_type] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [w, eSplit, Equiv.coe_fn_symm_mk]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
      intro a; exact congrFun hw0 a
    have hzero : ∀ (a : Fin M) (u' : Fin k → Fin M), c (Fin.cons a u') = 0 := fun a =>
      g3_vandermonde_tuple_sep hz (fun u' => c (Fin.cons a u')) (fun e' => htail e' a)
    simpa [Fin.cons_self_tail] using hzero (u 0) (Fin.tail u)

/-! ## 2. Exact `T`-Invariance of `g3BaseSLPs` (for ALL `x : Fin n → ℂ`) -/

theorem g3BaseSLPs_inv {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (c₀ : ℤ) (P : SLP f.natDegree) (hP : P ∈ g3BaseSLPs m c₀)
    (t : Perm (Fin f.natDegree)) (ht : t ∈ genGroup m.tGens)
    (x : Fin f.natDegree → ℂ) :
    (P.relabel t).eval x = P.eval x := by
  let _ : NeZero m.M := ⟨Nat.ne_of_gt m.hM⟩
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  have htA : t ∈ genGroup m.aGens := V.hAp_le_A (V.hZ_le_Ap (V.hT_le_Z ht))
  obtain ⟨h, hhSL, htP, htQ⟩ := V.hT_SL t ht
  let πPG : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ h)
  let πStar : Perm (Fin m.M) := ιStar.symm.permCongr (projHom K _ (dualGammaL h))
  have hactP : ∀ Q : Fin m.M, permOnSubsetFamily m.B_all t (inl2M m.M Q) = inl2M m.M (πPG Q) := fun Q => by
    simpa [πPG, Equiv.permCongr_apply] using htP Q
  have hactQ : ∀ Q : Fin m.M, permOnSubsetFamily m.B_all t (inr2M m.M Q) = inr2M m.M (πStar Q) := fun Q => by
    simpa [πStar, Equiv.permCongr_apply] using htQ Q
  have hy_sub : ∀ k : Fin (2 * m.M),
      (subsetProdSLP c₀ (m.B_all k)).eval (fun i => x (t i)) =
        (subsetProdSLP c₀ (m.B_all (permOnSubsetFamily m.B_all t k))).eval x := fun k => by
    rw [← eval_relabel_eq, eval_relabel_subsetProdSLP_all V.hA_sub htA c₀ k x]
  simp only [g3BaseSLPs, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hP
  rcases hP with (⟨r, rfl⟩ | hfrob) | hdiag
  · -- Case 1: `dualityPowerDiffE`
    rw [eval_relabel_eq, eval_dualityPowerDiffE, eval_dualityPowerDiffE]
    simp_rw [hy_sub, hactP, hactQ]
    rw [Equiv.sum_comp πPG (fun Q => ((subsetProdSLP c₀ (m.B_all (inl2M m.M Q))).eval x) ^ r.1),
      Equiv.sum_comp πStar (fun Q => ((subsetProdSLP c₀ (m.B_all (inr2M m.M Q))).eval x) ^ r.1)]
  · -- Case 2: `crossRatioE`
    split_ifs at hfrob with he2
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfrob
      rw [eval_relabel_eq, eval_crossRatioE m c₀ (nodup_crossRatio4Tuples m),
        eval_crossRatioE m c₀ (nodup_crossRatio4Tuples m)]
      simp_rw [hy_sub, hactP]
      have hinj_img : Function.Injective (fun u : Fin 4 → Fin m.M => πPG ∘ u) := fun u₁ u₂ hu =>
        funext fun s => πPG.injective (congrFun hu s)
      have hsum_img :
          (∑ u ∈ (crossRatio4Tuples m).toFinset, ∏ s : Fin 4,
            ((subsetProdSLP c₀ (m.B_all (inl2M m.M (πPG (u s))))).eval x) ^ (e s).1) =
          ∑ v ∈ (crossRatio4Tuples m).toFinset.image (fun u => πPG ∘ u), ∏ s : Fin 4,
            ((subsetProdSLP c₀ (m.B_all (inl2M m.M (v s)))).eval x) ^ (e s).1 := by
        rw [Finset.sum_image (fun u₁ _ u₂ _ h => hinj_img h)]; rfl
      rw [hsum_img, crossRatio4Tuples_perm_GL V h (SLV_le_GLV K _ hhSL)]
    · cases hfrob
  · -- Case 3: `vandermondePGE` (`gcd(d, q - 1) = 2` → `Odd m.p` → `Perm.sign πPG = 1`)
    split_ifs at hdiag with hg2
    · rw [List.mem_singleton] at hdiag; subst hdiag
      have hgcd2 : Nat.gcd (m.kd + 3) (m.q - 1) = 2 := beq_iff_eq.1 hg2
      have hdvd_q : 2 ∣ m.q - 1 := hgcd2 ▸ Nat.gcd_dvd_right (m.kd + 3) (m.q - 1)
      have hq2 : 2 ≤ m.q := by
        rw [← V.hq]; exact Nat.le_self_pow (by have := V.he; omega) m.p |>.trans' (Fact.out : m.p.Prime).two_le
      have hodd_p : Odd m.p := by
        rcases Nat.even_or_odd m.p with hev | hodd
        · exfalso
          have h2p : 2 ∣ m.p := even_iff_two_dvd.1 hev
          have h2q : 2 ∣ m.q := by
            rw [← V.hq]; exact h2p.trans (dvd_pow_self m.p (by have := V.he; omega))
          obtain ⟨a, ha⟩ := h2q; obtain ⟨b, hb⟩ := hdvd_q; omega
        · exact hodd
      have hsign1 : Perm.sign πPG = 1 := psl_sign_eq_one_of_odd_char V hodd_p ht πPG hactP
      rw [eval_relabel_eq, eval_vandermondePGE, eval_vandermondePGE]
      simp_rw [hy_sub, hactP]
      rw [vandermonde_relabel_sign (fun Q => (subsetProdSLP c₀ (m.B_all (inl2M m.M Q))).eval x) πPG,
        hsign1]
      simp
    · cases hdiag

/-! ## 3. Separation of All Distinct Coset Representatives in `g3Cosets m` -/

theorem g3BaseSLPs_sep {f : ℤ[X]} {ℓ : Labelling f} {m : G3Model f.natDegree}
    [Fact m.p.Prime] {σ ι ιStar} (V : G3Model.ValidCore ℓ m σ ι ιStar)
    (hg2 : Nat.gcd (m.kd + 3) (m.q - 1) ≤ 2)
    {c₀ : ℤ} (hc₀ : Function.Injective (fun idx : Fin (2 * m.M) => slpVal ℓ (subsetProdSLP c₀ (m.B_all idx)))) :
    ∀ idx₁ idx₂ : Fin (g3Cosets m).length, idx₁ ≠ idx₂ →
      ∃ k : Fin (g3BaseSLPs m c₀).length,
        slpVal ℓ (((g3BaseSLPs m c₀).get k).relabel ((g3Cosets m).get idx₁)) ≠
          slpVal ℓ (((g3BaseSLPs m c₀).get k).relabel ((g3Cosets m).get idx₂)) := by
  let _ : NeZero m.M := ⟨Nat.ne_of_gt m.hM⟩
  let _ : NeZero (m.kd + 3) := ⟨by omega⟩
  let K := GaloisField m.p m.e
  let d := m.kd + 3
  let g := Nat.gcd d (m.q - 1)
  obtain ⟨u, hu, huGen⟩ := V.hPrim
  let hF : GammaL K (Fin d → K) := ⟨coordAut d (Geometry.frobAut K m.p), coordAut_mem _ _⟩
  let hD : GammaL K (Fin d → K) := ⟨Geometry.dgPerm (i0 m.kd) u, Geometry.dgPerm_mem_Gamma (i0 m.kd) u⟩
  let πF : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ hF)
  let πD : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ hD)
  let y : Fin (2 * m.M) → ℂ := fun idx => slpVal ℓ (subsetProdSLP c₀ (m.B_all idx))
  have hdual_bij : Function.Bijective m.dualBij :=
    ⟨fun P₁ P₂ h => ι.injective (by rw [← V.hDualBij P₁, ← V.hDualBij P₂, h]),
     fun Q => ⟨ι.symm (ιStar Q), ιStar.injective (by rw [V.hDualBij, Equiv.apply_symm_apply])⟩⟩
  let eDual : Perm (Fin m.M) := Equiv.ofBijective m.dualBij hdual_bij
  have hdualInv : ∀ Q : Fin m.M, m.dualBijInv Q = eDual.symm Q := fun Q => by
    have h1 := V.hγ_act.1 (m.dualBijInv Q)
    have h2 := V.hγ_act.2 Q
    have hsq : permOnSubsetFamily m.B_all m.γPerm (permOnSubsetFamily m.B_all m.γPerm (inr2M m.M Q)) = inr2M m.M Q := by
      have hmul : permOnSubsetFamily m.B_all (m.γPerm * m.γPerm) =
          permOnSubsetFamily m.B_all m.γPerm * permOnSubsetFamily m.B_all m.γPerm := by
        ext j; refine congrArg Fin.val (V.hA_sub.1 ?_)
        dsimp only
        have ha1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem V.hγ_mem V.hγ_mem) j
        have ha2 := permOnSubsetFamily_apply V.hA_sub V.hγ_mem j
        have ha3 := permOnSubsetFamily_apply V.hA_sub V.hγ_mem (permOnSubsetFamily m.B_all m.γPerm j)
        rw [← ha1, show (m.B_all j).toFinset.map (m.γPerm * m.γPerm).toEmbedding =
          ((m.B_all j).toFinset.map m.γPerm.toEmbedding).map m.γPerm.toEmbedding by rw [Finset.map_map]; rfl, ha2, ha3]; rfl
      have h1' : permOnSubsetFamily m.B_all (1 : Perm (Fin f.natDegree)) = 1 := by
        ext j; refine congrArg Fin.val (V.hA_sub.1 ?_)
        dsimp only
        exact (permOnSubsetFamily_apply V.hA_sub (genGroup m.aGens).one_mem j).symm.trans (by
          rw [show ((1 : Perm (Fin f.natDegree))).toEmbedding = Function.Embedding.refl (Fin f.natDegree)
            from Equiv.refl_toEmbedding, Finset.map_refl]
          simp)
      have hsq_eq : permOnSubsetFamily m.B_all m.γPerm * permOnSubsetFamily m.B_all m.γPerm = 1 := by
        rw [← hmul, V.hγ_sq, h1']
      exact congrArg (fun π : Perm (Fin (2 * m.M)) => π (inr2M m.M Q)) hsq_eq
    rw [h2, h1] at hsq
    have hval := congrArg Fin.val hsq
    dsimp only [inr2M] at hval
    have hbij : eDual (m.dualBijInv Q) = Q := Fin.ext (by
      change (m.dualBij (m.dualBijInv Q)).1 = Q.1; omega)
    exact (eDual.eq_symm_apply.2 hbij)
  -- Helper: action of `c = (if b then γPerm else 1) * frobGen^j * diagGen^i` on `B_all`
  let sideMap (b : Bool) : Fin m.M → Fin (2 * m.M) := fun P =>
    if b then inr2M m.M (m.dualBij P) else inl2M m.M P
  have hside_inj : ∀ b : Bool, Function.Injective (sideMap b) := fun b P₁ P₂ h => by
    cases b
    · dsimp only [sideMap, Bool.false_eq_true, ↓reduceIte, inl2M] at h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · have h' : inr2M m.M (m.dualBij P₁) = inr2M m.M (m.dualBij P₂) := by simpa [sideMap] using h
      have hval := congrArg Fin.val h'
      simp only [inr2M] at hval
      exact hdual_bij.1 (Fin.ext (by omega))
  have hz_inj : ∀ b : Bool, Function.Injective (fun P : Fin m.M => y (sideMap b P)) := fun b =>
    hc₀.comp (hside_inj b)
  have hmulA : ∀ a₁ ∈ genGroup m.aGens, ∀ a₂ ∈ genGroup m.aGens,
      permOnSubsetFamily m.B_all (a₁ * a₂) = permOnSubsetFamily m.B_all a₁ * permOnSubsetFamily m.B_all a₂ := by
    intro a₁ ha₁ a₂ ha₂; ext j; refine congrArg Fin.val (V.hA_sub.1 ?_)
    dsimp only
    have h1 := permOnSubsetFamily_apply V.hA_sub ((genGroup m.aGens).mul_mem ha₁ ha₂) j
    have h2 := permOnSubsetFamily_apply V.hA_sub ha₂ j
    have h3 := permOnSubsetFamily_apply V.hA_sub ha₁ (permOnSubsetFamily m.B_all a₂ j)
    rw [← h1, show (m.B_all j).toFinset.map (a₁ * a₂).toEmbedding =
      ((m.B_all j).toFinset.map a₂.toEmbedding).map a₁.toEmbedding by rw [Finset.map_map]; rfl, h2, h3]; rfl
  have hcos_act : ∀ (b : Bool) (j i : ℕ),
      let c := (if b then m.γPerm else 1) * m.frobGen ^ j * m.diagGen ^ i
      let πP : Perm (Fin m.M) := πF ^ j * πD ^ i
      let πQ : Perm (Fin m.M) := ιStar.symm.permCongr (projHom K _ (dualGammaL (hF ^ j * hD ^ i)))
      (∀ P : Fin m.M, permOnSubsetFamily m.B_all c (inl2M m.M P) = sideMap b (πP P)) ∧
      (∀ Q : Fin m.M, permOnSubsetFamily m.B_all c (inr2M m.M Q) =
        if b then inl2M m.M (eDual.symm (πQ Q)) else inr2M m.M (πQ Q)) := by
    intro b j i c πP πQ
    have hfd := frob_diag_act V hu j i
    have hπP_eq : ∀ P, ι.symm (projHom K _ (hF ^ j * hD ^ i) (ι P)) = πP P := fun P => by
      have hmul : πP = ι.symm.permCongr (projHom K _ (hF ^ j * hD ^ i)) := by
        change (Equiv.permCongrHom ι.symm (projHom K _ hF)) ^ j *
            (Equiv.permCongrHom ι.symm (projHom K _ hD)) ^ i =
          Equiv.permCongrHom ι.symm (projHom K _ (hF ^ j * hD ^ i))
        simp only [← map_pow, ← map_mul]
      rw [hmul, Equiv.permCongr_apply, Equiv.symm_symm]
    have hπQ_eq : ∀ Q, ιStar.symm (projHom K _ (dualGammaL (hF ^ j * hD ^ i)) (ιStar Q)) = πQ Q := fun Q => by
      simp only [πQ, Equiv.permCongr_apply, Equiv.symm_symm]
      rfl
    have hfdA : m.frobGen ^ j * m.diagGen ^ i ∈ genGroup m.aGens :=
      (genGroup m.aGens).mul_mem ((genGroup m.aGens).pow_mem (V.hAp_le_A V.hfrob_mem) j)
        ((genGroup m.aGens).pow_mem (V.hAp_le_A (V.hZ_le_Ap V.hdiag_mem)) i)
    cases b
    · refine ⟨fun P => ?_, fun Q => ?_⟩
      · simp only [c, Bool.false_eq_true, ↓reduceIte, one_mul, sideMap]
        exact (hfd.1 P).trans (congrArg (inl2M m.M) (hπP_eq P))
      · simp only [c, Bool.false_eq_true, ↓reduceIte, one_mul]
        exact (hfd.2 Q).trans (congrArg (inr2M m.M) (hπQ_eq Q))
    · have hc_eq : c = m.γPerm * (m.frobGen ^ j * m.diagGen ^ i) := by simp [c, mul_assoc]
      refine ⟨fun P => ?_, fun Q => ?_⟩
      · rw [hc_eq, hmulA _ V.hγ_mem _ hfdA, Perm.mul_apply, hfd.1 P, V.hγ_act.1, hπP_eq]; rfl
      · rw [hc_eq, hmulA _ V.hγ_mem _ hfdA, Perm.mul_apply, hfd.2 Q, V.hγ_act.2, hdualInv, hπQ_eq]
        rfl
  -- Decode `idx₁`, `idx₂`!
  intro idx₁ idx₂ hne_idx
  -- Helper: turning `P ∈ g3BaseSLPs m c₀` into `∃ k : Fin (g3BaseSLPs m c₀).length, ...`
  have hmem_to_get : ∀ P ∈ g3BaseSLPs m c₀,
      slpVal ℓ (P.relabel ((g3Cosets m).get idx₁)) ≠ slpVal ℓ (P.relabel ((g3Cosets m).get idx₂)) →
      ∃ k : Fin (g3BaseSLPs m c₀).length,
        slpVal ℓ (((g3BaseSLPs m c₀).get k).relabel ((g3Cosets m).get idx₁)) ≠
          slpVal ℓ (((g3BaseSLPs m c₀).get k).relabel ((g3Cosets m).get idx₂)) := fun P hP hne => by
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 hP
    exact ⟨⟨k, hk⟩, by simpa [List.get_eq_getElem, hget] using hne⟩
  -- Helper: relabeling `subsetProdSLP` at `ℓ` by `c ∈ A`
  have hy_relabel : ∀ (c : Perm (Fin f.natDegree)), c ∈ genGroup m.aGens →
      ∀ idx : Fin (2 * m.M),
        (subsetProdSLP c₀ (m.B_all idx)).eval (fun r => (ℓ (c r) : ℂ)) =
          y (permOnSubsetFamily m.B_all c idx) := fun c hc idx => by
    change (subsetProdSLP c₀ (m.B_all idx)).eval (fun r => (fun s => (ℓ s : ℂ)) (c r)) = _
    rw [← eval_relabel_eq (subsetProdSLP c₀ (m.B_all idx)) c (fun s => (ℓ s : ℂ)),
      eval_relabel_subsetProdSLP_all V.hA_sub hc c₀ idx]; rfl
  obtain ⟨i₁, j₁, b₁, hc1, hv1⟩ := g3Cosets_decode m idx₁
  obtain ⟨i₂, j₂, b₂, hc2, hv2⟩ := g3Cosets_decode m idx₂
  have hc1A : (g3Cosets m).get idx₁ ∈ genGroup m.aGens := g3Cosets_mem_A V idx₁
  have hc2A : (g3Cosets m).get idx₂ ∈ genGroup m.aGens := g3Cosets_mem_A V idx₂
  -- Case split on `b₁ ≠ b₂`, then `j₁ ≠ j₂`, then `i₁ ≠ i₂`!
  by_cases hb : b₁ ≠ b₂
  · -- Case 1: `b₁ ≠ b₂` → separated by `dualityPowerDiffE m c₀ r`!
    let w : Fin (2 * m.M) → ℂ := fun idx => if idx.1 < m.M then 1 else -1
    have hw_ne : w ≠ 0 := fun h0 => by
      have := congrFun h0 (inl2M m.M ⟨0, m.hM⟩); simp [w, inl2M, m.hM] at this
    have hex_r : ∃ r : Fin (2 * m.M), ∑ idx : Fin (2 * m.M), (y idx) ^ r.1 * w idx ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw_ne (vandermonde_mulVec_eq_zero hc₀ w hall)
    obtain ⟨r, hr⟩ := hex_r
    set D_r : ℂ := (∑ P : Fin m.M, (y (inl2M m.M P)) ^ r.1) - (∑ Q : Fin m.M, (y (inr2M m.M Q)) ^ r.1)
    have hDr_ne : D_r ≠ 0 := by
      have hsum_eq : (∑ idx : Fin (2 * m.M), (y idx) ^ r.1 * w idx) = D_r := by
        let e2M : Fin m.M ⊕ Fin m.M ≃ Fin (2 * m.M) :=
          { toFun := fun s => match s with | Sum.inl P => inl2M m.M P | Sum.inr Q => inr2M m.M Q
            invFun := fun j => if h : j.1 < m.M then Sum.inl ⟨j.1, h⟩ else Sum.inr ⟨j.1 - m.M, by omega⟩
            left_inv := fun s => by cases s with | inl P => simp [inl2M, P.2] | inr Q => simp [inr2M]
            right_inv := fun j => by
              by_cases h : j.1 < m.M
              · simp [h, inl2M]
              · simp [h, inr2M]; apply Fin.ext; dsimp; omega }
        rw [← Equiv.sum_comp e2M, Fintype.sum_sum_type]
        have hL : (∑ P : Fin m.M, (y (e2M (Sum.inl P))) ^ r.1 * w (e2M (Sum.inl P))) =
            ∑ P : Fin m.M, (y (inl2M m.M P)) ^ r.1 :=
          Finset.sum_congr rfl fun P _ => by simp [e2M, w, inl2M, P.2]
        have hR : (∑ Q : Fin m.M, (y (e2M (Sum.inr Q))) ^ r.1 * w (e2M (Sum.inr Q))) =
            -∑ Q : Fin m.M, (y (inr2M m.M Q)) ^ r.1 := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun Q _ => by
            have hge : ¬ (m.M + Q.1 < m.M) := by omega
            simp [e2M, w, inr2M, hge]
        rw [hL, hR, ← sub_eq_add_neg]
      rwa [← hsum_eq]
    have heval_dual : ∀ (idx : Fin (g3Cosets m).length) (i : Fin g) (j : Fin m.e) (b : Bool),
        (g3Cosets m).get idx = (if b then m.γPerm else 1) * m.frobGen ^ j.1 * m.diagGen ^ i.1 →
        slpVal ℓ (((dualityPowerDiffE m c₀ r).toSLP).relabel ((g3Cosets m).get idx)) =
          if b then -D_r else D_r := by
      intro idx i j b hc
      have hact := hcos_act b j.1 i.1
      rw [slpVal, eval_relabel_eq, eval_dualityPowerDiffE]
      simp_rw [hy_relabel _ (g3Cosets_mem_A V idx), hc, hact.1, hact.2]
      cases b
      · simp only [sideMap, Bool.false_eq_true, ↓reduceIte]
        rw [Equiv.sum_comp (πF ^ j.1 * πD ^ i.1) (fun P => (y (inl2M m.M P)) ^ r.1),
          Equiv.sum_comp (ιStar.symm.permCongr (projHom K _ (dualGammaL (hF ^ j.1 * hD ^ i.1))))
            (fun Q => (y (inr2M m.M Q)) ^ r.1)]
      · simp only [sideMap, ↓reduceIte]
        have hdual_eq : ∀ x, m.dualBij x = eDual x := fun _ => rfl
        simp_rw [hdual_eq]
        rw [Equiv.sum_comp (πF ^ j.1 * πD ^ i.1) (fun P => (y (inr2M m.M (eDual P))) ^ r.1),
          Equiv.sum_comp eDual (fun P => (y (inr2M m.M P)) ^ r.1),
          Equiv.sum_comp (ιStar.symm.permCongr (projHom K _ (dualGammaL (hF ^ j.1 * hD ^ i.1))))
            (fun Q => (y (inl2M m.M (eDual.symm Q))) ^ r.1),
          Equiv.sum_comp eDual.symm (fun Q => (y (inl2M m.M Q)) ^ r.1)]
        dsimp only [D_r]; ring
    refine hmem_to_get (dualityPowerDiffE m c₀ r).toSLP
      (by simp [g3BaseSLPs]) ?_
    rw [heval_dual idx₁ i₁ j₁ b₁ hc1, heval_dual idx₂ i₂ j₂ b₂ hc2]
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hDr_ne (by linear_combination h / 2)
    · intro h; simp only [Bool.false_eq_true, ↓reduceIte] at h; exact hDr_ne (by linear_combination -h / 2)
    · exact absurd rfl hb
  · push Not at hb; subst hb
    by_cases hj : j₁ ≠ j₂
    · -- Case 2: `b₁ = b₂`, `j₁ ≠ j₂` → `2 ≤ m.e`, separated by `crossRatioE`!
      have he2 : 2 ≤ m.e := by
        have := j₁.2; have := j₂.2
        by_contra hlt; exact hj (Fin.ext (by omega))
      let π1 : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₁.1))
      let π2 : Perm (Fin m.M) := ι.symm.permCongr (projHom K _ (hF ^ j₂.1))
      let S1 := (crossRatio4Tuples m).toFinset.image (fun u => π1 ∘ u)
      let S2 := (crossRatio4Tuples m).toFinset.image (fun u => π2 ∘ u)
      have hS_ne : S1 ≠ S2 := crossRatio4Tuples_frob_ne V he2 hj
      let coeff : (Fin 4 → Fin m.M) → ℂ := fun v => (if v ∈ S1 then 1 else 0) - (if v ∈ S2 then 1 else 0)
      have hcoeff_ne : ∃ v, coeff v ≠ 0 := by
        by_contra hall; push Not at hall
        apply hS_ne; ext v
        have hv := hall v
        by_cases h1 : v ∈ S1 <;> by_cases h2 : v ∈ S2 <;> simp [coeff, h1, h2] at hv ⊢
      obtain ⟨v₀, hv₀⟩ := hcoeff_ne
      have hex_e : ∃ e : Fin 4 → Fin m.M,
          ∑ v : Fin 4 → Fin m.M, coeff v * ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv₀ (g3_vandermonde_tuple_sep (hz_inj b₁) coeff hall v₀)
      obtain ⟨e, he_sep⟩ := hex_e
      have heval_cr : ∀ (idx : Fin (g3Cosets m).length) (i : Fin g) (j : Fin m.e),
          (g3Cosets m).get idx = (if b₁ then m.γPerm else 1) * m.frobGen ^ j.1 * m.diagGen ^ i.1 →
          slpVal ℓ (((crossRatioE m c₀ (crossRatio4Tuples m) e).toSLP).relabel ((g3Cosets m).get idx)) =
            ∑ v ∈ (crossRatio4Tuples m).toFinset.image (fun u => (ι.symm.permCongr (projHom K _ (hF ^ j.1))) ∘ u),
              ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1 := by
        intro idx i j hc
        have hact := hcos_act b₁ j.1 i.1
        rw [slpVal, eval_relabel_eq, eval_crossRatioE m c₀ (nodup_crossRatio4Tuples m)]
        simp_rw [hy_relabel _ (g3Cosets_mem_A V idx), hc, hact.1]
        have hinj : Function.Injective (fun u : Fin 4 → Fin m.M => (πF ^ j.1 * πD ^ i.1) ∘ u) :=
          fun u₁ u₂ hu => funext fun t => (πF ^ j.1 * πD ^ i.1).injective (congrFun hu t)
        change ∑ u ∈ (crossRatio4Tuples m).toFinset,
            ∏ t : Fin 4, (y (sideMap b₁ (((πF ^ j.1 * πD ^ i.1) ∘ u) t))) ^ (e t).1 = _
        rw [← Finset.sum_image (f := fun v => ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1)
          (fun u₁ _ u₂ _ h => hinj h)]
        -- `πD ^ i.1` is in `GLV`, so it preserves `(crossRatio4Tuples m).toFinset`!
        have hD_GL : ((hD ^ i.1 : GammaL K (Fin d → K)) : Perm _) ∈ GLV K (Fin d → K) := by
          have h1 : (hD : Perm _) ∈ GLV K (Fin d → K) := ⟨diag0Lin (i0 m.kd) u, by
            ext v l
            change (diag0Lin (i0 m.kd) u) v l = Geometry.dgLin (i0 m.kd) u v l
            rw [Geometry.dgLin_apply]; unfold diag0Lin
            by_cases hl : l = i0 m.kd <;> simp [hl]⟩
          change ((hD : Perm _) ^ i.1) ∈ GLV K (Fin d → K)
          exact (GLV K (Fin d → K)).pow_mem h1 i.1
        have hD_pres : (crossRatio4Tuples m).toFinset.image (fun u => (πD ^ i.1) ∘ u) =
            (crossRatio4Tuples m).toFinset := by
          have hπDi : πD ^ i.1 = ι.symm.permCongr (projHom K _ (hD ^ i.1)) := by
            change (Equiv.permCongrHom ι.symm (projHom K _ hD)) ^ i.1 =
              Equiv.permCongrHom ι.symm (projHom K _ (hD ^ i.1))
            rw [← map_pow, ← map_pow]
          rw [hπDi]; exact crossRatio4Tuples_perm_GL V (hD ^ i.1) hD_GL
        have himg_comp : (crossRatio4Tuples m).toFinset.image (fun u => (πF ^ j.1 * πD ^ i.1) ∘ u) =
            (crossRatio4Tuples m).toFinset.image (fun u => (ι.symm.permCongr (projHom K _ (hF ^ j.1))) ∘ u) := by
          have hπFj : πF ^ j.1 = ι.symm.permCongr (projHom K _ (hF ^ j.1)) := by
            change (Equiv.permCongrHom ι.symm (projHom K _ hF)) ^ j.1 =
              Equiv.permCongrHom ι.symm (projHom K _ (hF ^ j.1))
            rw [← map_pow, ← map_pow]
          have hfun : (fun u : Fin 4 → Fin m.M => (πF ^ j.1 * πD ^ i.1) ∘ u) =
              (fun v : Fin 4 → Fin m.M => (πF ^ j.1) ∘ v) ∘
                (fun u : Fin 4 → Fin m.M => (πD ^ i.1) ∘ u) := by
            funext u
            simp [Function.comp_def, Perm.mul_apply]
          rw [hfun, ← Finset.image_image, hD_pres, hπFj]
        rw [himg_comp]
      refine hmem_to_get (crossRatioE m c₀ (crossRatio4Tuples m) e).toSLP
        (by simp [g3BaseSLPs, he2, mem_all4Exps]) ?_
      rw [heval_cr idx₁ i₁ j₁ hc1, heval_cr idx₂ i₂ j₂ hc2]
      intro hEq
      apply he_sep
      have hdiff :
          (∑ v : Fin 4 → Fin m.M, coeff v * ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1) =
          (∑ v ∈ S1, ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1) -
          (∑ v ∈ S2, ∏ t : Fin 4, (y (sideMap b₁ (v t))) ^ (e t).1) := by
        simp_rw [coeff, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter]
      rw [hdiff, sub_eq_zero]; exact hEq
    · push Not at hj; subst hj
      -- Case 3: `b₁ = b₂`, `j₁ = j₂`, so `i₁ ≠ i₂` (`g = 2`) → separated by `vandermondePGE`!
      have hi : i₁ ≠ i₂ := by
        intro hieq; subst hieq; exact hne_idx (Fin.ext (hv1.trans hv2.symm))
      have hg_eq2 : g = 2 := by
        have hne_val : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
        have h1 := i₁.2; have h2 := i₂.2
        dsimp only [g, d] at h1 h2 hg2 ⊢
        omega
      have hd_even : Even d := even_iff_two_dvd.2 (by rw [← hg_eq2]; exact Nat.gcd_dvd_left d (m.q - 1))
      have hq_odd : Odd m.q := by
        have hdvd : 2 ∣ m.q - 1 := by rw [← hg_eq2]; exact Nat.gcd_dvd_right d (m.q - 1)
        have hq2 : 2 ≤ m.q := by
          rw [← V.hq]; exact Nat.le_self_pow (by have := V.he; omega) m.p |>.trans' (Fact.out : m.p.Prime).two_le
        obtain ⟨k, hk⟩ := hdvd; exact ⟨k, by omega⟩
      have hq3 : 3 ≤ m.q := by
        have hq2 : 2 ≤ m.q := by
          rw [← V.hq]; exact Nat.le_self_pow (by have := V.he; omega) m.p |>.trans' (Fact.out : m.p.Prime).two_le
        obtain ⟨k, hk⟩ := hq_odd; omega
      have hsignD : Perm.sign πD = -1 := by
        let _ : Fintype K := Fintype.ofFinite K
        let _ : DecidableEq K := Classical.decEq K
        let _ : Fintype (ℙ K (Fin (m.kd + 3) → K)) := Fintype.ofFinite _
        let _ : DecidableEq (ℙ K (Fin (m.kd + 3) → K)) := Classical.decEq _
        have hcardK : Fintype.card K = m.q := by
          rw [Fintype.card_eq_nat_card, GaloisField.card m.p m.e (Nat.ne_of_gt V.he), V.hq]
        have h := diag_sign_eq_neg_one hcardK hd_even hq_odd hq3 huGen
        have hπD_eq : πD = ι.symm.permCongr (projHom K (Fin (m.kd + 3) → K) hD) := rfl
        rw [hπD_eq, Equiv.Perm.sign_permCongr]
        exact h
      set Vz : ℂ := ∏ P : Fin m.M, ∏ Q ∈ Finset.Ioi P, (y (sideMap b₁ P) - y (sideMap b₁ Q))
      have hVz_ne : Vz ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro P _
        rw [Finset.prod_ne_zero_iff]; intro Q hQ
        exact sub_ne_zero.2 ((hz_inj b₁).ne (ne_of_lt (Finset.mem_Ioi.1 hQ)))
      have heval_vdm : ∀ (idx : Fin (g3Cosets m).length) (i : Fin g),
          (g3Cosets m).get idx = (if b₁ then m.γPerm else 1) * m.frobGen ^ j₁.1 * m.diagGen ^ i.1 →
          slpVal ℓ (((vandermondePGE m c₀).toSLP).relabel ((g3Cosets m).get idx)) =
            (Perm.sign (πF ^ j₁.1) : ℂ) * (-1 : ℂ) ^ i.1 * Vz := by
        intro idx i hc
        have hact := hcos_act b₁ j₁.1 i.1
        rw [slpVal, eval_relabel_eq, eval_vandermondePGE]
        simp_rw [hy_relabel _ (g3Cosets_mem_A V idx), hc, hact.1]
        rw [vandermonde_relabel_sign (fun P => y (sideMap b₁ P)) (πF ^ j₁.1 * πD ^ i.1)]
        rw [map_mul, map_pow Perm.sign πD, hsignD, Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_mul,
          Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      refine hmem_to_get (vandermondePGE m c₀).toSLP
        (by simp [g3BaseSLPs, show Nat.gcd (m.kd + 3) (m.q - 1) = 2 from hg_eq2]) ?_
      rw [heval_vdm idx₁ i₁ hc1, heval_vdm idx₂ i₂ hc2]
      have hne_pow : (-1 : ℂ) ^ i₁.1 ≠ (-1 : ℂ) ^ i₂.1 := by
        have h1 := i₁.2; have h2 := i₂.2; have hne_val : i₁.1 ≠ i₂.1 := fun h => hi (Fin.ext h)
        have hcases : (i₁.1 = 0 ∧ i₂.1 = 1) ∨ (i₁.1 = 1 ∧ i₂.1 = 0) := by omega
        rcases hcases with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> rw [h0, h1'] <;> norm_num
      have hsignF_ne : ((Perm.sign (πF ^ j₁.1) : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Perm.sign (πF ^ j₁.1)) with h | h <;> simp [h]
      intro hEq
      have hEq' : (Perm.sign (πF ^ j₁.1) : ℂ) * (-1 : ℂ) ^ i₁.1 =
          (Perm.sign (πF ^ j₁.1) : ℂ) * (-1 : ℂ) ^ i₂.1 := mul_right_cancel₀ hVz_ne hEq
      exact hne_pow (mul_left_cancel₀ hsignF_ne hEq')

end OuterSepMain

end GaloisGroups.E2E.Primitive

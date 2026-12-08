import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.Ctx
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1OuterCoreB

/-!
# `F3.cl b ≥ 2` Affine Outer Basis (`PhaseC_HA/F3ClBGe2Outer/BasisS0.lean`)

Proves specifications for `c2TensorPerm_mem_S0`, list length bounds, `c2SpSympBasis?`,
and `c2SuOrthoBasis?`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section BasisS0

lemma c2_stdBasisVecQ_vecOf {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (a₀ : ℕ) (i : Fin a₀) :
    vecOf C.ρ (stdBasisVecQ C.ops a₀ i) = Pi.single i (1 : GaloisField M.p M.dQ) := by
  funext j; simp only [vecOf, stdBasisVecQ, Pi.single_apply]
  by_cases hji : j = i
  · subst hji; simp [C.hT.2.1]
  · simp [hji, beq_iff_eq, C.hT.1]

lemma c2TensorPerm_mem_S0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ))}
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfX : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom)
    (hTA : ∀ u i, C.ρ (TA u i) = fA (vecOf C.ρ u) i) :
    ∃ π ∈ C.S₀, c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b) = some π := by
  let := C.hpF; let := C.alg; let := C.instAG_A; let := C.instMod_qA; let := C.instMod_QA
  let := C.instTower; let := C.instAG_B; let := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  have ⟨xs, hxs, hxs_eq⟩ := hfX
  have hfA_eq : C.eA.toEquiv.permCongr xs = fA := hxs_eq
  have hL_X : ∃ L : (Fin M.a₀ → K_Q) ≃ₗ[K_Q] (Fin M.a₀ → K_Q), L.toEquiv = fA := by
    have hpol := C.hXpol
    cases hxt : M.polar.xType with
    | sl =>
      rw [hxt] at hpol; dsimp only at hpol; rw [hpol] at hfX
      exact ⟨hfX.choose, Equiv.ext fun x => DFunLike.congr_fun hfX.choose_spec.2 x⟩
    | sp =>
      rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, _, _, _, _, hSp, _⟩
      rw [hSp] at hfX; exact ⟨hfX.choose, Equiv.ext fun x => DFunLike.congr_fun hfX.choose_spec.2 x⟩
    | su =>
      rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, _, _, _, _, _, _, _, hSU, _⟩
      rw [hSU] at hfX; exact ⟨hfX.1.choose, hfX.1.choose_spec.1.symm⟩
    | orth =>
      rw [hxt] at hpol; dsimp only at hpol; rcases hpol with ⟨_, _, Q, _, _, hOm, _⟩
      rw [hOm] at hfX; have hgov := OmegaV_le_GOV Q hfX
      exact ⟨hgov.choose, hgov.choose_spec.1.symm⟩
  obtain ⟨fAL, hfAL⟩ := hL_X
  have hfA_add : ∀ u v, fA (u + v) = fA u + fA v := by rw [← hfAL]; exact fAL.map_add
  have hfA_smul : ∀ (c : K_Q) u, fA (c • u) = c • fA u := by rw [← hfAL]; exact fAL.map_smul
  let Bmat : Fin M.b → Fin M.b → K_q := fun m' m => if m' = m then 1 else 0
  have hLB : ∀ m' m, C.ρ (idMatQ C.ops M.b m' m) = @algebraMap _ _ _ _ C.alg (Bmat m' m) := fun m' m => by
    simp only [idMatQ, Bmat]; by_cases h : m' = m
    · simp [h, C.hT.2.1]
    · simp [h, C.hT.1]
  have hfGam : C.inGammaX fA := by
    have hpol := C.hXpol
    dsimp only [C2Ctx.inGammaX]
    cases hxt : M.polar.xType with
    | sl =>
      rw [hxt] at hpol; dsimp only at hpol ⊢
      exact GLV_le_GammaL _ _ (SLV_le_GLV _ _ (by rwa [hpol] at hfX))
    | sp =>
      rw [hxt] at hpol; dsimp only at hpol ⊢
      rcases hpol with ⟨Bmat, hB, Bf, hAlt, hNd, hBf, hSp, _⟩
      exact ⟨Bmat, hB, Bf, hAlt, hNd, hBf, Sp_le_GammaSp Bf (by rwa [hSp] at hfX)⟩
    | su =>
      rw [hxt] at hpol; dsimp only at hpol ⊢
      rcases hpol with ⟨Hm, hH, fu, σu, hdu, hs2, hne, hpow, hHm, hSU, _⟩
      refine ⟨Hm, hH, fu, σu, hdu, hs2, hne, hpow, hHm, ?_⟩
      rw [hSU] at hfX; obtain ⟨L, hLeq, hBL⟩ := hfX.1
      exact ⟨GLV_le_GammaL _ _ ⟨L, hLeq.symm⟩, RingEquiv.refl _, 1, one_ne_zero,
        fun k u => by rw [hLeq]; simp, fun u v => by simpa [hLeq] using hBL u v⟩
    | orth =>
      rw [hxt] at hpol; dsimp only at hpol ⊢
      rcases hpol with ⟨Qm, hQ, Q, hNd, hQE, hOm, _⟩
      refine ⟨Qm, hQ, Q, hNd, hQE, ?_⟩
      rw [hOm] at hfX
      obtain ⟨L, hLeq, hQL⟩ := OmegaV_le_GOV Q hfX
      exact ⟨GLV_le_GammaL _ _ ⟨L, hLeq.symm⟩, RingEquiv.refl _, 1, one_ne_zero,
        fun k u => by rw [hLeq]; simp, fun x => by simpa [hLeq] using hQL x⟩
  have hTA' : ∀ u i, C.ρ (TA u i) = fA (fun j => C.ρ (u j)) i := hTA
  obtain ⟨π, -, hπ_some, hπ_tmul⟩ := C.tensor_mem_a0 (RingEquiv.refl K_Q) (RingEquiv.refl K_q)
    (fun _ => rfl) fA hfA_add hfA_smul hTA' hfGam Bmat hLB 1 (fun _ _ => by simp [Bmat]; rfl)
  obtain ⟨s, hsS, hs_tmul⟩ := C.mem_S_X_iff_tensor.1 hxs
  have hpi_eval : ∀ t, (C.ι.toEquiv.permCongr (C.φ.permCongr π)) t =
      C.ι (M.vecIdx (π (C.φ.symm (C.ι.symm t)))) := fun t => by
    simp [Equiv.permCongr_apply, C.hφ]
  have hs_eval : ∀ t, (C.ι.toEquiv.permCongr (C.φ.permCongr s)) t =
      C.ι (M.vecIdx (s (C.φ.symm (C.ι.symm t)))) := fun t => by
    simp [Equiv.permCongr_apply, C.hφ]
  have hpi_s : π = s := by
    apply C.φ.permCongrHom.injective
    apply C.ι.toEquiv.permCongrHom.injective
    change C.ι.toEquiv.permCongr (C.φ.permCongr π) = C.ι.toEquiv.permCongr (C.φ.permCongr s)
    ext t
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      let x := C.φ.symm (C.ι.symm (u ⊗ₜ[K_q] w))
      have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA u) ⊗ₜ[K_q] C.eB.symm (C.eB w) := by
        rw [← C.hφ x, C.φ.apply_symm_apply, C.ι.apply_symm_apply, C.eA.symm_apply_apply, C.eB.symm_apply_apply]
      have hp1 := hπ_tmul x (C.eA u) (C.eB w) hx
      have hs_t : (C.ι.toEquiv.permCongr (C.φ.permCongr s)) (u ⊗ₜ[K_q] w) = xs u ⊗ₜ[K_q] w := hs_tmul u w
      rw [hpi_eval, show C.φ.symm (C.ι.symm (u ⊗ₜ[K_q] w)) = x from rfl, hp1, hs_t]
      simp [← hfA_eq, Equiv.permCongr_apply, K_q]
    | add x y hx hy =>
      rcases hsS with ⟨Ls, hLs, rfl⟩
      have hLs_add : ∀ t₁ t₂, (C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongrHom.toMonoidHom Ls))) (t₁ + t₂) =
          (C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongrHom.toMonoidHom Ls))) t₁ +
          (C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongrHom.toMonoidHom Ls))) t₂ := by
        have hG := (C.hG0_le_Gam (C.hXt_le hLs)).choose_spec.1
        intro t₁ t₂
        have hsimp : ∀ t, C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongrHom.toMonoidHom Ls)) t = Ls t :=
          fun t => by simp [Equiv.permCongr_apply]
        rw [hsimp, hsimp, hsimp]; exact hG t₁ t₂
      have hπ_add2 : ∀ t₁ t₂, (C.ι.toEquiv.permCongr (C.φ.permCongr π)) (t₁ + t₂) =
          (C.ι.toEquiv.permCongr (C.φ.permCongr π)) t₁ + (C.ι.toEquiv.permCongr (C.φ.permCongr π)) t₂ := by
        obtain ⟨π', hπ's, -, hadd', -⟩ := c2TensorPerm?_spec_full C.hV C.eT_spec.1 C.eF C.he0 C.he1
          C.heAdd C.heMul C.alg C.eA C.eB C.φ C.ι C.hφ C.hι_mat (RingEquiv.refl K_Q) (RingEquiv.refl K_q)
          (fun _ => rfl) fA hfA_add hfA_smul hTA' Bmat hLB 1 (fun _ _ => by simp [Bmat]; rfl)
        have : π = π' := Option.some.inj (hπ_some.symm.trans hπ's)
        exact this ▸ hadd'
      rw [hπ_add2 x y, hLs_add x y, hx, hy]
  exact ⟨π, hpi_s ▸ hsS, hπ_some⟩

lemma c2AllNormVecsListQ_length {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (k : ℕ) :
    (allNormVecsListQ C.ops (List.finRange (M.p ^ M.dQ)) k).length ≤ (M.p ^ M.dQ) ^ k := by
  have hq2 : 2 ≤ (List.finRange (M.p ^ M.dQ)).length := by
    rw [List.length_finRange]; exact le_trans M.hp (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  induction k with
  | zero => simp [allNormVecsListQ]
  | succ k ih =>
    have hall : (allVecsListQ (List.finRange (M.p ^ M.dQ)) k).length = (M.p ^ M.dQ) ^ k := by
      clear ih; induction k with
      | zero => simp [allVecsListQ]
      | succ k iha => simp [allVecsListQ, List.length_flatMap, iha, pow_succ']
    simp only [allNormVecsListQ, List.length_append, List.length_map, hall]
    calc (M.p ^ M.dQ) ^ k + (allNormVecsListQ C.ops (List.finRange (M.p ^ M.dQ)) k).length
        ≤ 2 * (M.p ^ M.dQ) ^ k := by omega
      _ ≤ (List.finRange (M.p ^ M.dQ)).length * (M.p ^ M.dQ) ^ k := Nat.mul_le_mul_right _ hq2
      _ = (M.p ^ M.dQ) ^ (k + 1) := by rw [List.length_finRange, pow_succ']

lemma c2FfFpBasis_length_le (p q : ℕ) (ops : FFOps q) (elems : List (Fin q)) :
    (ffFpBasis p ops elems).length ≤ elems.length := by
  unfold ffFpBasis
  have hfold : ∀ (rest : List (Fin q)) (acc : List (Fin q) × List (Fin q)),
      (rest.foldl (fun (acc : List (Fin q) × List (Fin q)) x =>
        if x ∈ acc.2 then acc else
          let newSpan := acc.2.flatMap fun y => (List.range p).map fun c =>
            ops.add y (ops.mul ((List.range c).foldl (fun z _ => ops.add z ops.one) ops.zero) x)
          (acc.1 ++ [x], newSpan.dedup)) acc).1.length ≤ acc.1.length + rest.length := by
    intro rest; induction rest with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; rw [List.foldl_cons]
      refine (ih _).trans ?_
      dsimp only; split_ifs
      · simp
      · simp; omega
  simpa using hfold elems ([], [ops.zero])

lemma c2_qPow_le_n {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) {k : ℕ} (hk : k ≤ M.a₀ * M.b) :
    (M.p ^ M.dQ) ^ k ≤ f.natDegree := by
  calc (M.p ^ M.dQ) ^ k ≤ (M.p ^ M.dQ) ^ (M.a₀ * M.b) := Nat.pow_le_pow_right (by have := C.hdQ1; have := M.hp; positivity) hk
    _ = M.p ^ (M.dQ * M.a₀ * M.b) := by rw [← pow_mul, mul_assoc]
    _ = f.natDegree := by rw [← M.he, ← M.hn]

lemma c2_a0_le_qPow {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}
    (C : C2Ctx f a ℓ M) : M.a₀ ≤ (M.p ^ M.dQ) ^ M.a₀ := by
  have hq2 : 2 ≤ M.p ^ M.dQ := le_trans M.hp (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  exact (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans (Nat.pow_le_pow_left hq2 M.a₀)

section SymplecticBasis

private def c2SpProjQ {q a₀ : ℕ} (ops : FFOps q) (bMatQ : Fin a₀ → Fin a₀ → Fin q)
    (ps : List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) (v : Fin a₀ → Fin q) : Fin a₀ → Fin q :=
  ps.foldl (fun w (e, f) =>
    vSub ops w (vSub ops (vScale ops (ffMatBilin ops bMatQ w f) e)
      (vScale ops (ffMatBilin ops bMatQ w e) f))) v

private def c2SpStepFn {q a₀ : ℕ} (ops : FFOps q) (bMatQ : Fin a₀ → Fin a₀ → Fin q)
    (ps : List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) (_ : ℕ) :
    Option (List ((Fin a₀ → Fin q) × (Fin a₀ → Fin q))) :=
  let es := (List.finRange a₀).map (stdBasisVecQ ops a₀)
  (es.findSome? fun x1 =>
    let e := c2SpProjQ ops bMatQ ps x1
    es.findSome? fun x2 =>
      let f0 := c2SpProjQ ops bMatQ ps x2; let bef := ffMatBilin ops bMatQ e f0
      if bef == ops.zero then none else some (e, vScale ops (ffInv ops bef) f0)).map
    fun p => ps ++ [p]

private lemma c2_sum_append_singleton {α V : Type*} [AddCommMonoid V]
    (l : List α) (e : α) (F : α → V) :
    (∑ i : Fin (l ++ [e]).length, F (l ++ [e])[i.1]) =
      (∑ i : Fin l.length, F l[i.1]) + F e := by
  have hlen : (l ++ [e]).length = l.length + 1 := by simp
  have h1 : (∑ i : Fin (l ++ [e]).length, F (l ++ [e])[i.1]) =
      ∑ i : Fin (l.length + 1), F (l ++ [e])[(finCongr hlen.symm i).1] :=
    Fintype.sum_equiv (finCongr hlen)
      (fun i => F (l ++ [e])[i.1])
      (fun i => F (l ++ [e])[(finCongr hlen.symm i).1])
      fun i => by simp [finCongr]
  rw [h1, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp [finCongr, List.getElem_append_left i.2]
  · simp [finCongr]

private lemma c2_bilin_alt_skew {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hAlt : B.IsAlt) (u v : V) : B u v = -B v u := by
  have h0 := hAlt (u + v)
  simp only [map_add, LinearMap.add_apply, hAlt u, hAlt v, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_left (by linear_combination h0)

set_option maxHeartbeats 400000 in
private lemma c2SpProj_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAlt : B.IsAlt) (bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hBeq : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v))
    (ps : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (h1 : ∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j →
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0)
    (w0 : Fin M.a₀ → Fin (M.p ^ M.dQ)) :
    vecOf C.ρ (c2SpProjQ C.ops bMatQ ps w0) = vecOf C.ρ w0 - ∑ i : Fin ps.length,
      (B (vecOf C.ρ w0) (vecOf C.ρ ps[i.1].2) • vecOf C.ρ ps[i.1].1 -
       B (vecOf C.ρ w0) (vecOf C.ρ ps[i.1].1) • vecOf C.ρ ps[i.1].2) ∧
    (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps w0)) = 0 ∧
      B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps w0)) = 0) := by
  let V := Fin M.a₀ → GaloisField M.p M.dQ
  have hskew : ∀ u v : V, B u v = -B v u := c2_bilin_alt_skew hAlt
  induction ps using List.reverseRecOn generalizing w0 with
  | nil => simp [c2SpProjQ]
  | append_singleton l ef ih =>
    have hl1' : ∀ i : Fin l.length, B (vecOf C.ρ l[i.1].1) (vecOf C.ρ l[i.1].2) = 1 := fun i => by
      simpa [List.getElem_append_left i.2] using h1 ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
    have hl0' : ∀ i j : Fin l.length, i ≠ j →
        B (vecOf C.ρ l[i.1].1) (vecOf C.ρ l[j.1].1) = 0 ∧
        B (vecOf C.ρ l[i.1].1) (vecOf C.ρ l[j.1].2) = 0 ∧
        B (vecOf C.ρ l[i.1].2) (vecOf C.ρ l[j.1].2) = 0 := fun i j hij => by
      have hne : (⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩ :
          Fin (l ++ [ef]).length) ≠ ⟨j.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩ :=
        fun h => hij (Fin.ext (Fin.mk.inj h))
      simpa [List.getElem_append_left i.2, List.getElem_append_left j.2] using
        h0 ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          ⟨j.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩ hne
    obtain ⟨ih_eq, ih_perp⟩ := ih hl1' hl0' w0
    have hw1_def : c2SpProjQ C.ops bMatQ l w0 =
        l.foldl (fun w x => vSub C.ops w (vSub C.ops (vScale C.ops (ffMatBilin C.ops bMatQ w x.2) x.1)
          (vScale C.ops (ffMatBilin C.ops bMatQ w x.1) x.2))) w0 := rfl
    set w1 := c2SpProjQ C.ops bMatQ l w0
    dsimp only [c2SpProjQ]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← hw1_def]
    have hstep_v : vecOf C.ρ (vSub C.ops w1 (vSub C.ops (vScale C.ops (ffMatBilin C.ops bMatQ w1 ef.2) ef.1)
        (vScale C.ops (ffMatBilin C.ops bMatQ w1 ef.1) ef.2))) =
        vecOf C.ρ w1 - (B (vecOf C.ρ w1) (vecOf C.ρ ef.2) • vecOf C.ρ ef.1 -
          B (vecOf C.ρ w1) (vecOf C.ρ ef.1) • vecOf C.ρ ef.2) := by
      rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1,
        vecOf_vScale C.ρ C.hT.2.2.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, hBeq, hBeq]
    have hef1 : B (vecOf C.ρ ef.1) (vecOf C.ρ ef.2) = 1 := by simpa using h1 ⟨l.length, by simp⟩
    have hperp_ef : ∀ i : Fin l.length,
        B (vecOf C.ρ l[i.1].1) (vecOf C.ρ ef.1) = 0 ∧ B (vecOf C.ρ l[i.1].1) (vecOf C.ρ ef.2) = 0 ∧
        B (vecOf C.ρ l[i.1].2) (vecOf C.ρ ef.1) = 0 ∧ B (vecOf C.ρ l[i.1].2) (vecOf C.ρ ef.2) = 0 := fun i => by
      have h := h0 ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
        ⟨l.length, by simp⟩ (by intro he; exact Nat.ne_of_lt i.2 (Fin.mk.inj he))
      have hb1 : B (vecOf C.ρ l[i.1].2) (vecOf C.ρ ef.1) = 0 := by
        have hh := (h0 ⟨l.length, by simp⟩
          ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          (by intro he; exact Nat.ne_of_gt i.2 (Fin.mk.inj he))).2.1
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
          List.getElem_append_left i.2] at hh
        rw [hskew, hh, neg_zero]
      simp only [List.getElem_append_left i.2, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_cons_zero] at h
      exact ⟨h.1, h.2.1, hb1, h.2.2⟩
    have hw1_ef : B (vecOf C.ρ w1) (vecOf C.ρ ef.1) = B (vecOf C.ρ w0) (vecOf C.ρ ef.1) ∧
        B (vecOf C.ρ w1) (vecOf C.ρ ef.2) = B (vecOf C.ρ w0) (vecOf C.ρ ef.2) := by
      have hl_ef : ∀ x : V, (∀ i : Fin l.length, B (vecOf C.ρ l[i.1].1) x = 0 ∧ B (vecOf C.ρ l[i.1].2) x = 0) →
          B (vecOf C.ρ w1) x = B (vecOf C.ρ w0) x := fun x hx => by
        have hz : ∑ i : Fin l.length, B (B (vecOf C.ρ w0) (vecOf C.ρ l[i.1].2) • vecOf C.ρ l[i.1].1 -
            B (vecOf C.ρ w0) (vecOf C.ρ l[i.1].1) • vecOf C.ρ l[i.1].2) x = 0 :=
          Finset.sum_eq_zero fun i _ => by
            simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
              (hx i).1, (hx i).2, mul_zero, sub_zero]
        rw [ih_eq, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply, hz, sub_zero]
      exact ⟨hl_ef _ fun i => ⟨(hperp_ef i).1, (hperp_ef i).2.2.1⟩,
        hl_ef _ fun i => ⟨(hperp_ef i).2.1, (hperp_ef i).2.2.2⟩⟩
    constructor
    · rw [hstep_v, hw1_ef.1, hw1_ef.2, ih_eq]
      rw [c2_sum_append_singleton l ef fun x =>
        B (vecOf C.ρ w0) (vecOf C.ρ x.2) • vecOf C.ρ x.1 -
        B (vecOf C.ρ w0) (vecOf C.ρ x.1) • vecOf C.ρ x.2]
      module
    · intro i
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · rw [List.getElem_append_left hi, hstep_v]
        have hli := ih_perp ⟨i.1, hi⟩; have hp := hperp_ef ⟨i.1, hi⟩
        simp [map_sub, map_smul, smul_eq_mul, hli.1, hli.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      · simp only [hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        rw [hstep_v]
        have h11 : B (vecOf C.ρ ef.1) (vecOf C.ρ ef.1) = 0 := hAlt _
        have h22 : B (vecOf C.ρ ef.2) (vecOf C.ρ ef.2) = 0 := hAlt _
        have h21 : B (vecOf C.ρ ef.2) (vecOf C.ρ ef.1) = -1 := by rw [hskew, hef1]
        constructor <;> simp [map_sub, map_smul, smul_eq_mul, h11, h22, hef1, h21,
          hskew (vecOf C.ρ ef.1) (vecOf C.ρ w1), hskew (vecOf C.ρ ef.2) (vecOf C.ρ w1)]

private lemma c2Sp_pairs_bilin {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAlt : B.IsAlt)
    (ps : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (h1 : ∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j →
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0) :
    (∀ i j : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0) ∧
    (∀ i j : Fin ps.length, B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0) ∧
    (∀ i j : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = if i = j then 1 else 0) ∧
    (∀ i j : Fin ps.length, B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].1) = if i = j then -1 else 0) := by
  have hskew := c2_bilin_alt_skew hAlt
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · by_cases hij : i = j
    · subst hij; exact hAlt _
    · exact (h0 i j hij).1
  · by_cases hij : i = j
    · subst hij; exact hAlt _
    · exact (h0 i j hij).2.2
  · by_cases hij : i = j
    · subst hij; simp [h1 i]
    · simp [hij, (h0 i j hij).2.1]
  · by_cases hij : i = j
    · subst hij; rw [hskew, h1 i]; simp
    · rw [hskew, (h0 j i (Ne.symm hij)).2.1, neg_zero, ite_eq_right hij]

set_option maxHeartbeats 400000 in
private lemma c2Sp_odd_contra {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate) (bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hBeq : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v))
    (ps0 : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (hlen0 : ps0.length = M.a₀ / 2)
    (h1 : ∀ i : Fin ps0.length, B (vecOf C.ρ ps0[i.1].1) (vecOf C.ρ ps0[i.1].2) = 1)
    (h0 : ∀ i j : Fin ps0.length, i ≠ j →
      B (vecOf C.ρ ps0[i.1].1) (vecOf C.ρ ps0[j.1].1) = 0 ∧
      B (vecOf C.ρ ps0[i.1].1) (vecOf C.ρ ps0[j.1].2) = 0 ∧
      B (vecOf C.ρ ps0[i.1].2) (vecOf C.ρ ps0[j.1].2) = 0)
    (_hodd : M.a₀ % 2 ≠ 0)
    (i1 : Fin M.a₀) (hi1 : vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i1)) ≠ 0) :
    False := by
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  have hskew : ∀ u v : V, B u v = -B v u := c2_bilin_alt_skew hAlt
  obtain ⟨hB11, hB22, hB12, hB21⟩ := c2Sp_pairs_bilin C B hAlt ps0 h1 h0
  let u₁ := vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i1))
  let eP (j : Fin (2 * ps0.length + 1)) : V :=
    if hj : j.1 < ps0.length then vecOf C.ρ ps0[j.1].1
    else if hj2 : j.1 < 2 * ps0.length then vecOf C.ρ ps0[j.1 - ps0.length].2
    else u₁
  have hli : LinearIndependent K eP := by
    rw [linearIndependent_iff']; intro s c hc j hj
    by_cases hj1 : j.1 < ps0.length
    · have hB := congrArg (fun x => B x (vecOf C.ρ ps0[j.1].2)) hc
      rw [map_zero, map_sum, LinearMap.sum_apply] at hB
      have hterm : ∀ m ∈ s, B (c m • eP m) (vecOf C.ρ ps0[j.1].2) = if m = j then c j else 0 := fun m _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hmj : m = j
        · rw [hmj, ite_eq_left rfl]; simp only [eP, dite_eq_left hj1, h1 ⟨j.1, hj1⟩, mul_one]
        · rw [ite_eq_right hmj]
          by_cases hm1 : m.1 < ps0.length
          · rw [show eP m = vecOf C.ρ ps0[m.1].1 from dite_eq_left hm1, hB12 ⟨m.1, hm1⟩ ⟨j.1, hj1⟩,
              ite_eq_right (fun h => hmj (Fin.ext (Fin.mk.inj h))), mul_zero]
          · by_cases hm2 : m.1 < 2 * ps0.length
            · rw [show eP m = vecOf C.ρ ps0[m.1 - ps0.length].2 from (dite_eq_right hm1).trans (dite_eq_left hm2),
                hB22 ⟨m.1 - ps0.length, by omega⟩ ⟨j.1, hj1⟩, mul_zero]
            · rw [show eP m = u₁ from (dite_eq_right hm1).trans (dite_eq_right hm2), hskew,
                (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 ⟨j.1, hj1⟩ |>.2,
                neg_zero, mul_zero]
      simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj] at hB; exact hB
    · by_cases hj2 : j.1 < 2 * ps0.length
      · have hB := congrArg (fun x => B (vecOf C.ρ ps0[j.1 - ps0.length].1) x) hc
        rw [map_zero, map_sum] at hB
        have hterm : ∀ m ∈ s, B (vecOf C.ρ ps0[j.1 - ps0.length].1) (c m • eP m) = if m = j then c j else 0 := fun m _ => by
          rw [map_smul, smul_eq_mul]
          by_cases hmj : m = j
          · rw [hmj, ite_eq_left rfl]; simp only [eP, dite_eq_right hj1, dite_eq_left hj2, h1 ⟨j.1 - ps0.length, by omega⟩, mul_one]
          · rw [ite_eq_right hmj]
            by_cases hm1 : m.1 < ps0.length
            · rw [show eP m = vecOf C.ρ ps0[m.1].1 from dite_eq_left hm1, hB11 ⟨j.1 - ps0.length, by omega⟩ ⟨m.1, hm1⟩, mul_zero]
            · by_cases hm2 : m.1 < 2 * ps0.length
              · rw [show eP m = vecOf C.ρ ps0[m.1 - ps0.length].2 from (dite_eq_right hm1).trans (dite_eq_left hm2),
                  hB12 ⟨j.1 - ps0.length, by omega⟩ ⟨m.1 - ps0.length, by omega⟩,
                  ite_eq_right (fun h => hmj (Fin.ext (by have := Fin.mk.inj h; omega))), mul_zero]
              · rw [show eP m = u₁ from (dite_eq_right hm1).trans (dite_eq_right hm2),
                  (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 ⟨j.1 - ps0.length, by omega⟩ |>.1,
                  mul_zero]
        simp only [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj] at hB; exact hB
      · have hneq : (∑ m ∈ s, c m • eP m) = c j • u₁ + ∑ m ∈ s.erase j, c m • eP m := by
          rw [← Finset.add_sum_erase s _ hj]; simp [eP, hj1, hj2]
        by_contra hcj
        have hu1_in : u₁ = ∑ m ∈ s.erase j, (-(c j)⁻¹ * c m) • eP m := by
          have hsum : c j • u₁ = -∑ m ∈ s.erase j, c m • eP m := eq_neg_of_add_eq_zero_left (hneq ▸ hc)
          have hsc := congrArg ((c j)⁻¹ • ·) hsum
          rw [smul_smul, inv_mul_cancel₀ hcj, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hsc
          exact hsc.trans (Finset.sum_congr rfl fun m _ => by rw [← neg_smul, smul_smul, neg_mul])
        have hu1_perp := (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2
        have hcm0 : ∀ m ∈ s.erase j, -(c j)⁻¹ * c m = 0 := fun m hm => by
          have hmj : m ≠ j := (Finset.mem_erase.1 hm).1
          have hm2 : m.1 < 2 * ps0.length := by have := m.2; have := j.2; simp [Fin.ext_iff] at hmj; omega
          by_cases hm1 : m.1 < ps0.length
          · have hB := congrArg (fun x => B x (vecOf C.ρ ps0[m.1].2)) hu1_in
            rw [hskew, (hu1_perp ⟨m.1, hm1⟩).2, neg_zero, map_sum, LinearMap.sum_apply] at hB
            have ht : ∀ m' ∈ s.erase j, B ((-(c j)⁻¹ * c m') • eP m') (vecOf C.ρ ps0[m.1].2) =
                if m' = m then -(c j)⁻¹ * c m else 0 := fun m' hm' => by
              have hm'j : m' ≠ j := (Finset.mem_erase.1 hm').1
              have hm'2 : m'.1 < 2 * ps0.length := by have := m'.2; have := j.2; simp [Fin.ext_iff] at hm'j; omega
              rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
              by_cases hmm : m' = m
              · rw [hmm, ite_eq_left rfl]; simp only [eP, dite_eq_left hm1]; rw [h1 ⟨m.1, hm1⟩, mul_one]
              · rw [ite_eq_right hmm]
                by_cases hm'1 : m'.1 < ps0.length
                · rw [show eP m' = vecOf C.ρ ps0[m'.1].1 from dite_eq_left hm'1, hB12 ⟨m'.1, hm'1⟩ ⟨m.1, hm1⟩,
                    ite_eq_right (fun h => hmm (Fin.ext (Fin.mk.inj h))), mul_zero]
                · rw [show eP m' = vecOf C.ρ ps0[m'.1 - ps0.length].2 from (dite_eq_right hm'1).trans (dite_eq_left hm'2),
                    hB22 ⟨m'.1 - ps0.length, by omega⟩ ⟨m.1, hm1⟩, mul_zero]
            simp_rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hm] at hB; exact hB.symm
          · have hB := congrArg (fun x => B (vecOf C.ρ ps0[m.1 - ps0.length].1) x) hu1_in
            rw [(hu1_perp ⟨m.1 - ps0.length, by omega⟩).1, map_sum] at hB
            have ht : ∀ m' ∈ s.erase j, B (vecOf C.ρ ps0[m.1 - ps0.length].1) ((-(c j)⁻¹ * c m') • eP m') =
                if m' = m then -(c j)⁻¹ * c m else 0 := fun m' hm' => by
              have hm'j : m' ≠ j := (Finset.mem_erase.1 hm').1
              have hm'2 : m'.1 < 2 * ps0.length := by have := m'.2; have := j.2; simp [Fin.ext_iff] at hm'j; omega
              rw [map_smul, smul_eq_mul]
              by_cases hmm : m' = m
              · rw [hmm, ite_eq_left rfl]; simp only [eP, dite_eq_right hm1, dite_eq_left hm2]; rw [h1 ⟨m.1 - ps0.length, by omega⟩, mul_one]
              · rw [ite_eq_right hmm]
                by_cases hm'1 : m'.1 < ps0.length
                · rw [show eP m' = vecOf C.ρ ps0[m'.1].1 from dite_eq_left hm'1, hB11 ⟨m.1 - ps0.length, by omega⟩ ⟨m'.1, hm'1⟩, mul_zero]
                · rw [show eP m' = vecOf C.ρ ps0[m'.1 - ps0.length].2 from (dite_eq_right hm'1).trans (dite_eq_left hm'2),
                    hB12 ⟨m.1 - ps0.length, by omega⟩ ⟨m'.1 - ps0.length, by omega⟩,
                    ite_eq_right (fun h => hmm (Fin.ext (by have := Fin.mk.inj h; omega))), mul_zero]
            simp_rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hm] at hB; exact hB.symm
        exact hi1 (by change u₁ = 0; rw [hu1_in]; exact Finset.sum_eq_zero fun m hm => by rw [hcm0 m hm, zero_smul])
  have heP_span : Submodule.span K (Set.range eP) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [V, hlen0]; omega)
  have hB_u1 : ∀ w : V, B u₁ w = 0 := fun w => by
    have hw : w = ∑ i : Fin M.a₀, w i • (Pi.single i (1 : K) : V) := funext fun j => by simp [Pi.single_apply]
    rw [hw, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_; rw [map_smul, smul_eq_mul]
    have hp := (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i)).1
    rw [c2_stdBasisVecQ_vecOf C M.a₀ i] at hp
    have hpi : (Pi.single i (1 : K) : V) = vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i)) +
        ∑ k : Fin ps0.length, (B (Pi.single i (1 : K)) (vecOf C.ρ ps0[k.1].2) • vecOf C.ρ ps0[k.1].1 -
          B (Pi.single i (1 : K)) (vecOf C.ρ ps0[k.1].1) • vecOf C.ρ ps0[k.1].2) := eq_add_of_sub_eq hp.symm
    rw [hpi, map_add, map_sum]
    have hz2 : ∀ k : Fin ps0.length, B u₁ (B (Pi.single i (1 : K)) (vecOf C.ρ ps0[k.1].2) • vecOf C.ρ ps0[k.1].1 -
          B (Pi.single i (1 : K)) (vecOf C.ρ ps0[k.1].1) • vecOf C.ρ ps0[k.1].2) = 0 := fun k => by
      have hk := (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 k
      have hk1 : B u₁ (vecOf C.ρ ps0[k.1].1) = 0 := by rw [hskew, hk.1, neg_zero]
      have hk2 : B u₁ (vecOf C.ρ ps0[k.1].2) = 0 := by rw [hskew, hk.2, neg_zero]
      simp [map_sub, map_smul, smul_eq_mul, hk1, hk2]
    rw [Finset.sum_eq_zero fun k _ => hz2 k, add_zero]
    have hmem : vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i)) ∈ (⊤ : Submodule K V) := Submodule.mem_top
    rw [← heP_span, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    let j0 : Fin (2 * ps0.length + 1) := ⟨2 * ps0.length, by omega⟩
    have hc0 : ∀ m : Fin (2 * ps0.length + 1), m ≠ j0 → c m = 0 := fun m hm => by
      have hm2 : m.1 < 2 * ps0.length := by have := m.2; simp [j0, Fin.ext_iff] at hm; omega
      by_cases hm1 : m.1 < ps0.length
      · have hB := congrArg (fun x => B x (vecOf C.ρ ps0[m.1].2)) hc
        have hm_p := (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i)).2 ⟨m.1, hm1⟩
        dsimp only at hm_p
        rw [hskew (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i))) (vecOf C.ρ ps0[m.1].2),
          hm_p.2, neg_zero, Finsupp.sum_fintype _ _ (fun _ => by simp), map_sum, LinearMap.sum_apply] at hB
        have ht : ∀ m' : Fin (2 * ps0.length + 1), B (c m' • eP m') (vecOf C.ρ ps0[m.1].2) = if m' = m then c m else 0 := fun m' => by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
          by_cases hmm : m' = m
          · rw [hmm, ite_eq_left rfl]; simp only [eP, dite_eq_left hm1, h1 ⟨m.1, hm1⟩, mul_one]
          · rw [ite_eq_right hmm]
            by_cases hm'1 : m'.1 < ps0.length
            · rw [show eP m' = vecOf C.ρ ps0[m'.1].1 from dite_eq_left hm'1, hB12 ⟨m'.1, hm'1⟩ ⟨m.1, hm1⟩,
                ite_eq_right (fun h => hmm (Fin.ext (Fin.mk.inj h))), mul_zero]
            · by_cases hm'2 : m'.1 < 2 * ps0.length
              · rw [show eP m' = vecOf C.ρ ps0[m'.1 - ps0.length].2 from (dite_eq_right hm'1).trans (dite_eq_left hm'2),
                  hB22 ⟨m'.1 - ps0.length, by omega⟩ ⟨m.1, hm1⟩, mul_zero]
              · rw [show eP m' = u₁ from (dite_eq_right hm'1).trans (dite_eq_right hm'2), hskew,
                  (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 ⟨m.1, hm1⟩ |>.2, neg_zero, mul_zero]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hB; exact hB
      · have hB := congrArg (fun x => B (vecOf C.ρ ps0[m.1 - ps0.length].1) x) hc
        have hm_p := (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i)).2 ⟨m.1 - ps0.length, by omega⟩
        dsimp only at hm_p
        rw [hm_p.1, Finsupp.sum_fintype _ _ (fun _ => by simp), map_sum] at hB
        have ht : ∀ m' : Fin (2 * ps0.length + 1), B (vecOf C.ρ ps0[m.1 - ps0.length].1) (c m' • eP m') = if m' = m then c m else 0 := fun m' => by
          rw [map_smul, smul_eq_mul]
          by_cases hmm : m' = m
          · rw [hmm, ite_eq_left rfl]; simp only [eP, dite_eq_right hm1, dite_eq_left hm2, h1 ⟨m.1 - ps0.length, by omega⟩, mul_one]
          · rw [ite_eq_right hmm]
            by_cases hm'1 : m'.1 < ps0.length
            · rw [show eP m' = vecOf C.ρ ps0[m'.1].1 from dite_eq_left hm'1, hB11 ⟨m.1 - ps0.length, by omega⟩ ⟨m'.1, hm'1⟩, mul_zero]
            · by_cases hm'2 : m'.1 < 2 * ps0.length
              · rw [show eP m' = vecOf C.ρ ps0[m'.1 - ps0.length].2 from (dite_eq_right hm'1).trans (dite_eq_left hm'2),
                  hB12 ⟨m.1 - ps0.length, by omega⟩ ⟨m'.1 - ps0.length, by omega⟩,
                  ite_eq_right (fun h => hmm (Fin.ext (by have := Fin.mk.inj h; omega))), mul_zero]
              · rw [show eP m' = u₁ from (dite_eq_right hm'1).trans (dite_eq_right hm'2),
                  (c2SpProj_spec C B hAlt bMatQ hBeq ps0 h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 ⟨m.1 - ps0.length, by omega⟩ |>.1, mul_zero]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hB; exact hB
    have hui_eq : vecOf C.ρ (c2SpProjQ C.ops bMatQ ps0 (stdBasisVecQ C.ops M.a₀ i)) = c j0 • u₁ := by
      have hj0_1 : ¬ j0.1 < ps0.length := by simp [j0]; omega
      have hj0_2 : ¬ j0.1 < 2 * ps0.length := by simp [j0]
      rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp), Finset.sum_eq_single j0
        (fun m _ hm => by rw [hc0 m hm, zero_smul]) (fun h => absurd (Finset.mem_univ _) h)]
      rw [show eP j0 = u₁ from (dite_eq_right hj0_1).trans (dite_eq_right hj0_2)]
    rw [hui_eq, map_smul, smul_eq_mul, hAlt u₁, mul_zero, mul_zero]
  exact hi1 (hNd.1 u₁ hB_u1)

set_option maxHeartbeats 400000 in
private lemma c2Sp_pairs_coord {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAlt : B.IsAlt)
    (ps : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ))))
    (hlen : ps.length = M.a₀ / 2) (heven : M.a₀ % 2 = 0)
    (h1 : ∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1)
    (h0 : ∀ i j : Fin ps.length, i ≠ j →
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0)
    (v : Fin M.a₀ → GaloisField M.p M.dQ) :
    v = ∑ i : Fin ps.length,
      (B v (vecOf C.ρ ps[i.1].2) • vecOf C.ρ ps[i.1].1 -
       B v (vecOf C.ρ ps[i.1].1) • vecOf C.ρ ps[i.1].2) := by
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  have hskew : ∀ u w : V, B u w = -B w u := c2_bilin_alt_skew hAlt
  obtain ⟨hB11, hB22, hB12, _⟩ := c2Sp_pairs_bilin C B hAlt ps h1 h0
  have ha0 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
  have : Nonempty (Fin (2 * ps.length)) := ⟨⟨0, by omega⟩⟩
  let eF (i : Fin (2 * ps.length)) : V :=
    if h : i.1 < ps.length then vecOf C.ρ ps[i.1].1 else vecOf C.ρ ps[i.1 - ps.length].2
  have hli : LinearIndependent K eF := by
    rw [linearIndependent_iff']; intro s c hc j hj
    by_cases hj1 : j.1 < ps.length
    · have hB := congrArg (fun x => B x (vecOf C.ρ ps[j.1].2)) hc
      rw [map_zero, map_sum, LinearMap.sum_apply] at hB
      have ht : ∀ m ∈ s, B (c m • eF m) (vecOf C.ρ ps[j.1].2) = if m = j then c j else 0 := fun m _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        by_cases hmj : m = j
        · rw [hmj, ite_eq_left rfl]; simp only [eF, dite_eq_left hj1, h1 ⟨j.1, hj1⟩, mul_one]
        · rw [ite_eq_right hmj]
          by_cases hm1 : m.1 < ps.length
          · rw [show eF m = vecOf C.ρ ps[m.1].1 from dite_eq_left hm1, hB12 ⟨m.1, hm1⟩ ⟨j.1, hj1⟩,
              ite_eq_right (fun h => hmj (Fin.ext (Fin.mk.inj h))), mul_zero]
          · have hm2 := m.2
            rw [show eF m = vecOf C.ρ ps[m.1 - ps.length].2 from dite_eq_right hm1,
              hB22 ⟨m.1 - ps.length, by omega⟩ ⟨j.1, hj1⟩, mul_zero]
      simp only [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hj] at hB; exact hB
    · have hj2 := j.2
      have hB := congrArg (fun x => B (vecOf C.ρ ps[j.1 - ps.length].1) x) hc
      rw [map_zero, map_sum] at hB
      have ht : ∀ m ∈ s, B (vecOf C.ρ ps[j.1 - ps.length].1) (c m • eF m) = if m = j then c j else 0 := fun m _ => by
        rw [map_smul, smul_eq_mul]
        by_cases hmj : m = j
        · rw [hmj, ite_eq_left rfl]; simp only [eF, dite_eq_right hj1, h1 ⟨j.1 - ps.length, by omega⟩, mul_one]
        · rw [ite_eq_right hmj]
          by_cases hm1 : m.1 < ps.length
          · rw [show eF m = vecOf C.ρ ps[m.1].1 from dite_eq_left hm1, hB11 ⟨j.1 - ps.length, by omega⟩ ⟨m.1, hm1⟩, mul_zero]
          · have hm2 := m.2
            rw [show eF m = vecOf C.ρ ps[m.1 - ps.length].2 from dite_eq_right hm1,
              hB12 ⟨j.1 - ps.length, by omega⟩ ⟨m.1 - ps.length, by omega⟩,
              ite_eq_right (fun h => hmj (Fin.ext (by have := Fin.mk.inj h; omega))), mul_zero]
      simp only [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_eq_left hj] at hB; exact hB
  have hspan : Submodule.span K (Set.range eF) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [V, hlen]; omega)
  have hv_mem : v ∈ Submodule.span K (Set.range eF) := hspan ▸ Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
  obtain ⟨c, hc⟩ := hv_mem
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at hc
  have hc1 : ∀ i : Fin ps.length, c ⟨i.1, by omega⟩ = B v (vecOf C.ρ ps[i.1].2) := fun i => by
    have hB := congrArg (fun x => B x (vecOf C.ρ ps[i.1].2)) hc
    rw [map_sum, LinearMap.sum_apply] at hB
    have ht : ∀ m : Fin (2 * ps.length), B (c m • eF m) (vecOf C.ρ ps[i.1].2) =
        if m = ⟨i.1, by omega⟩ then c ⟨i.1, by omega⟩ else 0 := fun m => by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hmi : m = ⟨i.1, by omega⟩
      · rw [hmi, ite_eq_left rfl]; simp only [eF, dite_eq_left i.2, h1 i, mul_one]
      · rw [ite_eq_right hmi]
        by_cases hm1 : m.1 < ps.length
        · rw [show eF m = vecOf C.ρ ps[m.1].1 from dite_eq_left hm1, hB12 ⟨m.1, hm1⟩ i,
            ite_eq_right (fun h => hmi (Fin.ext (Fin.mk.inj h))), mul_zero]
        · have hm2 := m.2
          rw [show eF m = vecOf C.ρ ps[m.1 - ps.length].2 from dite_eq_right hm1,
            hB22 ⟨m.1 - ps.length, by omega⟩ i, mul_zero]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hB; exact hB
  have hc2 : ∀ i : Fin ps.length, c ⟨i.1 + ps.length, by omega⟩ = -B v (vecOf C.ρ ps[i.1].1) := fun i => by
    have hB := congrArg (fun x => B (vecOf C.ρ ps[i.1].1) x) hc
    rw [map_sum] at hB
    have ht : ∀ m : Fin (2 * ps.length), B (vecOf C.ρ ps[i.1].1) (c m • eF m) =
        if m = ⟨i.1 + ps.length, by omega⟩ then c ⟨i.1 + ps.length, by omega⟩ else 0 := fun m => by
      rw [map_smul, smul_eq_mul]
      by_cases hmi : m = ⟨i.1 + ps.length, by omega⟩
      · rw [hmi, ite_eq_left rfl]; simp only [eF, dite_eq_right (show ¬ i.1 + ps.length < ps.length by omega), Nat.add_sub_cancel, h1 i, mul_one]
      · rw [ite_eq_right hmi]
        by_cases hm1 : m.1 < ps.length
        · rw [show eF m = vecOf C.ρ ps[m.1].1 from dite_eq_left hm1, hB11 i ⟨m.1, hm1⟩, mul_zero]
        · have hm2 := m.2
          rw [show eF m = vecOf C.ρ ps[m.1 - ps.length].2 from dite_eq_right hm1,
            hB12 i ⟨m.1 - ps.length, by omega⟩,
            ite_eq_right (fun h => hmi (Fin.ext (by have := Fin.mk.inj h; dsimp only; omega))), mul_zero]
    simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial] at hB
    rw [hB, hskew (vecOf C.ρ ps[i.1].1) v]
  conv_lhs => rw [← hc]
  have hsplit : ∀ f : Fin (2 * ps.length) → V, ∑ m : Fin (2 * ps.length), f m =
      ∑ i : Fin ps.length, (f ⟨i.1, by omega⟩ + f ⟨i.1 + ps.length, by omega⟩) := fun f => by
    rw [Finset.sum_add_distrib]
    let e : Fin ps.length ⊕ Fin ps.length ≃ Fin (2 * ps.length) :=
      { toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + ps.length, by omega⟩)
        invFun := fun m => if h : m.1 < ps.length then Sum.inl ⟨m.1, h⟩ else Sum.inr ⟨m.1 - ps.length, by omega⟩
        left_inv := fun s => by cases s with | inl i => simp [i.2] | inr i => simp [show ¬ i.1 + ps.length < ps.length by omega]
        right_inv := fun m => Fin.ext (by by_cases hm : m.1 < ps.length <;> simp [hm]; omega) }
    rw [← Fintype.sum_equiv e (fun s => f (e s)) f (fun _ => rfl), Fintype.sum_sum_type]; rfl
  rw [hsplit]; refine Finset.sum_congr rfl fun i _ => ?_
  simp [eF, i.2, show ¬ i.1 + ps.length < ps.length by omega, hc1 i, hc2 i, sub_eq_add_neg]

set_option maxHeartbeats 500000 in
/-- Specification of `c2SpSympBasis?`: returns `a₀ / 2` orthogonal hyperbolic pairs with `2 ∣ a₀`. -/
lemma c2SpSympBasis?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {Bmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p}
    (B : LinearMap.BilinForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (hB : ∀ u v, B u v = ∑ i, ∑ j, u i * C.eF (Bmat i j) * v j) :
    let eZ := zvecEquivFin M.p M.dQ M.hp
    let bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Bmat i j)
    (∃ ps, c2SpSympBasis? C.ops M.a₀ bMatQ = some ps) ∧
    (∀ ps, c2SpSympBasis? C.ops M.a₀ bMatQ = some ps →
      M.a₀ % 2 = 0 ∧ ps.length = M.a₀ / 2 ∧
      (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1) ∧
      (∀ i j : Fin ps.length, i ≠ j →
        B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
        B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
        B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0) ∧
      ∀ v : Fin M.a₀ → GaloisField M.p M.dQ,
        v = ∑ i : Fin ps.length,
          (B v (vecOf C.ρ ps[i.1].2) • vecOf C.ρ ps[i.1].1 -
           B v (vecOf C.ρ ps[i.1].1) • vecOf C.ρ ps[i.1].2)) := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let bMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Bmat i j)
  have hBeq : ∀ u v, C.ρ (ffMatBilin C.ops bMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    have hfm := foldl_mat_sum C.ρ C.hT.1 C.hT.2.2.1 (fun _ _ => true)
      fun i j => C.ops.mul (u i) (C.ops.mul (bMatQ i j) (v j))
    dsimp only [ffMatBilin]
    simp only [C.hT.2.2.2.2.1, ite_true] at hfm
    rw [hfm, hB]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Bmat i j)) = C.eF (Bmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [vecOf, bMatQ, hce, mul_assoc]
  let es := (List.finRange M.a₀).map (stdBasisVecQ C.ops M.a₀)
  let invS (k : ℕ) (ps : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ)))) : Prop :=
    ps.length = k ∧
    (∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[i.1].2) = 1) ∧
    (∀ i j : Fin ps.length, i ≠ j →
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].1) = 0 ∧
      B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ ps[j.1].2) = 0 ∧
      B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ ps[j.1].2) = 0)
  have hskew : ∀ u v : V, B u v = -B v u := c2_bilin_alt_skew hAlt
  have hstep_sound : ∀ k ps a ps', invS k ps → c2SpStepFn C.ops bMatQ ps a = some ps' → invS (k + 1) ps' := by
    intro k ps a ps' ⟨hlen, h1, h0⟩ hs
    simp only [c2SpStepFn, Option.map_eq_some_iff] at hs; rcases hs with ⟨⟨e, f_v⟩, hcand, rfl⟩
    obtain ⟨x1, _, hx1⟩ := (findSome?_spec es _).2 (e, f_v) hcand
    obtain ⟨x2, _, hx2⟩ := (findSome?_spec es _).2 (e, f_v) hx1
    split_ifs at hx2 with hbz
    cases hx2
    have hbef_ne : C.ρ (ffMatBilin C.ops bMatQ (c2SpProjQ C.ops bMatQ ps x1) (c2SpProjQ C.ops bMatQ ps x2)) ≠ 0 :=
      fun h => hbz (beq_iff_eq.2 (C.ρ.injective (h.trans C.hT.1.symm)))
    have hp1 := (c2SpProj_spec C B hAlt bMatQ hBeq ps h1 h0 x1).2
    have hp2 := (c2SpProj_spec C B hAlt bMatQ hBeq ps h1 h0 x2).2
    refine ⟨by simp [hlen], fun i => ?_, fun i j hij => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · rw [List.getElem_append_left hi]; exact h1 ⟨i.1, hi⟩
      · simp only [hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul,
          ffInv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 hbef_ne, hBeq, inv_mul_cancel₀ (hBeq _ _ ▸ hbef_ne)]
    · have hpair : ∀ i : Fin ps.length, B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps x1)) = 0 ∧
          B (vecOf C.ρ ps[i.1].1) (vecOf C.ρ (vScale C.ops (ffInv C.ops (ffMatBilin C.ops bMatQ (c2SpProjQ C.ops bMatQ ps x1) (c2SpProjQ C.ops bMatQ ps x2))) (c2SpProjQ C.ops bMatQ ps x2))) = 0 ∧
          B (vecOf C.ρ ps[i.1].2) (vecOf C.ρ (vScale C.ops (ffInv C.ops (ffMatBilin C.ops bMatQ (c2SpProjQ C.ops bMatQ ps x1) (c2SpProjQ C.ops bMatQ ps x2))) (c2SpProjQ C.ops bMatQ ps x2))) = 0 := fun i => by
        refine ⟨(hp1 i).1, ?_, ?_⟩
        · rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul, (hp2 i).1, mul_zero]
        · rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, map_smul, smul_eq_mul, (hp2 i).2, mul_zero]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;>
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
      · simpa [List.getElem_append_left hi, List.getElem_append_left hj, Fin.ext_iff] using
          h0 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (by simpa [Fin.ext_iff] using hij)
      · simp only [List.getElem_append_left hi, hj, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        exact hpair ⟨i.1, hi⟩
      · simp only [List.getElem_append_left hj, hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
        have hpj := hpair ⟨j.1, hj⟩
        have hb21 : B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps x1)) (vecOf C.ρ ps[j.1].2) = 0 := by
          have := (hp1 ⟨j.1, hj⟩).2; rw [hskew, this, neg_zero]
        exact ⟨by rw [hskew, hpj.1, neg_zero], hb21, by rw [hskew, hpj.2.2, neg_zero]⟩
      · exact absurd (Fin.ext (hi.trans hj.symm)) hij
  have hstep_ex : ∀ ps, invS ps.length ps → 2 * ps.length < M.a₀ →
      (∃ i0 : Fin M.a₀, vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i0)) ≠ 0) ∧
      ∃ ps', c2SpStepFn C.ops bMatQ ps 0 = some ps' ∧ invS (ps.length + 1) ps' := by
    intro ps ⟨_, h1, h0⟩ hlt
    let U : Submodule K V := Submodule.span K (Set.range fun i : Fin (2 * ps.length) =>
      if h : i.1 < ps.length then vecOf C.ρ ps[i.1].1 else vecOf C.ρ ps[i.1 - ps.length].2)
    have hdimU : Module.finrank K U ≤ 2 * ps.length := by
      refine (finrank_span_le_card _).trans ?_
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by simp)
    have hnot_top : U ≠ ⊤ := fun h => by
      have := h ▸ hdimU; rw [finrank_top, Module.finrank_fin_fun] at this; omega
    have hex_x1 : ∃ i1 : Fin M.a₀, vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1)) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsub : ∀ i : Fin M.a₀, (Pi.single i (1 : K) : V) ∈ U := fun i => by
        have hp := (c2SpProj_spec C B hAlt bMatQ hBeq ps h1 h0 (stdBasisVecQ C.ops M.a₀ i)).1
        rw [c2_stdBasisVecQ_vecOf C M.a₀ i, hall i] at hp
        have hp' := eq_of_sub_eq_zero hp.symm
        rw [hp']; refine Submodule.sum_mem U fun k _ => Submodule.sub_mem U (Submodule.smul_mem U _ ?_) (Submodule.smul_mem U _ ?_)
        · exact Submodule.subset_span ⟨⟨k.1, by omega⟩, by simp [k.2]⟩
        · exact Submodule.subset_span ⟨⟨k.1 + ps.length, by omega⟩, by
            simp [show ¬ k.1 + ps.length < ps.length by omega]⟩
      apply hnot_top; rw [eq_top_iff]; intro v _
      have hv : v = ∑ i : Fin M.a₀, v i • (Pi.single i (1 : K) : V) := funext fun j => by simp [Pi.single_apply]
      rw [hv]; exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (hsub i)
    obtain ⟨i1, hi1⟩ := hex_x1
    have hex_i2 : ∃ i2 : Fin M.a₀,
        ffMatBilin C.ops bMatQ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1))
          (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i2)) ≠ C.ops.zero := by
      by_contra hall; push Not at hall
      have hB_e : ∀ w : V, B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1))) w = 0 := fun w => by
        have hw : w = ∑ i : Fin M.a₀, w i • (Pi.single i (1 : K) : V) := funext fun j => by simp [Pi.single_apply]
        rw [hw, map_sum]; refine Finset.sum_eq_zero fun i _ => ?_; rw [map_smul, smul_eq_mul]
        have hp := (c2SpProj_spec C B hAlt bMatQ hBeq ps h1 h0 (stdBasisVecQ C.ops M.a₀ i)).1
        rw [c2_stdBasisVecQ_vecOf C M.a₀ i] at hp
        have hpi : (Pi.single i (1 : K) : V) = vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i)) +
            ∑ k : Fin ps.length, (B (Pi.single i (1 : K)) (vecOf C.ρ ps[k.1].2) • vecOf C.ρ ps[k.1].1 -
              B (Pi.single i (1 : K)) (vecOf C.ρ ps[k.1].1) • vecOf C.ρ ps[k.1].2) := eq_add_of_sub_eq hp.symm
        rw [hpi, map_add, map_sum]
        have hz1 : B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1)))
            (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i))) = 0 := by
          rw [← hBeq, hall i, C.hT.1]
        have hz2 : ∀ k : Fin ps.length, B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1)))
            (B (Pi.single i (1 : K)) (vecOf C.ρ ps[k.1].2) • vecOf C.ρ ps[k.1].1 -
              B (Pi.single i (1 : K)) (vecOf C.ρ ps[k.1].1) • vecOf C.ρ ps[k.1].2) = 0 := fun k => by
          have hk := (c2SpProj_spec C B hAlt bMatQ hBeq ps h1 h0 (stdBasisVecQ C.ops M.a₀ i1)).2 k
          have hk1 : B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1))) (vecOf C.ρ ps[k.1].1) = 0 := by
            rw [hskew, hk.1, neg_zero]
          have hk2 : B (vecOf C.ρ (c2SpProjQ C.ops bMatQ ps (stdBasisVecQ C.ops M.a₀ i1))) (vecOf C.ρ ps[k.1].2) = 0 := by
            rw [hskew, hk.2, neg_zero]
          simp [map_sub, map_smul, smul_eq_mul, hk1, hk2]
        rw [hz1, Finset.sum_eq_zero fun k _ => hz2 k, add_zero, mul_zero]
      exact hi1 (hNd.1 _ hB_e)
    have hex_some : (c2SpStepFn C.ops bMatQ ps 0).isSome := by
      cases hs : c2SpStepFn C.ops bMatQ ps 0 with
      | some _ => rfl
      | none =>
        dsimp only [c2SpStepFn] at hs; rw [Option.map_eq_none_iff] at hs
        have h1s := (findSome?_spec es _).1 hs (stdBasisVecQ C.ops M.a₀ i1) (List.mem_map.2 ⟨i1, List.mem_finRange _, rfl⟩)
        obtain ⟨i2, hi2⟩ := hex_i2
        have h2s := (findSome?_spec es _).1 h1s (stdBasisVecQ C.ops M.a₀ i2) (List.mem_map.2 ⟨i2, List.mem_finRange _, rfl⟩)
        rw [ite_eq_right (by simpa [beq_iff_eq] using hi2)] at h2s; cases h2s
    obtain ⟨ps', hps'⟩ := Option.isSome_iff_exists.1 hex_some
    exact ⟨⟨i1, hi1⟩, ps', hps', hstep_sound ps.length ps 0 ps' ⟨rfl, h1, h0⟩ hps'⟩
  have hfold_ex : ∀ (l : List ℕ) (ps : List ((Fin M.a₀ → Fin (M.p ^ M.dQ)) × (Fin M.a₀ → Fin (M.p ^ M.dQ)))),
      2 * (ps.length + l.length) ≤ M.a₀ → invS ps.length ps →
      ∃ ps', l.foldlM (c2SpStepFn C.ops bMatQ) ps = some ps' ∧ invS (ps.length + l.length) ps' := by
    intro l; induction l with
    | nil => intro ps _ h; exact ⟨ps, rfl, h⟩
    | cons a l ih =>
      intro ps hle hinv
      obtain ⟨_, ps1, h1s, h1i⟩ := hstep_ex ps hinv (by simp at hle; omega)
      have hs0 : c2SpStepFn C.ops bMatQ ps a = some ps1 := by simpa [c2SpStepFn] using h1s
      obtain ⟨ps', h2s, h2i⟩ := ih ps1 (by simp [h1i.1] at hle ⊢; omega) (h1i.1 ▸ h1i)
      exact ⟨ps', by simp [List.foldlM_cons, hs0, h2s], by
        simp [h1i.1] at h2i ⊢; rwa [show ps.length + (l.length + 1) = ps.length + 1 + l.length by omega]⟩
  obtain ⟨ps0, hps0, hinv0⟩ := hfold_ex (List.range (M.a₀ / 2)) [] (by simp; omega)
    ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  have heven : M.a₀ % 2 = 0 := by
    by_contra hodd
    have hlt : 2 * ps0.length < M.a₀ := by simp [hinv0.1]; omega
    obtain ⟨⟨i1, hi1⟩, _⟩ := hstep_ex ps0 (hinv0.1 ▸ hinv0) hlt
    exact c2Sp_odd_contra C B hAlt hNd bMatQ hBeq ps0 (by simpa using hinv0.1) hinv0.2.1 hinv0.2.2 hodd i1 hi1
  have hsp_eq : c2SpSympBasis? C.ops M.a₀ bMatQ = (List.range (M.a₀ / 2)).foldlM (c2SpStepFn C.ops bMatQ) [] := rfl
  refine ⟨⟨ps0, by rw [hsp_eq]; exact hps0⟩, fun ps hps => ?_⟩
  rw [hsp_eq] at hps
  have hinv := option_foldlM_sound invS (c2SpStepFn C.ops bMatQ) hstep_sound (List.range (M.a₀ / 2)) 0 [] ps
    ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _), fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hps
  rw [zero_add, List.length_range] at hinv
  exact ⟨heven, hinv.1, hinv.2.1, hinv.2.2, c2Sp_pairs_coord C B hAlt ps hinv.1 heven hinv.2.1 hinv.2.2⟩

end SymplecticBasis

section UnitaryBasis

lemma c2CandVecsA_mem {q a₀ : ℕ} (ops : FFOps q) (ζ : Fin q) :
    (∀ i : Fin a₀, stdBasisVecQ ops a₀ i ∈ c2CandVecsA ops ζ a₀) ∧
    (∀ i j : Fin a₀, vAdd ops (stdBasisVecQ ops a₀ i) (stdBasisVecQ ops a₀ j) ∈ c2CandVecsA ops ζ a₀) ∧
    (∀ i j : Fin a₀, vAdd ops (stdBasisVecQ ops a₀ i) (vScale ops ζ (stdBasisVecQ ops a₀ j)) ∈ c2CandVecsA ops ζ a₀) := by
  refine ⟨fun i => List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩),
    fun i j => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
      List.mem_flatMap.2 ⟨j, List.mem_finRange _, by simp⟩⟩),
    fun i j => List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange _,
      List.mem_flatMap.2 ⟨j, List.mem_finRange _, by simp⟩⟩)⟩

private def c2SuStepFn {q a₀ : ℕ} (ops : FFOps q) (frobSU : Fin q → Fin q) (ζ : Fin q)
    (hMatQ : Fin a₀ → Fin a₀ → Fin q) (acc : List (Fin a₀ → Fin q)) (_ : ℕ) :
    Option (List (Fin a₀ → Fin q)) :=
  ((c2CandVecsA ops ζ a₀).findSome? fun x =>
    let v := acc.foldl (fun w ei => vSub ops w (vScale ops (ffHermBilin ops frobSU hMatQ ei w) ei)) x
    let nrm := ffHermBilin ops frobSU hMatQ v v
    if nrm != ops.zero then (ffNormRep? q ops frobSU nrm).map fun α => vScale ops (ffInv ops α) v
    else none).map fun enew => acc ++ [enew]

private lemma c2SuFold_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {σu : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ}
    (B : (Fin M.a₀ → GaloisField M.p M.dQ) → (Fin M.a₀ → GaloisField M.p M.dQ) → GaloisField M.p M.dQ)
    (hHerm : IsHermitianForm σu B) (frobSU : Fin (M.p ^ M.dQ) → Fin (M.p ^ M.dQ))
    (hMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hB_ff : ∀ u v, C.ρ (ffHermBilin C.ops frobSU hMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v))
    (l : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) (w0 : Fin M.a₀ → Fin (M.p ^ M.dQ))
    (hor : ∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 1 else 0) :
    vecOf C.ρ (l.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) w0) =
      vecOf C.ρ w0 - ∑ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) • vecOf C.ρ l[i.1] ∧
    ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ (l.foldl (fun w ei =>
      vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) w0)) = 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l e ih =>
    have hor' : ∀ i j : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ l[j.1]) = if i = j then 1 else 0 := fun i j => by
      have h := hor ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
        ⟨j.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
      simp only [List.getElem_append_left i.2, List.getElem_append_left j.2] at h
      by_cases hij : i = j
      · subst hij; simpa using h
      · rw [ite_eq_right hij]; rw [ite_eq_right (fun he => hij (Fin.ext (Fin.mk.inj he)))] at h; exact h
    obtain ⟨ih_eq, ih_p⟩ := ih hor'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    set w1 := l.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) w0
    have hv_eq : vecOf C.ρ (vSub C.ops w1 (vScale C.ops (ffHermBilin C.ops frobSU hMatQ e w1) e)) =
        vecOf C.ρ w1 - B (vecOf C.ρ e) (vecOf C.ρ w1) • vecOf C.ρ e := by
      rw [vecOf_vSub C.ρ C.hT.1 C.hT.2.2.1, vecOf_vScale C.ρ C.hT.2.2.2.2.1, hB_ff]
    have hpe : ∀ i : Fin l.length, B (vecOf C.ρ l[i.1]) (vecOf C.ρ e) = 0 := fun i => by
      have h := hor ⟨i.1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩ ⟨l.length, by simp⟩
      simp only [List.getElem_append_left i.2, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at h
      exact h.trans (ite_eq_right fun he => Nat.ne_of_lt i.2 (Fin.mk.inj he))
    have hBew1 : B (vecOf C.ρ e) (vecOf C.ρ w1) = B (vecOf C.ρ e) (vecOf C.ρ w0) := by
      rw [ih_eq, herm_sub hHerm, herm_sum hHerm]
      have hz : ∑ i : Fin l.length, B (vecOf C.ρ e) (B (vecOf C.ρ l[i.1]) (vecOf C.ρ w0) • vecOf C.ρ l[i.1]) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [hHerm.2.1, show B (vecOf C.ρ e) (vecOf C.ρ l[i.1]) = σu (B (vecOf C.ρ l[i.1]) (vecOf C.ρ e)) from
            hHerm.2.2.1 _ _, hpe i, map_zero, mul_zero]
      rw [hz, sub_zero]
    have hee : B (vecOf C.ρ e) (vecOf C.ρ e) = 1 := by simpa using hor ⟨l.length, by simp⟩ ⟨l.length, by simp⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [hv_eq, hBew1, ih_eq]
      rw [c2_sum_append_singleton l e fun x => B (vecOf C.ρ x) (vecOf C.ρ w0) • vecOf C.ρ x]
      module
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi
      · rw [List.getElem_append_left hi, hv_eq, herm_sub hHerm, hHerm.2.1, ih_p ⟨i.1, hi⟩, hpe ⟨i.1, hi⟩, mul_zero, sub_zero]
      · simp only [hi, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hv_eq]
        rw [herm_sub hHerm, hHerm.2.1, hee, mul_one, sub_self]

set_option maxHeartbeats 500000 in
/-- Specification of `c2SuOrthoBasis?`: produces an orthonormal basis for the Hermitian form. -/
lemma c2SuOrthoBasis?_spec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {Hmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p}
    {fu : ℕ} {σu : GaloisField M.p M.dQ ≃+* GaloisField M.p M.dQ}
    (hdu : M.dQ = 2 * fu) (hs2 : σu.symm = σu) (hne : σu ≠ RingEquiv.refl _)
    (hpow : ∀ x, σu x = x ^ M.p ^ fu)
    (B : (Fin M.a₀ → GaloisField M.p M.dQ) → (Fin M.a₀ → GaloisField M.p M.dQ) → GaloisField M.p M.dQ)
    (hBeq : ∀ u v, B u v = ∑ i, ∑ j, σu (u i) * C.eF (Hmat i j) * v j)
    (hHerm : IsHermitianForm σu B)
    {ζ : Fin (M.p ^ M.dQ)} (_hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let eZ := zvecEquivFin M.p M.dQ M.hp
    let hMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Hmat i j)
    let frobSU : Fin (M.p ^ M.dQ) → Fin (M.p ^ M.dQ) := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
    (∃ es, c2SuOrthoBasis? C.ops frobSU M.a₀ ζ hMatQ = some es) ∧
    (∀ es, c2SuOrthoBasis? C.ops frobSU M.a₀ ζ hMatQ = some es →
      es.length = M.a₀ ∧
      ∀ i j : Fin es.length, B (vecOf C.ρ es[i.1]) (vecOf C.ρ es[j.1]) = if i = j then 1 else 0) := by
  classical
  let K := GaloisField M.p M.dQ; let V := Fin M.a₀ → K
  let eZ := zvecEquivFin M.p M.dQ M.hp
  let hMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => eZ (Hmat i j)
  let frobSU : Fin (M.p ^ M.dQ) → Fin (M.p ^ M.dQ) := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
  have hfu1 : 1 ≤ fu := by have := C.hdQ1; omega
  have hq0_eq : M.p ^ (M.dQ / 2) = M.p ^ fu := by rw [hdu, Nat.mul_div_cancel_left _ (by norm_num)]
  have hfrob : ∀ x, C.ρ (frobSU x) = σu (C.ρ x) := fun x => by
    change C.ρ (C.ops.pow x (M.p ^ (M.dQ / 2))) = _
    rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hq0_eq, hpow]
  have hB_ff : ∀ u v, C.ρ (ffHermBilin C.ops frobSU hMatQ u v) = B (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
    have hm := ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hfrob x).symm) hMatQ u v
    rw [hm, hBeq]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hce : C.ρ (eZ (Hmat i j)) = C.eF (Hmat i j) := by simp [C2Ctx.ρ, eZ]
    simp [vecOf, hMatQ, hce]
  have hσ_ζ : σu (C.ρ ζ) ≠ C.ρ ζ := by
    intro h; apply hne; ext x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨k, _, rfl⟩ := hζ x hx; simp [map_pow, h]
  let cands := c2CandVecsA C.ops ζ M.a₀
  let inv (k : ℕ) (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))) : Prop :=
    acc.length = k ∧ ∀ i j : Fin acc.length, B (vecOf C.ρ acc[i.1]) (vecOf C.ρ acc[j.1]) = if i = j then 1 else 0
  have hstep_sound : ∀ k acc a acc', inv k acc → c2SuStepFn C.ops frobSU ζ hMatQ acc a = some acc' → inv (k + 1) acc' := by
    intro k acc a acc' ⟨hlen, horth⟩ hs
    simp only [c2SuStepFn, Option.map_eq_some_iff] at hs; rcases hs with ⟨enew, hcand, rfl⟩
    obtain ⟨x, _, hcandx⟩ := (findSome?_spec cands _).2 enew hcand; split_ifs at hcandx with hnrm
    simp only [Option.map_eq_some_iff] at hcandx; rcases hcandx with ⟨α, hα, rfl⟩
    let v0 := acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) x
    have hα_mul : C.ρ α * σu (C.ρ α) = C.ρ (ffHermBilin C.ops frobSU hMatQ v0 v0) := by
      unfold ffNormRep? at hα
      rw [← hfrob, ← C.hT.2.2.2.2.1, beq_iff_eq.1 (List.find?_some (p := fun x_1 => C.ops.mul x_1 (frobSU x_1) == _) hα)]
    have hα_ne : C.ρ α ≠ 0 := fun h => bne_iff_ne.1 hnrm (C.ρ.injective (by rw [C.hT.1, ← hα_mul, h, zero_mul]))
    have hσ_ne : σu (C.ρ α) ≠ 0 := fun h => hα_ne (by simpa [RingEquiv.ext_iff.1 hs2] using congrArg σu h)
    have hv0_p := (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc x horth).2
    have hnorm1 : B (vecOf C.ρ (vScale C.ops (ffInv C.ops α) v0)) (vecOf C.ρ (vScale C.ops (ffInv C.ops α) v0)) = 1 := by
      rw [vecOf_vScale C.ρ C.hT.2.2.2.2.1, herm_smul_left hHerm, hHerm.2.1, ffInv_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1 hα_ne,
        map_inv₀, ← hB_ff, ← hα_mul]; field_simp [hα_ne, hσ_ne]
    refine ⟨by simp [hlen], fun i j => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using i.2)) with hi | hi <;>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa using j.2)) with hj | hj
    · simpa [List.getElem_append_left hi, List.getElem_append_left hj, Fin.ext_iff] using horth ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · have hij : i ≠ j := fun h => by subst h; omega
      have hj_eq : (acc ++ [vScale C.ops (ffInv C.ops α) v0])[j.1] = vScale C.ops (ffInv C.ops α) v0 := by simp [hj]
      rw [List.getElem_append_left hi, hj_eq, vecOf_vScale C.ρ C.hT.2.2.2.2.1, hHerm.2.1, hv0_p ⟨i.1, hi⟩, mul_zero, ite_eq_right hij]
    · have hij : i ≠ j := fun h => by subst h; omega
      have hi_eq : (acc ++ [vScale C.ops (ffInv C.ops α) v0])[i.1] = vScale C.ops (ffInv C.ops α) v0 := by simp [hi]
      rw [List.getElem_append_left hj, hi_eq, vecOf_vScale C.ρ C.hT.2.2.2.2.1, herm_smul_left hHerm,
        show B (vecOf C.ρ v0) (vecOf C.ρ acc[j.1]) = σu (B (vecOf C.ρ acc[j.1]) (vecOf C.ρ v0)) from hHerm.2.2.1 _ _,
        hv0_p ⟨j.1, hj⟩, map_zero, mul_zero, ite_eq_right hij]
    · rw [ite_eq_left (Fin.ext (hi.trans hj.symm)),
        show (acc ++ [vScale C.ops (ffInv C.ops α) v0])[i.1] = vScale C.ops (ffInv C.ops α) v0 by simp [hi],
        show (acc ++ [vScale C.ops (ffInv C.ops α) v0])[j.1] = vScale C.ops (ffInv C.ops α) v0 by simp [hj]]
      exact hnorm1
  have hstep_ex : ∀ acc, acc.length < M.a₀ → inv acc.length acc →
      ∃ acc', c2SuStepFn C.ops frobSU ζ hMatQ acc 0 = some acc' ∧ inv (acc.length + 1) acc' := by
    intro acc hlt ⟨_, horth⟩
    let P (x : Fin M.a₀ → Fin (M.p ^ M.dQ)) := vecOf C.ρ (acc.foldl (fun w ei =>
      vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) x)
    have hP_lin : ∀ w1 w2, P (vAdd C.ops w1 w2) = P w1 + P w2 := fun w1 w2 => by
      dsimp only [P]
      rw [(c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc _ horth).1,
        (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc w1 horth).1,
        (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc w2 horth).1,
        vecOf_vAdd C.ρ C.hT.2.2.1]; simp_rw [hHerm.1, add_smul, Finset.sum_add_distrib]; module
    have hP_smul : ∀ c w, P (vScale C.ops c w) = C.ρ c • P w := fun c w => by
      dsimp only [P]
      rw [(c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc _ horth).1,
        (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc w horth).1, vecOf_vScale C.ρ C.hT.2.2.2.2.1]
      simp_rw [hHerm.2.1, mul_smul, ← Finset.smul_sum]; rw [smul_sub]
    have hex_nz : ∃ x ∈ cands, B (P x) (P x) ≠ 0 := by
      by_contra hall; push Not at hall
      have hPe : ∀ i j : Fin M.a₀, B (P (stdBasisVecQ C.ops M.a₀ i)) (P (stdBasisVecQ C.ops M.a₀ j)) = 0 := fun i j => by
        let ei := stdBasisVecQ C.ops M.a₀ i; let ej := stdBasisVecQ C.ops M.a₀ j
        have h1 := hall ei ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).1 i)
        have h2 := hall ej ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).1 j)
        have h3 := hall (vAdd C.ops ei ej) ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).2.1 i j)
        have h4 := hall (vAdd C.ops ei (vScale C.ops ζ ej)) ((c2CandVecsA_mem (a₀ := M.a₀) C.ops ζ).2.2 i j)
        rw [hP_lin] at h3 h4; rw [hP_smul] at h4
        have hz1 : B (P ei) (P ej) + σu (B (P ei) (P ej)) = 0 := by
          rw [hHerm.1, herm_add_left hHerm, herm_add_left hHerm, h1, h2, hHerm.2.2.1 (P ej) (P ei)] at h3
          linear_combination h3
        have hz2 : C.ρ ζ * B (P ei) (P ej) + σu (C.ρ ζ) * σu (B (P ei) (P ej)) = 0 := by
          rw [hHerm.1, herm_add_left hHerm, herm_add_left hHerm, hHerm.2.1, herm_smul_left hHerm,
            herm_smul_left hHerm, hHerm.2.1, h1, h2, hHerm.2.2.1 (P ej) (P ei)] at h4
          linear_combination h4
        have hσz : σu (B (P ei) (P ej)) = -B (P ei) (P ej) := eq_neg_of_add_eq_zero_left (by linear_combination hz1)
        rw [hσz] at hz2
        have hmul0 : (C.ρ ζ - σu (C.ρ ζ)) * B (P ei) (P ej) = 0 := by linear_combination hz2
        exact (mul_eq_zero.1 hmul0).resolve_left (sub_ne_zero.2 hσ_ζ.symm)
      have hPe0 : ∀ i : Fin M.a₀, P (stdBasisVecQ C.ops M.a₀ i) = 0 := fun i => by
        apply hHerm.2.2.2 (P (stdBasisVecQ C.ops M.a₀ i))
        intro y
        have hy : y = ∑ j : Fin M.a₀, y j • vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j) := by
          funext k; simp [c2_stdBasisVecQ_vecOf C M.a₀, Pi.single_apply]
        rw [hy, herm_sum hHerm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hHerm.2.1]
        have hPeq : vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j) = P (stdBasisVecQ C.ops M.a₀ j) +
            ∑ k : Fin acc.length, B (vecOf C.ρ acc[k.1]) (vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j)) • vecOf C.ρ acc[k.1] :=
          eq_add_of_sub_eq ((c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc (stdBasisVecQ C.ops M.a₀ j) horth).1.symm)
        rw [hPeq, hHerm.1, herm_sum hHerm, hPe i j, zero_add]
        have hz2 : ∑ k : Fin acc.length, B (P (stdBasisVecQ C.ops M.a₀ i))
            (B (vecOf C.ρ acc[k.1]) (vecOf C.ρ (stdBasisVecQ C.ops M.a₀ j)) • vecOf C.ρ acc[k.1]) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            rw [hHerm.2.1, hHerm.2.2.1 (P _) (vecOf C.ρ acc[k.1]),
              (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc _ horth).2 k, map_zero, mul_zero]
        rw [hz2, mul_zero]
      have htop : Submodule.span K (Set.range fun k : Fin acc.length => vecOf C.ρ acc[k.1]) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hv : v = ∑ i : Fin M.a₀, v i • vecOf C.ρ (stdBasisVecQ C.ops M.a₀ i) := by
          funext k; simp [c2_stdBasisVecQ_vecOf C M.a₀, Pi.single_apply]
        rw [hv]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        have hp := (c2SuFold_spec C B hHerm frobSU hMatQ hB_ff acc (stdBasisVecQ C.ops M.a₀ i) horth).1
        change P (stdBasisVecQ C.ops M.a₀ i) = _ at hp
        rw [hPe0 i] at hp
        have hp' := eq_of_sub_eq_zero hp.symm
        rw [hp']; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      have hdim := htop ▸ (finrank_span_le_card (Set.range fun k : Fin acc.length => vecOf C.ρ acc[k.1]))
      rw [finrank_top, Module.finrank_fin_fun, Set.toFinset_range] at hdim
      have hle : #(Finset.image (fun k : Fin acc.length => vecOf C.ρ acc[k.1]) Finset.univ) ≤ acc.length :=
        Finset.card_image_le.trans (by simp)
      omega
    obtain ⟨x, hx_mem, hx_nrm⟩ := hex_nz
    have hnorm_ex := (unitary_norm_and_ker hfu1 hdu rfl hq0_eq C.ρ C.hT.1 C.hT.2.1 C.hT.2.2.1
      C.hT.2.2.2.2.1 (fun x => (hfrob x).symm) hs2 hne).1
      (ffHermBilin C.ops frobSU hMatQ
        (acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) x)
        (acc.foldl (fun w ei => vSub C.ops w (vScale C.ops (ffHermBilin C.ops frobSU hMatQ ei w) ei)) x))
      (by rwa [hB_ff]) (by rw [hB_ff, ← hHerm.2.2.1])
    obtain ⟨α, hα, _⟩ := hnorm_ex
    have hsome : (c2SuStepFn C.ops frobSU ζ hMatQ acc 0).isSome := by
      cases hs : c2SuStepFn C.ops frobSU ζ hMatQ acc 0 with
      | some _ => rfl
      | none =>
        dsimp only [c2SuStepFn] at hs; rw [Option.map_eq_none_iff] at hs
        have h1 := (findSome?_spec cands _).1 hs x hx_mem
        rw [ite_eq_left (bne_iff_ne.2 fun h => hx_nrm (by rw [← hB_ff, h, C.hT.1])), hα] at h1; cases h1
    obtain ⟨acc', hacc'⟩ := Option.isSome_iff_exists.1 hsome
    exact ⟨acc', hacc', hstep_sound acc.length acc 0 acc' ⟨rfl, horth⟩ hacc'⟩
  have hfold_ex : ∀ (l : List ℕ) (acc : List (Fin M.a₀ → Fin (M.p ^ M.dQ))),
      acc.length + l.length ≤ M.a₀ → inv acc.length acc →
      ∃ acc', l.foldlM (c2SuStepFn C.ops frobSU ζ hMatQ) acc = some acc' ∧ inv (acc.length + l.length) acc' := by
    intro l; induction l with
    | nil => intro acc _ h; exact ⟨acc, rfl, h⟩
    | cons a l ih =>
      intro acc hle hinv
      obtain ⟨acc1, h1s, h1i⟩ := hstep_ex acc (by simp at hle; omega) hinv
      have hs0 : c2SuStepFn C.ops frobSU ζ hMatQ acc a = some acc1 := by simpa [c2SuStepFn] using h1s
      obtain ⟨acc', h2s, h2i⟩ := ih acc1 (by simp [h1i.1] at hle ⊢; omega) (h1i.1 ▸ h1i)
      exact ⟨acc', by simp [List.foldlM_cons, hs0, h2s], by
        simp [h1i.1] at h2i ⊢; rwa [show acc.length + (l.length + 1) = acc.length + 1 + l.length by omega]⟩
  obtain ⟨es0, hes0, _⟩ := hfold_ex (List.range M.a₀) [] (by simp) ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _)⟩
  have hsu_eq : c2SuOrthoBasis? C.ops frobSU M.a₀ ζ hMatQ = (List.range M.a₀).foldlM (c2SuStepFn C.ops frobSU ζ hMatQ) [] := rfl
  refine ⟨⟨es0, by rw [hsu_eq]; exact hes0⟩, fun es hes => ?_⟩
  rw [hsu_eq] at hes
  have hinv := option_foldlM_sound inv (c2SuStepFn C.ops frobSU ζ hMatQ) hstep_sound (List.range M.a₀) 0 [] es
    ⟨rfl, fun i => absurd i.2 (Nat.not_lt_zero _)⟩ hes
  rw [zero_add, List.length_range] at hinv; exact hinv

end UnitaryBasis

end BasisS0

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

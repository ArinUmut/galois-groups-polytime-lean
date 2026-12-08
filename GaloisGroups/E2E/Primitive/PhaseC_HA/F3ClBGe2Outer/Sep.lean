import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.SepCocycle

/-!
# `F3.cl b ≥ 2` Coset Separation, `AffineOuterSpec`, and Outer Completeness (`PhaseC_HA/F3ClBGe2Outer/Sep.lean`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section

section SepMain

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

/-! ### Section 3: `c2_coset_sep`, `AffineOuterSpec`, and Completeness of `extraOpt` + `findFThetaU_P` -/

private lemma c2_mem_S0_of_X {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (g : Perm (Fin f.natDegree))
    (Lg : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ))
    (hg_A0 : g ∈ C.A₀)
    (hg_tmul :
      letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA
      letI := C.instAG_B; letI := C.instMod_qB
      ∀ (u : C.A) (w : C.B),
        (C.ι.toEquiv.permCongr (C.φ.permCongr g)) (u ⊗ₜ[GaloisField M.p M.f₀] w) =
          C.eA.symm (Lg (C.eA u)) ⊗ₜ[GaloisField M.p M.f₀] w)
    (hLg_X :
      letI := C.instAG_A; letI := C.instMod_QA
      Lg.toEquiv ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom) :
    g ∈ C.S₀ := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀
  let V := Fin M.a₀ → GaloisField M.p M.dQ
  obtain ⟨xA, hxA, hxA_eq⟩ := hLg_X
  let Ls := (C.ψ ⟨xA, hxA⟩ : Perm (TensorProduct K_q C.A C.B))
  have hLs_mem : Ls ∈ C.Xtilde := (C.ψ ⟨xA, hxA⟩).2
  have hs0_A0 := C.s0_le_a0 ⟨Ls, hLs_mem, rfl⟩
  have hs_eq : ∀ t : TensorProduct K_q C.A C.B,
      (C.ι.toEquiv.permCongr (C.φ.permCongr ((C.φ.trans C.ι.toEquiv).symm.permCongrHom.toMonoidHom Ls))) t =
        Ls t := fun t => by
    change C.ι (C.φ ((C.φ.trans C.ι.toEquiv).symm (Ls ((C.φ.trans C.ι.toEquiv) (C.φ.symm (C.ι.symm t)))))) = Ls t
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply,
      AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Equiv.apply_symm_apply]
    change C.ι (C.ι.symm (Ls (C.ι (C.ι.symm t)))) = Ls t
    rw [C.ι.apply_symm_apply, C.ι.apply_symm_apply]
  have hLs_add : ∀ t₁ t₂ : TensorProduct K_q C.A C.B, Ls (t₁ + t₂) = Ls t₁ + Ls t₂ := fun t₁ t₂ => by
    have h0 := hs0_A0.2.1 t₁ t₂
    rwa [hs_eq (t₁ + t₂), hs_eq t₁, hs_eq t₂] at h0
  have hten : ∀ t : TensorProduct K_q C.A C.B,
      (C.ι.toEquiv.permCongr (C.φ.permCongr g)) t = Ls t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      rw [hg_tmul u w, C.hψ_tmul ⟨xA, hxA⟩ u w]
      congr 1; apply C.eA.injective
      have h1 := congrArg (fun f : Perm V => f (C.eA u)) hxA_eq
      change C.eA (xA (C.eA.symm (C.eA u))) = Lg (C.eA u) at h1
      rw [C.eA.symm_apply_apply] at h1
      rw [C.eA.apply_symm_apply]
      exact h1.symm
    | add t₁ t₂ ih₁ ih₂ =>
      rw [hg_A0.2.1, hLs_add, ih₁, ih₂]
  have hg_eq : g = (C.φ.trans C.ι.toEquiv).symm.permCongr Ls := by
    refine Equiv.ext fun z => C.φ.injective (C.ι.injective ?_)
    have h_lhs : C.ι (C.φ (g z)) = (C.ι.toEquiv.permCongr (C.φ.permCongr g)) (C.ι (C.φ z)) := by
      simp [Equiv.permCongr_apply]
    have h_rhs : C.ι (C.φ (((C.φ.trans C.ι.toEquiv).symm.permCongr Ls) z)) = Ls (C.ι (C.φ z)) := by
      simp [Equiv.permCongr_apply]
    rw [h_lhs, h_rhs, hten]
  exact hg_eq ▸ ⟨Ls, hLs_mem, rfl⟩

set_option maxHeartbeats 600000 in
lemma c2_coset_sep {O : GOracle} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hLit : PrimitiveLiterature) (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (ws : List (ℤ × (Fin 3 → Fin f.natDegree)))
    (hws_sep : ∀ p ∈ c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ,
      slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws p.2))
    (E_spin : List (SLP f.natDegree))
    (c₁ c₂ : Perm (Fin f.natDegree)) (hc1 : c₁ ∈ C.A₀) (hc2 : c₂ ∈ C.A₀) (hdiff : c₂⁻¹ * c₁ ∉ C.S₀)
    (hSpin_orth : M.polar.xType = .orth → ∃ gSO ∈ C.A₀, gSO ∉ C.S₀ ∧
      ∃ Qmat Qform e₀ w₀ he0 hw0, M.polar.omegaQ = some Qmat ∧
        (QuadraticMap.polarBilin Qform).Nondegenerate ∧
        (∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
        Qform e₀ = 1 ∧ ¬ IsSquare (Qform w₀) ∧
        (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
         letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
         ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
           C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) ∧
        ∃ dS ∈ E_spin, (∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑s) = dS.eval x) ∧
          (∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑gSO) = -dS.eval x) ∧
          dS.eval (fun k => (ℓ (c₂ k) : ℂ)) ≠ 0)
    (u₀ : ℕ) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ (M.p ^ M.dQ - 1))
    (hu₀ : ((c2ProjLinesPV C.eT M C.ops ζ).map (lineEvalFactor (fun k => (ℓ (c₂ k) : ℂ)) u₀ ξ)).prod ≠ 0) :
    ∃ Q ∈ (c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ).map
        (fun p => comboMultilinearSLP f.natDegree 3 ws p.1) ++ E_spin ++
        (fThetaCycSLPP f.natDegree (M.p ^ M.dQ - 1) (c2ProjLinesPV C.eT M C.ops ζ) u₀).run O,
      slpVal ℓ (Q.relabel ⇑c₁) ≠ slpVal ℓ (Q.relabel ⇑c₂) := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let Q := M.p ^ M.dQ; let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  let V := Fin M.a₀ → K_Q
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let normVecsB := allNormVecsListQ C.ops subElems M.b
  let nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  let pairs := c2OuterSepPairs C.eT M C.ops subElems ζ
  let E_mult := pairs.map fun p => comboMultilinearSLP f.natDegree 3 ws p.1
  let Fu := (fThetaCycSLPP f.natDegree (Q - 1) (c2ProjLinesPV C.eT M C.ops ζ) u₀).run O
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  obtain ⟨_, hfam_nd, _, hfam_mem⟩ := c2OuterFam_bounds C (ζ := ζ)
  have hnd_nzA : nzA.Nodup := (allVecsListQ_nodup (List.nodup_finRange Q) M.a₀).filter _
  have hb2 : 2 ≤ M.b := M.hb
  have ha14 : 14 ≤ M.a₀ := C.hV.2.2.2.2.1
  have hnorm_ge2 : ∀ w ∈ normVecsB, ∃ w' ∈ normVecsB, w ≠ w' := fun w hw => by
    let w0 := stdBasisVecQ C.ops M.b ⟨0, by omega⟩
    let w1 := stdBasisVecQ C.ops M.b ⟨1, by omega⟩
    have hw0 : w0 ∈ normVecsB := (c2_normVecs_mem_iff C h1_sub h0_sub w0).2
      ⟨⟨0, by omega⟩, fun j hj => absurd hj (Nat.not_lt_zero j.1), by simp [w0, stdBasisVecQ], fun _ => by
        dsimp only [w0, stdBasisVecQ]; split_ifs <;> assumption⟩
    have hw1 : w1 ∈ normVecsB := (c2_normVecs_mem_iff C h1_sub h0_sub w1).2
      ⟨⟨1, by omega⟩, fun j hj => by
        dsimp only [w1, stdBasisVecQ]
        rw [ite_eq_right (fun h => absurd (beq_iff_eq.1 h) (Fin.ne_of_lt hj))],
        by simp [w1, stdBasisVecQ], fun _ => by dsimp only [w1, stdBasisVecQ]; split_ifs <;> assumption⟩
    have h01_fin : (⟨0, by omega⟩ : Fin M.b) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hw01 : w0 ≠ w1 := fun h => C.h01.symm
      (by simpa [w0, w1, stdBasisVecQ, beq_false_of_ne h01_fin] using congrFun h ⟨0, by omega⟩)
    by_cases h : w = w0
    · exact ⟨w1, hw1, h ▸ hw01⟩
    · exact ⟨w0, hw0, h⟩
  by_contra hall_eq; push Not at hall_eq
  have hEm_eq : ∀ p ∈ pairs, slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws p.1).relabel ⇑c₁) =
      slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws p.1).relabel ⇑c₂) := fun p hp =>
    hall_eq _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)))
  have hc1_A0 : c₁ ∈ C.A₀ := hc1
  have hc2_A0 : c₂ ∈ C.A₀ := hc2
  rcases hc1 with ⟨hc1_src, _, σ₁, σB₁, gA₁, gB₁, hσAB1, ha1, hsm1, hb1, hbs1, ht1, hxG1⟩
  rcases hc2 with ⟨hc2_src, _, σ₂, σB₂, gA₂, gB₂, hσAB2, ha2, hsm2, hb2', hbs2, ht2, hxG2⟩
  let fA₁ : Perm V := C.eA.toEquiv.permCongr gA₁; let fB₁ : Perm (Fin M.b → K_q) := C.eB.toEquiv.permCongr gB₁
  let fA₂ : Perm V := C.eA.toEquiv.permCongr gA₂; let fB₂ : Perm (Fin M.b → K_q) := C.eB.toEquiv.permCongr gB₂
  have hfA1_add : ∀ u₁ u₂, fA₁ (u₁ + u₂) = fA₁ u₁ + fA₁ u₂ := fun _ _ => by simp [fA₁, Equiv.permCongr_apply, ha1]
  have hfA2_add : ∀ u₁ u₂, fA₂ (u₁ + u₂) = fA₂ u₁ + fA₂ u₂ := fun _ _ => by simp [fA₂, Equiv.permCongr_apply, ha2]
  have hfA1_smul : ∀ c u, fA₁ (c • u) = σ₁ c • fA₁ u := fun _ _ => by simp [fA₁, Equiv.permCongr_apply, hsm1]
  have hfA2_smul : ∀ c u, fA₂ (c • u) = σ₂ c • fA₂ u := fun _ _ => by simp [fA₂, Equiv.permCongr_apply, hsm2]
  have hfB1_add : ∀ w₁ w₂, fB₁ (w₁ + w₂) = fB₁ w₁ + fB₁ w₂ := fun _ _ => by simp [fB₁, Equiv.permCongr_apply, hb1]
  have hfB2_add : ∀ w₁ w₂, fB₂ (w₁ + w₂) = fB₂ w₁ + fB₂ w₂ := fun _ _ => by simp [fB₂, Equiv.permCongr_apply, hb2']
  have hfB1_smul : ∀ (c : K_q) w, fB₁ (c • w) = σB₁ c • fB₁ w := fun _ _ => by simp [fB₁, Equiv.permCongr_apply, hbs1]
  have hfB2_smul : ∀ (c : K_q) w, fB₂ (c • w) = σB₂ c • fB₂ w := fun _ _ => by simp [fB₂, Equiv.permCongr_apply, hbs2]
  -- Step 1: `slicePairs` forces `∀ wB ≠ 0, ∃ μ : K_qˣ, fB₁ wB = μ • fB₂ wB`
  have hwB_collin : ∀ (wB : Fin M.b → K_q), wB ≠ 0 → ∃ μ : K_qˣ, fB₁ wB = (μ : K_q) • fB₂ wB := by
    intro wB hwB
    obtain ⟨w, w'B, k_w, hw_mem, hw_eq, hwB_eq, hw'B_ne⟩ := c2_normVecsB_repr C wB hwB
    have hfw1_ne : fB₁ w'B ≠ 0 := fun h => hw'B_ne (fB₁.injective (h.trans (c2_map_zero_of_add hfB1_add).symm))
    have hfw2_ne : fB₂ w'B ≠ 0 := fun h => hw'B_ne (fB₂.injective (h.trans (c2_map_zero_of_add hfB2_add).symm))
    obtain ⟨w₁', wB₁', k₁, hw1_mem, hw1_eq, hfw1_eq, _⟩ := c2_normVecsB_repr C (fB₁ w'B) hfw1_ne
    obtain ⟨w₂', wB₂', k₂, hw2_mem, hw2_eq, hfw2_eq, _⟩ := c2_normVecsB_repr C (fB₂ w'B) hfw2_ne
    have hw_eq12 : w₁' = w₂' := by
      by_contra hne_w
      obtain ⟨w_oth, hw_oth, hw_ne_oth⟩ := hnorm_ge2 w hw_mem
      have hp_mem : (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i))],
          nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w_oth m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w_oth m) (u i))]) ∈ pairs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw_mem,
          List.mem_filterMap.2 ⟨w_oth, hw_oth, by
            dsimp only [C2Ctx.src0, nzA]
            rw [ite_eq_right (fun h => hw_ne_oth (beq_iff_eq.1 h))]⟩⟩))
      have hp_12 : (_, _) ∈ pairs := List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨w₁', hw1_mem,
        List.mem_filterMap.2 ⟨w₂', hw2_mem, by
          rw [ite_eq_right (fun h => hne_w (beq_iff_eq.1 h))]⟩⟩))
      have hnd0 := hfam_nd _ (hfam_mem _ hp_mem).1
      have hnd1 := hfam_nd _ (hfam_mem _ hp_12).1
      have hnd2 := hfam_nd _ (hfam_mem _ hp_12).2
      have hbij_fn : ∀ (c : Perm (Fin f.natDegree)) (hc : c ∈ C.A₀) (σc : K_Q ≃+* K_Q) (σBc : K_q ≃+* K_q)
          (gAc : Perm C.A) (gBc : Perm C.B)
          (hc_tmul : ∀ u w'', (C.ι.toEquiv.permCongr (C.φ.permCongr c)) (u ⊗ₜ w'') = gAc u ⊗ₜ gBc w'')
          (w'' : Fin M.b → Fin Q) (hw''_mem : w'' ∈ normVecsB), True := fun _ _ _ _ _ _ _ _ _ => trivial
      have hmap_sl : ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ C.A₀) (w' : Fin M.b → Fin Q) (hw' : w' ∈ normVecsB)
          (wB' : Fin M.b → K_q) (hwB' : ∀ m, C.ρ (w' m) = @algebraMap _ _ _ _ C.alg (wB' m))
          (k_g : K_qˣ) (fA_g : Perm V) (hfA_g_add : ∀ u₁ u₂, fA_g (u₁ + u₂) = fA_g u₁ + fA_g u₂)
          (hg_act : ∀ u, g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
            c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k_g⁻¹ * fA_g (vecOf C.ρ u) i))),
          ∀ t, t ∈ (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
              c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i))]) ↔
            (fun j => g (t j)) ∈ (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
              c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i))]) := by
        intro g hg w' hw' wB' hwB' k_g fA_g hfA_g_add hg_act t
        let hkQ : K_Qˣ := Units.map (algebraMap K_q K_Q).toMonoidHom k_g⁻¹
        let actA : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
          { toFun := fun u i => C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) i)
            invFun := fun u i => C.ρ.symm (fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) i)
            left_inv := fun u => funext fun i => by
              dsimp only
              have hvec : vecOf C.ρ (fun j => C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) j)) =
                  (hkQ : K_Q) • fA_g (vecOf C.ρ u) := by
                ext j; simp [vecOf]; rfl
              rw [hvec, ← Units.smul_def, smul_smul, inv_mul_cancel, one_smul, Equiv.symm_apply_apply]
              exact C.ρ.symm_apply_apply (u i)
            right_inv := fun u => funext fun i => by
              dsimp only
              have hvec : vecOf C.ρ (fun j => C.ρ.symm (fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) j)) =
                  fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) := funext fun j => by simp [vecOf]
              rw [hvec, Equiv.apply_symm_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul,
                Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ hkQ.ne_zero]
              exact C.ρ.symm_apply_apply (u i) }
        have hact_nz : ∀ u, u ∈ nzA ↔ actA u ∈ nzA := fun u => by
          have hf0 := c2_map_zero_of_add hfA_g_add
          simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
            List.any_eq_true, bne_iff_ne]
          constructor
          · rintro ⟨i, hi⟩
            have hu : vecOf C.ρ u ≠ 0 := fun h => hi (C.ρ.injective (by simpa [vecOf, C.hT.1] using congrFun h i))
            have hfu : fA_g (vecOf C.ρ u) ≠ 0 := fun h => hu (fA_g.injective (h.trans hf0.symm))
            obtain ⟨j, hj⟩ := Function.ne_iff.1 hfu
            exact ⟨j, fun h => mul_ne_zero hkQ.ne_zero hj (by simpa [actA, C.hT.1] using congrArg C.ρ h)⟩
          · rintro ⟨j, hj⟩
            have hfu : fA_g (vecOf C.ρ u) ≠ 0 := fun h => hj (C.ρ.injective (by
              change C.ρ (C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) j)) = C.ρ C.ops.zero
              rw [C.ρ.apply_symm_apply, h, Pi.zero_apply, mul_zero, C.hT.1]))
            have hu : vecOf C.ρ u ≠ 0 := fun h => hfu (by rw [h, hf0])
            obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
            exact ⟨i, fun h => hi (by simpa [vecOf, C.hT.1] using congrArg C.ρ h)⟩
        have hkQ_eq : (hkQ : K_Q) = @algebraMap _ _ _ _ C.alg k_g⁻¹ := by
          dsimp [hkQ]; rw [Units.val_inv_eq_inv_val]
        constructor
        · rintro ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
          refine List.mem_map.2 ⟨actA u, (hact_nz u).1 hu, funext fun j => ?_⟩
          fin_cases j
          · simp [hg.1]
          · dsimp; rw [hg_act u]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
          · dsimp; rw [hg_act u]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
        · rintro ht; obtain ⟨u', hu', hu'_eq⟩ := List.mem_map.1 ht
          obtain ⟨u, rfl⟩ := actA.surjective u'
          refine List.mem_map.2 ⟨u, (hact_nz u).2 hu', funext fun j => ?_⟩
          apply g.injective; have hj := congrFun hu'_eq j
          fin_cases j
          · dsimp at hj ⊢; rw [hg.1]; exact hj
          · dsimp at hj ⊢; rw [hg_act u, ← hj]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
          · dsimp at hj ⊢; rw [hg_act u, ← hj]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
      have hc1_act : ∀ u, c₁ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w₁' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k₁⁻¹ * fA₁ (vecOf C.ρ u) i)) := fun u => by
        apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
        have h1 : C.ι (M.vecIdx (c₁ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) =
            (C.ι.toEquiv.permCongr (C.φ.permCongr c₁)) (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) := by
          simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
        rw [h1, c2_ofA_tmul C w'B hw_eq u, ht1]
        have heA : gA₁ (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA₁ (vecOf C.ρ u)) := by simp [fA₁, Equiv.permCongr_apply]
        have heB : gB₁ (C.eB.symm w'B) = C.eB.symm (fB₁ w'B) := by simp [fB₁, Equiv.permCongr_apply]
        have htmul1 : C.eA.symm (fA₁ (vecOf C.ρ u)) ⊗ₜ[K_q] (((k₁⁻¹ : K_qˣ) : K_q) • C.eB.symm wB₁') =
            (((k₁⁻¹ : K_qˣ) : K_q) • C.eA.symm (fA₁ (vecOf C.ρ u))) ⊗ₜ[K_q] C.eB.symm wB₁' := by
          simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        rw [heA, heB, hfw1_eq, Units.smul_def, C.eB.symm.map_smul, htmul1,
          ← algebraMap_smul K_Q ((k₁⁻¹ : K_qˣ) : K_q) (C.eA.symm (fA₁ (vecOf C.ρ u))),
          ← C.eA.symm.map_smul, c2_ofA_tmul C wB₁' hw1_eq]
        refine congrArg (· ⊗ₜ[K_q] C.eB.symm wB₁') (congrArg C.eA.symm (funext fun i => ?_))
        simp only [vecOf, C.ρ.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]; rfl
      have hc2_act : ∀ u, c₂ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w₂' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ (vecOf C.ρ u) i)) := fun u => by
        apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
        have h1 : C.ι (M.vecIdx (c₂ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) =
            (C.ι.toEquiv.permCongr (C.φ.permCongr c₂)) (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) := by
          simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
        rw [h1, c2_ofA_tmul C w'B hw_eq u, ht2]
        have heA : gA₂ (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA₂ (vecOf C.ρ u)) := by simp [fA₂, Equiv.permCongr_apply]
        have heB : gB₂ (C.eB.symm w'B) = C.eB.symm (fB₂ w'B) := by simp [fB₂, Equiv.permCongr_apply]
        have htmul2 : C.eA.symm (fA₂ (vecOf C.ρ u)) ⊗ₜ[K_q] (((k₂⁻¹ : K_qˣ) : K_q) • C.eB.symm wB₂') =
            (((k₂⁻¹ : K_qˣ) : K_q) • C.eA.symm (fA₂ (vecOf C.ρ u))) ⊗ₜ[K_q] C.eB.symm wB₂' := by
          simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
        rw [heA, heB, hfw2_eq, Units.smul_def, C.eB.symm.map_smul, htmul2,
          ← algebraMap_smul K_Q ((k₂⁻¹ : K_qˣ) : K_q) (C.eA.symm (fA₂ (vecOf C.ρ u))),
          ← C.eA.symm.map_smul, c2_ofA_tmul C wB₂' hw2_eq]
        refine congrArg (· ⊗ₜ[K_q] C.eB.symm wB₂') (congrArg C.eA.symm (funext fun i => ?_))
        simp only [vecOf, C.ρ.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]; rfl
      have hv1 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i))])).relabel ⇑c₁) =
          slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁' m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₁' m) (u i))])) := by
        simp only [slpVal, SLP.eval_relabel]
        exact eval_relabel_combo_of_bij ws hnd0 hnd1 c₁ (hmap_sl c₁ hc1_A0 w₁' hw1_mem wB₁' hw1_eq k₁ fA₁ hfA1_add hc1_act) _
      have hv2 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i))])).relabel ⇑c₂) =
          slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂' m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w₂' m) (u i))])) := by
        simp only [slpVal, SLP.eval_relabel]
        exact eval_relabel_combo_of_bij ws hnd0 hnd2 c₂ (hmap_sl c₂ hc2_A0 w₂' hw2_mem wB₂' hw2_eq k₂ fA₂ hfA2_add hc2_act) _
      exact hws_sep _ hp_12 (hv1.symm.trans ((hEm_eq _ hp_mem).trans hv2))
    subst hw_eq12
    have hwB12 : wB₁' = wB₂' := funext fun m =>
      RingHom.injective (@algebraMap K_q K_Q _ _ C.alg) (by rw [← hw1_eq, ← hw2_eq])
    subst hwB12
    have hsm1' : fB₁ ((k_w⁻¹ : K_qˣ) • w'B) = (σB₁ (k_w⁻¹ : K_qˣ) * (k₁⁻¹ : K_qˣ)) • wB₁' := by
      rw [Units.smul_def, hfB1_smul, hfw1_eq, Units.smul_def, smul_smul]
    have hsm2' : fB₂ ((k_w⁻¹ : K_qˣ) • w'B) = (σB₂ (k_w⁻¹ : K_qˣ) * (k₂⁻¹ : K_qˣ)) • wB₁' := by
      rw [Units.smul_def, hfB2_smul, hfw2_eq, Units.smul_def, smul_smul]
    have h1n : σB₁ (k_w⁻¹ : K_qˣ) * (k₁⁻¹ : K_qˣ) ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero σB₁).2 k_w⁻¹.ne_zero) k₁⁻¹.ne_zero
    have h2n : σB₂ (k_w⁻¹ : K_qˣ) * (k₂⁻¹ : K_qˣ) ≠ 0 :=
      mul_ne_zero ((_root_.map_ne_zero σB₂).2 k_w⁻¹.ne_zero) k₂⁻¹.ne_zero
    let μ := Units.mk0 ((σB₁ (k_w⁻¹ : K_qˣ) * (k₁⁻¹ : K_qˣ)) * (σB₂ (k_w⁻¹ : K_qˣ) * (k₂⁻¹ : K_qˣ))⁻¹)
      (mul_ne_zero h1n (inv_ne_zero h2n))
    refine ⟨μ, ?_⟩
    rw [hwB_eq, ← Units.smul_def, hsm1', hsm2', Units.smul_def, smul_smul]
    congr 1; dsimp only [μ]; rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ h2n, mul_one]
  -- Extract uniform λ₀ : K_qˣ with `∀ w, fB₁ w = λ₀ • fB₂ w`
  have hB_scale : ∃ lam₀ : K_qˣ, ∀ w : Fin M.b → K_q, fB₁ w = (lam₀ : K_q) • fB₂ w := by
    let e : Fin M.b → (Fin M.b → K_q) := fun m => Pi.single m 1
    have he_ne : ∀ m, e m ≠ 0 := fun m h => (one_ne_zero : (1 : K_q) ≠ 0) (by simpa [e] using congrFun h m)
    obtain ⟨μ0, hμ0⟩ := hwB_collin (e ⟨0, by omega⟩) (he_ne ⟨0, by omega⟩)
    have hμ_all : ∀ m : Fin M.b, fB₁ (e m) = (μ0 : K_q) • fB₂ (e m) := fun m => by
      by_cases hm0 : m = ⟨0, by omega⟩
      · subst hm0; exact hμ0
      · obtain ⟨μm, hμm⟩ := hwB_collin (e m) (he_ne m)
        have hsum_ne : e ⟨0, by omega⟩ + e m ≠ 0 := fun h => (one_ne_zero : (1 : K_q) ≠ 0) (by
          have := congrFun h ⟨0, by omega⟩
          simp [e, Ne.symm hm0] at this)
        obtain ⟨ν, hν⟩ := hwB_collin (e ⟨0, by omega⟩ + e m) hsum_ne
        have heq_sum : ((μ0 : K_q) - ν) • fB₂ (e ⟨0, by omega⟩) + ((μm : K_q) - ν) • fB₂ (e m) = 0 := by
          have h1 : fB₁ (e ⟨0, by omega⟩ + e m) = fB₁ (e ⟨0, by omega⟩) + fB₁ (e m) := hfB1_add _ _
          have h2 : fB₂ (e ⟨0, by omega⟩ + e m) = fB₂ (e ⟨0, by omega⟩) + fB₂ (e m) := hfB2_add _ _
          rw [h1, h2, hμ0, hμm, smul_add] at hν
          have h3 : ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) + (μm : K_q) • fB₂ (e m)) -
              ((ν : K_q) • fB₂ (e ⟨0, by omega⟩) + (ν : K_q) • fB₂ (e m)) = 0 := sub_eq_zero.2 hν
          rw [sub_smul, sub_smul, show ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) - (ν : K_q) • fB₂ (e ⟨0, by omega⟩)) +
              ((μm : K_q) • fB₂ (e m) - (ν : K_q) • fB₂ (e m)) =
              ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) + (μm : K_q) • fB₂ (e m)) -
              ((ν : K_q) • fB₂ (e ⟨0, by omega⟩) + (ν : K_q) • fB₂ (e m)) by abel]
          exact h3
        have hpre : fB₂ (σB₂.symm ((μ0 : K_q) - ν) • e ⟨0, by omega⟩ + σB₂.symm ((μm : K_q) - ν) • e m) = 0 := by
          rw [hfB2_add, hfB2_smul, hfB2_smul, σB₂.apply_symm_apply, σB₂.apply_symm_apply]; exact heq_sum
        have hin := fB₂.injective (hpre.trans (c2_map_zero_of_add hfB2_add).symm)
        have hm_zero := congrFun hin m
        simp [e, hm0] at hm_zero
        have h0_zero := congrFun hin ⟨0, by omega⟩
        simp [e, Ne.symm hm0] at h0_zero
        have hμm_eq : (μm : K_q) = μ0 :=
          σB₂.symm.injective ((sub_eq_zero.1 hm_zero).trans (sub_eq_zero.1 h0_zero).symm)
        rw [hμm, hμm_eq]
    have hσB_eq : σB₁ = σB₂ := RingEquiv.ext fun c => by
      by_cases hc0 : c = 0
      · rw [hc0, map_zero, map_zero]
      · have hsum_ne : e ⟨0, by omega⟩ + c • e ⟨1, by omega⟩ ≠ 0 := fun h => (one_ne_zero : (1 : K_q) ≠ 0) (by
          have := congrFun h ⟨0, by omega⟩; simp [e] at this)
        obtain ⟨ν, hν⟩ := hwB_collin (e ⟨0, by omega⟩ + c • e ⟨1, by omega⟩) hsum_ne
        have heq_c : ((μ0 : K_q) - ν) • fB₂ (e ⟨0, by omega⟩) +
            ((μ0 : K_q) * σB₁ c - (ν : K_q) * σB₂ c) • fB₂ (e ⟨1, by omega⟩) = 0 := by
          rw [hfB1_add, hfB1_smul, hfB2_add, hfB2_smul, hμ0, hμ_all ⟨1, by omega⟩, smul_add, smul_smul,
            smul_smul, mul_comm (σB₁ c) (μ0 : K_q)] at hν
          have h3 : ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) + ((μ0 : K_q) * σB₁ c) • fB₂ (e ⟨1, by omega⟩)) -
              ((ν : K_q) • fB₂ (e ⟨0, by omega⟩) + ((ν : K_q) * σB₂ c) • fB₂ (e ⟨1, by omega⟩)) = 0 :=
            sub_eq_zero.2 hν
          rw [sub_smul, sub_smul, show ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) - (ν : K_q) • fB₂ (e ⟨0, by omega⟩)) +
              (((μ0 : K_q) * σB₁ c) • fB₂ (e ⟨1, by omega⟩) - ((ν : K_q) * σB₂ c) • fB₂ (e ⟨1, by omega⟩)) =
              ((μ0 : K_q) • fB₂ (e ⟨0, by omega⟩) + ((μ0 : K_q) * σB₁ c) • fB₂ (e ⟨1, by omega⟩)) -
              ((ν : K_q) • fB₂ (e ⟨0, by omega⟩) + ((ν : K_q) * σB₂ c) • fB₂ (e ⟨1, by omega⟩)) by abel]
          exact h3
        have hpre : fB₂ (σB₂.symm ((μ0 : K_q) - ν) • e ⟨0, by omega⟩ +
            σB₂.symm ((μ0 : K_q) * σB₁ c - (ν : K_q) * σB₂ c) • e ⟨1, by omega⟩) = 0 := by
          rw [hfB2_add, hfB2_smul, hfB2_smul, σB₂.apply_symm_apply, σB₂.apply_symm_apply]; exact heq_c
        have hin := fB₂.injective (hpre.trans (c2_map_zero_of_add hfB2_add).symm)
        have h0_z : (μ0 : K_q) - ν = 0 := by
          have := congrFun hin ⟨0, by omega⟩
          simp [e] at this; simpa using congrArg σB₂ this
        have h1_z : (μ0 : K_q) * σB₁ c - (ν : K_q) * σB₂ c = 0 := by
          have := congrFun hin ⟨1, by omega⟩
          simp [e] at this; simpa using congrArg σB₂ this
        have hμν : (μ0 : K_q) = ν := sub_eq_zero.1 h0_z
        rw [← hμν] at h1_z
        exact mul_left_cancel₀ μ0.ne_zero (sub_eq_zero.1 h1_z)
    refine ⟨μ0, fun w => ?_⟩
    have hw_sum : w = ∑ m : Fin M.b, w m • e m := funext fun j => by
      simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hadd_sum1 : ∀ (s : Finset (Fin M.b)) (g : Fin M.b → (Fin M.b → K_q)),
        fB₁ (∑ m ∈ s, g m) = ∑ m ∈ s, fB₁ (g m) := fun s g => by
      induction s using Finset.induction with
      | empty => simp [c2_map_zero_of_add hfB1_add]
      | insert a s ha ih => simp [Finset.sum_insert ha, hfB1_add, ih]
    have hadd_sum2 : ∀ (s : Finset (Fin M.b)) (g : Fin M.b → (Fin M.b → K_q)),
        fB₂ (∑ m ∈ s, g m) = ∑ m ∈ s, fB₂ (g m) := fun s g => by
      induction s using Finset.induction with
      | empty => simp [c2_map_zero_of_add hfB2_add]
      | insert a s ha ih => simp [Finset.sum_insert ha, hfB2_add, ih]
    conv_lhs => rw [hw_sum, hadd_sum1]
    conv_rhs => rw [hw_sum, hadd_sum2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hfB1_smul, hfB2_smul, hσB_eq, hμ_all m, smul_comm]
  obtain ⟨lam₀, hlam₀⟩ := hB_scale
  -- Step 2: `frobPairs` forces `σ₁ = σ₂` (via `w0` -> `w'`)
  let w0 := stdBasisVecQ C.ops M.b ⟨0, by omega⟩
  let w0B : Fin M.b → K_q := Pi.single ⟨0, by omega⟩ 1
  have hw0_eq : ∀ m, C.ρ (w0 m) = @algebraMap _ _ _ _ C.alg (w0B m) := fun m => by
    dsimp only [w0, w0B, stdBasisVecQ]
    split_ifs with hm
    · have hm' : m = ⟨0, by omega⟩ := beq_iff_eq.1 hm
      subst hm'; simp [C.hT.2.1]
    · have hm' : m ≠ ⟨0, by omega⟩ := fun h => hm (beq_iff_eq.2 h)
      simp [hm', C.hT.1]
  have hw0_mem : w0 ∈ normVecsB := (c2_normVecs_mem_iff C h1_sub h0_sub w0).2
    ⟨⟨0, by omega⟩, fun j hj => absurd hj (Nat.not_lt_zero j.1), by simp [w0, stdBasisVecQ], fun _ => by
      dsimp only [w0, stdBasisVecQ]; split_ifs <;> assumption⟩
  have hw0B_ne : w0B ≠ 0 := fun h => (one_ne_zero : (1 : K_q) ≠ 0) (by simpa [w0B] using congrFun h ⟨0, by omega⟩)
  have hfw02_ne : fB₂ w0B ≠ 0 := fun h => hw0B_ne (fB₂.injective (h.trans (c2_map_zero_of_add hfB2_add).symm))
  obtain ⟨w', w'B, k₂, hw'_mem, hw'_eq, hfw02_eq, hw'B_ne⟩ := c2_normVecsB_repr C (fB₂ w0B) hfw02_ne
  let k₁ : K_qˣ := lam₀⁻¹ * k₂
  have hfw01_eq : fB₁ w0B = (k₁⁻¹ : K_qˣ) • w'B := by
    rw [hlam₀ w0B, hfw02_eq, Units.smul_def, Units.smul_def, smul_smul]
    congr 1; simp [k₁, mul_comm]
  obtain ⟨r₁, hr1, hr1_eq⟩ := ringAut_eq_sigmaP_pow C.hdQ1 σ₁
  obtain ⟨r₂, hr2, hr2_eq⟩ := ringAut_eq_sigmaP_pow C.hdQ1 σ₂
  have hr_eq : r₁ = r₂ := by
    by_contra hne_r
    have hdQ2 : 2 ≤ M.dQ := by omega
    let c₀ := C.ops.pow ζ (M.p ^ 0)
    have hne_lt : ∀ a b, a < b → b < M.dQ → C.ops.pow ζ (M.p ^ a) ≠ C.ops.pow ζ (M.p ^ b) := fun a b hab hbQ h => by
      have h1 := congrArg C.ρ h
      rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1] at h1
      have hpow_lt : M.p ^ a < M.p ^ b := Nat.pow_lt_pow_right (Fact.out : M.p.Prime).one_lt hab
      have h1' : Units.mk0 (C.ρ ζ) hζ0 ^ (M.p ^ b - M.p ^ a) = 1 := Units.ext <| by
        rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        exact mul_left_cancel₀ (pow_ne_zero _ hζ0)
          (by rw [← pow_add, Nat.add_sub_cancel' hpow_lt.le, mul_one, h1])
      have hdvd := primGen_dvd_of_pow_eq_one C.hdQ1 rfl hζ0 hζ h1'
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hpow_lt) hdvd
      have hltQ : M.p ^ b < M.p ^ M.dQ := Nat.pow_lt_pow_right (Fact.out : M.p.Prime).one_lt hbQ
      have h1pos : 1 ≤ M.p ^ a := Nat.pow_pos (Fact.out : M.p.Prime).pos
      omega
    have hpow_ne : C.ops.pow ζ (M.p ^ r₁) ≠ C.ops.pow ζ (M.p ^ r₂) := by
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hlt
      · exact hne_lt r₁ r₂ hlt hr2
      · exact absurd rfl hne_r
      · exact (hne_lt r₂ r₁ hlt hr1).symm
    have h0ne1 : (0 : ℕ) ≠ 1 := by decide
    have hp0_mem : (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u i))],
        nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ (M.p ^ 1)) u i))]) ∈ pairs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨w0, hw0_mem,
        List.mem_flatMap.2 ⟨0, List.mem_range.2 (by omega), List.mem_filterMap.2 ⟨1, List.mem_range.2 hdQ2,
          by simp [C2Ctx.src0, nzA, Q]⟩⟩⟩))
    have hpr_mem : (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) u i))],
        nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₂)) u i))]) ∈ pairs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨w', hw'_mem,
        List.mem_flatMap.2 ⟨r₁, List.mem_range.2 hr1, List.mem_filterMap.2 ⟨r₂, List.mem_range.2 hr2,
          by simp [beq_false_of_ne hne_r, C2Ctx.src0, nzA, Q]⟩⟩⟩))
    have hnd0 := hfam_nd _ (hfam_mem _ hp0_mem).1
    have hnd1 := hfam_nd _ (hfam_mem _ hpr_mem).1
    have hnd2 := hfam_nd _ (hfam_mem _ hpr_mem).2
    have hbij_fr : ∀ (g : Perm (Fin f.natDegree)) (hg : g ∈ C.A₀) (σg : K_Q ≃+* K_Q) (rg : ℕ)
        (hσg : σg = sigmaP ^ rg) (k_g : K_qˣ) (fA_g : Perm V)
        (hfA_g_add : ∀ u₁ u₂, fA_g (u₁ + u₂) = fA_g u₁ + fA_g u₂)
        (hfA_g_smul : ∀ c u, fA_g (c • u) = σg c • fA_g u)
        (hg_act : ∀ u, g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)) =
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k_g⁻¹ * fA_g (vecOf C.ρ u) i))),
        ∀ t, t ∈ (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u i))]) ↔
          (fun j => g (t j)) ∈ (nzA.map fun u => ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
            c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (vScale C.ops (C.ops.pow ζ (M.p ^ rg)) u i))]) := by
      intro g hg σg rg hσg k_g fA_g hfA_g_add hfA_g_smul hg_act t
      let hkQ : K_Qˣ := Units.map (algebraMap K_q K_Q).toMonoidHom k_g⁻¹
      have hkQ_eq : (hkQ : K_Q) = @algebraMap _ _ _ _ C.alg k_g⁻¹ := by
        dsimp [hkQ]; rw [Units.val_inv_eq_inv_val]
      let actA : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
        { toFun := fun u i => C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) i)
          invFun := fun u i => C.ρ.symm (fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) i)
          left_inv := fun u => funext fun i => by
            dsimp only
            have hvec : vecOf C.ρ (fun j => C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) j)) =
                (hkQ : K_Q) • fA_g (vecOf C.ρ u) := by
              ext j; simp [vecOf]; rfl
            rw [hvec, ← Units.smul_def, smul_smul, inv_mul_cancel, one_smul, Equiv.symm_apply_apply]
            exact C.ρ.symm_apply_apply (u i)
          right_inv := fun u => funext fun i => by
            dsimp only
            have hvec : vecOf C.ρ (fun j => C.ρ.symm (fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) j)) =
                fA_g.symm ((hkQ⁻¹ : K_Qˣ) • vecOf C.ρ u) := funext fun j => by simp [vecOf]
            rw [hvec, Equiv.apply_symm_apply, Units.smul_def, Pi.smul_apply, smul_eq_mul,
              Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ hkQ.ne_zero]
            exact C.ρ.symm_apply_apply (u i) }
      have hact_nz : ∀ u, u ∈ nzA ↔ actA u ∈ nzA := fun u => by
        have hf0 := c2_map_zero_of_add hfA_g_add
        simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
          List.any_eq_true, bne_iff_ne]
        constructor
        · rintro ⟨i, hi⟩
          have hu : vecOf C.ρ u ≠ 0 := fun h => hi (C.ρ.injective (by simpa [vecOf, C.hT.1] using congrFun h i))
          have hfu : fA_g (vecOf C.ρ u) ≠ 0 := fun h => hu (fA_g.injective (h.trans hf0.symm))
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hfu
          exact ⟨j, fun h => mul_ne_zero hkQ.ne_zero hj (by simpa [actA, C.hT.1] using congrArg C.ρ h)⟩
        · rintro ⟨j, hj⟩
          have hfu : fA_g (vecOf C.ρ u) ≠ 0 := fun h => hj (C.ρ.injective (by
            change C.ρ (C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) j)) = C.ρ C.ops.zero
            rw [C.ρ.apply_symm_apply, h, Pi.zero_apply, mul_zero, C.hT.1]))
          have hu : vecOf C.ρ u ≠ 0 := fun h => hfu (by rw [h, hf0])
          obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
          exact ⟨i, fun h => hi (by simpa [vecOf, C.hT.1] using congrArg C.ρ h)⟩
      have hsc_act : ∀ u, actA (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u) =
          vScale C.ops (C.ops.pow ζ (M.p ^ rg)) (actA u) := fun u => by
        refine funext fun i => C.ρ.injective ?_
        have hvec : vecOf C.ρ (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u) = C.ρ ζ • vecOf C.ρ u := funext fun j => by
          simp [vScale, C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, vecOf]
        change C.ρ (C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u)) i)) =
          C.ρ (C.ops.mul (C.ops.pow ζ (M.p ^ rg)) (C.ρ.symm ((hkQ : K_Q) * fA_g (vecOf C.ρ u) i)))
        rw [C.ρ.apply_symm_apply, C.hT.2.2.2.2.1, C.ρ.apply_symm_apply,
          ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hvec, hfA_g_smul, hσg, sigmaP_pow_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hact_pt : ∀ v i, C.ρ.symm (@algebraMap _ _ _ _ C.alg k_g⁻¹ * fA_g (vecOf C.ρ v) i) = actA v i :=
        fun v i => by simp [actA, hkQ_eq]
      have hsc_act1 : ∀ u, actA (vScale C.ops (C.ops.pow ζ 1) u) =
          vScale C.ops (C.ops.pow ζ (M.p ^ rg)) (actA u) := fun u => by
        simpa only [pow_zero] using hsc_act u
      constructor
      · rintro ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        refine List.mem_map.2 ⟨actA u, (hact_nz u).1 hu, funext fun j => ?_⟩
        fin_cases j
        · simp [hg.1]
        · dsimp; rw [hg_act u]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
        · dsimp; rw [hg_act]; simp_rw [hact_pt]; rw [hsc_act1 u]
      · rintro ht; obtain ⟨u', hu', hu'_eq⟩ := List.mem_map.1 ht
        obtain ⟨u, rfl⟩ := actA.surjective u'
        refine List.mem_map.2 ⟨u, (hact_nz u).2 hu', funext fun j => ?_⟩
        apply g.injective; have hj := congrFun hu'_eq j
        fin_cases j
        · dsimp at hj ⊢; rw [hg.1]; exact hj
        · dsimp at hj ⊢; rw [hg_act u, ← hj]; simp only [actA, Equiv.coe_fn_mk, hkQ_eq]
        · dsimp at hj ⊢; rw [← hj, hg_act]; simp_rw [hact_pt]; rw [hsc_act1 u]
    have hc1_act : ∀ u, c₁ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k₁⁻¹ * fA₁ (vecOf C.ρ u) i)) := fun u => by
      apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
      have h1 : C.ι (M.vecIdx (c₁ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) =
          (C.ι.toEquiv.permCongr (C.φ.permCongr c₁)) (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) := by
        simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
      rw [h1, c2_ofA_tmul C w0B hw0_eq u, ht1]
      have heA : gA₁ (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA₁ (vecOf C.ρ u)) := by simp [fA₁, Equiv.permCongr_apply]
      have heB : gB₁ (C.eB.symm w0B) = C.eB.symm (fB₁ w0B) := by simp [fB₁, Equiv.permCongr_apply]
      have htmul1 : C.eA.symm (fA₁ (vecOf C.ρ u)) ⊗ₜ[K_q] (((k₁⁻¹ : K_qˣ) : K_q) • C.eB.symm w'B) =
          (((k₁⁻¹ : K_qˣ) : K_q) • C.eA.symm (fA₁ (vecOf C.ρ u))) ⊗ₜ[K_q] C.eB.symm w'B := by
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      rw [heA, heB, hfw01_eq, Units.smul_def, C.eB.symm.map_smul, htmul1,
        ← algebraMap_smul K_Q ((k₁⁻¹ : K_qˣ) : K_q) (C.eA.symm (fA₁ (vecOf C.ρ u))),
        ← C.eA.symm.map_smul, c2_ofA_tmul C w'B hw'_eq]
      refine congrArg (· ⊗ₜ[K_q] C.eB.symm w'B) (congrArg C.eA.symm (funext fun i => ?_))
      simp only [vecOf, C.ρ.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]; rfl
    have hc2_act : ∀ u, c₂ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (C.ρ.symm (@algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ (vecOf C.ρ u) i)) := fun u => by
      apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
      have h1 : C.ι (M.vecIdx (c₂ (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) =
          (C.ι.toEquiv.permCongr (C.φ.permCongr c₂)) (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) := by
        simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
      rw [h1, c2_ofA_tmul C w0B hw0_eq u, ht2]
      have heA : gA₂ (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA₂ (vecOf C.ρ u)) := by simp [fA₂, Equiv.permCongr_apply]
      have heB : gB₂ (C.eB.symm w0B) = C.eB.symm (fB₂ w0B) := by simp [fB₂, Equiv.permCongr_apply]
      have htmul2 : C.eA.symm (fA₂ (vecOf C.ρ u)) ⊗ₜ[K_q] (((k₂⁻¹ : K_qˣ) : K_q) • C.eB.symm w'B) =
          (((k₂⁻¹ : K_qˣ) : K_q) • C.eA.symm (fA₂ (vecOf C.ρ u))) ⊗ₜ[K_q] C.eB.symm w'B := by
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      rw [heA, heB, hfw02_eq, Units.smul_def, C.eB.symm.map_smul, htmul2,
        ← algebraMap_smul K_Q ((k₂⁻¹ : K_qˣ) : K_q) (C.eA.symm (fA₂ (vecOf C.ρ u))),
        ← C.eA.symm.map_smul, c2_ofA_tmul C w'B hw'_eq]
      refine congrArg (· ⊗ₜ[K_q] C.eB.symm w'B) (congrArg C.eA.symm (funext fun i => ?_))
      simp only [vecOf, C.ρ.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]; rfl
    have hv1 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u i))])).relabel ⇑c₁) =
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) u i))])) := by
      simp only [slpVal, SLP.eval_relabel]
      exact eval_relabel_combo_of_bij ws hnd0 hnd1 c₁ (hbij_fr c₁ hc1_A0 σ₁ r₁ hr1_eq k₁ fA₁ hfA1_add hfA1_smul hc1_act) _
    have hv2 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (vScale C.ops (C.ops.pow ζ (M.p ^ 0)) u i))])).relabel ⇑c₂) =
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws (nzA.map fun u => ![C.src0,
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₂)) u i))])) := by
      simp only [slpVal, SLP.eval_relabel]
      exact eval_relabel_combo_of_bij ws hnd0 hnd2 c₂ (hbij_fr c₂ hc2_A0 σ₂ r₂ hr2_eq k₂ fA₂ hfA2_add hfA2_smul hc2_act) _
    exact hws_sep _ hpr_mem (hv1.symm.trans ((hEm_eq _ hp0_mem).trans hv2))
  subst hr_eq
  have hσ_eq : σ₁ = σ₂ := hr1_eq.trans hr2_eq.symm
  subst hσ_eq
  -- Step 3: Now `h := c₂⁻¹ * c₁ ∈ C.A₀ \ C.S₀` acts on `ofV` by a `K_Q`-linear `L_h : V ≃ₗ[K_Q] V`!
  let k_rel : K_Q := @algebraMap _ K_Q _ _ C.alg lam₀
  have hk_rel0 : k_rel ≠ 0 := (_root_.map_ne_zero _).2 lam₀.ne_zero
  let k_rel' : K_Q := σ₁.symm k_rel
  have hk_rel'0 : k_rel' ≠ 0 := (_root_.map_ne_zero σ₁.symm).2 hk_rel0
  let L_h : V ≃ₗ[K_Q] V :=
    { toFun := fun v => k_rel' • fA₂⁻¹ (fA₁ v)
      invFun := fun v => fA₁⁻¹ (fA₂ (k_rel'⁻¹ • v))
      left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hk_rel'0]
      right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hk_rel'0]
      map_add' := fun u v => by
        have hf2i_add : ∀ x y, fA₂⁻¹ (x + y) = fA₂⁻¹ x + fA₂⁻¹ y := fun x y => fA₂.injective (by simp [hfA2_add])
        rw [hfA1_add, hf2i_add, smul_add]
      map_smul' := fun c u => by
        have hf2i_smul : ∀ a x, fA₂⁻¹ (a • x) = σ₁.symm a • fA₂⁻¹ x := fun a x => fA₂.injective (by simp [hfA2_smul])
        simp only [RingHom.id_apply, hfA1_smul, hf2i_smul, RingEquiv.symm_apply_apply, smul_comm k_rel' c] }
  let h : Perm (Fin f.natDegree) := c₂⁻¹ * c₁
  have hh_tmul : ∀ x (u : C.A) (w : C.B),
      C.ι (M.vecIdx x) = u ⊗ₜ[K_q] w →
        C.ι (M.vecIdx (h x)) = C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w := by
    intro x u w hxw
    have hL1 : ∀ t, C.ι (M.vecIdx (c₁ t)) = (C.ι.toEquiv.permCongr (C.φ.permCongr c₁)) (C.ι (M.vecIdx t)) := fun t => by
      simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
    have hL2 : ∀ t, C.ι (M.vecIdx (c₂ t)) = (C.ι.toEquiv.permCongr (C.φ.permCongr c₂)) (C.ι (M.vecIdx t)) := fun t => by
      simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
    have h12 : C.ι (M.vecIdx (c₁ x)) = C.ι (M.vecIdx (c₂ (C.φ.symm (C.ι.symm (C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w))))) := by
      rw [hL1, hL2]
      conv_rhs => rw [← C.hφ, C.φ.apply_symm_apply, C.ι.apply_symm_apply]
      rw [hxw, ht1, ht2]
      have h_fA2 : gA₂ (C.eA.symm (L_h (C.eA u))) = C.eA.symm (fA₂ (L_h (C.eA u))) := by
        simp [fA₂, Equiv.permCongr_apply]
      have h_fA1 : gA₁ u = C.eA.symm (fA₁ (C.eA u)) := by simp [fA₁, Equiv.permCongr_apply]
      have h_fA2L : fA₂ (L_h (C.eA u)) = k_rel • fA₁ (C.eA u) := by
        change fA₂ (k_rel' • fA₂⁻¹ (fA₁ (C.eA u))) = k_rel • fA₁ (C.eA u)
        rw [hfA2_smul, Perm.inv_def, fA₂.apply_symm_apply, RingEquiv.apply_symm_apply]
      have h_B : gB₁ w = (lam₀ : K_q) • gB₂ w := by
        apply C.eB.injective; rw [map_smul]
        simpa [fB₁, fB₂, Equiv.permCongr_apply] using hlam₀ (C.eB w)
      rw [h_fA2, h_fA2L, h_fA1, h_B, ← TensorProduct.smul_tmul]
      exact congrArg (· ⊗ₜ[K_q] gB₂ w)
        ((algebraMap_smul K_Q (lam₀ : K_q) (C.eA.symm (fA₁ (C.eA u)))).symm.trans
          (C.eA.symm.map_smul k_rel (fA₁ (C.eA u))).symm)
    have h2' : c₁ x = c₂ (C.φ.symm (C.ι.symm (C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w))) :=
      C.φ.injective (C.ι.injective (by simpa [C.hφ] using h12))
    have h3 : h x = C.φ.symm (C.ι.symm (C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w)) := by
      change (c₂⁻¹ * c₁) x = _; rw [Perm.mul_apply, Perm.inv_def, c₂.symm_apply_eq]; exact h2'
    rw [h3, ← C.hφ, C.φ.apply_symm_apply, C.ι.apply_symm_apply]
  have hh_act : ∀ v : V, h (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (v i))) =
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (C.ρ.symm (L_h v i)) := fun v => by
    apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
    rw [hh_tmul _ (C.eA.symm v) (C.eB.symm w0B) (by
      rw [c2_ofA_tmul C w0B hw0_eq]; congr 2; ext i; simp [vecOf])]
    rw [c2_ofA_tmul C w0B hw0_eq]; congr 2; ext i; simp [vecOf]
  have hmem_S0_of_X := c2_mem_S0_of_X C
  have hh_tmul_all : ∀ (u : C.A) (w : C.B),
      (C.ι.toEquiv.permCongr (C.φ.permCongr h)) (u ⊗ₜ[K_q] w) =
        C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w := by
    intro u w
    let x := C.φ.symm (C.ι.symm (u ⊗ₜ[K_q] w))
    have hx : C.ι (M.vecIdx x) = u ⊗ₜ[K_q] w := by
      rw [← C.hφ]; simp [x]
    have hL : (C.ι.toEquiv.permCongr (C.φ.permCongr h)) (u ⊗ₜ[K_q] w) = C.ι (M.vecIdx (h x)) := by
      simp [x, Equiv.permCongr_apply, C.hφ]
    exact hL.trans (hh_tmul x u w hx)
  have hh_A0 : h ∈ C.A₀ := C.A₀.mul_mem (C.A₀.inv_mem hc2_A0) hc1_A0
  have hh_nX : L_h.toEquiv ∉ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := fun hx_mem =>
    hdiff (hmem_S0_of_X h L_h hh_A0 hh_tmul_all hx_mem)
  -- Step 4: Separate `c₁` and `c₂` using `extraPairs`, `fThetaCycSLPP`, or `E_spin`!
  have hh_gam : C.inGammaX L_h.toEquiv := by
    rcases hh_A0 with ⟨_, _, _, _, gA_h, gB_h, _, ha_h, _, hb_h, _, htmul_h, hgam_h⟩
    have hLh_add : ∀ u₁ u₂ : C.A,
        (C.eA.toEquiv.symm.permCongr L_h.toEquiv) (u₁ + u₂) =
          (C.eA.toEquiv.symm.permCongr L_h.toEquiv) u₁ + (C.eA.toEquiv.symm.permCongr L_h.toEquiv) u₂ := by
      intro u₁ u₂; apply C.eA.injective
      change C.eA (C.eA.symm (L_h (C.eA (u₁ + u₂)))) =
        C.eA (C.eA.symm (L_h (C.eA u₁)) + C.eA.symm (L_h (C.eA u₂)))
      rw [C.eA.apply_symm_apply]
      conv_lhs => rw [map_add, map_add]
      conv_rhs => rw [map_add, C.eA.apply_symm_apply, C.eA.apply_symm_apply]
    have hteq : ∀ (u : C.A) (w : C.B),
        (C.eA.toEquiv.symm.permCongr L_h.toEquiv) u ⊗ₜ[K_q] (1 : Perm C.B) w = gA_h u ⊗ₜ[K_q] gB_h w := by
      intro u w
      change C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w = gA_h u ⊗ₜ[K_q] gB_h w
      exact (hh_tmul_all u w).symm.trans (htmul_h u w)
    haveI : Nontrivial V := ⟨⟨Pi.single ⟨0, by omega⟩ 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    haveI : Nontrivial C.A := C.eA.symm.injective.nontrivial
    haveI : Nontrivial (Fin M.b → K_q) := ⟨⟨Pi.single ⟨0, by omega⟩ 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    haveI : Nontrivial C.B := C.eB.symm.injective.nontrivial
    obtain ⟨k_sc, hk_sc, _⟩ := c2Tensor_tmul_eq_iff hLh_add ha_h (fun _ _ => rfl) hb_h hteq
    let c_sc : K_Q := @algebraMap _ K_Q _ _ C.alg (k_sc : K_q)
    have hc_sc0 : c_sc ≠ 0 := (_root_.map_ne_zero _).2 k_sc.ne_zero
    have hLh_eq : ∀ v : V, L_h v = c_sc • (C.eA.toEquiv.permCongr gA_h) v := fun v => by
      have h1 := congrArg C.eA (hk_sc (C.eA.symm v))
      have h1L : C.eA ((C.eA.toEquiv.symm.permCongr L_h.toEquiv) (C.eA.symm v)) = L_h v := by
        rw [Equiv.permCongr_apply, Equiv.symm_symm, LinearEquiv.coe_toEquiv]
        exact (C.eA.toEquiv.apply_symm_apply (L_h (C.eA.toEquiv (C.eA.symm v)))).trans
          (congrArg L_h (C.eA.apply_symm_apply v))
      rw [h1L, ← algebraMap_smul K_Q (k_sc : K_q) (gA_h (C.eA.symm v)), C.eA.map_smul] at h1
      exact h1
    have hσ_refl : ∀ (σ' : K_Q ≃+* K_Q),
        (∀ a u, (C.eA.toEquiv.permCongr gA_h) (a • u) = σ' a • (C.eA.toEquiv.permCongr gA_h) u) →
        σ' = RingEquiv.refl K_Q := fun σ' hsm' => RingEquiv.ext fun a => by
      let e0 : V := Pi.single ⟨0, by omega⟩ 1
      have he0 : (C.eA.toEquiv.permCongr gA_h) e0 ≠ 0 := fun hz => one_ne_zero (by
        have hz' : L_h e0 = 0 := by rw [hLh_eq, hz, smul_zero]
        exact congrFun (L_h.injective (hz'.trans (map_zero L_h).symm)) ⟨0, by omega⟩)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he0
      have hsm1 : c_sc • (C.eA.toEquiv.permCongr gA_h) (a • e0) =
          c_sc • (a • (C.eA.toEquiv.permCongr gA_h) e0) := by
        rw [← hLh_eq, L_h.map_smul, hLh_eq, smul_comm]
      have hsm2 := congrFun hsm1 j
      simp only [hsm', Pi.smul_apply, smul_eq_mul] at hsm2
      exact mul_right_cancel₀ hj (mul_left_cancel₀ hc_sc0 hsm2)
    cases hx : M.polar.xType <;> simp only [C2Ctx.inGammaX, hx] at hgam_h ⊢
    · exact ⟨RingEquiv.refl K_Q, L_h.map_add, fun a v => L_h.map_smul a v⟩
    · obtain ⟨Bm, hB1, Bf, hAlt, hNd, hBf, σ', d', hd0', ha', hsm', hB'⟩ := hgam_h
      refine ⟨Bm, hB1, Bf, hAlt, hNd, hBf, RingEquiv.refl K_Q, c_sc * c_sc * d',
        mul_ne_zero (mul_ne_zero hc_sc0 hc_sc0) hd0', L_h.map_add, fun a v => L_h.map_smul a v, ?_⟩
      have hσ' := hσ_refl σ' hsm'; subst hσ'
      intro u v; dsimp only [LinearEquiv.coe_toEquiv]
      rw [hLh_eq u, hLh_eq v, map_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, smul_eq_mul, hB']
      rw [RingEquiv.refl_apply]; ring
    · obtain ⟨Hm, hH1, fu, σu, hdu, hs2, hne, hpow, hHm, hgam⟩ := hgam_h
      refine ⟨Hm, hH1, fu, σu, hdu, hs2, hne, hpow, hHm, ?_⟩
      obtain ⟨_, σ', d', hd0', hsm', hB'⟩ := hgam
      refine ⟨GLV_le_GammaL _ _ ⟨L_h, rfl⟩, RingEquiv.refl K_Q, σu c_sc * c_sc * d',
        mul_ne_zero (mul_ne_zero (by simpa using (_root_.map_ne_zero σu).2 hc_sc0) hc_sc0) hd0',
        fun a v => L_h.map_smul a v, ?_⟩
      have hσ' := hσ_refl σ' hsm'; subst hσ'
      intro u v; dsimp only [LinearEquiv.coe_toEquiv]
      rw [hLh_eq u, hLh_eq v]
      have hL1 := herm_smul_left hHm (c_sc : GaloisField M.p M.dQ) ((C.eA.toEquiv.permCongr gA_h) u)
        ((c_sc : GaloisField M.p M.dQ) • (C.eA.toEquiv.permCongr gA_h) v)
      have hL2 := hHm.2.1 (c_sc : GaloisField M.p M.dQ) ((C.eA.toEquiv.permCongr gA_h) u)
        ((C.eA.toEquiv.permCongr gA_h) v)
      have hL3 := hB' u v
      exact (hL1.trans (congrArg (σu c_sc * ·) (hL2.trans (congrArg (c_sc * ·) hL3)))).trans
        (by rw [RingEquiv.refl_apply]; ring)
    · obtain ⟨Qm, hQ1, Qform, hNd, hQ, _, σ', d', hd0', hsm', hQ'⟩ := hgam_h
      refine ⟨Qm, hQ1, Qform, hNd, hQ, GLV_le_GammaL _ _ ⟨L_h, rfl⟩, RingEquiv.refl K_Q,
        c_sc * c_sc * d', mul_ne_zero (mul_ne_zero hc_sc0 hc_sc0) hd0',
        fun a v => L_h.map_smul a v, ?_⟩
      have hσ' := hσ_refl σ' hsm'; subst hσ'
      intro u; dsimp only [LinearEquiv.coe_toEquiv]
      rw [hLh_eq u, QuadraticMap.map_smul, smul_eq_mul, hQ', RingEquiv.refl_apply]; ring
  have hχ_sep : ∀ (hQ3 : 3 ≤ Q), LinearEquiv.det L_h ≠ 1 → False := fun hQ3 hdet => by
    obtain ⟨_, hlines_len, χ, hcyc, hχ_det⟩ := c2_projLines_props C hζ0 hζ
    letI : Fintype K_Q := Fintype.ofFinite K_Q
    have hcardK : Fintype.card K_Q = Q := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega)]
    have hχ_ne : χ ⟨L_h.toEquiv, L_h, rfl⟩ ≠ 1 := fun h1 => hdet (by
      rw [hχ_det hQ3 L_h] at h1
      exact c2_pow_Q_pred_inj hcardK (by omega : 2 ≤ Q) (by have := C.hV.2.2.2.2.1; omega) h1)
    obtain ⟨P, hP, hne_P⟩ := c2_fTheta_sep_of_chi_ne_one C hζ0 hζ O hcyc
      (fun P hP => (hlines_len P hP).1) u₀ hξ _ hu₀ h ⟨L_h.toEquiv, L_h, rfl⟩ hh_act hχ_ne
    have hc1_eq := hall_eq P (List.mem_append_right _ hP)
    rw [slpVal, slpVal, SLP.eval_relabel, SLP.eval_relabel] at hc1_eq
    have hc12 : ((fun i => (ℓ i : ℂ)) ∘ ⇑c₁) = (fun k => (ℓ (c₂ k) : ℂ)) ∘ ⇑h := by
      ext k; simp [h]
    rw [hc12] at hc1_eq
    exact hne_P hc1_eq
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hσ2_eq : ∀ (σ2' : K_Q ≃+* K_Q), (∀ c u, fA₂ (c • u) = σ2' c • fA₂ u) → σ2' = σ₁ := fun σ2' hsm2' =>
    RingEquiv.ext fun c => by
      let e0 : V := Pi.single ⟨0, by omega⟩ 1
      have he0 : fA₂ e0 ≠ 0 := fun hz => one_ne_zero (by
        exact congrFun (fA₂.injective (hz.trans (c2_map_zero_of_add hfA2_add).symm)) ⟨0, by omega⟩)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he0
      have h1 := congrFun (hsm2' c e0) j; rw [hfA2_smul] at h1
      change σ₁ c * fA₂ e0 j = σ2' c * fA₂ e0 j at h1
      exact (mul_right_cancel₀ hj h1).symm
  have hofA_inj : ∀ w ∈ normVecsB, Function.Injective fun u : Fin M.a₀ → Fin Q =>
      c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i) := by
    intro w hw
    obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
    exact c2_ofA_inj C ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
  have hbuck_sep : ∀ (singQ : List (Fin M.a₀ → Fin Q)) (hsing_nd : singQ.Nodup)
      (bilQ : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q)
      (bil : V → V → K_Q) (hbil_eq : ∀ u v, C.ρ (bilQ u v) = bil (vecOf C.ρ u) (vecOf C.ρ v))
      (hp_in : ∀ w ∈ normVecsB, ∀ p,
        p ∈ c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))
          singQ bilQ → p ∈ pairs)
      (d_sim : K_Qˣ) (hd_ne1 : (d_sim : K_Q) ≠ 1)
      (hsing_invL : ∀ u, u ∈ singQ ↔ (fun i => C.ρ.symm (L_h (vecOf C.ρ u) i)) ∈ singQ)
      (hbil_L : ∀ u v, bil (L_h u) (L_h v) = (d_sim : K_Q) * bil u v)
      (c2' : K_Qˣ)
      (hsing_inv2 : ∀ u, u ∈ singQ ↔ (fun i => C.ρ.symm (@algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ (vecOf C.ρ u) i)) ∈ singQ)
      (hbil_2 : ∀ u v, bil (fun i => @algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ u i)
          (fun i => @algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ v i) = (c2' : K_Q) * σ₁ (bil u v)),
      False := by
    intro singQ hsing_nd bilQ bil hbil_eq hp_in d_sim hd_ne1 hsing_invL hbil_L c2' hsing_inv2 hbil_2
    let c1Q := C.ops.one
    let c2Q := C.ρ.symm (d_sim : K_Q)
    have hc1_nz : c1Q ≠ C.ops.zero := C.h01.symm
    have hc2_nz : c2Q ≠ C.ops.zero := fun h => d_sim.ne_zero (by simpa [c2Q, C.hT.1] using congrArg C.ρ h)
    have hc12_ne : c1Q ≠ c2Q := fun h => hd_ne1 (by simpa [c1Q, c2Q, C.hT.2.1] using (congrArg C.ρ h).symm)
    let c1' : K_Qˣ := c2' * Units.mk0 (σ₁ (d_sim : K_Q)) ((_root_.map_ne_zero σ₁).2 d_sim.ne_zero)
    have hc12'_ne : (c1' : K_Q) ≠ (c2' : K_Q) := fun h => hd_ne1 (σ₁.injective (by
      have h1 : (c2' : K_Q) * σ₁ (d_sim : K_Q) = (c2' : K_Q) * 1 := by simpa [c1'] using h
      exact (mul_left_cancel₀ c2'.ne_zero h1).trans (map_one σ₁).symm))
    let c1'Q := C.ρ.symm (c1' : K_Q)
    let c2'Q := C.ρ.symm (c2' : K_Q)
    have hc1'_nz : c1'Q ≠ C.ops.zero := fun h => c1'.ne_zero (by simpa [c1'Q, C.hT.1] using congrArg C.ρ h)
    have hc2'_nz : c2'Q ≠ C.ops.zero := fun h => c2'.ne_zero (by simpa [c2'Q, C.hT.1] using congrArg C.ρ h)
    have hc12'Q_ne : c1'Q ≠ c2'Q := fun h => hc12'_ne (by simpa [c1'Q, c2'Q] using congrArg C.ρ h)
    let mkBuckets (w : Fin M.b → Fin Q) := singQ.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
      singQ.foldl (fun arr2 v =>
        let val := bilQ u v
        if val == C.ops.zero then arr2
        else arr2.set! val.1 ((arr2.getD val.1 []) ++ [![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w m) (v i))]])) arr) (Array.replicate Q [])
    let b01 := (mkBuckets w0).getD c1Q.1 []
    let b02 := (mkBuckets w0).getD c2Q.1 []
    let bw1 := (mkBuckets w').getD c1'Q.1 []
    let bw2 := (mkBuckets w').getD c2'Q.1 []
    have hinv0 := (c2_formBucketPairs_inv C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i))
      (hofA_inj w0 hw0_mem) singQ hsing_nd bilQ (Nat.lt_of_lt_of_le (by decide) hQ2)).2.2.2
    have hinvw := (c2_formBucketPairs_inv C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (u i))
      (hofA_inj w' hw'_mem) singQ hsing_nd bilQ (Nat.lt_of_lt_of_le (by decide) hQ2)).2.2.2
    have hb01 : ∀ t, t ∈ b01 ↔ ∃ u ∈ singQ, ∃ v ∈ singQ, bilQ u v = c1Q ∧
        t = ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w0 m) (v i))] := fun t => by
      simpa [b01, mkBuckets, hc1_nz] using hinv0 c1Q t
    have hbw1 : ∀ t, t ∈ bw1 ↔ ∃ u ∈ singQ, ∃ v ∈ singQ, bilQ u v = c1'Q ∧
        t = ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (v i))] := fun t => by
      simpa [bw1, mkBuckets, hc1'_nz] using hinvw c1'Q t
    have hbw2 : ∀ t, t ∈ bw2 ↔ ∃ u ∈ singQ, ∃ v ∈ singQ, bilQ u v = c2'Q ∧
        t = ![C.src0, c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (u i)),
          c2FromTensorQ M C.eT (fun i m => C.ops.mul (w' m) (v i))] := fun t => by
      simpa [bw2, mkBuckets, hc2'_nz] using hinvw c2'Q t
    have hpair_mem : ∀ (w : Fin M.b → Fin Q) (c₁ c₂ : Fin Q),
        c₁ ≠ C.ops.zero → c₂ ≠ C.ops.zero → c₁ ≠ c₂ →
        ((mkBuckets w).getD c₁.1 [], (mkBuckets w).getD c₂.1 []) ∈
          c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) singQ bilQ := by
      intro w c₁ c₂ hc1z hc2z hc12
      unfold c2FormBucketPairs
      exact List.mem_flatMap.2 ⟨c₁, List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 hc1z⟩,
        List.mem_map.2 ⟨c₂, List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 hc2z⟩,
          bne_iff_ne.2 hc12.symm⟩, rfl⟩⟩
    have hp0 : (b01, b02) ∈ pairs := hp_in w0 hw0_mem _ (hpair_mem w0 c1Q c2Q hc1_nz hc2_nz hc12_ne)
    have hpw : (bw1, bw2) ∈ pairs := hp_in w' hw'_mem _ (hpair_mem w' c1'Q c2'Q hc1'_nz hc2'_nz hc12'Q_ne)
    let smulAct (c : K_qˣ) : V ≃ V :=
      { toFun := fun v i => @algebraMap _ K_Q _ _ C.alg c * v i
        invFun := fun v i => @algebraMap _ K_Q _ _ C.alg c⁻¹ * v i
        left_inv := fun v => funext fun i => by
          dsimp only; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one, one_mul]
        right_inv := fun v => funext fun i => by
          dsimp only; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul] }
    let act1 : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
      (Equiv.piCongrRight fun _ => C.ρ).trans ((fA₁.trans (smulAct k₁⁻¹)).trans (Equiv.piCongrRight fun _ => C.ρ.symm))
    let act2 : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
      (Equiv.piCongrRight fun _ => C.ρ).trans ((fA₂.trans (smulAct k₂⁻¹)).trans (Equiv.piCongrRight fun _ => C.ρ.symm))
    let actL : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
      (Equiv.piCongrRight fun _ => C.ρ).trans (L_h.toEquiv.trans (Equiv.piCongrRight fun _ => C.ρ.symm))
    have hact12 : ∀ u, act1 u = act2 (actL u) := fun u => funext fun i => by
      dsimp only [act1, act2, actL, smulAct, Equiv.trans_apply, Equiv.piCongrRight, Equiv.coe_fn_mk, Pi.map_apply]
      congr 1
      have hpm : Pi.map (fun (_ : Fin M.a₀) => ⇑C.ρ) u = vecOf C.ρ u := rfl
      have hvec : Pi.map (fun (_ : Fin M.a₀) => ⇑C.ρ)
          (Pi.map (fun (_ : Fin M.a₀) => ⇑C.ρ.symm) (L_h.toEquiv (vecOf C.ρ u))) = L_h (vecOf C.ρ u) :=
        funext fun j => C.ρ.apply_symm_apply _
      rw [hpm, hvec]
      have hL2 : fA₂ (L_h (vecOf C.ρ u)) = (@algebraMap _ K_Q _ _ C.alg lam₀) • fA₁ (vecOf C.ρ u) := by
        change fA₂ (k_rel' • fA₂.symm (fA₁ (vecOf C.ρ u))) = _
        rw [hfA2_smul, fA₂.apply_symm_apply, RingEquiv.apply_symm_apply]
      rw [hL2, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul]
      congr 2
    have hact2_eq : ∀ z, act2 z = fun i => C.ρ.symm (@algebraMap _ _ _ _ C.alg k₂⁻¹ * fA₂ (vecOf C.ρ z) i) :=
      fun z => funext fun i => by
        dsimp only [act2, smulAct, Equiv.trans_apply, Equiv.piCongrRight_apply, Equiv.coe_fn_mk, vecOf]
        simp only [Units.val_inv_eq_inv_val]; rfl
    have hactL_eq : ∀ z, actL z = fun i => C.ρ.symm (L_h (vecOf C.ρ z) i) :=
      fun z => funext fun i => by
        dsimp only [actL, Equiv.trans_apply, Equiv.piCongrRight_apply, vecOf, LinearEquiv.coe_toEquiv]; rfl
    have hsing_inv2' : ∀ z, z ∈ singQ ↔ act2 z ∈ singQ := fun z => by
      rw [hact2_eq z]; exact hsing_inv2 z
    have hact1_sing : ∀ u, u ∈ singQ ↔ act1 u ∈ singQ := fun u => by
      rw [hact12, hact2_eq (actL u)]
      have hL := hsing_invL u; rw [← hactL_eq u] at hL
      exact hL.trans (hsing_inv2 (actL u))
    have hc_act_w : ∀ (c : Perm (Fin f.natDegree)) (gA : Perm C.A) (gB : Perm C.B)
        (ht : ∀ u w, (C.ι.toEquiv.permCongr (C.φ.permCongr c)) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] gB w)
        (fA : V ≃ V) (_hfA : fA = C.eA.toEquiv.permCongr gA)
        (fB : (Fin M.b → K_q) ≃ (Fin M.b → K_q)) (_hfB : fB = C.eB.toEquiv.permCongr gB)
        (k : K_qˣ) (_hfw : fB w0B = (k⁻¹ : K_qˣ) • w'B)
        (act : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q))
        (_hact : ∀ z, act z = fun i => C.ρ.symm (@algebraMap _ _ _ _ C.alg k⁻¹ * fA (vecOf C.ρ z) i)),
        ∀ u, c (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)) =
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (act u i) := by
      intro c gA gB ht fA hfA fB hfB k hfw act hact u
      rw [hact u]; apply C.φ.injective; apply C.ι.injective; rw [C.hφ, C.hφ]
      have h1 : C.ι (M.vecIdx (c (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) =
          (C.ι.toEquiv.permCongr (C.φ.permCongr c)) (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)))) := by
        simp [Equiv.permCongr_apply, C.hφs, C.hφ, C.hV.2.2.2.2.2.2.1]
      rw [h1, c2_ofA_tmul C w0B hw0_eq u, ht]
      have heA : gA (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA (vecOf C.ρ u)) := by simp [hfA, Equiv.permCongr_apply]
      have heB : gB (C.eB.symm w0B) = C.eB.symm (fB w0B) := by simp [hfB, Equiv.permCongr_apply]
      have htmul : C.eA.symm (fA (vecOf C.ρ u)) ⊗ₜ[K_q] (((k⁻¹ : K_qˣ) : K_q) • C.eB.symm w'B) =
          (((k⁻¹ : K_qˣ) : K_q) • C.eA.symm (fA (vecOf C.ρ u))) ⊗ₜ[K_q] C.eB.symm w'B := by
        simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      rw [heA, heB, hfw, Units.smul_def, C.eB.symm.map_smul, htmul,
        ← algebraMap_smul K_Q ((k⁻¹ : K_qˣ) : K_q) (C.eA.symm (fA (vecOf C.ρ u))),
        ← C.eA.symm.map_smul, c2_ofA_tmul C w'B hw'_eq]
      refine congrArg (· ⊗ₜ[K_q] C.eB.symm w'B) (congrArg C.eA.symm (funext fun i => ?_))
      simp only [vecOf, C.ρ.apply_symm_apply, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val]; rfl
    have hc1_act_w := hc_act_w c₁ gA₁ gB₁ ht1 fA₁ rfl fB₁ rfl k₁ hfw01_eq act1 (fun z => funext fun i => by
      dsimp only [act1, smulAct, Equiv.trans_apply, Equiv.piCongrRight_apply, Equiv.coe_fn_mk, vecOf]
      simp only [Units.val_inv_eq_inv_val]; rfl)
    have hc2_act_w := hc_act_w c₂ gA₂ gB₂ ht2 fA₂ rfl fB₂ rfl k₂ hfw02_eq act2 hact2_eq
    have ha2L : ∀ z, vecOf C.ρ (act2 (actL z)) =
        (fun i => @algebraMap _ K_Q _ _ C.alg k₂⁻¹ * fA₂ (L_h (vecOf C.ρ z)) i) := fun z => funext fun i => by
      dsimp only [vecOf]; rw [hact2_eq, hactL_eq, C.ρ.apply_symm_apply]
      have hvec : vecOf C.ρ (fun j => C.ρ.symm (L_h (vecOf C.ρ z) j)) = L_h (vecOf C.ρ z) :=
        funext fun j => C.ρ.apply_symm_apply _
      rw [hvec]
    have ha2 : ∀ z, vecOf C.ρ (act2 z) =
        (fun i => @algebraMap _ K_Q _ _ C.alg k₂⁻¹ * fA₂ (vecOf C.ρ z) i) := fun z => funext fun i => by
      dsimp only [vecOf]; rw [hact2_eq, C.ρ.apply_symm_apply]
    have hbij1 : ∀ t, t ∈ b01 ↔ (fun j => c₁ (t j)) ∈ bw1 := fun t => by
      rw [hb01, hbw1]; constructor
      · rintro ⟨u, hu, v, hv, hb, rfl⟩
        refine ⟨act1 u, (hact1_sing u).1 hu, act1 v, (hact1_sing v).1 hv, C.ρ.injective ?_, funext fun j => ?_⟩
        · rw [hbil_eq]; simp_rw [hact12]
          rw [ha2L u, ha2L v, hbil_2, hbil_L, map_mul, ← hbil_eq, hb, show C.ρ c1Q = 1 by simp [c1Q, C.hT.2.1],
            map_one, mul_one, show C.ρ c1'Q = (c1' : K_Q) from C.ρ.apply_symm_apply _]
          dsimp only [c1', Units.val_mul, Units.val_mk0]
        · fin_cases j <;> simp [hc1_A0.1, hc1_act_w]
      · rintro ⟨u', hu', v', hv', hb', heq'⟩
        obtain ⟨u, rfl⟩ := act1.surjective u'; obtain ⟨v, rfl⟩ := act1.surjective v'
        refine ⟨u, (hact1_sing u).2 hu', v, (hact1_sing v).2 hv', C.ρ.injective ?_, funext fun j => ?_⟩
        · have hb'' := congrArg C.ρ hb'; rw [hbil_eq] at hb''; simp_rw [hact12] at hb''
          rw [ha2L u, ha2L v, hbil_2, hbil_L, map_mul, ← hbil_eq] at hb''
          have hmul_eq : (c1' : K_Q) * σ₁ (C.ρ (bilQ u v)) = (c1' : K_Q) * 1 := by simpa [c1', c1'Q, mul_assoc] using hb''.symm
          exact (σ₁.injective ((mul_left_cancel₀ c1'.ne_zero hmul_eq).trans (map_one σ₁).symm)).trans (by simp [c1Q, C.hT.2.1])
        · apply c₁.injective
          fin_cases j <;> [exact (congrFun heq' 0).trans hc1_A0.1.symm;
            exact (congrFun heq' 1).trans (hc1_act_w u).symm; exact (congrFun heq' 2).trans (hc1_act_w v).symm]
    have hbij2 : ∀ t, t ∈ b01 ↔ (fun j => c₂ (t j)) ∈ bw2 := fun t => by
      rw [hb01, hbw2]; constructor
      · rintro ⟨u, hu, v, hv, hb, rfl⟩
        refine ⟨act2 u, (hsing_inv2' u).1 hu, act2 v, (hsing_inv2' v).1 hv, C.ρ.injective ?_, funext fun j => ?_⟩
        · rw [hbil_eq, ha2 u, ha2 v, hbil_2, ← hbil_eq, hb, show C.ρ c1Q = 1 by simp [c1Q, C.hT.2.1],
            map_one, mul_one, show C.ρ c2'Q = (c2' : K_Q) from C.ρ.apply_symm_apply _]
        · fin_cases j <;> simp [hc2_A0.1, hc2_act_w]
      · rintro ⟨u', hu', v', hv', hb', heq'⟩
        obtain ⟨u, rfl⟩ := act2.surjective u'; obtain ⟨v, rfl⟩ := act2.surjective v'
        refine ⟨u, (hsing_inv2' u).2 hu', v, (hsing_inv2' v).2 hv', C.ρ.injective ?_, funext fun j => ?_⟩
        · have hb'' := congrArg C.ρ hb'; rw [hbil_eq] at hb''
          rw [ha2 u, ha2 v, hbil_2, ← hbil_eq] at hb''
          have hmul_eq : (c2' : K_Q) * σ₁ (C.ρ (bilQ u v)) = (c2' : K_Q) * 1 := by simpa [c2'Q] using hb''.symm
          exact (σ₁.injective ((mul_left_cancel₀ c2'.ne_zero hmul_eq).trans (map_one σ₁).symm)).trans (by simp [c1Q, C.hT.2.1])
        · apply c₂.injective
          fin_cases j <;> [exact (congrFun heq' 0).trans hc2_A0.1.symm;
            exact (congrFun heq' 1).trans (hc2_act_w u).symm; exact (congrFun heq' 2).trans (hc2_act_w v).symm]
    have hv1 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws b01).relabel ⇑c₁) =
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws bw1) := by
      simp only [slpVal, SLP.eval_relabel]
      exact eval_relabel_combo_of_bij ws (hfam_nd _ (hfam_mem _ hp0).1) (hfam_nd _ (hfam_mem _ hpw).1) c₁ hbij1 _
    have hv2 : slpVal ℓ ((comboMultilinearSLP f.natDegree 3 ws b01).relabel ⇑c₂) =
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws bw2) := by
      simp only [slpVal, SLP.eval_relabel]
      exact eval_relabel_combo_of_bij ws (hfam_nd _ (hfam_mem _ hp0).1) (hfam_nd _ (hfam_mem _ hpw).2) c₂ hbij2 _
    exact hws_sep _ hpw (hv1.symm.trans ((hEm_eq _ hp0).trans hv2))
  have hmem_nzA_iff : ∀ u : Fin M.a₀ → Fin Q, u ∈ nzA ↔ vecOf C.ρ u ≠ 0 := fun u => by
    simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
      List.any_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨i, hi⟩ h0; exact hi (C.ρ.injective (by simpa [vecOf, C.hT.1] using congrFun h0 i))
    · intro h0; obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
      exact ⟨i, fun h => hi (by simpa [vecOf, C.hT.1] using congrArg C.ρ h)⟩
  have hσL_refl : ∀ (σ' : K_Q ≃+* K_Q), (∀ a (u : V), L_h (a • u) = σ' a • L_h u) → σ' = RingEquiv.refl K_Q :=
    fun σ' hsm' => RingEquiv.ext fun c => by
      let e0 : V := Pi.single ⟨0, by omega⟩ 1
      have he0 : L_h e0 ≠ 0 := fun hz => one_ne_zero (congrFun (L_h.injective (hz.trans (map_zero L_h).symm)) ⟨0, by omega⟩)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 he0
      have h1 := congrFun (hsm' c e0) j
      rw [L_h.map_smul] at h1
      change c * L_h e0 j = σ' c * L_h e0 j at h1
      exact (mul_right_cancel₀ hj h1).symm
  let k2Q : K_Q := @algebraMap _ K_Q _ _ C.alg k₂⁻¹
  have hk2Q0 : k2Q ≠ 0 := (_root_.map_ne_zero _).2 (inv_ne_zero k₂.ne_zero)
  have hvec_L : ∀ u, vecOf C.ρ (fun i => C.ρ.symm (L_h (vecOf C.ρ u) i)) = L_h (vecOf C.ρ u) :=
    fun u => funext fun i => by simp [vecOf]
  have hvec_fA2 : ∀ u, vecOf C.ρ (fun i => C.ρ.symm (k2Q * fA₂ (vecOf C.ρ u) i)) = k2Q • fA₂ (vecOf C.ρ u) :=
    fun u => funext fun i => by dsimp only [vecOf]; rw [C.ρ.apply_symm_apply]; rfl
  have hnz_L : ∀ u, vecOf C.ρ u ≠ 0 ↔ L_h (vecOf C.ρ u) ≠ 0 := fun u =>
    ⟨fun h hz => h (L_h.injective (hz.trans (map_zero L_h).symm)), fun h hz => h (by rw [hz, map_zero])⟩
  have hnz_fA2 : ∀ u, vecOf C.ρ u ≠ 0 ↔ k2Q • fA₂ (vecOf C.ρ u) ≠ 0 := fun u =>
    ⟨fun h hz => h (fA₂.injective ((smul_eq_zero.1 hz).resolve_left hk2Q0 |>.trans (c2_map_zero_of_add hfA2_add).symm)),
     fun h hz => h (by rw [hz, c2_map_zero_of_add hfA2_add, smul_zero])⟩
  have hpol := C.hXpol
  cases hx : M.polar.xType <;> simp only [C2Ctx.inGammaX, hx] at hpol hh_gam
  · -- `.sl`: `C.X_map = SLV`, so `det L_h ≠ 1`, hence `Q ≥ 3` and `χ L_h ≠ 1`
    rw [hpol] at hh_nX
    have hdet1 : LinearEquiv.det L_h ≠ 1 := fun hd => hh_nX ⟨L_h, MonoidHom.mem_ker.2 hd, rfl⟩
    have hQ3 : 3 ≤ Q := by
      by_contra hlt; have hQ_eq2 : M.p ^ M.dQ = 2 := by change Q = 2 at *; exact show M.p ^ M.dQ = 2 by omega
      letI : Fintype K_Q := Fintype.ofFinite K_Q
      have hcardU : Fintype.card K_Qˣ = 1 := by
        rw [Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card M.p M.dQ (by have := C.hdQ1; omega), hQ_eq2]
      letI : Subsingleton K_Qˣ := Fintype.card_le_one_iff_subsingleton.1 hcardU.le
      exact hdet1 (Subsingleton.elim _ _)
    exact hχ_sep hQ3 hdet1
  · -- `.sp`: `L_h ∈ GammaSp` and `L_h ∉ Sp` implies `d_sim ≠ 1`, separated by `extraPairs`
    obtain ⟨Bm, hB1, Bf, _, _, hBf, hsp, _⟩ := hpol
    obtain ⟨Bm', hB1', Bf', _, _, hBf', σ_L, d_sim, hd0, _, hsm_L, hB_L⟩ := hh_gam
    have hσL := hσL_refl σ_L hsm_L; subst hσL
    obtain rfl : Bm = Bm' := Option.some.inj (hB1.symm.trans hB1')
    have hBfeq : Bf = Bf' := LinearMap.BilinForm.ext fun u v => (hBf u v).trans (hBf' u v).symm
    subst hBfeq
    have hd_ne1 : d_sim ≠ 1 := fun hd => by
      subst hd; apply hh_nX; rw [hsp]; exact ⟨L_h, fun u v => (hB_L u v).trans (by rw [one_mul, RingEquiv.refl_apply]), rfl⟩
    have hfA2_G : C.inGammaX fA₂ := hxG2; simp only [C2Ctx.inGammaX, hx] at hfA2_G
    obtain ⟨Bm2, hB12, Bf2, _, _, hBf2, σ2', d2, hd20, _, hsm2', hB2'⟩ := hfA2_G
    obtain rfl : Bm = Bm2 := Option.some.inj (hB1.symm.trans hB12)
    have hBfeq2 : Bf = Bf2 := LinearMap.BilinForm.ext fun u v => (hBf u v).trans (hBf2 u v).symm
    subst hBfeq2
    have hσ2' := (hσ2_eq σ2' hsm2').symm; subst hσ2'
    let bMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Bm i j)
    let bilQ := ffMatBilin C.ops bMatQ
    have hbil_eq : ∀ u v, C.ρ (bilQ u v) = Bf (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
      rw [ffMatBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hBf]; simp only [bMatQ, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply, vecOf]
    let d_u := Units.mk0 d_sim hd0
    let c2_u := Units.mk0 (k2Q * k2Q * d2) (mul_ne_zero (mul_ne_zero hk2Q0 hk2Q0) hd20)
    refine hbuck_sep nzA hnd_nzA bilQ (fun u v => Bf u v) hbil_eq
      (fun w hw p hp => List.mem_append_right _ (by simpa only [pairs, c2OuterSepPairs, hx, hB1] using List.mem_flatMap.2 ⟨w, hw, hp⟩))
      d_u hd_ne1 (fun u => by rw [hmem_nzA_iff, hmem_nzA_iff, hvec_L]; exact hnz_L u)
      (fun u v => hB_L u v) c2_u (fun u => by rw [hmem_nzA_iff, hmem_nzA_iff, hvec_fA2]; exact hnz_fA2 u)
      (fun u v => by change Bf (k2Q • fA₂ u) (k2Q • fA₂ v) = _; rw [Bf.map_smul, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, hB2']; simp only [c2_u, Units.val_mk0]; ring)
  · -- `.su`: if `d_sim ≠ 1`, `extraPairs` separates; if `d_sim = 1`, `L_h ∈ UV \ SUV` so `det L_h ≠ 1` and `Fu` separates
    obtain ⟨Hm, hH1, fu, σu, hdu, hs2, hne, hpow, hHm, hsu, _⟩ := hpol
    obtain ⟨Hm', hH1', fu', σu', _, _, _, hpow', _, _, σ_L, d_sim, hd0, hsm_L, hH_L⟩ := hh_gam
    have hσL := hσL_refl σ_L hsm_L; subst hσL
    obtain rfl : Hm = Hm' := Option.some.inj (hH1.symm.trans hH1'); obtain rfl : fu = fu' := by omega
    have hσu_eq : σu = σu' := RingEquiv.ext fun x => (hpow x).trans (hpow' x).symm; subst hσu_eq
    by_cases hd1 : d_sim = 1
    · subst hd1
      have hdet1 : LinearEquiv.det L_h ≠ 1 := fun hd => hh_nX (by rw [hsu]; exact ⟨⟨L_h, rfl, fun u v => (hH_L u v).trans (by rw [one_mul, RingEquiv.refl_apply])⟩, L_h, MonoidHom.mem_ker.2 hd, rfl⟩)
      have hQ3 : 3 ≤ Q := by
        have hp2' : 2 ≤ M.p := (Fact.out : M.p.Prime).two_le; have hdQ2 : 2 ≤ M.dQ := by omega
        calc 3 ≤ 2 ^ 2 := by decide
          _ ≤ M.p ^ 2 := Nat.pow_le_pow_left hp2' 2
          _ ≤ M.p ^ M.dQ := Nat.pow_le_pow_right (Fact.out : M.p.Prime).pos hdQ2
      exact hχ_sep hQ3 hdet1
    · have hfA2_G : C.inGammaX fA₂ := hxG2; simp only [C2Ctx.inGammaX, hx] at hfA2_G
      obtain ⟨Hm2, hH12, fu2, σu2, _, _, _, hpow2, _, _, σ2', d2, hd20, hsm2', hB2'⟩ := hfA2_G
      obtain rfl : Hm = Hm2 := Option.some.inj (hH1.symm.trans hH12); obtain rfl : fu = fu2 := by omega
      have hσu2_eq : σu = σu2 := RingEquiv.ext fun x => (hpow x).trans (hpow2 x).symm; subst hσu2_eq
      have hσ2' := (hσ2_eq σ2' hsm2').symm; subst hσ2'
      let hMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Hm i j)
      let frobSU : Fin Q → Fin Q := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
      have hfrob_su : ∀ x, C.ρ (frobSU x) = σu (C.ρ x) := fun x => by
        dsimp only [frobSU]; rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hpow, show M.dQ / 2 = fu by omega]
      let bilQ := ffHermBilin C.ops frobSU hMatQ
      let Hform := fun u v : V => ∑ i, ∑ j, σu (u i) * C.eF (Hm i j) * v j
      have hbil_eq : ∀ u v, C.ρ (bilQ u v) = Hform (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
        rw [ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hfrob_su x).symm)]
        dsimp only [hermFormOfMat, Hform, hMatQ, C2Ctx.ρ, Equiv.trans_apply, vecOf]; simp only [Equiv.symm_apply_apply]
      let singU := nzA.filter fun u => bilQ u u == C.ops.zero
      have hsing_iff : ∀ u, u ∈ singU ↔ vecOf C.ρ u ≠ 0 ∧ Hform (vecOf C.ρ u) (vecOf C.ρ u) = 0 := fun u => by
        simp only [singU, List.mem_filter, hmem_nzA_iff, beq_iff_eq]
        exact and_congr Iff.rfl ⟨fun h => by rw [← hbil_eq, h, C.hT.1], fun h => C.ρ.injective (by rw [hbil_eq, C.hT.1, h])⟩
      let d_u := Units.mk0 d_sim hd0
      let c2_u := Units.mk0 (σu k2Q * k2Q * d2) (mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero σu).2 hk2Q0) hk2Q0) hd20)
      refine hbuck_sep singU (hnd_nzA.filter _) bilQ Hform hbil_eq
        (fun w hw p hp => List.mem_append_right _ (by simpa only [pairs, c2OuterSepPairs, hx, hH1] using List.mem_flatMap.2 ⟨w, hw, hp⟩))
        d_u hd1
        (fun u => by
          rw [hsing_iff, hsing_iff, hvec_L]
          have hHL0 := hH_L (vecOf C.ρ u) (vecOf C.ρ u); dsimp only [LinearEquiv.coe_toEquiv] at hHL0
          rw [RingEquiv.refl_apply] at hHL0; dsimp only [Hform]; rw [hHL0]
          exact and_congr (hnz_L u) ⟨fun h => by rw [h, mul_zero], fun h => mul_eq_zero.1 h |>.resolve_left (by simpa using hd0)⟩)
        (fun u v => hH_L u v) c2_u
        (fun u => by
          rw [hsing_iff, hsing_iff, hvec_fA2]
          have h12 : Hform (k2Q • fA₂ (vecOf C.ρ u)) (k2Q • fA₂ (vecOf C.ρ u)) =
              σu k2Q * (k2Q * (d2 * σ₁ (Hform (vecOf C.ρ u) (vecOf C.ρ u)))) :=
            (herm_smul_left hHm (k2Q : GaloisField M.p M.dQ) _ _).trans (congrArg (σu k2Q * ·)
              ((hHm.2.1 (k2Q : GaloisField M.p M.dQ) _ _).trans (congrArg (k2Q * ·) (hB2' (vecOf C.ρ u) (vecOf C.ρ u)))))
          dsimp only [Hform] at h12 ⊢; rw [h12]
          refine and_congr (hnz_fA2 u) ⟨fun h => by rw [h, map_zero, mul_zero, mul_zero, mul_zero], fun h => by
            have hz := ((mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ((_root_.map_ne_zero σu).2 hk2Q0))).resolve_left hk2Q0)).resolve_left hd20)
            exact σ₁.injective (hz.trans (map_zero σ₁).symm)⟩)
        (fun u v => ((herm_smul_left hHm (k2Q : GaloisField M.p M.dQ) (fA₂ u) ((k2Q : GaloisField M.p M.dQ) • fA₂ v)).trans
          (congrArg (σu k2Q * ·) ((hHm.2.1 (k2Q : GaloisField M.p M.dQ) (fA₂ u) (fA₂ v)).trans (congrArg (k2Q * ·) (hB2' u v))))).trans
          (by dsimp only [c2_u, Units.val_mk0]; ring))
  · -- `.orth`: if `d_sim ≠ 1`, `extraPairs` separates; if `det L_h ≠ 1`, `Fu` separates; else `L_h ∈ SO \ Ω`, separated by `dS`
    obtain ⟨Qm, hQ1, Qform, hQnd, hQeq, hom, _⟩ := hpol
    obtain ⟨Qm', hQ1', Qform', _, hQeq', _, σ_L, d_sim, hd0, hsm_L, hQ_L⟩ := hh_gam
    have hσL := hσL_refl σ_L hsm_L; subst hσL
    obtain rfl : Qm = Qm' := Option.some.inj (hQ1.symm.trans hQ1')
    have hQfeq : Qform = Qform' := QuadraticMap.ext fun u => (hQeq u).trans (hQeq' u).symm; subst hQfeq
    by_cases hd1 : d_sim = 1
    · subst hd1
      by_cases hdet1 : LinearEquiv.det L_h = 1
      · have hLh_SO : L_h.toEquiv ∈ SOV K_Q V Qform := ⟨⟨L_h, rfl, fun u => (hQ_L u).trans (by rw [one_mul, RingEquiv.refl_apply])⟩, L_h, MonoidHom.mem_ker.2 hdet1, rfl⟩
        have hLh_nOm : L_h.toEquiv ∉ OmegaV K_Q V Qform := fun h => hh_nX (hom ▸ h)
        obtain ⟨gSO, hgSO_A0, hgSO_nS0, Qm2, Qform2, e₀, w₀, he0, hw0, hQ2_some, hQ2_nd, hQ2_eq, he0_Q, hw0_nsq, hgSO_tmul, dS, hdS_E, hdS_S0, hdS_gSO, hdS_nz⟩ := hSpin_orth hx
        obtain rfl : Qm = Qm2 := Option.some.inj (hQ1.symm.trans hQ2_some)
        have hQfeq2 : Qform = Qform2 := QuadraticMap.ext fun u => (hQeq u).trans (hQ2_eq u).symm; subst hQfeq2
        obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 M.p M.dQ M.a₀ Qform C.hdQ1 (by omega) hQnd
        obtain ⟨_, hidx_SO, hr_ex⟩ := hodd (hp2 hx)
        obtain ⟨r_vw, hr_SOV, hr_fn, hr_iff⟩ := hr_ex e₀ w₀ (by rw [he0_Q]; exact one_ne_zero) hw0
        have hr_eq : r_vw = ((reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)).toEquiv := Equiv.ext fun x => by
          have hsym : ∀ a b, QuadraticMap.polarBilin Qform a b = QuadraticMap.polarBilin Qform b a := fun a b => by simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
          rw [hr_fn x, hsym x w₀, hsym _ e₀]; rfl
        subst hr_eq
        have hr_nOm : ((reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)).toEquiv ∉ OmegaV K_Q V Qform := fun h =>
          hw0_nsq (by have hsq := hr_iff.1 h; rw [he0_Q, one_div] at hsq; rcases hsq with ⟨u, hu⟩; exact ⟨u⁻¹, by have := congrArg Inv.inv hu; simpa [mul_inv] using this⟩)
        have hquot_Om : ((reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)).toEquiv⁻¹ * L_h.toEquiv ∈ OmegaV K_Q V Qform := by
          let SO := SOV K_Q V Qform; let Om := OmegaV K_Q V Qform; let H := Om.subgroupOf SO
          letI : H.Normal := ⟨fun ⟨x, hx⟩ hxH ⟨g, hg⟩ => by
            change g * x * g⁻¹ ∈ ⁅SO, SO⁆
            have hcomm : g * x * g⁻¹ * x⁻¹ ∈ ⁅SO, SO⁆ := Subgroup.subset_closure ⟨g, hg, x, hx, rfl⟩
            simpa [mul_assoc] using Subgroup.mul_mem _ hcomm hxH⟩
          have hcard2 : Nat.card (SO ⧸ H) = 2 := hidx_SO
          letI : Fintype (SO ⧸ H) := Fintype.ofFinite _
          have hfc2 : Fintype.card (SO ⧸ H) = 2 := by rw [← Nat.card_eq_fintype_card]; exact hcard2
          let q0 : SO ⧸ H := 1; let q1 : SO ⧸ H := QuotientGroup.mk ⟨_, hr_SOV⟩; let q2 : SO ⧸ H := QuotientGroup.mk ⟨_, hLh_SO⟩
          have h01 : q0 ≠ q1 := fun h => hr_nOm ((QuotientGroup.eq_one_iff (⟨_, hr_SOV⟩ : SO)).1 h.symm)
          have h02 : q0 ≠ q2 := fun h => hLh_nOm ((QuotientGroup.eq_one_iff (⟨_, hLh_SO⟩ : SO)).1 h.symm)
          have h12 : q1 = q2 := by
            by_contra hne12
            have h3 : ({q0, q1, q2} : Finset (SO ⧸ H)).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
            have hle := Finset.card_le_univ ({q0, q1, q2} : Finset (SO ⧸ H)); omega
          have hmem : (⟨_, hr_SOV⟩ : SO)⁻¹ * ⟨_, hLh_SO⟩ ∈ H := QuotientGroup.eq.1 h12
          exact hmem
        let s := gSO⁻¹ * h
        have hs_A0 : s ∈ C.A₀ := C.A₀.mul_mem (C.A₀.inv_mem hgSO_A0) hh_A0
        let Ls_V : V ≃ₗ[K_Q] V := L_h.trans ((reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)).symm
        have hs_tmul_all : ∀ (u : C.A) (w : C.B),
            (C.ι.toEquiv.permCongr (C.φ.permCongr s)) (u ⊗ₜ[K_q] w) = C.eA.symm (Ls_V (C.eA u)) ⊗ₜ[K_q] w := by
          intro u w
          let gSO_L := (reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)
          have hgSO_all : ∀ u' w', (C.ι.toEquiv.permCongr (C.φ.permCongr gSO)) (u' ⊗ₜ[K_q] w') = C.eA.symm (gSO_L (C.eA u')) ⊗ₜ[K_q] w' := fun u' w' => by
            let x := C.φ.symm (C.ι.symm (u' ⊗ₜ[K_q] w'))
            have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA u') ⊗ₜ[K_q] C.eB.symm (C.eB w') := by rw [← C.hφ]; simp [x]
            have hL : (C.ι.toEquiv.permCongr (C.φ.permCongr gSO)) (u' ⊗ₜ[K_q] w') = C.ι (M.vecIdx (gSO x)) := by simp [x, Equiv.permCongr_apply, C.hφ]
            exact hL.trans (by have h0 := hgSO_tmul x (C.eA u') (C.eB w') hx; simp only [C.eB.symm_apply_apply] at h0; exact h0)
          have hm : C.ι.toEquiv.permCongr (C.φ.permCongr s) = (C.ι.toEquiv.permCongr (C.φ.permCongr gSO))⁻¹ * (C.ι.toEquiv.permCongr (C.φ.permCongr h)) := by
            change (permCongrHom C.ι.toEquiv) ((permCongrHom C.φ) (gSO⁻¹ * h)) = _; simp only [map_mul, map_inv]; rfl
          rw [hm, Perm.mul_apply, hh_tmul_all]
          apply (C.ι.toEquiv.permCongr (C.φ.permCongr gSO)).injective
          rw [show (C.ι.toEquiv.permCongr (C.φ.permCongr gSO)) ((C.ι.toEquiv.permCongr (C.φ.permCongr gSO))⁻¹ (C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w)) =
              C.eA.symm (L_h (C.eA u)) ⊗ₜ[K_q] w from by simp, hgSO_all]; simp [Ls_V, gSO_L]
        have hs_S0 : s ∈ C.S₀ := hmem_S0_of_X s Ls_V hs_A0 hs_tmul_all (by
          rw [hom]; have hLs_eq : Ls_V.toEquiv = ((reflV Qform w₀ hw0).trans (reflV Qform e₀ he0)).toEquiv⁻¹ * L_h.toEquiv := Equiv.ext fun _ => rfl
          rw [hLs_eq]; exact hquot_Om)
        have hc1_eq := hall_eq dS (List.mem_append_left _ (List.mem_append_right _ hdS_E))
        rw [slpVal, slpVal, SLP.eval_relabel, SLP.eval_relabel] at hc1_eq
        have hcomp : ((fun i => (ℓ i : ℂ)) ∘ ⇑c₁) = ((fun k => (ℓ (c₂ k) : ℂ)) ∘ ⇑gSO) ∘ ⇑s := by ext k; simp [s, h]
        rw [hcomp, hdS_S0 s hs_S0, hdS_gSO] at hc1_eq
        change -dS.eval (fun k => (ℓ (c₂ k) : ℂ)) = dS.eval (fun k => (ℓ (c₂ k) : ℂ)) at hc1_eq
        exact hdS_nz ((mul_eq_zero.1 (by linear_combination hc1_eq : (-1 - 1 : ℂ) * dS.eval (fun k => (ℓ (c₂ k) : ℂ)) = 0)).resolve_left (by norm_num))
      · have hp3 : 3 ≤ M.p := (Fact.out : M.p.Prime).two_le.lt_of_ne (Ne.symm (hp2 hx))
        exact hχ_sep (le_trans hp3 (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)) hdet1
    · have hfA2_G : C.inGammaX fA₂ := hxG2; simp only [C2Ctx.inGammaX, hx] at hfA2_G
      obtain ⟨Qm2, hQ12, Qform2, _, hQeq2, _, σ2', d2, hd20, hsm2', hQ2'⟩ := hfA2_G
      obtain rfl : Qm = Qm2 := Option.some.inj (hQ1.symm.trans hQ12)
      have hQfeq2 : Qform = Qform2 := QuadraticMap.ext fun u => (hQeq u).trans (hQeq2 u).symm; subst hQfeq2
      have hσ2' := (hσ2_eq σ2' hsm2').symm; subst hσ2'
      let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qm i j)
      let bilQ := ffPolarBilin C.ops qMatQ; let Bform := QuadraticMap.polarBilin Qform
      have hbil_eq : ∀ u v, C.ρ (bilQ u v) = Bform (vecOf C.ρ u) (vecOf C.ρ v) := fun u v => by
        rw [ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, polarBilin_eq_sub]
        have hsub : ∀ a b : V, Bform a b = Qform (a + b) - Qform a - Qform b := fun a b => by rw [QuadraticMap.polarBilin_apply_apply]; rfl
        rw [hsub, hQeq, hQeq, hQeq]; simp only [quadFormOfMat, QuadraticMap.coe_mk, qMatQ, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply, vecOf, Pi.add_apply]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs
          · change _ = C.eF (Qm i j) * (C.eF ((zvecEquivFin M.p M.dQ M.hp).symm (u i)) + C.eF ((zvecEquivFin M.p M.dQ M.hp).symm (v i))) * (C.eF ((zvecEquivFin M.p M.dQ M.hp).symm (u j)) + C.eF ((zvecEquivFin M.p M.dQ M.hp).symm (v j))); ring
          · rfl
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> [ring; rfl]
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> [ring; rfl]
      let singO := nzA.filter fun u => evalQuadMat C.ops M.a₀ qMatQ u == C.ops.zero
      have hQ_eval : ∀ u, Qform (vecOf C.ρ u) = C.ρ (evalQuadMat C.ops M.a₀ qMatQ u) := fun u => by
        rw [evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hQeq]
        simp only [quadFormOfMat, QuadraticMap.coe_mk, qMatQ, C2Ctx.ρ, Equiv.trans_apply, Equiv.symm_apply_apply, vecOf]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
      have hsing_iff : ∀ u, u ∈ singO ↔ vecOf C.ρ u ≠ 0 ∧ Qform (vecOf C.ρ u) = 0 := fun u => by
        simp only [singO, List.mem_filter, hmem_nzA_iff, beq_iff_eq]
        exact and_congr Iff.rfl ⟨fun h => by rw [hQ_eval, h, C.hT.1], fun h => C.ρ.injective (by rw [← hQ_eval, C.hT.1, h])⟩
      let d_u := Units.mk0 d_sim hd0
      let c2_u := Units.mk0 (k2Q * k2Q * d2) (mul_ne_zero (mul_ne_zero hk2Q0 hk2Q0) hd20)
      refine hbuck_sep singO (hnd_nzA.filter _) bilQ (fun u v => Bform u v) hbil_eq
        (fun w hw p hp => List.mem_append_right _ (by simpa only [pairs, c2OuterSepPairs, hx, hQ1] using List.mem_flatMap.2 ⟨w, hw, hp⟩))
        d_u hd1
        (fun u => by
          rw [hsing_iff, hsing_iff, hvec_L]
          have hQL0 := hQ_L (vecOf C.ρ u); dsimp only [LinearEquiv.coe_toEquiv] at hQL0; rw [RingEquiv.refl_apply] at hQL0; rw [hQL0]
          exact and_congr (hnz_L u) ⟨fun h => by rw [h, mul_zero], fun h => mul_eq_zero.1 h |>.resolve_left hd0⟩)
        (fun u v => by
          have hQL1 := hQ_L (u + v); have hQL2 := hQ_L u; have hQL3 := hQ_L v
          dsimp only [LinearEquiv.coe_toEquiv] at hQL1 hQL2 hQL3; rw [RingEquiv.refl_apply] at hQL1 hQL2 hQL3
          rw [polarBilin_eq_sub Qform, polarBilin_eq_sub Qform u v, ← map_add, hQL1, hQL2, hQL3]; dsimp only [d_u, Units.val_mk0]; ring)
        c2_u
        (fun u => by
          rw [hsing_iff, hsing_iff, hvec_fA2, Qform.map_smul, smul_eq_mul, hQ2']
          refine and_congr (hnz_fA2 u) ⟨fun h => by rw [h, map_zero, mul_zero, mul_zero], fun h => by
            have hz := mul_eq_zero.1 (by linear_combination h : k2Q * k2Q * d2 * σ₁ (Qform (vecOf C.ρ u)) = 0) |>.resolve_left (mul_ne_zero (mul_ne_zero hk2Q0 hk2Q0) hd20)
            exact σ₁.injective (hz.trans (map_zero σ₁).symm)⟩)
        (fun u v => by
          change Bform (k2Q • fA₂ u) (k2Q • fA₂ v) = _
          rw [Bform.map_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, polarBilin_eq_sub Qform, polarBilin_eq_sub Qform u v, ← hfA2_add, hQ2', hQ2', hQ2']
          simp only [c2_u, Units.val_mk0, map_sub]; ring)

set_option maxHeartbeats 600000 in
lemma c2_extraOpt_and_findFThetaU_complete {O : GOracle} (hO : Level0Spec O)
    (hLit : PrimitiveLiterature) [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (hg : GoodInput f a ℓ) (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x)
    (cosetsA0 : List (Perm (Fin f.natDegree)))
    (hcos_len : 0 < cosetsA0.length) (hcos_one : (1 : Perm (Fin f.natDegree)) ∈ cosetsA0)
    (hcos_mem : ∀ c ∈ cosetsA0, c ∈ C.A₀)
    (hcos_cov : ∀ g ∈ C.A₀, ∃ c ∈ cosetsA0, ∃ s ∈ C.S₀, g = c * s)
    (hcos_uniq : ∀ (i j : Fin cosetsA0.length) (s : Perm (Fin f.natDegree)),
      s ∈ C.S₀ → cosetsA0[i.1]'i.2 = cosetsA0[j.1]'j.2 * s → i = j)
    (gSO? : Option (Perm (Fin f.natDegree)))
    (hSpin : M.polar.xType = .orth → ∃ gSO, gSO? = some gSO ∧ gSO ∈ C.A₀ ∧ gSO ∉ C.S₀ ∧
      ∃ Qmat Q e₀ w₀ he0 hw0, M.polar.omegaQ = some Qmat ∧
        (QuadraticMap.polarBilin Q).Nondegenerate ∧
        (∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
        Q e₀ = 1 ∧ ¬ IsSquare (Q w₀) ∧
        (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
         letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
         ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
           C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Q e₀ he0 (reflV Q w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w))
    (ws : List (ℤ × (Fin 3 → Fin f.natDegree)))
    (hws_sep : ∀ p ∈ c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ,
      slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws p.1) ≠
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws p.2)) :
    let Q := M.p ^ M.dQ; let n := f.natDegree
    let pairs := c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ
    let E_mult := pairs.map fun p => comboMultilinearSLP n 3 ws p.1
    let extraOpt : GProg (Option (List (SLP n))) :=
      match (motive := C2XType → Option (Perm (Fin f.natDegree)) → GProg (Option (List (SLP n))))
        M.polar.xType, gSO? with
      | .orth, some gSO =>
        let eZ := zvecEquivFin M.p M.dQ M.hp
        match M.polar.omegaQ with
        | none => pure none
        | some qMatRaw =>
          let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
          if M.a₀ % 2 == 0 then
            let w0 := stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩
            let s1Pts := ((allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
              evalQuadMat C.ops M.a₀ qMat u == C.ops.one).map fun u =>
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w0 m) (u i)
            if _hs1 : s1Pts.length ≤ n then
              pure (some [vdmSubsetSLP (s1Pts.map varSLP) ((List.finRange n).take s1Pts.length)])
            else pure none
          else
            let sLines := c2SingLinesPV C.eT M C.ops qMat ζ
            if _hsl : sLines.length ≤ n then
              firstSomeM (fun u0 => do
                let dS := c2DeltaProjVdmSLP u0 sLines
                let ok ← cosetsA0.foldlM (fun acc c =>
                  if !acc then pure false else
                    sepTestSLPsP f a (n * cosetsA0.length) [c, c * gSO] [dS]) true
                pure (if ok then some [dS] else none))
                (List.range (cosetsA0.length * sLines.length * sLines.length * Q + 1))
            else pure none
      | _, _ => pure (some [])
    ∃ E_spin, extraOpt.run O = some E_spin ∧
      ∃ E0, (findFThetaU_P f a Q (c2ProjLinesPV C.eT M C.ops ζ) cosetsA0 (E_mult ++ E_spin)
          (cosetsA0.length * (c2ProjLinesPV C.eT M C.ops ζ).length * n + 1)).run O = some E0 ∧
        ∀ P ∈ E0, ∀ s ∈ C.S₀, ∀ x : Fin n → ℂ, P.eval (x ∘ ⇑s) = P.eval x := by
  classical
  intro Q n pairs E_mult extraOpt
  obtain ⟨hv_le, hv_tr⟩ := c2_vTrans_spec C
  have hg0_le : ∀ g ∈ GalLab f ℓ, g C.src0 = C.src0 → g ∈ C.A₀ := fun g hgG hgs => C.g0_le_a0 ⟨hgG, hgs⟩
  have hQ2 : 2 ≤ Q := le_trans (Fact.out : M.p.Prime).two_le (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have hSpin_res : ∃ E_spin, extraOpt.run O = some E_spin ∧
      (∀ P ∈ E_spin, ∀ s ∈ C.S₀, ∀ x : Fin n → ℂ, P.eval (x ∘ ⇑s) = P.eval x) ∧
      (M.polar.xType = .orth → ∃ gSO ∈ C.A₀, gSO ∉ C.S₀ ∧
        ∃ Qmat Qform e₀ w₀ he0 hw0, M.polar.omegaQ = some Qmat ∧
          (QuadraticMap.polarBilin Qform).Nondegenerate ∧
          (∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
          Qform e₀ = 1 ∧ ¬ IsSquare (Qform w₀) ∧
          (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
           ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
             C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) ∧
          ∃ dS ∈ E_spin, (∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑s) = dS.eval x) ∧
            (∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑gSO) = -dS.eval x) ∧
            ∀ c ∈ cosetsA0, dS.eval (fun k => (ℓ (c k) : ℂ)) ≠ 0) := by
    by_cases hxt : M.polar.xType = .orth
    · obtain ⟨gSO, hgSO_eq, hgSO_A0, hgSO_nS0, Qmat, Qform, e₀, w₀, he0, hw0, hQ_some, hQnd, hQeq,
        he0_Q, hw0_nsq, hgSO_tmul⟩ := hSpin hxt
      have hfold_true : ∀ {l : List (Perm (Fin n))} {P : Perm (Fin n) → GProg Bool},
          (∀ c ∈ l, (P c).run O = true) → ∀ acc : Bool,
          (l.foldlM (fun acc c => if !acc then pure false else P c) acc).run O = acc := by
        intro l P hP acc; induction l generalizing acc with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.foldlM_cons, Prog.run_bind]
          cases acc
          · simp only [Bool.not_false, ↓reduceIte, Prog.run_pure']
            clear hP ih
            induction tl with
            | nil => simp
            | cons _ tl' ih' => simp only [List.foldlM_cons, Prog.run_bind, Bool.not_false, ↓reduceIte, Prog.run_pure']; exact ih'
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hP hd List.mem_cons_self]
            exact ih (fun c hc => hP c (List.mem_cons_of_mem _ hc)) true
      have hfold_sound : ∀ {l : List (Perm (Fin n))} {P : Perm (Fin n) → GProg Bool} {acc : Bool},
          (l.foldlM (fun acc c => if !acc then pure false else P c) acc).run O = true →
          acc = true ∧ ∀ c ∈ l, (P c).run O = true := by
        intro l P acc hrun; induction l generalizing acc with
        | nil => simp only [List.foldlM_nil, Prog.run_pure'] at hrun; exact ⟨hrun, fun _ h => by simp at h⟩
        | cons hd tl ih =>
          simp only [List.foldlM_cons, Prog.run_bind] at hrun
          cases acc
          · simp only [Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun
            obtain ⟨hf, _⟩ := ih hrun; cases hf
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun
            have ⟨hhead, htl⟩ := ih hrun
            refine ⟨rfl, fun c hc => ?_⟩
            rcases List.mem_cons.1 hc with rfl | hc'
            · exact hhead
            · exact htl c hc'
      clear hSpin
      dsimp only [extraOpt]; rw [hxt, hgSO_eq, hQ_some]; dsimp only
      by_cases ha_even : M.a₀ % 2 = 0
      · have ha_b : (M.a₀ % 2 == 0) = true := beq_iff_eq.2 ha_even
        simp only [ha_b, ↓reduceIte]
        obtain ⟨hs1_len, _, hd_S0, hd_gSO, hd_inj⟩ :=
          c2_Espin_even_props C (hp2 hxt) hxt ha_even hQ_some hQnd hQeq he0_Q hw0_nsq hgSO_tmul
        have hs1_len' : (((allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
            evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) u == C.ops.one).map fun u =>
              c2FromTensorQ M C.eT fun i m => C.ops.mul (stdBasisVecQ C.ops M.b ⟨0, by have := M.hb; omega⟩ m) (u i)).length ≤ n :=
          hs1_len
        simp only [hs1_len', ↓reduceDIte]
        refine ⟨_, Prog.run_pure' O _, ?_, fun _ => ?_⟩
        · intro P hP s hs x; simp only [List.mem_singleton] at hP; subst hP; exact hd_S0 s hs x
        · refine ⟨gSO, hgSO_A0, hgSO_nS0, Qmat, Qform, e₀, w₀, he0, hw0, rfl, hQnd, hQeq,
            he0_Q, hw0_nsq, hgSO_tmul, _, List.mem_singleton.2 rfl, hd_S0, hd_gSO, fun c _ => hd_inj _ fun i j hij =>
              c.injective (ℓ.injective (Subtype.ext hij))⟩
      · have ha_odd : M.a₀ % 2 = 1 := by omega
        have ha_b : (M.a₀ % 2 == 0) = false := beq_false_of_ne (by omega)
        simp only [ha_b, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hs_len, hd_S0, hd_gSO, hu0_ex⟩ :=
          c2_Espin_odd_props C (hp2 hxt) hxt ha_odd hζ0 hζ hQ_some hQnd hQeq he0_Q hw0_nsq hgSO_tmul
        have hs_len' : (c2SingLinesPV C.eT M C.ops (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) ζ).length ≤ n :=
          hs_len
        simp only [hs_len', ↓reduceDIte]
        obtain ⟨u0, hu0_mem, hu0_nz⟩ := hu0_ex cosetsA0 (fun i => (ℓ i : ℂ)) (fun i j hij => ℓ.injective (Subtype.ext hij))
        let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
        let sLines := c2SingLinesPV C.eT M C.ops qMat ζ
        have hstep_ok : (do
            let dS := c2DeltaProjVdmSLP u0 sLines
            let ok ← cosetsA0.foldlM (fun acc c =>
              if !acc then pure false else
                sepTestSLPsP f a (n * cosetsA0.length) [c, c * gSO] [dS]) true
            pure (if ok then some [dS] else none)).run O = some [c2DeltaProjVdmSLP u0 sLines] := by
          simp only [Prog.run_bind, Prog.run_pure']
          have hall_c : ∀ c ∈ cosetsA0,
              (sepTestSLPsP f a (n * cosetsA0.length) [c, c * gSO] [c2DeltaProjVdmSLP u0 sLines]).run O = true := by
            intro c hc
            let dS := c2DeltaProjVdmSLP u0 sLines
            obtain ⟨R, hRcc, hRint, hRcard, hRnorm, hRcov⟩ :=
              conjClosed_of_galLab_closed hg C.src0 M.transGens hv_le (fun v => let ⟨t, ht, htv, _⟩ := hv_tr v; ⟨t, ht, htv⟩)
                C.S₀ C.A₀ hg0_le cosetsA0 hcos_mem hcos_cov dS (hd_S0 u0)
            refine sepTestSLPsP_complete hO hg (n * cosetsA0.length) [c, c * gSO] [dS] ?_ ?_
            · intro Q' hQ'
              rw [List.mem_singleton] at hQ'; subst hQ'
              refine ⟨R, hRcc, hRint, hRcard, hRnorm, fun σ hσ => ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
              rcases hσ with hσc | hσg
              · rw [hσc]; exact hRcov c hc
              · rw [hσg]
                obtain ⟨c', hc', s', hs', hcs⟩ := hcos_cov (c * gSO) (C.A₀.mul_mem (hcos_mem c hc) hgSO_A0)
                have hval : slpVal ℓ (dS.relabel ⇑(c * gSO)) = slpVal ℓ (dS.relabel ⇑c') := by
                  rw [hcs]; simp only [slpVal, SLP.eval_relabel, Perm.coe_mul, Function.comp_def]
                  exact hd_S0 u0 s' hs' (fun k => (ℓ (c' k) : ℂ))
                rw [hval]; exact hRcov c' hc'
            · intro i j hij
              refine ⟨dS, List.mem_singleton.2 rfl, ?_⟩
              have hne_val : slpVal ℓ (dS.relabel ⇑c) ≠ slpVal ℓ (dS.relabel ⇑(c * gSO)) := fun h => by
                simp only [slpVal, SLP.eval_relabel] at h
                have hcomp : ((fun i : Fin f.natDegree => (ℓ i : ℂ)) ∘ ⇑(c * gSO)) =
                    ((fun i : Fin f.natDegree => (ℓ i : ℂ)) ∘ ⇑c) ∘ ⇑gSO := by
                  ext k; simp
                rw [hcomp, hd_gSO u0] at h
                have hnz := hu0_nz c hc
                simp only [Function.comp_def] at hnz
                exact hnz (by
                  have h2 : (1 - (-1) : ℂ) * dS.eval ((fun i : Fin f.natDegree => (ℓ i : ℂ)) ∘ ⇑c) = 0 := by
                    linear_combination h
                  exact (mul_eq_zero.1 h2).resolve_left (by norm_num))
              fin_cases i <;> fin_cases j
              · exact absurd rfl hij
              · exact hne_val
              · exact hne_val.symm
              · exact absurd rfl hij
          rw [hfold_true hall_c true]; rfl
        have hrun_ex := firstSomeM_isSome
          (g := fun u0 => do
            let dS := c2DeltaProjVdmSLP u0 sLines
            let ok ← cosetsA0.foldlM (fun acc c =>
              if !acc then pure false else
                sepTestSLPsP f a (n * cosetsA0.length) [c, c * gSO] [dS]) true
            pure (if ok then some [dS] else none))
          hu0_mem hstep_ok
        obtain ⟨E_spin, hE_run⟩ := hrun_ex
        obtain ⟨u', _, hu'_eq⟩ := firstSomeM_eq_some hE_run
        simp only [Prog.run_bind, Prog.run_pure'] at hu'_eq
        split_ifs at hu'_eq with hok'
        cases hu'_eq
        have ⟨_, hok_all⟩ := hfold_sound hok'
        refine ⟨[c2DeltaProjVdmSLP u' sLines], hE_run, fun P hP s hs x => by
            simp only [List.mem_singleton] at hP; subst hP; exact hd_S0 u' s hs x,
          fun _ => ⟨gSO, hgSO_A0, hgSO_nS0, Qmat, Qform, e₀, w₀, he0, hw0, rfl, hQnd, hQeq,
            he0_Q, hw0_nsq, hgSO_tmul, _, List.mem_singleton.2 rfl, hd_S0 u', hd_gSO u', fun c hc => ?_⟩⟩
        have hsnd := sepTestSLPsP_sound hO hg (n * cosetsA0.length) [c, c * gSO] [c2DeltaProjVdmSLP u' sLines] (hok_all c hc)
        have hne12 := hsnd ⟨0, by simp⟩ ⟨1, by simp⟩ (Fin.ne_of_lt (by decide : (0 : ℕ) < 1))
        simp only [List.mem_singleton] at hne12
        obtain ⟨_, rfl, hne_val⟩ := hne12
        intro hz; apply hne_val
        change slpVal ℓ ((c2DeltaProjVdmSLP u' sLines).relabel ⇑c) =
          slpVal ℓ ((c2DeltaProjVdmSLP u' sLines).relabel ⇑(c * gSO))
        simp only [slpVal, SLP.eval_relabel]
        have hcomp1 : ((fun i : Fin f.natDegree => (ℓ i : ℂ)) ∘ ⇑c) = (fun k => (ℓ (c k) : ℂ)) := rfl
        have hcomp2 : ((fun i : Fin f.natDegree => (ℓ i : ℂ)) ∘ ⇑(c * gSO)) = (fun k => (ℓ (c k) : ℂ)) ∘ ⇑gSO := by
          ext k; simp
        rw [hcomp1, hcomp2, hd_gSO u', hz, neg_zero]
    · clear hSpin
      have hextra_eq : extraOpt = pure (some []) := by
        dsimp only [extraOpt]
        cases h1 : M.polar.xType with
        | orth => exact absurd h1 hxt
        | sl => cases gSO? <;> rfl
        | sp => cases gSO? <;> rfl
        | su => cases gSO? <;> rfl
      rw [hextra_eq]
      exact ⟨[], Prog.run_pure' O _, fun _ h => by simp at h, fun h => absurd h hxt⟩
  obtain ⟨E_spin, hE_spin_run, hE_spin_inv, hSpin_orth⟩ := hSpin_res
  let ξ := Complex.exp (2 * Real.pi * Complex.I / ((Q - 1 : ℕ) : ℂ))
  have hξ : IsPrimitiveRoot ξ (Q - 1) := Complex.isPrimitiveRoot_exp (Q - 1) (by omega)
  obtain ⟨u₀, hu₀_lt, hu₀_nz⟩ := c2_exists_u0_all_cosets C hζ0 hζ cosetsA0 hcos_one
    (fun i => (ℓ i : ℂ)) (fun i j hij => ℓ.injective (Subtype.ext hij)) hξ
  have hE_base_inv : ∀ P ∈ E_mult ++ E_spin, ∀ s ∈ C.S₀, ∀ x : Fin n → ℂ, P.eval (x ∘ ⇑s) = P.eval x := fun P hP s hs x => by
    rcases List.mem_append.1 hP with hPm | hPs
    · exact c2_Emult_S0_inv C ws P hPm s hs x
    · exact hE_spin_inv P hPs s hs x
  have hconj : ∀ Q' ∈ (E_mult ++ E_spin) ++ (fThetaCycSLPP n (Q - 1) (c2ProjLinesPV C.eT M C.ops ζ) u₀).run O,
      ∃ R : Finset ℂ, ConjClosed R ∧ (∀ x ∈ R, IsIntegral ℤ x) ∧
        R.card ≤ n * cosetsA0.length ∧ (∀ x ∈ R, ‖x‖ ≤ 2 ^ (slpΔ Q' * (polySize f + 2))) ∧
        ∀ σ ∈ cosetsA0, slpVal ℓ (Q'.relabel ⇑σ) ∈ R := fun Q' hQ' => by
    refine conjClosed_of_galLab_closed hg C.src0 M.transGens hv_le
      (fun v => let ⟨t, ht, htv, _⟩ := hv_tr v; ⟨t, ht, htv⟩) C.S₀ C.A₀ hg0_le cosetsA0 hcos_mem hcos_cov Q' ?_
    intro s hs x
    rcases List.mem_append.1 hQ' with hQb | hQf
    · exact hE_base_inv Q' hQb s hs x
    · exact c2_fTheta_S0_inv C hζ0 hζ O u₀ Q' hQf s hs x
  have hsep : ∀ i j : Fin cosetsA0.length, i ≠ j →
      ∃ Q' ∈ (E_mult ++ E_spin) ++ (fThetaCycSLPP n (Q - 1) (c2ProjLinesPV C.eT M C.ops ζ) u₀).run O,
        slpVal ℓ (Q'.relabel ⇑(cosetsA0[i.1]'i.2)) ≠ slpVal ℓ (Q'.relabel ⇑(cosetsA0[j.1]'j.2)) := by
    intro i j hij
    let c₁ := cosetsA0[i.1]'i.2
    let c₂ := cosetsA0[j.1]'j.2
    have hdiff : c₂⁻¹ * c₁ ∉ C.S₀ := fun hm => hij (hcos_uniq i j (c₂⁻¹ * c₁) hm (by dsimp only [c₁, c₂]; group))
    have hSp_orth : M.polar.xType = .orth → ∃ gSO ∈ C.A₀, gSO ∉ C.S₀ ∧
        ∃ Qmat Qform e₀ w₀ he0 hw0, M.polar.omegaQ = some Qmat ∧
          (QuadraticMap.polarBilin Qform).Nondegenerate ∧
          (∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) ∧
          Qform e₀ = 1 ∧ ¬ IsSquare (Qform w₀) ∧
          (letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
           letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
           ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
             C.ι (M.vecIdx (gSO x)) = C.eA.symm (reflV Qform e₀ he0 (reflV Qform w₀ hw0 u)) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) ∧
          ∃ dS ∈ E_spin, (∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑s) = dS.eval x) ∧
            (∀ x : Fin f.natDegree → ℂ, dS.eval (x ∘ ⇑gSO) = -dS.eval x) ∧
            dS.eval (fun k => (ℓ (c₂ k) : ℂ)) ≠ 0 := fun hx => by
      obtain ⟨gSO, hgSO_A0, hgSO_nS0, Qmat, Qform, e₀, w₀, he0, hw0, hQ_some, hQnd, hQeq,
        he0_Q, hw0_nsq, hgSO_tmul, dS, hdS_E, hdS_S0, hdS_gSO, hdS_nz⟩ := hSpin_orth hx
      exact ⟨gSO, hgSO_A0, hgSO_nS0, Qmat, Qform, e₀, w₀, he0, hw0, hQ_some, hQnd, hQeq,
        he0_Q, hw0_nsq, hgSO_tmul, dS, hdS_E, hdS_S0, hdS_gSO, hdS_nz c₂ (List.getElem_mem j.2)⟩
    have hcs := c2_coset_sep (O := O) C hLit hp2 hζ0 hζ ws hws_sep E_spin c₁ c₂
      (hcos_mem c₁ (List.getElem_mem i.2)) (hcos_mem c₂ (List.getElem_mem j.2)) hdiff hSp_orth
      u₀ hξ (hu₀_nz c₂ (List.getElem_mem j.2))
    simpa only [List.append_assoc] using hcs
  obtain ⟨E0, hE0⟩ := findFThetaU_P_complete hO hg Q (c2ProjLinesPV C.eT M C.ops ζ) cosetsA0 (E_mult ++ E_spin)
    (cosetsA0.length * (c2ProjLinesPV C.eT M C.ops ζ).length * n + 1) u₀ hu₀_lt hconj hsep
  refine ⟨E_spin, hE_spin_run, E0, hE0, fun P hP s hs x => ?_⟩
  obtain ⟨u', _, rfl, _⟩ := findFThetaU_P_sound O Q (c2ProjLinesPV C.eT M C.ops ζ) cosetsA0 (E_mult ++ E_spin) _ hE0
  rcases List.mem_append.1 hP with hPb | hPf
  · exact hE_base_inv P hPb s hs x
  · exact c2_fTheta_S0_inv C hζ0 hζ O u' P hPf s hs x




end SepMain

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

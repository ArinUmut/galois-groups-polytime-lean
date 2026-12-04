import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.OrbitGeom

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

noncomputable section

/-! ### 2. Lower bounds on `|SLV|`, `|GOV|`, `|SUV|`, `|Sp|` -/

/-- `q^(d^2 - d - 1) ≤ |SL_d(q)|` for `d ≥ 1`. -/
theorem card_SLV_ge_pow {K : Type*} [Field K] [Fintype K] {d : ℕ} (hd : 1 ≤ d) :
    (Fintype.card K) ^ (d * d - d - 1) ≤ Nat.card (SLV K (Fin d → K)) := by
  have _ : NeZero d := ⟨by omega⟩
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hmul := card_SLV_mul K d
  rw [card_GLV] at hmul
  have hterm : ∀ i : Fin d, (Fintype.card K) ^ (d - 1) ≤ (Fintype.card K) ^ d - (Fintype.card K) ^ i.1 := by
    intro i
    have hi : (Fintype.card K) ^ i.1 ≤ (Fintype.card K) ^ (d - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : (Fintype.card K) ^ d = Fintype.card K * (Fintype.card K) ^ (d - 1) := by
      rw [← pow_succ', show d - 1 + 1 = d by omega]
    have h2 : 2 * (Fintype.card K) ^ (d - 1) ≤ (Fintype.card K) ^ d := by
      rw [hpow]; exact Nat.mul_le_mul_right _ hq2
    omega
  have hprod : (Fintype.card K) ^ (d * (d - 1)) ≤ ∏ i : Fin d, ((Fintype.card K) ^ d - (Fintype.card K) ^ i.1) := by
    calc (Fintype.card K) ^ (d * (d - 1)) = ∏ _i : Fin d, (Fintype.card K) ^ (d - 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      _ ≤ ∏ i : Fin d, ((Fintype.card K) ^ d - (Fintype.card K) ^ i.1) := Finset.prod_le_prod' fun i _ => hterm i
  have h1 : (Fintype.card K) ^ (d * d - d - 1) * (Fintype.card K - 1) ≤
      Nat.card (SLV K (Fin d → K)) * (Fintype.card K - 1) := by
    rcases Nat.lt_or_ge d 2 with hdlt | hd2
    · have hexp : d * d - d - 1 = 0 := by interval_cases d <;> norm_num
      rw [hexp, pow_zero, one_mul]
      exact Nat.le_mul_of_pos_left _ Nat.card_pos
    · rw [hmul]
      calc (Fintype.card K) ^ (d * d - d - 1) * (Fintype.card K - 1)
          ≤ (Fintype.card K) ^ (d * d - d - 1) * Fintype.card K := Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
        _ = (Fintype.card K) ^ (d * d - d - 1 + 1) := (pow_succ _ _).symm
        _ ≤ (Fintype.card K) ^ (d * (d - 1)) := by
            apply Nat.pow_le_pow_right (by omega)
            have hdd : d * (d - 1) = d * d - d := by rw [Nat.mul_sub_left_distrib, mul_one]
            have h2 : 2 ≤ d * (d - 1) := by simpa using Nat.mul_le_mul hd2 (show 1 ≤ d - 1 by omega)
            omega
        _ ≤ ∏ i : Fin d, ((Fintype.card K) ^ d - (Fintype.card K) ^ i.1) := hprod
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

/-- Hyperbolic-pair induction lower bound: `q^{d(d-2)/2} ≤ |GOV(W, Q)|`. -/
theorem card_GOV_ge_pow (hWitt : WittGeneral) {K : Type} [Field K] [Fintype K] {d : ℕ}
    (Q : QuadraticForm K (Fin d → K)) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    (Fintype.card K) ^ (d * (d - 2) / 2) ≤ Nat.card (GOV K (Fin d → K) Q) := by
  revert Q hQ
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Q hQ
    rcases Nat.lt_or_ge d 3 with hlt | h3
    · have hexp : d * (d - 2) / 2 = 0 := by interval_cases d <;> norm_num
      rw [hexp, pow_zero]; exact Nat.card_pos
    · let V := Fin d → K
      obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ
        (by rw [Module.finrank_fin_fun]; exact h3)
      have hfe : QuadraticMap.polarBilin Q f e = 1 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
          ← QuadraticMap.polarBilin_apply_apply]; exact hef
      have he_self : QuadraticMap.polarBilin Q e e = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
      have hf_self : QuadraticMap.polarBilin Q f f = 0 := by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
      let H : Submodule K V := K ∙ e ⊔ K ∙ f
      let U : Submodule K V :=
        LinearMap.ker (QuadraticMap.polarBilin Q e) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q f)
      have hHU_disj : Disjoint H U := by
        rw [Submodule.disjoint_def]; intro x hxH hxU
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have h1 : QuadraticMap.polarBilin Q e (c₁ • e + c₂ • f) = 0 := hxU.1
        have h2 : QuadraticMap.polarBilin Q f (c₁ • e + c₂ • f) = 0 := hxU.2
        simp only [map_add, map_smul, smul_eq_mul, he_self, hf_self, hef, hfe, mul_zero, mul_one,
          zero_add, add_zero] at h1 h2
        rw [h1, h2]; simp
      have hHU_sup : H ⊔ U = ⊤ := by
        rw [eq_top_iff]; intro v _
        let c₁ := QuadraticMap.polarBilin Q f v
        let c₂ := QuadraticMap.polarBilin Q e v
        have hu : v - (c₁ • e + c₂ • f) ∈ U := by
          constructor <;> change QuadraticMap.polarBilin Q _ _ = 0 <;>
            simp only [c₁, c₂, map_sub, map_add, map_smul, smul_eq_mul, he_self, hf_self, hef, hfe,
              mul_zero, mul_one, zero_add, add_zero, sub_self]
        have hmem : (c₁ • e + c₂ • f) + (v - (c₁ • e + c₂ • f)) ∈ H ⊔ U :=
          Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
            (Submodule.smul_mem _ _ (Submodule.subset_span rfl))) hu
        simpa using hmem
      have hUdim : Module.finrank K U = d - 2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
        rw [hHU_sup, hHU_disj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
        have hHdim : Module.finrank K H = 2 := by
          have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
            have h1 := congrArg (QuadraticMap.polarBilin Q e) hst
            have h2 := congrArg (QuadraticMap.polarBilin Q f) hst
            simp only [map_add, map_smul, map_zero, smul_eq_mul, he_self, hf_self, hef, hfe,
              mul_zero, mul_one, zero_add, add_zero] at h1 h2
            exact ⟨h2, h1⟩
          have hsp : Submodule.span K (Set.range ![e, f]) = H := by
            have hr : Set.range ![e, f] = {e, f} := by
              ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
            rw [hr, Submodule.span_insert]
          rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        omega
      -- Transport `U` to `Fin (d - 2) → K` and apply IH.
      let eU : (Fin (d - 2) → K) ≃ₗ[K] U :=
        (LinearEquiv.funCongrLeft K K (finCongr hUdim)).trans (Module.finBasis K U).equivFun.symm
      let QU : QuadraticForm K (Fin (d - 2) → K) := Q.comp (U.subtype.comp eU.toLinearMap)
      have hQUnd : (QuadraticMap.polarBilin QU).Nondegenerate := by
        have hsep : (QuadraticMap.polarBilin QU).SeparatingLeft := by
          intro u hu
          have hu0 : (eU u).1 = 0 := hQ.1 (eU u).1 fun w => by
            obtain ⟨h, hh, u', hu', rfl⟩ := Submodule.mem_sup.1 (show w ∈ H ⊔ U by rw [hHU_sup]; trivial)
            rw [map_add]
            have h1 : QuadraticMap.polarBilin Q (eU u).1 h = 0 := by
              obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hh
              obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
              obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
              have h1e : QuadraticMap.polarBilin Q (eU u).1 e = 0 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact (eU u).2.1
              have h1f : QuadraticMap.polarBilin Q (eU u).1 f = 0 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact (eU u).2.2
              rw [map_add, map_smul, map_smul, h1e, h1f]; simp
            have h2 : QuadraticMap.polarBilin Q (eU u).1 u' = 0 := by
              have := hu (eU.symm ⟨u', hu'⟩)
              simpa [QU, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using this
            rw [h1, h2, add_zero]
          exact eU.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU)).symm))
        exact ⟨hsep, fun u hu => hsep u fun w => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
            ← QuadraticMap.polarBilin_apply_apply]; exact hu w⟩
      have hIH := ih (d - 2) (by omega) QU hQUnd
      -- Embed `GOV QU` into `Stab_{GOV Q} (e, f)`.
      let StabEF : Subgroup (GOV K V Q) :=
        { carrier := {g | g.1 e = e ∧ g.1 f = f}
          one_mem' := ⟨rfl, rfl⟩
          mul_mem' := fun {a b} ha hb => ⟨by change a.1 (b.1 e) = e; rw [hb.1, ha.1],
            by change a.1 (b.1 f) = f; rw [hb.2, ha.2]⟩
          inv_mem' := fun {g} hg => ⟨g.1.injective (by simp [hg.1]), g.1.injective (by simp [hg.2])⟩ }
      have hStab_ge : Nat.card (GOV K (Fin (d - 2) → K) QU) ≤ Nat.card StabEF := by
        -- For `g ∈ GOV QU`, define `L : V ≃ₗ V` fixing `H` and acting as `eU ∘ g ∘ eU⁻¹` on `U`.
        let projU : V →ₗ[K] U :=
          { toFun := fun v => ⟨v - ((QuadraticMap.polarBilin Q f v) • e + (QuadraticMap.polarBilin Q e v) • f), by
              constructor <;> change QuadraticMap.polarBilin Q _ _ = 0 <;>
                simp only [map_sub, map_add, map_smul, smul_eq_mul, he_self, hf_self, hef, hfe,
                  mul_zero, mul_one, zero_add, add_zero, sub_self]⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        have hdecomp : ∀ v : V, v = (QuadraticMap.polarBilin Q f v) • e +
            (QuadraticMap.polarBilin Q e v) • f + (projU v).1 := fun v => by
          change v = _ + (v - _); abel
        let lift : GOV K (Fin (d - 2) → K) QU → StabEF := fun g =>
          let Lg := Classical.choose g.2
          have hLg := Classical.choose_spec g.2
          let L : V ≃ₗ[K] V :=
            { toFun := fun v => (QuadraticMap.polarBilin Q f v) • e +
                (QuadraticMap.polarBilin Q e v) • f + (eU (Lg (eU.symm (projU v)))).1
              invFun := fun v => (QuadraticMap.polarBilin Q f v) • e +
                (QuadraticMap.polarBilin Q e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1
              map_add' := fun x y => by simp [add_smul]; abel
              map_smul' := fun c x => by simp [smul_add, smul_smul]
              left_inv := fun v => by
                have hu1 : QuadraticMap.polarBilin Q e (eU (Lg (eU.symm (projU v)))).1 = 0 :=
                  (eU (Lg (eU.symm (projU v)))).2.1
                have hu2 : QuadraticMap.polarBilin Q f (eU (Lg (eU.symm (projU v)))).1 = 0 :=
                  (eU (Lg (eU.symm (projU v)))).2.2
                have hpf : QuadraticMap.polarBilin Q f ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg (eU.symm (projU v)))).1) =
                    QuadraticMap.polarBilin Q f v := by
                  simp only [map_add, map_smul, smul_eq_mul, hfe, hf_self, hu2, mul_one, mul_zero,
                    add_zero, zero_add]
                have hpe : QuadraticMap.polarBilin Q e ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg (eU.symm (projU v)))).1) =
                    QuadraticMap.polarBilin Q e v := by
                  simp only [map_add, map_smul, smul_eq_mul, hef, he_self, hu1, mul_one, mul_zero,
                    add_zero, zero_add]
                have hpr : projU ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg (eU.symm (projU v)))).1) =
                    eU (Lg (eU.symm (projU v))) := Subtype.ext (by
                      change (_ + _ + _) - (_ • e + _ • f) = _
                      rw [hpf, hpe]; abel)
                change _ • e + _ • f + (eU (Lg.symm (eU.symm (projU _)))).1 = v
                rw [hpf, hpe, hpr, eU.symm_apply_apply, Lg.symm_apply_apply, eU.apply_symm_apply]
                exact (hdecomp v).symm
              right_inv := fun v => by
                have hu1 : QuadraticMap.polarBilin Q e (eU (Lg.symm (eU.symm (projU v)))).1 = 0 :=
                  (eU (Lg.symm (eU.symm (projU v)))).2.1
                have hu2 : QuadraticMap.polarBilin Q f (eU (Lg.symm (eU.symm (projU v)))).1 = 0 :=
                  (eU (Lg.symm (eU.symm (projU v)))).2.2
                have hpf : QuadraticMap.polarBilin Q f ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) =
                    QuadraticMap.polarBilin Q f v := by
                  simp only [map_add, map_smul, smul_eq_mul, hfe, hf_self, hu2, mul_one, mul_zero,
                    add_zero, zero_add]
                have hpe : QuadraticMap.polarBilin Q e ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) =
                    QuadraticMap.polarBilin Q e v := by
                  simp only [map_add, map_smul, smul_eq_mul, hef, he_self, hu1, mul_one, mul_zero,
                    add_zero, zero_add]
                have hpr : projU ((QuadraticMap.polarBilin Q f v) • e +
                    (QuadraticMap.polarBilin Q e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) =
                    eU (Lg.symm (eU.symm (projU v))) := Subtype.ext (by
                      change (_ + _ + _) - (_ • e + _ • f) = _
                      rw [hpf, hpe]; abel)
                change _ • e + _ • f + (eU (Lg (eU.symm (projU _)))).1 = v
                rw [hpf, hpe, hpr, eU.symm_apply_apply, Lg.apply_symm_apply, eU.apply_symm_apply]
                exact (hdecomp v).symm }
          have hQL : ∀ v, Q (L v) = Q v := fun v => by
            have hQsum : ∀ (a b : K) (u : U), Q (a • e + b • f + u.1) = a * b + Q u.1 := fun a b u => by
              have hue : QuadraticMap.polarBilin Q e u.1 = 0 := u.2.1
              have huf : QuadraticMap.polarBilin Q f u.1 = 0 := u.2.2
              rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
                hee, hff, smul_zero, smul_zero, zero_add, zero_add,
                ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                hef, hue, huf]; ring
            change Q (_ + _ + (eU (Lg (eU.symm (projU v)))).1) = Q v
            rw [hQsum, show Q (eU (Lg (eU.symm (projU v)))).1 = QU (Lg (eU.symm (projU v))) from rfl,
              hLg.2, show QU (eU.symm (projU v)) = Q (projU v).1 from by simp [QU]]
            conv_rhs => rw [hdecomp v, hQsum]
          ⟨⟨L.toEquiv, L, rfl, hQL⟩,
            by
              have hp0 : projU e = 0 := Subtype.ext (by
                change e - (QuadraticMap.polarBilin Q f e • e + QuadraticMap.polarBilin Q e e • f) = 0
                rw [hfe, he_self, one_smul, zero_smul, add_zero, sub_self])
              change QuadraticMap.polarBilin Q f e • e + QuadraticMap.polarBilin Q e e • f +
                (eU (Lg (eU.symm (projU e)))).1 = e
              rw [hfe, he_self, hp0, map_zero, map_zero, map_zero]; simp,
            by
              have hp0 : projU f = 0 := Subtype.ext (by
                change f - (QuadraticMap.polarBilin Q f f • e + QuadraticMap.polarBilin Q e f • f) = 0
                rw [hf_self, hef, zero_smul, one_smul, zero_add, sub_self])
              change QuadraticMap.polarBilin Q f f • e + QuadraticMap.polarBilin Q e f • f +
                (eU (Lg (eU.symm (projU f)))).1 = f
              rw [hf_self, hef, hp0, map_zero, map_zero, map_zero]; simp⟩
        refine Nat.card_le_card_of_injective lift fun g₁ g₂ h => Subtype.ext (Equiv.ext fun x => ?_)
        have hval := congrArg (fun z : StabEF => z.1.1 (eU x).1) h
        have hpr : projU (eU x).1 = eU x := Subtype.ext (by
          change (eU x).1 - (QuadraticMap.polarBilin Q f (eU x).1 • e +
            QuadraticMap.polarBilin Q e (eU x).1 • f) = (eU x).1
          rw [(eU x).2.1, (eU x).2.2, zero_smul, zero_smul, add_zero, sub_zero])
        change QuadraticMap.polarBilin Q f (eU x).1 • e + QuadraticMap.polarBilin Q e (eU x).1 • f +
            (eU ((Classical.choose g₁.2) (eU.symm (projU (eU x).1)))).1 =
          QuadraticMap.polarBilin Q f (eU x).1 • e + QuadraticMap.polarBilin Q e (eU x).1 • f +
            (eU ((Classical.choose g₂.2) (eU.symm (projU (eU x).1)))).1 at hval
        rw [(eU x).2.1, (eU x).2.2, zero_smul, zero_smul, add_zero, zero_add, zero_add,
          hpr, eU.symm_apply_apply] at hval
        have heq := eU.injective (Subtype.ext hval)
        rw [(Classical.choose_spec g₁.2).1, (Classical.choose_spec g₂.2).1]
        exact heq
      -- Count hyperbolic pairs `(e', f')` in `V`: `≥ (q - 1) * q^(2d - 4)`.
      let Hyp := {p : V × V // Q p.1 = 0 ∧ Q p.2 = 0 ∧ QuadraticMap.polarBilin Q p.1 p.2 = 1}
      have hHyp_ge : (Fintype.card K - 1) * (Fintype.card K) ^ (2 * d - 4) ≤ Nat.card Hyp := by
        have hE := card_quad_eq_c_ge Q hQ (by rw [Module.finrank_fin_fun]; exact h3) 0
        rw [Module.finrank_fin_fun] at hE
        have hF_for : ∀ e' : {w : V // w ≠ 0 ∧ Q w = 0},
            (Fintype.card K) ^ (d - 2) ≤ Nat.card {f' : V // Q f' = 0 ∧ QuadraticMap.polarBilin Q e'.1 f' = 1} := by
          intro e'
          have he0 : e ≠ 0 := fun h0 => one_ne_zero (by rw [h0, map_zero, LinearMap.zero_apply] at hef; exact hef.symm)
          let φ1 : ↥(K ∙ e) ≃ₗ[K] ↥(K ∙ e'.1) :=
            (LinearEquiv.toSpanNonzeroSingleton K V e he0).symm.trans
              (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1)
          have hQφ1 : ∀ x : ↥(K ∙ e), Q (φ1 x).1 = Q x.1 := fun x => by
            obtain ⟨c, rfl⟩ := (LinearEquiv.toSpanNonzeroSingleton K V e he0).surjective x
            have h1 : (φ1 (LinearEquiv.toSpanNonzeroSingleton K V e he0 c)).1 = c • e'.1 := by
              change (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1
                ((LinearEquiv.toSpanNonzeroSingleton K V e he0).symm
                  (LinearEquiv.toSpanNonzeroSingleton K V e he0 c))).1 = _
              rw [LinearEquiv.symm_apply_apply]; rfl
            rw [h1]
            change Q (c • e'.1) = Q (c • e)
            rw [QuadraticMap.map_smul, QuadraticMap.map_smul, hee, e'.2.2]
          obtain ⟨L₁, hQL₁, hL₁⟩ := hWitt.2 K d Q hQ _ _ φ1 hQφ1
          have hL₁e : L₁ e = e'.1 := by
            have h1 := hL₁ (LinearEquiv.toSpanNonzeroSingleton K V e he0 1)
            have h2 : (LinearEquiv.toSpanNonzeroSingleton K V e he0 1).1 = e := by
              change (1 : K) • e = e; simp
            have h3 : (φ1 (LinearEquiv.toSpanNonzeroSingleton K V e he0 1)).1 = e'.1 := by
              change (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1
                ((LinearEquiv.toSpanNonzeroSingleton K V e he0).symm
                  (LinearEquiv.toSpanNonzeroSingleton K V e he0 1))).1 = _
              rw [LinearEquiv.symm_apply_apply]; change (1 : K) • e'.1 = e'.1; simp
            rw [h2, h3] at h1; exact h1
          let f₀ : V := L₁ f
          have hf₀_Q : Q f₀ = 0 := by rw [hQL₁]; exact hff
          have hef₀ : QuadraticMap.polarBilin Q e'.1 f₀ = 1 := by
            rw [← hL₁e]; simp only [f₀, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
              ← map_add, hQL₁]; exact hef
          have he'_self : QuadraticMap.polarBilin Q e'.1 e'.1 = 0 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, e'.2.2, smul_zero]
          have hf₀e' : QuadraticMap.polarBilin Q f₀ e'.1 = 1 := by
            rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef₀
          let U' : Submodule K V :=
            LinearMap.ker (QuadraticMap.polarBilin Q e'.1) ⊓ LinearMap.ker (QuadraticMap.polarBilin Q f₀)
          have hU'dim : d - 2 ≤ Module.finrank K U' := by
            let ψ' : V →ₗ[K] (K × K) :=
              { toFun := fun w => (QuadraticMap.polarBilin Q e'.1 w, QuadraticMap.polarBilin Q f₀ w)
                map_add' := fun _ _ => by simp
                map_smul' := fun _ _ => by simp }
            have hker : LinearMap.ker ψ' = U' := by ext w; simp [ψ', U', LinearMap.mem_ker]
            have hrn := LinearMap.finrank_range_add_finrank_ker ψ'; rw [hker, Module.finrank_fin_fun] at hrn
            have hrg : Module.finrank K (LinearMap.range ψ') ≤ 2 := by
              simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ')
            omega
          let mkF : U' → {f' : V // Q f' = 0 ∧ QuadraticMap.polarBilin Q e'.1 f' = 1} := fun u =>
            ⟨f₀ + u.1 + (-Q u.1) • e'.1, by
              have hfu : QuadraticMap.polarBilin Q f₀ u.1 = 0 := u.2.2
              have heu : QuadraticMap.polarBilin Q e'.1 u.1 = 0 := u.2.1
              have hue : QuadraticMap.polarBilin Q u.1 e'.1 = 0 := by
                rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact heu
              refine ⟨?_, by
                simp only [map_add, map_smul, smul_eq_mul, hef₀, heu, he'_self, mul_zero, add_zero]⟩
              rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q,
                hf₀_Q, e'.2.2, smul_zero, zero_add, add_zero,
                ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                hfu, hf₀e', hue, mul_one, mul_zero, add_zero, zero_add]; ring⟩
          have hinj : Function.Injective mkF := fun u₁ u₂ h => Subtype.ext (by
            have hval : f₀ + u₁.1 + (-Q u₁.1) • e'.1 = f₀ + u₂.1 + (-Q u₂.1) • e'.1 := congrArg Subtype.val h
            have hcoeff : -Q u₁.1 = -Q u₂.1 := by
              have h1 := congrArg (QuadraticMap.polarBilin Q f₀) hval
              have hfu1 : QuadraticMap.polarBilin Q f₀ u₁.1 = 0 := u₁.2.2
              have hfu2 : QuadraticMap.polarBilin Q f₀ u₂.1 = 0 := u₂.2.2
              simp only [map_add, map_smul, smul_eq_mul, hfu1, hfu2, hf₀e', mul_one, add_zero] at h1
              exact add_left_cancel h1
            rw [hcoeff] at hval
            exact add_left_cancel (add_right_cancel hval))
          calc (Fintype.card K) ^ (d - 2) ≤ Nat.card U' := by
                rw [Module.natCard_eq_pow_finrank (K := K) (V := U'), Nat.card_eq_fintype_card]
                exact Nat.pow_le_pow_right Fintype.card_pos hU'dim
            _ ≤ Nat.card {f' : V // Q f' = 0 ∧ QuadraticMap.polarBilin Q e'.1 f' = 1} :=
                Nat.card_le_card_of_injective mkF hinj
        let _ : Fintype {w : V // w ≠ 0 ∧ Q w = 0} := Fintype.ofFinite _
        have hsig : Nat.card (Σ e' : {w : V // w ≠ 0 ∧ Q w = 0},
            {f' : V // Q f' = 0 ∧ QuadraticMap.polarBilin Q e'.1 f' = 1}) ≤ Nat.card Hyp :=
          Nat.card_le_card_of_injective (fun p => ⟨(p.1.1, p.2.1), p.1.2.2, p.2.2.1, p.2.2.2⟩)
            fun p₁ p₂ h => by
              have h1 : p₁.1.1 = p₂.1.1 := congrArg (fun z : Hyp => z.1.1) h
              have h2 : p₁.2.1 = p₂.2.1 := congrArg (fun z : Hyp => z.1.2) h
              have hp1 : p₁.1 = p₂.1 := Subtype.ext h1
              cases p₁; cases p₂; dsimp only at hp1 h2; subst hp1; congr; exact Subtype.ext h2
        rw [Nat.card_sigma] at hsig
        calc (Fintype.card K - 1) * (Fintype.card K) ^ (2 * d - 4)
            = ((Fintype.card K - 1) * (Fintype.card K) ^ (d - 2)) * (Fintype.card K) ^ (d - 2) := by
              rw [mul_assoc, ← pow_add, show d - 2 + (d - 2) = 2 * d - 4 by omega]
          _ ≤ Nat.card {w : V // w ≠ 0 ∧ Q w = 0} * (Fintype.card K) ^ (d - 2) := Nat.mul_le_mul_right _ hE
          _ = ∑ _e' : {w : V // w ≠ 0 ∧ Q w = 0}, (Fintype.card K) ^ (d - 2) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
          _ ≤ ∑ e' : {w : V // w ≠ 0 ∧ Q w = 0},
                Nat.card {f' : V // Q f' = 0 ∧ QuadraticMap.polarBilin Q e'.1 f' = 1} :=
              Finset.sum_le_sum fun e' _ => hF_for e'
          _ ≤ Nat.card Hyp := hsig
      -- Every hyperbolic pair `(e', f')` lies in the `GOV`-orbit of `(e, f)` by Witt extension.
      have hWitt_pair : ∀ p : Hyp, ∃ g : GOV K V Q, g.1 e = p.1.1 ∧ g.1 f = p.1.2 := by
        intro ⟨⟨e', f'⟩, he'Q, hf'Q, hef'⟩
        have hfe' : QuadraticMap.polarBilin Q f' e' = 1 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact hef'
        have he'_self : QuadraticMap.polarBilin Q e' e' = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, he'Q, smul_zero]
        have hf'_self : QuadraticMap.polarBilin Q f' f' = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hf'Q, smul_zero]
        let H' : Submodule K V := K ∙ e' ⊔ K ∙ f'
        let mkPair : ∀ (u v : V), QuadraticMap.polarBilin Q u u = 0 → QuadraticMap.polarBilin Q v v = 0 →
            QuadraticMap.polarBilin Q u v = 1 → (K × K) ≃ₗ[K] ↥(K ∙ u ⊔ K ∙ v) :=
          fun u v huu hvv huv =>
            have hvu : QuadraticMap.polarBilin Q v u = 1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm, ← QuadraticMap.polarBilin_apply_apply]; exact huv
            LinearEquiv.ofBijective
              ({ toFun := fun p => ⟨p.1 • u + p.2 • v, Submodule.add_mem_sup
                  (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
                  (Submodule.smul_mem _ _ (Submodule.subset_span rfl))⟩
                 map_add' := fun _ _ => Subtype.ext (by simp [add_smul]; abel)
                 map_smul' := fun _ _ => Subtype.ext (by simp [smul_add, smul_smul]) } :
                (K × K) →ₗ[K] ↥(K ∙ u ⊔ K ∙ v))
              ⟨fun p₁ p₂ h => by
                have hv := congrArg Subtype.val h
                have h1 := congrArg (QuadraticMap.polarBilin Q u) hv
                have h2 := congrArg (QuadraticMap.polarBilin Q v) hv
                simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul,
                  huu, hvv, huv, hvu, mul_one, mul_zero, add_zero, zero_add] at h1 h2
                exact Prod.ext h2 h1,
               fun ⟨x, hx⟩ => by
                obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
                obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
                obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
                exact ⟨(c₁, c₂), rfl⟩⟩
        let e1 := mkPair e f he_self hf_self hef
        let e2 := mkPair e' f' he'_self hf'_self hef'
        let φ := e1.symm.trans e2
        have hQφ : ∀ x : H, Q (φ x).1 = Q x.1 := fun x => by
          obtain ⟨⟨c₁, c₂⟩, rfl⟩ := e1.surjective x
          have h1 : (φ (e1 (c₁, c₂))).1 = c₁ • e' + c₂ • f' := by
            change (e2 (e1.symm (e1 (c₁, c₂)))).1 = _; rw [e1.symm_apply_apply]; rfl
          rw [h1]
          change Q (c₁ • e' + c₂ • f') = Q (c₁ • e + c₂ • f)
          rw [QuadraticMap.map_add Q, QuadraticMap.map_add Q, QuadraticMap.map_smul Q, QuadraticMap.map_smul Q,
            QuadraticMap.map_smul Q, QuadraticMap.map_smul Q, hee, hff, he'Q, hf'Q,
            ← QuadraticMap.polarBilin_apply_apply, ← QuadraticMap.polarBilin_apply_apply]
          simp [hef, hef']
        obtain ⟨L, hQL, hLφ⟩ := hWitt.2 K d Q hQ H H' φ hQφ
        refine ⟨⟨L.toEquiv, L, rfl, hQL⟩, ?_, ?_⟩
        · have h1 := hLφ (e1 (1, 0))
          have h2 : (e1 (1, 0)).1 = e := by change (1 : K) • e + (0 : K) • f = e; simp
          have h3 : (φ (e1 (1, 0))).1 = e' := by
            change (e2 (e1.symm (e1 (1, 0)))).1 = _; rw [e1.symm_apply_apply]
            change (1 : K) • e' + (0 : K) • f' = e'; simp
          rw [h2, h3] at h1; exact h1
        · have h1 := hLφ (e1 (0, 1))
          have h2 : (e1 (0, 1)).1 = f := by change (0 : K) • e + (1 : K) • f = f; simp
          have h3 : (φ (e1 (0, 1))).1 = f' := by
            change (e2 (e1.symm (e1 (0, 1)))).1 = _; rw [e1.symm_apply_apply]
            change (0 : K) • e' + (1 : K) • f' = f'; simp
          rw [h2, h3] at h1; exact h1
      have hQuot_ge : Nat.card Hyp ≤ Nat.card (GOV K V Q ⧸ StabEF) := by
        refine Nat.card_le_card_of_injective
            (fun p : Hyp => QuotientGroup.mk (s := StabEF) (Classical.choose (hWitt_pair p)))
          fun p₁ p₂ h => by
            have hmem : (Classical.choose (hWitt_pair p₁))⁻¹ * Classical.choose (hWitt_pair p₂) ∈ StabEF :=
              QuotientGroup.eq.1 h
            have h1 := Classical.choose_spec (hWitt_pair p₁)
            have h2 := Classical.choose_spec (hWitt_pair p₂)
            have heq1 : p₁.1.1 = p₂.1.1 := by
              have := congrArg (Classical.choose (hWitt_pair p₁)).1 hmem.1
              simpa [h1.1, h2.1] using this.symm
            have heq2 : p₁.1.2 = p₂.1.2 := by
              have := congrArg (Classical.choose (hWitt_pair p₁)).1 hmem.2
              simpa [h1.2, h2.2] using this.symm
            exact Subtype.ext (Prod.ext heq1 heq2)
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup StabEF
      have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
      have hexp : d * (d - 2) / 2 ≤ 2 * d - 4 + (d - 2) * (d - 2 - 2) / 2 := by
        have haux : ∀ m : ℕ, 3 ≤ m → m * (m - 2) / 2 ≤ 2 * m - 4 + (m - 2) * (m - 2 - 2) / 2 := fun m hm => by
          rcases Nat.eq_or_lt_of_le hm with rfl | hm4
          · norm_num
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
            have h2 : (k + 4) * (k + 2) = (k + 2) * k + 2 * (2 * k + 4) := by ring
            rw [show k + 4 - 2 = k + 2 by omega, show k + 2 - 2 = k by omega,
              show 2 * (k + 4) - 4 = 2 * k + 4 by omega, h2, Nat.add_mul_div_left _ _ (by norm_num)]
            omega
        exact haux d h3
      calc (Fintype.card K) ^ (d * (d - 2) / 2)
          ≤ (Fintype.card K) ^ (2 * d - 4 + (d - 2) * (d - 2 - 2) / 2) :=
            Nat.pow_le_pow_right Fintype.card_pos hexp
        _ = (Fintype.card K) ^ (2 * d - 4) * (Fintype.card K) ^ ((d - 2) * (d - 2 - 2) / 2) :=
            pow_add _ _ _
        _ ≤ ((Fintype.card K - 1) * (Fintype.card K) ^ (2 * d - 4)) *
              (Fintype.card K) ^ ((d - 2) * (d - 2 - 2) / 2) :=
            Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
        _ ≤ Nat.card Hyp * Nat.card (GOV K (Fin (d - 2) → K) QU) := Nat.mul_le_mul hHyp_ge hIH
        _ ≤ Nat.card (GOV K V Q ⧸ StabEF) * Nat.card StabEF := Nat.mul_le_mul hQuot_ge hStab_ge
        _ = Nat.card (GOV K V Q) := hlag.symm

/-- Hyperbolic-pair induction lower bound: `q^{d(d-2)/2} ≤ |SUV(W, B)|` for `d ≥ 2`. -/
theorem card_SUV_ge_pow (hWitt : WittGeneral) {K : Type} [Field K] [Fintype K]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {d : ℕ} (hd : 2 ≤ d)
    {B : (Fin d → K) → (Fin d → K) → K} (hB : IsHermitianForm σ B) :
    (Fintype.card K) ^ (d * (d - 2) / 2) ≤ Nat.card (SUV K (Fin d → K) B) := by
  have hGUV_all : ∀ n : ℕ, ∀ (Bn : (Fin n → K) → (Fin n → K) → K), IsHermitianForm σ Bn →
      (2 ≤ n → (Fintype.card K - 1) * (Fintype.card K) ^ (n * (n - 2) / 2) ≤ Nat.card (GUV K (Fin n → K) Bn)) ∧
      (Fintype.card K) ^ (n * (n - 2) / 2) ≤ Nat.card (GUV K (Fin n → K) Bn) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Bn hBn
      rcases Nat.lt_or_ge n 2 with hlt | h2
      · have hexp : n * (n - 2) / 2 = 0 := by interval_cases n <;> norm_num
        rw [hexp, pow_zero]
        exact ⟨fun h => by omega, Nat.card_pos⟩
      · let V := Fin n → K
        obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hBn
          (by rw [Module.finrank_fin_fun]; exact h2)
        have hfe : Bn f e = 1 := by rw [hBn.2.2.1, hef, map_one]
        have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
          have := congrArg (fun g : K ≃+* K => g (σ x)) hσ.symm; simpa using this
        let H : Submodule K V := K ∙ e ⊔ K ∙ f
        let U : Submodule K V :=
          { carrier := {w | Bn e w = 0 ∧ Bn f w = 0}
            add_mem' := fun hx hy => ⟨by rw [hBn.1, hx.1, hy.1, add_zero], by rw [hBn.1, hx.2, hy.2, add_zero]⟩
            zero_mem' := ⟨hermitian_zero_right hBn e, hermitian_zero_right hBn f⟩
            smul_mem' := fun c _ hx => ⟨by rw [hBn.2.1, hx.1, mul_zero], by rw [hBn.2.1, hx.2, mul_zero]⟩ }
        have hHU_disj : Disjoint H U := by
          rw [Submodule.disjoint_def]; intro x hxH hxU
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
          have h1 : Bn e (c₁ • e + c₂ • f) = 0 := hxU.1
          have h2 : Bn f (c₁ • e + c₂ • f) = 0 := hxU.2
          simp only [hBn.1, hBn.2.1, hee, hff, hef, hfe, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          rw [h1, h2]; simp
        have hHU_sup : H ⊔ U = ⊤ := by
          rw [eq_top_iff]; intro v _
          let c₁ := Bn f v; let c₂ := Bn e v
          have hu : v - (c₁ • e + c₂ • f) ∈ U := by
            have hsub : ∀ x y z, Bn x (y - z) = Bn x y - Bn x z := fun x y z => hermitian_sub_right hBn x y z
            constructor <;> simp [c₁, c₂, hsub, hBn.1, hBn.2.1, hee, hff, hef, hfe]
          have hmem : (c₁ • e + c₂ • f) + (v - (c₁ • e + c₂ • f)) ∈ H ⊔ U :=
            Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
              (Submodule.smul_mem _ _ (Submodule.subset_span rfl))) hu
          simpa using hmem
        have hUdim : Module.finrank K U = n - 2 := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
          rw [hHU_sup, hHU_disj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h1
          have hHdim : Module.finrank K H = 2 := by
            have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
              have h1 := congrArg (Bn e) hst; have h2 := congrArg (Bn f) hst
              simp [hBn.1, hBn.2.1, hermitian_zero_right hBn, hee, hff, hef, hfe] at h1 h2
              exact ⟨h2, h1⟩
            have hsp : Submodule.span K (Set.range ![e, f]) = H := by
              have hr : Set.range ![e, f] = {e, f} := by
                ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
              rw [hr, Submodule.span_insert]
            rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
          omega
        let eU : (Fin (n - 2) → K) ≃ₗ[K] U :=
          (LinearEquiv.funCongrLeft K K (finCongr hUdim)).trans (Module.finBasis K U).equivFun.symm
        let BU : (Fin (n - 2) → K) → (Fin (n - 2) → K) → K := fun x y => Bn (eU x).1 (eU y).1
        have hBU : IsHermitianForm σ BU :=
          ⟨fun x y z => by simp [BU, hBn.1], fun c x y => by simp [BU, hBn.2.1],
           fun x y => hBn.2.2.1 _ _, fun u hu => by
            have hu0 : (eU u).1 = 0 := hBn.2.2.2 (eU u).1 fun w => by
              obtain ⟨h, hh, u', hu', rfl⟩ := Submodule.mem_sup.1 (show w ∈ H ⊔ U by rw [hHU_sup]; trivial)
              rw [hBn.1]
              have h1 : Bn (eU u).1 h = 0 := by
                obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hh
                obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
                obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
                rw [hBn.1, hBn.2.1, hBn.2.1, hBn.2.2.1 (eU u).1 e, hBn.2.2.1 (eU u).1 f,
                  (eU u).2.1, (eU u).2.2, map_zero]; ring
              have h2 : Bn (eU u).1 u' = 0 := by
                have := hu (eU.symm ⟨u', hu'⟩); simpa [BU] using this
              rw [h1, h2, add_zero]
            exact eU.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU)).symm))⟩
        have hIH := (ih (n - 2) (by omega) BU hBU).2
        let StabEF : Subgroup (GUV K V Bn) :=
          { carrier := {g | g.1 e = e ∧ g.1 f = f}
            one_mem' := ⟨rfl, rfl⟩
            mul_mem' := fun {a b} ha hb => ⟨by change a.1 (b.1 e) = e; rw [hb.1, ha.1],
              by change a.1 (b.1 f) = f; rw [hb.2, ha.2]⟩
            inv_mem' := fun {g} hg => ⟨g.1.injective (by simp [hg.1]), g.1.injective (by simp [hg.2])⟩ }
        have hStab_ge : Nat.card (GUV K (Fin (n - 2) → K) BU) ≤ Nat.card StabEF := by
          let projU : V →ₗ[K] U :=
            { toFun := fun v => ⟨v - ((Bn f v) • e + (Bn e v) • f), by
                have hsub : ∀ x y z, Bn x (y - z) = Bn x y - Bn x z := fun x y z => hermitian_sub_right hBn x y z
                constructor <;> simp [hsub, hBn.1, hBn.2.1, hee, hff, hef, hfe]⟩
              map_add' := fun x y => Subtype.ext (by simp [hBn.1, add_smul]; abel)
              map_smul' := fun c x => Subtype.ext (by simp [hBn.2.1, smul_add, smul_smul, smul_sub]) }
          have hdecomp : ∀ v : V, v = (Bn f v) • e + (Bn e v) • f + (projU v).1 := fun v => by
            change v = _ + (v - _); abel
          let lift : GUV K (Fin (n - 2) → K) BU → StabEF := fun g =>
            let Lg := Classical.choose g.2
            have hLg := Classical.choose_spec g.2
            let L : V ≃ₗ[K] V :=
              { toFun := fun v => (Bn f v) • e + (Bn e v) • f + (eU (Lg (eU.symm (projU v)))).1
                invFun := fun v => (Bn f v) • e + (Bn e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1
                map_add' := fun x y => by simp [hBn.1, add_smul]; abel
                map_smul' := fun c x => by simp [hBn.2.1, smul_add, smul_smul]
                left_inv := fun v => by
                  have hu := (eU (Lg (eU.symm (projU v)))).2
                  have hbf : Bn f ((Bn f v) • e + (Bn e v) • f + (eU (Lg (eU.symm (projU v)))).1) = Bn f v := by
                    simp [hBn.1, hBn.2.1, hfe, hff, hu.2]
                  have hbe : Bn e ((Bn f v) • e + (Bn e v) • f + (eU (Lg (eU.symm (projU v)))).1) = Bn e v := by
                    simp [hBn.1, hBn.2.1, hef, hee, hu.1]
                  have hpr : projU ((Bn f v) • e + (Bn e v) • f + (eU (Lg (eU.symm (projU v)))).1) =
                      eU (Lg (eU.symm (projU v))) := Subtype.ext (by
                        change (_ + _ + _) - (_ • e + _ • f) = _
                        rw [hbf, hbe]; abel)
                  change _ • e + _ • f + (eU (Lg.symm (eU.symm (projU _)))).1 = v
                  rw [hbf, hbe, hpr, eU.symm_apply_apply, Lg.symm_apply_apply, eU.apply_symm_apply]
                  exact (hdecomp v).symm
                right_inv := fun v => by
                  have hu := (eU (Lg.symm (eU.symm (projU v)))).2
                  have hbf : Bn f ((Bn f v) • e + (Bn e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) = Bn f v := by
                    simp [hBn.1, hBn.2.1, hfe, hff, hu.2]
                  have hbe : Bn e ((Bn f v) • e + (Bn e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) = Bn e v := by
                    simp [hBn.1, hBn.2.1, hef, hee, hu.1]
                  have hpr : projU ((Bn f v) • e + (Bn e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) =
                      eU (Lg.symm (eU.symm (projU v))) := Subtype.ext (by
                        change (_ + _ + _) - (_ • e + _ • f) = _
                        rw [hbf, hbe]; abel)
                  change _ • e + _ • f + (eU (Lg (eU.symm (projU _)))).1 = v
                  rw [hbf, hbe, hpr, eU.symm_apply_apply, Lg.apply_symm_apply, eU.apply_symm_apply]
                  exact (hdecomp v).symm }
            have hBL : ∀ x y, Bn (L x) (L y) = Bn x y := fun x y => by
              have hBsum : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U),
                  Bn (a₁ • e + b₁ • f + u₁.1) (a₂ • e + b₂ • f + u₂.1) =
                    σ a₁ * b₂ + σ b₁ * a₂ + Bn u₁.1 u₂.1 := fun a₁ b₁ a₂ b₂ u₁ u₂ => by
                have hu1e : Bn u₁.1 e = 0 := by rw [hBn.2.2.1, u₁.2.1, map_zero]
                have hu1f : Bn u₁.1 f = 0 := by rw [hBn.2.2.1, u₁.2.2, map_zero]
                simp only [hermitian_add_left hBn, hBn.1, hermitian_smul_left hBn, hBn.2.1,
                  hee, hff, hef, hfe, u₁.2.1, u₁.2.2, u₂.2.1, u₂.2.2, hu1e, hu1f]; ring
              change Bn (_ + _ + (eU (Lg (eU.symm (projU x)))).1) (_ + _ + (eU (Lg (eU.symm (projU y)))).1) = Bn x y
              rw [hBsum, show Bn (eU (Lg (eU.symm (projU x)))).1 (eU (Lg (eU.symm (projU y)))).1 =
                BU (Lg (eU.symm (projU x))) (Lg (eU.symm (projU y))) from rfl, hLg.2,
                show BU (eU.symm (projU x)) (eU.symm (projU y)) = Bn (projU x).1 (projU y).1 from by simp [BU]]
              conv_rhs => rw [hdecomp x, hdecomp y, hBsum]
            ⟨⟨L.toEquiv, L, rfl, hBL⟩,
              by
                have hp0 : projU e = 0 := Subtype.ext (by change e - (Bn f e • e + Bn e e • f) = 0; rw [hfe, hee]; simp)
                change Bn f e • e + Bn e e • f + (eU (Lg (eU.symm (projU e)))).1 = e
                rw [hfe, hee, hp0, map_zero, map_zero, map_zero]; simp,
              by
                have hp0 : projU f = 0 := Subtype.ext (by change f - (Bn f f • e + Bn e f • f) = 0; rw [hff, hef]; simp)
                change Bn f f • e + Bn e f • f + (eU (Lg (eU.symm (projU f)))).1 = f
                rw [hff, hef, hp0, map_zero, map_zero, map_zero]; simp⟩
          refine Nat.card_le_card_of_injective lift fun g₁ g₂ h => Subtype.ext (Equiv.ext fun x => ?_)
          have hval := congrArg (fun z : StabEF => z.1.1 (eU x).1) h
          have hpr : projU (eU x).1 = eU x := Subtype.ext (by
            change (eU x).1 - (Bn f (eU x).1 • e + Bn e (eU x).1 • f) = (eU x).1
            rw [(eU x).2.1, (eU x).2.2]; simp)
          change Bn f (eU x).1 • e + Bn e (eU x).1 • f + (eU ((Classical.choose g₁.2) (eU.symm (projU (eU x).1)))).1 =
            Bn f (eU x).1 • e + Bn e (eU x).1 • f + (eU ((Classical.choose g₂.2) (eU.symm (projU (eU x).1)))).1 at hval
          rw [(eU x).2.1, (eU x).2.2, zero_smul, zero_smul, add_zero, zero_add, zero_add,
            hpr, eU.symm_apply_apply] at hval
          have heq := eU.injective (Subtype.ext hval)
          rw [(Classical.choose_spec g₁.2).1, (Classical.choose_spec g₂.2).1]; exact heq
        let Hyp := {p : V × V // Bn p.1 p.1 = 0 ∧ Bn p.2 p.2 = 0 ∧ Bn p.1 p.2 = 1}
        have hHyp_ge : (Fintype.card K - 1) * (Fintype.card K) ^ (2 * n - 4) ≤ Nat.card Hyp := by
          have hE := card_herm_eq_c_ge hσ hne hBn (by rw [Module.finrank_fin_fun]; exact h2) (map_zero σ)
          rw [Module.finrank_fin_fun] at hE
          have hF_for : ∀ e' : {w : V // w ≠ 0 ∧ Bn w w = 0},
              (Fintype.card K) ^ (n - 2) ≤ Nat.card {f' : V // Bn f' f' = 0 ∧ Bn e'.1 f' = 1} := by
            intro e'
            have he0 : e ≠ 0 := fun h0 => one_ne_zero (by rw [h0, hermitian_zero_left hBn] at hef; exact hef.symm)
            let φ1 : ↥(K ∙ e) ≃ₗ[K] ↥(K ∙ e'.1) :=
              (LinearEquiv.toSpanNonzeroSingleton K V e he0).symm.trans
                (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1)
            have hBφ1 : ∀ x y : ↥(K ∙ e), Bn (φ1 x).1 (φ1 y).1 = Bn x.1 y.1 := fun x y => by
              obtain ⟨c₁, rfl⟩ := (LinearEquiv.toSpanNonzeroSingleton K V e he0).surjective x
              obtain ⟨c₂, rfl⟩ := (LinearEquiv.toSpanNonzeroSingleton K V e he0).surjective y
              have h1 : (φ1 (LinearEquiv.toSpanNonzeroSingleton K V e he0 c₁)).1 = c₁ • e'.1 := by
                change (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1
                  ((LinearEquiv.toSpanNonzeroSingleton K V e he0).symm
                    (LinearEquiv.toSpanNonzeroSingleton K V e he0 c₁))).1 = _
                rw [LinearEquiv.symm_apply_apply]; rfl
              have h2 : (φ1 (LinearEquiv.toSpanNonzeroSingleton K V e he0 c₂)).1 = c₂ • e'.1 := by
                change (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1
                  ((LinearEquiv.toSpanNonzeroSingleton K V e he0).symm
                    (LinearEquiv.toSpanNonzeroSingleton K V e he0 c₂))).1 = _
                rw [LinearEquiv.symm_apply_apply]; rfl
              rw [h1, h2]
              change Bn (c₁ • e'.1) (c₂ • e'.1) = Bn (c₁ • e) (c₂ • e)
              rw [hermitian_smul_left hBn, hBn.2.1, hermitian_smul_left hBn, hBn.2.1, hee, e'.2.2]
            obtain ⟨L₁, hBL₁, hL₁⟩ := hWitt.1 K σ n Bn hσ hne hBn _ _ φ1 hBφ1
            have hL₁e : L₁ e = e'.1 := by
              have h1 := hL₁ (LinearEquiv.toSpanNonzeroSingleton K V e he0 1)
              have h2 : (LinearEquiv.toSpanNonzeroSingleton K V e he0 1).1 = e := by
                change (1 : K) • e = e; simp
              have h3 : (φ1 (LinearEquiv.toSpanNonzeroSingleton K V e he0 1)).1 = e'.1 := by
                change (LinearEquiv.toSpanNonzeroSingleton K V e'.1 e'.2.1
                  ((LinearEquiv.toSpanNonzeroSingleton K V e he0).symm
                    (LinearEquiv.toSpanNonzeroSingleton K V e he0 1))).1 = _
                rw [LinearEquiv.symm_apply_apply]; change (1 : K) • e'.1 = e'.1; simp
              rw [h2, h3] at h1; exact h1
            let f₀ : V := L₁ f
            have hf₀_B : Bn f₀ f₀ = 0 := by rw [hBL₁]; exact hff
            have hef₀ : Bn e'.1 f₀ = 1 := by rw [← hL₁e, hBL₁]; exact hef
            have hf₀e' : Bn f₀ e'.1 = 1 := by rw [hBn.2.2.1, hef₀, map_one]
            let U' : Submodule K V :=
              { carrier := {w | Bn e'.1 w = 0 ∧ Bn f₀ w = 0}
                add_mem' := fun hx hy => ⟨by rw [hBn.1, hx.1, hy.1, add_zero], by rw [hBn.1, hx.2, hy.2, add_zero]⟩
                zero_mem' := ⟨hermitian_zero_right hBn e'.1, hermitian_zero_right hBn f₀⟩
                smul_mem' := fun c _ hx => ⟨by rw [hBn.2.1, hx.1, mul_zero], by rw [hBn.2.1, hx.2, mul_zero]⟩ }
            have hU'dim : n - 2 ≤ Module.finrank K U' := by
              let ψ' : V →ₗ[K] (K × K) :=
                { toFun := fun w => (Bn e'.1 w, Bn f₀ w)
                  map_add' := fun _ _ => by simp [hBn.1]
                  map_smul' := fun _ _ => by simp [hBn.2.1] }
              have hker : LinearMap.ker ψ' = U' := by ext w; simp [ψ', U', LinearMap.mem_ker]
              have hrn := LinearMap.finrank_range_add_finrank_ker ψ'; rw [hker, Module.finrank_fin_fun] at hrn
              have hrg : Module.finrank K (LinearMap.range ψ') ≤ 2 := by
                simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ')
              omega
            have htr : ∀ u : U', ∃ t : K, t + σ t = -Bn u.1 u.1 := fun u =>
              (hermitian_norm_trace_surjective σ hσ hne).2 (-Bn u.1 u.1)
                (by rw [map_neg, hermitian_self_fixed hBn u.1])
            let tOf : U' → K := fun u => Classical.choose (htr u)
            let mkF : U' → {f' : V // Bn f' f' = 0 ∧ Bn e'.1 f' = 1} := fun u =>
              ⟨f₀ + u.1 + (tOf u) • e'.1, by
                have hue : Bn u.1 e'.1 = 0 := by rw [hBn.2.2.1, u.2.1, map_zero]
                have huf : Bn u.1 f₀ = 0 := by rw [hBn.2.2.1, u.2.2, map_zero]
                refine ⟨?_, by simp [hBn.1, hBn.2.1, hef₀, u.2.1, e'.2.2]⟩
                simp only [hermitian_add_left hBn, hBn.1, hermitian_smul_left hBn, hBn.2.1,
                  hf₀_B, e'.2.2, hef₀, hf₀e', u.2.1, u.2.2, hue, huf, mul_zero, mul_one, zero_add, add_zero]
                have ht := Classical.choose_spec (htr u)
                linear_combination ht⟩
            have hinj : Function.Injective mkF := fun u₁ u₂ h => Subtype.ext (by
              have hval : f₀ + u₁.1 + (tOf u₁) • e'.1 = f₀ + u₂.1 + (tOf u₂) • e'.1 := congrArg Subtype.val h
              have hcoeff : tOf u₁ = tOf u₂ := by
                have := congrArg (Bn f₀) hval
                simp [hBn.1, hBn.2.1, hf₀_B, u₁.2.2, u₂.2.2, hf₀e'] at this; exact this
              rw [hcoeff] at hval; exact add_left_cancel (add_right_cancel hval))
            calc (Fintype.card K) ^ (n - 2) ≤ Nat.card U' := by
                  rw [Module.natCard_eq_pow_finrank (K := K) (V := U'), Nat.card_eq_fintype_card]
                  exact Nat.pow_le_pow_right Fintype.card_pos hU'dim
              _ ≤ Nat.card {f' : V // Bn f' f' = 0 ∧ Bn e'.1 f' = 1} := Nat.card_le_card_of_injective mkF hinj
          let _ : Fintype {w : V // w ≠ 0 ∧ Bn w w = 0} := Fintype.ofFinite _
          have hsig : Nat.card (Σ e' : {w : V // w ≠ 0 ∧ Bn w w = 0},
              {f' : V // Bn f' f' = 0 ∧ Bn e'.1 f' = 1}) ≤ Nat.card Hyp :=
            Nat.card_le_card_of_injective (fun p => ⟨(p.1.1, p.2.1), p.1.2.2, p.2.2.1, p.2.2.2⟩)
              fun p₁ p₂ h => by
                have h1 : p₁.1.1 = p₂.1.1 := congrArg (fun z : Hyp => z.1.1) h
                have h2 : p₁.2.1 = p₂.2.1 := congrArg (fun z : Hyp => z.1.2) h
                have hp1 : p₁.1 = p₂.1 := Subtype.ext h1
                cases p₁; cases p₂; dsimp only at hp1 h2; subst hp1; congr; exact Subtype.ext h2
          rw [Nat.card_sigma] at hsig
          calc (Fintype.card K - 1) * (Fintype.card K) ^ (2 * n - 4)
              = ((Fintype.card K - 1) * (Fintype.card K) ^ (n - 2)) * (Fintype.card K) ^ (n - 2) := by
                rw [mul_assoc, ← pow_add, show n - 2 + (n - 2) = 2 * n - 4 by omega]
            _ ≤ Nat.card {w : V // w ≠ 0 ∧ Bn w w = 0} * (Fintype.card K) ^ (n - 2) := Nat.mul_le_mul_right _ hE
            _ = ∑ _e' : {w : V // w ≠ 0 ∧ Bn w w = 0}, (Fintype.card K) ^ (n - 2) := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
            _ ≤ ∑ e' : {w : V // w ≠ 0 ∧ Bn w w = 0},
                  Nat.card {f' : V // Bn f' f' = 0 ∧ Bn e'.1 f' = 1} := Finset.sum_le_sum fun e' _ => hF_for e'
            _ ≤ Nat.card Hyp := hsig
        have hWitt_pair : ∀ p : Hyp, ∃ g : GUV K V Bn, g.1 e = p.1.1 ∧ g.1 f = p.1.2 := by
          intro ⟨⟨e', f'⟩, he'B, hf'B, hef'⟩
          let H' : Submodule K V := K ∙ e' ⊔ K ∙ f'
          let mkPair : ∀ (u v : V), Bn u u = 0 → Bn v v = 0 → Bn u v = 1 → (K × K) ≃ₗ[K] ↥(K ∙ u ⊔ K ∙ v) :=
            fun u v huu hvv huv =>
              have hvu : Bn v u = 1 := by rw [hBn.2.2.1, huv, map_one]
              LinearEquiv.ofBijective
                ({ toFun := fun p => ⟨p.1 • u + p.2 • v, Submodule.add_mem_sup
                    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
                    (Submodule.smul_mem _ _ (Submodule.subset_span rfl))⟩
                   map_add' := fun _ _ => Subtype.ext (by simp [add_smul]; abel)
                   map_smul' := fun _ _ => Subtype.ext (by simp [smul_add, smul_smul]) } :
                  (K × K) →ₗ[K] ↥(K ∙ u ⊔ K ∙ v))
                ⟨fun p₁ p₂ h => by
                  have hv := congrArg Subtype.val h
                  have h1 := congrArg (Bn u) hv; have h2 := congrArg (Bn v) hv
                  simp only [LinearMap.coe_mk, AddHom.coe_mk, hBn.1, hBn.2.1, huu, hvv, huv, hvu,
                    mul_one, mul_zero, add_zero, zero_add] at h1 h2
                  exact Prod.ext h2 h1,
                 fun ⟨x, hx⟩ => by
                  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
                  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
                  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
                  exact ⟨(c₁, c₂), rfl⟩⟩
          let e1 := mkPair e f hee hff hef
          let e2 := mkPair e' f' he'B hf'B hef'
          let φ := e1.symm.trans e2
          have hfe' : Bn f' e' = 1 := by rw [hBn.2.2.1, hef', map_one]
          have hBφ : ∀ x y : H, Bn (φ x).1 (φ y).1 = Bn x.1 y.1 := fun x y => by
            obtain ⟨⟨a₁, b₁⟩, rfl⟩ := e1.surjective x
            obtain ⟨⟨a₂, b₂⟩, rfl⟩ := e1.surjective y
            have h1 : (φ (e1 (a₁, b₁))).1 = a₁ • e' + b₁ • f' := by
              change (e2 (e1.symm (e1 (a₁, b₁)))).1 = _; rw [e1.symm_apply_apply]; rfl
            have h2 : (φ (e1 (a₂, b₂))).1 = a₂ • e' + b₂ • f' := by
              change (e2 (e1.symm (e1 (a₂, b₂)))).1 = _; rw [e1.symm_apply_apply]; rfl
            rw [h1, h2]
            change Bn (a₁ • e' + b₁ • f') (a₂ • e' + b₂ • f') = Bn (a₁ • e + b₁ • f) (a₂ • e + b₂ • f)
            simp only [hermitian_add_left hBn, hBn.1, hermitian_smul_left hBn, hBn.2.1,
              hee, hff, hef, hfe, he'B, hf'B, hef', hfe', mul_zero, mul_one, zero_add, add_zero]
          obtain ⟨L, hBL, hLφ⟩ := hWitt.1 K σ n Bn hσ hne hBn H H' φ hBφ
          refine ⟨⟨L.toEquiv, L, rfl, hBL⟩, ?_, ?_⟩
          · have h1 := hLφ (e1 (1, 0))
            have h2 : (e1 (1, 0)).1 = e := by change (1 : K) • e + (0 : K) • f = e; simp
            have h3 : (φ (e1 (1, 0))).1 = e' := by
              change (e2 (e1.symm (e1 (1, 0)))).1 = _; rw [e1.symm_apply_apply]
              change (1 : K) • e' + (0 : K) • f' = e'; simp
            rw [h2, h3] at h1; exact h1
          · have h1 := hLφ (e1 (0, 1))
            have h2 : (e1 (0, 1)).1 = f := by change (0 : K) • e + (1 : K) • f = f; simp
            have h3 : (φ (e1 (0, 1))).1 = f' := by
              change (e2 (e1.symm (e1 (0, 1)))).1 = _; rw [e1.symm_apply_apply]
              change (0 : K) • e' + (1 : K) • f' = f'; simp
            rw [h2, h3] at h1; exact h1
        have hQuot_ge : Nat.card Hyp ≤ Nat.card (GUV K V Bn ⧸ StabEF) := by
          refine Nat.card_le_card_of_injective
              (fun p : Hyp => QuotientGroup.mk (s := StabEF) (Classical.choose (hWitt_pair p)))
            fun p₁ p₂ h => by
              have hmem : (Classical.choose (hWitt_pair p₁))⁻¹ * Classical.choose (hWitt_pair p₂) ∈ StabEF :=
                QuotientGroup.eq.1 h
              have h1 := Classical.choose_spec (hWitt_pair p₁)
              have h2 := Classical.choose_spec (hWitt_pair p₂)
              have heq1 : p₁.1.1 = p₂.1.1 := by
                have := congrArg (Classical.choose (hWitt_pair p₁)).1 hmem.1
                simpa [h1.1, h2.1] using this.symm
              have heq2 : p₁.1.2 = p₂.1.2 := by
                have := congrArg (Classical.choose (hWitt_pair p₁)).1 hmem.2
                simpa [h1.2, h2.2] using this.symm
              exact Subtype.ext (Prod.ext heq1 heq2)
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup StabEF
        have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have hexp : n * (n - 2) / 2 ≤ 2 * n - 4 + (n - 2) * (n - 2 - 2) / 2 := by
          have haux : ∀ m : ℕ, 2 ≤ m → m * (m - 2) / 2 ≤ 2 * m - 4 + (m - 2) * (m - 2 - 2) / 2 := fun m hm => by
            rcases Nat.lt_or_ge m 4 with hm4 | hm4
            · interval_cases m <;> norm_num
            · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
              have h2 : (k + 4) * (k + 2) = (k + 2) * k + 2 * (2 * k + 4) := by ring
              rw [show k + 4 - 2 = k + 2 by omega, show k + 2 - 2 = k by omega,
                show 2 * (k + 4) - 4 = 2 * k + 4 by omega, h2, Nat.add_mul_div_left _ _ (by norm_num)]
              omega
          exact haux n (by omega)
        have hmain : (Fintype.card K - 1) * (Fintype.card K) ^ (n * (n - 2) / 2) ≤ Nat.card (GUV K V Bn) := by
          calc (Fintype.card K - 1) * (Fintype.card K) ^ (n * (n - 2) / 2)
              ≤ (Fintype.card K - 1) * (Fintype.card K) ^ (2 * n - 4 + (n - 2) * (n - 2 - 2) / 2) :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hexp)
            _ = ((Fintype.card K - 1) * (Fintype.card K) ^ (2 * n - 4)) *
                  (Fintype.card K) ^ ((n - 2) * (n - 2 - 2) / 2) := by
                rw [pow_add, mul_assoc]
            _ ≤ Nat.card Hyp * Nat.card (GUV K (Fin (n - 2) → K) BU) := Nat.mul_le_mul hHyp_ge hIH
            _ ≤ Nat.card (GUV K V Bn ⧸ StabEF) * Nat.card StabEF := Nat.mul_le_mul hQuot_ge hStab_ge
            _ = Nat.card (GUV K V Bn) := hlag.symm
        exact ⟨fun _ => hmain, (Nat.le_mul_of_pos_left _ (by omega)).trans hmain⟩
  have h1 := (hGUV_all d B hB).1 hd
  have h2 := card_GUV_le_mul_SUV B
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by omega)

private theorem symp_equiv_fin {K : Type*} [Field K] [Fintype K] :
    ∀ (n : ℕ) (B₁ B₂ : LinearMap.BilinForm K (Fin n → K)),
      B₁.IsAlt → B₁.Nondegenerate → B₂.IsAlt → B₂.Nondegenerate →
      ∃ L : (Fin n → K) ≃ₗ[K] (Fin n → K), ∀ x y, B₂ (L x) (L y) = B₁ x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro B₁ B₂ h1a h1n h2a h2n
      rcases eq_or_ne n 0 with rfl | hn0
      · exact ⟨LinearEquiv.refl K _, fun x y => by
          have hx : x = 0 := funext fun i => i.elim0
          have hy : y = 0 := funext fun i => i.elim0
          rw [hx, hy]; simp only [map_zero, LinearMap.zero_apply]⟩
      · have hexPair : ∀ (B₀ : LinearMap.BilinForm K (Fin n → K)), B₀.IsAlt → B₀.Nondegenerate →
            ∃ e f : Fin n → K, B₀ e f = 1 := fun B₀ h0a h0n => by
          let e : Fin n → K := Pi.single ⟨0, Nat.pos_of_ne_zero hn0⟩ 1
          have he0 : e ≠ 0 := fun h0 => by
            have h1 := congrFun h0 ⟨0, Nat.pos_of_ne_zero hn0⟩
            dsimp only [e] at h1
            rw [Pi.single_eq_same, Pi.zero_apply] at h1
            exact one_ne_zero h1
          have hne : ∃ w, B₀ e w ≠ 0 := by
            by_contra hall; push Not at hall; exact he0 (h0n.1 e hall)
          obtain ⟨w, hw⟩ := hne
          exact ⟨e, (B₀ e w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
        obtain ⟨e₁, f₁, h1ef⟩ := hexPair B₁ h1a h1n
        obtain ⟨e₂, f₂, h2ef⟩ := hexPair B₂ h2a h2n
        have hsplit : ∀ (B₀ : LinearMap.BilinForm K (Fin n → K)) (e f : Fin n → K),
            B₀.IsAlt → B₀.Nondegenerate → B₀ e f = 1 →
            let U := LinearMap.ker (B₀ e) ⊓ LinearMap.ker (B₀ f)
            Module.finrank K U = n - 2 ∧ 2 ≤ n ∧
            ∀ v : Fin n → K, v = (-B₀ f v) • e + (B₀ e v) • f +
              (v - ((-B₀ f v) • e + (B₀ e v) • f)) ∧
              (v - ((-B₀ f v) • e + (B₀ e v) • f)) ∈ U := by
          intro B₀ e f h0a h0n hef
          have hfe : B₀ f e = -1 := by rw [← h0a.neg_eq e f, hef]
          let H : Submodule K (Fin n → K) := K ∙ e ⊔ K ∙ f
          let U : Submodule K (Fin n → K) := LinearMap.ker (B₀ e) ⊓ LinearMap.ker (B₀ f)
          have hdisj : Disjoint H U := by
            rw [Submodule.disjoint_def]; intro x hxH hxU
            obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
            obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
            obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
            have h1 : B₀ e (c₁ • e + c₂ • f) = 0 := hxU.1
            have h2 : B₀ f (c₁ • e + c₂ • f) = 0 := hxU.2
            simp [h0a e, h0a f, hef, hfe] at h1 h2; rw [h1, h2]; simp
          have hmemU : ∀ v : Fin n → K, v - ((-B₀ f v) • e + (B₀ e v) • f) ∈ U := fun v => by
            constructor <;> change B₀ _ _ = 0 <;> simp [h0a e, h0a f, hef, hfe]
          have hsup : H ⊔ U = ⊤ := by
            rw [eq_top_iff]; intro v _
            have hHmem : (-B₀ f v) • e + (B₀ e v) • f ∈ H :=
              Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
            have hmem : (-B₀ f v) • e + (B₀ e v) • f + (v - ((-B₀ f v) • e + (B₀ e v) • f)) ∈ H ⊔ U :=
              Submodule.add_mem_sup hHmem (hmemU v)
            simpa using hmem
          have hHdim : Module.finrank K H = 2 := by
            have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
              have h1 := congrArg (B₀ e) hst; have h2 := congrArg (B₀ f) hst
              simp [h0a e, h0a f, hef, hfe] at h1 h2; exact ⟨h2, h1⟩
            have hsp : Submodule.span K (Set.range ![e, f]) = H := by
              have hr : Set.range ![e, f] = {e, f} := by
                ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
              rw [hr, Submodule.span_insert]
            rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
          rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun, hHdim] at h1
          have hUdim' : Module.finrank K U = n - 2 := by omega
          exact ⟨hUdim', by omega, fun v => ⟨by abel, hmemU v⟩⟩
        obtain ⟨hU1dim, hn2, hdec1⟩ := hsplit B₁ e₁ f₁ h1a h1n h1ef
        obtain ⟨hU2dim, -, hdec2⟩ := hsplit B₂ e₂ f₂ h2a h2n h2ef
        let U₁ := LinearMap.ker (B₁ e₁) ⊓ LinearMap.ker (B₁ f₁)
        let U₂ := LinearMap.ker (B₂ e₂) ⊓ LinearMap.ker (B₂ f₂)
        let eU₁ : (Fin (n - 2) → K) ≃ₗ[K] U₁ :=
          (LinearEquiv.funCongrLeft K K (finCongr hU1dim)).trans (Module.finBasis K U₁).equivFun.symm
        let eU₂ : (Fin (n - 2) → K) ≃ₗ[K] U₂ :=
          (LinearEquiv.funCongrLeft K K (finCongr hU2dim)).trans (Module.finBasis K U₂).equivFun.symm
        let B₁' : LinearMap.BilinForm K (Fin (n - 2) → K) := B₁.comp (U₁.subtype.comp eU₁.toLinearMap) (U₁.subtype.comp eU₁.toLinearMap)
        let B₂' : LinearMap.BilinForm K (Fin (n - 2) → K) := B₂.comp (U₂.subtype.comp eU₂.toLinearMap) (U₂.subtype.comp eU₂.toLinearMap)
        have h1'a : B₁'.IsAlt := fun x => h1a (eU₁ x).1
        have h2'a : B₂'.IsAlt := fun x => h2a (eU₂ x).1
        have h1'n : B₁'.Nondegenerate := by
          have hsep : B₁'.SeparatingLeft := fun u hu => by
            have hu0 : (eU₁ u).1 = 0 := h1n.1 (eU₁ u).1 fun w => by
              have hw := hdec1 w
              have hue : B₁ (eU₁ u).1 e₁ = 0 := by rw [← h1a.neg_eq e₁ (eU₁ u).1, (eU₁ u).2.1, neg_zero]
              have huf : B₁ (eU₁ u).1 f₁ = 0 := by rw [← h1a.neg_eq f₁ (eU₁ u).1, (eU₁ u).2.2, neg_zero]
              have h2 : B₁ (eU₁ u).1 (w - ((-B₁ f₁ w) • e₁ + (B₁ e₁ w) • f₁)) = 0 := by
                have := hu (eU₁.symm ⟨_, hw.2⟩)
                change B₁ (eU₁ u).1 (eU₁ (eU₁.symm ⟨_, hw.2⟩)).1 = 0 at this
                rwa [eU₁.apply_symm_apply] at this
              calc B₁ (eU₁ u).1 w = B₁ (eU₁ u).1 ((-B₁ f₁ w) • e₁ + (B₁ e₁ w) • f₁ + (w - ((-B₁ f₁ w) • e₁ + (B₁ e₁ w) • f₁))) :=
                    congrArg (B₁ (eU₁ u).1) hw.1
                _ = (-B₁ f₁ w) * B₁ (eU₁ u).1 e₁ + (B₁ e₁ w) * B₁ (eU₁ u).1 f₁ + B₁ (eU₁ u).1 (w - ((-B₁ f₁ w) • e₁ + (B₁ e₁ w) • f₁)) := by
                    simp only [map_add, map_smul, smul_eq_mul]
                _ = 0 := by rw [hue, huf, h2, mul_zero, mul_zero, add_zero, add_zero]
            exact eU₁.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU₁)).symm))
          exact ⟨hsep, fun u hu => hsep u fun w => by rw [← h1'a.neg_eq w u, hu w, neg_zero]⟩
        have h2'n : B₂'.Nondegenerate := by
          have hsep : B₂'.SeparatingLeft := fun u hu => by
            have hu0 : (eU₂ u).1 = 0 := h2n.1 (eU₂ u).1 fun w => by
              have hw := hdec2 w
              have hue : B₂ (eU₂ u).1 e₂ = 0 := by rw [← h2a.neg_eq e₂ (eU₂ u).1, (eU₂ u).2.1, neg_zero]
              have huf : B₂ (eU₂ u).1 f₂ = 0 := by rw [← h2a.neg_eq f₂ (eU₂ u).1, (eU₂ u).2.2, neg_zero]
              have h2 : B₂ (eU₂ u).1 (w - ((-B₂ f₂ w) • e₂ + (B₂ e₂ w) • f₂)) = 0 := by
                have := hu (eU₂.symm ⟨_, hw.2⟩)
                change B₂ (eU₂ u).1 (eU₂ (eU₂.symm ⟨_, hw.2⟩)).1 = 0 at this
                rwa [eU₂.apply_symm_apply] at this
              calc B₂ (eU₂ u).1 w = B₂ (eU₂ u).1 ((-B₂ f₂ w) • e₂ + (B₂ e₂ w) • f₂ + (w - ((-B₂ f₂ w) • e₂ + (B₂ e₂ w) • f₂))) :=
                    congrArg (B₂ (eU₂ u).1) hw.1
                _ = (-B₂ f₂ w) * B₂ (eU₂ u).1 e₂ + (B₂ e₂ w) * B₂ (eU₂ u).1 f₂ + B₂ (eU₂ u).1 (w - ((-B₂ f₂ w) • e₂ + (B₂ e₂ w) • f₂)) := by
                    simp only [map_add, map_smul, smul_eq_mul]
                _ = 0 := by rw [hue, huf, h2, mul_zero, mul_zero, add_zero, add_zero]
            exact eU₂.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU₂)).symm))
          exact ⟨hsep, fun u hu => hsep u fun w => by rw [← h2'a.neg_eq w u, hu w, neg_zero]⟩
        obtain ⟨LU, hLU⟩ := ih (n - 2) (by omega) B₁' B₂' h1'a h1'n h2'a h2'n
        let p₁ : (Fin n → K) →ₗ[K] U₁ :=
          { toFun := fun v => ⟨v - ((-B₁ f₁ v) • e₁ + (B₁ e₁ v) • f₁), (hdec1 v).2⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        let p₂ : (Fin n → K) →ₗ[K] U₂ :=
          { toFun := fun v => ⟨v - ((-B₂ f₂ v) • e₂ + (B₂ e₂ v) • f₂), (hdec2 v).2⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        have h1fe : B₁ f₁ e₁ = -1 := by rw [← h1a.neg_eq e₁ f₁, h1ef]
        have h2fe : B₂ f₂ e₂ = -1 := by rw [← h2a.neg_eq e₂ f₂, h2ef]
        refine ⟨{
          toFun := fun v => (-B₁ f₁ v) • e₂ + (B₁ e₁ v) • f₂ + (eU₂ (LU (eU₁.symm (p₁ v)))).1
          invFun := fun v => (-B₂ f₂ v) • e₁ + (B₂ e₂ v) • f₁ + (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1
          map_add' := fun x y => by simp [add_smul]; abel
          map_smul' := fun c x => by simp [smul_add, smul_smul]
          left_inv := fun v => by
            have hu1 : B₂ e₂ (eU₂ (LU (eU₁.symm (p₁ v)))).1 = 0 := (eU₂ _).2.1
            have hu2 : B₂ f₂ (eU₂ (LU (eU₁.symm (p₁ v)))).1 = 0 := (eU₂ _).2.2
            have hbf : B₂ f₂ ((-B₁ f₁ v) • e₂ + (B₁ e₁ v) • f₂ + (eU₂ (LU (eU₁.symm (p₁ v)))).1) = B₁ f₁ v := by
              simp only [map_add, map_smul, smul_eq_mul, h2a f₂, h2fe, hu2, mul_zero, mul_neg,
                mul_one, neg_neg, add_zero, zero_add]
            have hbe : B₂ e₂ ((-B₁ f₁ v) • e₂ + (B₁ e₁ v) • f₂ + (eU₂ (LU (eU₁.symm (p₁ v)))).1) = B₁ e₁ v := by
              simp only [map_add, map_smul, smul_eq_mul, h2a e₂, h2ef, hu1, mul_zero, mul_one,
                add_zero, zero_add]
            have hpr : p₂ ((-B₁ f₁ v) • e₂ + (B₁ e₁ v) • f₂ + (eU₂ (LU (eU₁.symm (p₁ v)))).1) =
                eU₂ (LU (eU₁.symm (p₁ v))) := Subtype.ext (by
                  change (_ + _ + _) - ((-_) • e₂ + _ • f₂) = _
                  rw [hbf, hbe]; abel)
            change (-_) • e₁ + _ • f₁ + (eU₁ (LU.symm (eU₂.symm (p₂ _)))).1 = v
            rw [hbf, hbe, hpr, eU₂.symm_apply_apply, LU.symm_apply_apply, eU₁.apply_symm_apply]
            exact (hdec1 v).1.symm
          right_inv := fun v => by
            have hu1 : B₁ e₁ (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1 = 0 := (eU₁ _).2.1
            have hu2 : B₁ f₁ (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1 = 0 := (eU₁ _).2.2
            have hbf : B₁ f₁ ((-B₂ f₂ v) • e₁ + (B₂ e₂ v) • f₁ + (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1) = B₂ f₂ v := by
              simp only [map_add, map_smul, smul_eq_mul, h1a f₁, h1fe, hu2, mul_zero, mul_neg,
                mul_one, neg_neg, add_zero, zero_add]
            have hbe : B₁ e₁ ((-B₂ f₂ v) • e₁ + (B₂ e₂ v) • f₁ + (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1) = B₂ e₂ v := by
              simp only [map_add, map_smul, smul_eq_mul, h1a e₁, h1ef, hu1, mul_zero, mul_one,
                add_zero, zero_add]
            have hpr : p₁ ((-B₂ f₂ v) • e₁ + (B₂ e₂ v) • f₁ + (eU₁ (LU.symm (eU₂.symm (p₂ v)))).1) =
                eU₁ (LU.symm (eU₂.symm (p₂ v))) := Subtype.ext (by
                  change (_ + _ + _) - ((-_) • e₁ + _ • f₁) = _
                  rw [hbf, hbe]; abel)
            change (-_) • e₂ + _ • f₂ + (eU₂ (LU (eU₁.symm (p₁ _)))).1 = v
            rw [hbf, hbe, hpr, eU₁.symm_apply_apply, LU.apply_symm_apply, eU₂.apply_symm_apply]
            exact (hdec2 v).1.symm }, fun x y => ?_⟩
        have hB2_exp : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U₂),
            B₂ (a₁ • e₂ + b₁ • f₂ + u₁.1) (a₂ • e₂ + b₂ • f₂ + u₂.1) = a₁ * b₂ - b₁ * a₂ + B₂ u₁.1 u₂.1 := by
          intro a₁ b₁ a₂ b₂ u₁ u₂
          have hu1e : B₂ u₁.1 e₂ = 0 := by rw [← h2a.neg_eq e₂ u₁.1, u₁.2.1, neg_zero]
          have hu1f : B₂ u₁.1 f₂ = 0 := by rw [← h2a.neg_eq f₂ u₁.1, u₁.2.2, neg_zero]
          have hu2e : B₂ e₂ u₂.1 = 0 := u₂.2.1
          have hu2f : B₂ f₂ u₂.1 = 0 := u₂.2.2
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            h2a e₂, h2a f₂, h2ef, h2fe, hu2e, hu2f, hu1e, hu1f]; ring
        have hB1_exp : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U₁),
            B₁ (a₁ • e₁ + b₁ • f₁ + u₁.1) (a₂ • e₁ + b₂ • f₁ + u₂.1) = a₁ * b₂ - b₁ * a₂ + B₁ u₁.1 u₂.1 := by
          intro a₁ b₁ a₂ b₂ u₁ u₂
          have hu1e : B₁ u₁.1 e₁ = 0 := by rw [← h1a.neg_eq e₁ u₁.1, u₁.2.1, neg_zero]
          have hu1f : B₁ u₁.1 f₁ = 0 := by rw [← h1a.neg_eq f₁ u₁.1, u₁.2.2, neg_zero]
          have hu2e : B₁ e₁ u₂.1 = 0 := u₂.2.1
          have hu2f : B₁ f₁ u₂.1 = 0 := u₂.2.2
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            h1a e₁, h1a f₁, h1ef, h1fe, hu2e, hu2f, hu1e, hu1f]; ring
        change B₂ (_ + _ + (eU₂ (LU (eU₁.symm (p₁ x)))).1) (_ + _ + (eU₂ (LU (eU₁.symm (p₁ y)))).1) = B₁ x y
        rw [hB2_exp]
        have hlu : B₂ (eU₂ (LU (eU₁.symm (p₁ x)))).1 (eU₂ (LU (eU₁.symm (p₁ y)))).1 =
            B₁ (p₁ x).1 (p₁ y).1 := by
          have h := hLU (eU₁.symm (p₁ x)) (eU₁.symm (p₁ y))
          change B₂ (eU₂ (LU (eU₁.symm (p₁ x)))).1 (eU₂ (LU (eU₁.symm (p₁ y)))).1 =
            B₁ (eU₁ (eU₁.symm (p₁ x))).1 (eU₁ (eU₁.symm (p₁ y))).1 at h
          rwa [eU₁.apply_symm_apply, eU₁.apply_symm_apply] at h
        rw [hlu]
        conv_rhs => rw [(hdec1 x).1, (hdec1 y).1]
        exact (hB1_exp _ _ _ _ (p₁ x) (p₁ y)).symm

/-- Symplectic lower bound: `q^{d(d-2)/2} ≤ |Sp(V, B)|` for nondegenerate alternating `B` (`d` even). -/
theorem card_Sp_ge_pow {K : Type*} [Field K] [Fintype K] {d : ℕ}
    (B : LinearMap.BilinForm K (Fin d → K)) (hBa : B.IsAlt) (hBnd : B.Nondegenerate) :
    (Fintype.card K) ^ (d * (d - 2) / 2) ≤ Nat.card (Sp K (Fin d → K) B) := by
  revert B hBa hBnd
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro B hBa hBnd
    rcases Nat.lt_or_ge d 3 with hlt | h3
    · have hexp : d * (d - 2) / 2 = 0 := by interval_cases d <;> norm_num
      rw [hexp, pow_zero]; exact Nat.card_pos
    · let V := Fin d → K
      let e : V := Pi.single ⟨0, by omega⟩ 1
      have he0 : e ≠ 0 := fun h0 => by
        have h1 := congrFun h0 ⟨0, by omega⟩
        dsimp only [e] at h1
        rw [Pi.single_eq_same, Pi.zero_apply] at h1
        exact one_ne_zero h1
      obtain ⟨w₀, hw₀⟩ : ∃ w, B e w ≠ 0 := by
        by_contra hall; push Not at hall; exact he0 (hBnd.1 e hall)
      let f : V := (B e w₀)⁻¹ • w₀
      have hef : B e f = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
      have hfe : B f e = -1 := by rw [← hBa.neg_eq e f, hef]
      let H : Submodule K V := K ∙ e ⊔ K ∙ f
      let U : Submodule K V := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
      have hmemU : ∀ v : V, v - ((-B f v) • e + (B e v) • f) ∈ U := fun v => by
        constructor <;> change B _ _ = 0 <;> simp [hBa e, hBa f, hef, hfe]
      have hdisj : Disjoint H U := by
        rw [Submodule.disjoint_def]; intro x hxH hxU
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
        have h1 : B e (c₁ • e + c₂ • f) = 0 := hxU.1
        have h2 : B f (c₁ • e + c₂ • f) = 0 := hxU.2
        simp [hBa e, hBa f, hef, hfe] at h1 h2; rw [h1, h2]; simp
      have hsup : H ⊔ U = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hHmem : (-B f v) • e + (B e v) • f ∈ H :=
          Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
            (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
        have hmem : (-B f v) • e + (B e v) • f + (v - ((-B f v) • e + (B e v) • f)) ∈ H ⊔ U :=
          Submodule.add_mem_sup hHmem (hmemU v)
        simpa using hmem
      have hUdim : Module.finrank K U = d - 2 := by
        have hHdim : Module.finrank K H = 2 := by
          have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
            have h1 := congrArg (B e) hst; have h2 := congrArg (B f) hst
            simp [hBa e, hBa f, hef, hfe] at h1 h2; exact ⟨h2, h1⟩
          have hsp : Submodule.span K (Set.range ![e, f]) = H := by
            have hr : Set.range ![e, f] = {e, f} := by
              ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
            rw [hr, Submodule.span_insert]
          rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
        rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun, hHdim] at h1
        omega
      let eU : (Fin (d - 2) → K) ≃ₗ[K] U :=
        (LinearEquiv.funCongrLeft K K (finCongr hUdim)).trans (Module.finBasis K U).equivFun.symm
      let BU : LinearMap.BilinForm K (Fin (d - 2) → K) :=
        B.comp (U.subtype.comp eU.toLinearMap) (U.subtype.comp eU.toLinearMap)
      have hBUa : BU.IsAlt := fun x => hBa (eU x).1
      have hBUnd : BU.Nondegenerate := by
        have hsep : BU.SeparatingLeft := fun u hu => by
          have hu0 : (eU u).1 = 0 := hBnd.1 (eU u).1 fun w => by
            have hw : w = (-B f w) • e + (B e w) • f + (w - ((-B f w) • e + (B e w) • f)) := by abel
            have hue : B (eU u).1 e = 0 := by rw [← hBa.neg_eq e (eU u).1, (eU u).2.1, neg_zero]
            have huf : B (eU u).1 f = 0 := by rw [← hBa.neg_eq f (eU u).1, (eU u).2.2, neg_zero]
            have h2 : B (eU u).1 (w - ((-B f w) • e + (B e w) • f)) = 0 := by
              have := hu (eU.symm ⟨_, hmemU w⟩)
              change B (eU u).1 (eU (eU.symm ⟨_, hmemU w⟩)).1 = 0 at this
              rwa [eU.apply_symm_apply] at this
            calc B (eU u).1 w = B (eU u).1 ((-B f w) • e + (B e w) • f + (w - ((-B f w) • e + (B e w) • f))) :=
                  congrArg (B (eU u).1) hw
              _ = (-B f w) * B (eU u).1 e + (B e w) * B (eU u).1 f + B (eU u).1 (w - ((-B f w) • e + (B e w) • f)) := by
                  simp only [map_add, map_smul, smul_eq_mul]
              _ = 0 := by rw [hue, huf, h2, mul_zero, mul_zero, add_zero, add_zero]
          exact eU.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU)).symm))
        exact ⟨hsep, fun u hu => hsep u fun w => by rw [← hBUa.neg_eq w u, hu w, neg_zero]⟩
      have hIH := ih (d - 2) (by omega) BU hBUa hBUnd
      let StabEF : Subgroup (Sp K V B) :=
        { carrier := {g | g.1 e = e ∧ g.1 f = f}
          one_mem' := ⟨rfl, rfl⟩
          mul_mem' := fun {a b} ha hb => ⟨by change a.1 (b.1 e) = e; rw [hb.1, ha.1],
            by change a.1 (b.1 f) = f; rw [hb.2, ha.2]⟩
          inv_mem' := fun {g} hg => ⟨g.1.injective (by simp [hg.1]), g.1.injective (by simp [hg.2])⟩ }
      have hStab_ge : Nat.card (Sp K (Fin (d - 2) → K) BU) ≤ Nat.card StabEF := by
        let projU : V →ₗ[K] U :=
          { toFun := fun v => ⟨v - ((-B f v) • e + (B e v) • f), hmemU v⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        let lift : Sp K (Fin (d - 2) → K) BU → StabEF := fun g =>
          let Lg := Classical.choose g.2
          have hLg := Classical.choose_spec g.2
          let L : V ≃ₗ[K] V :=
            { toFun := fun v => (-B f v) • e + (B e v) • f + (eU (Lg (eU.symm (projU v)))).1
              invFun := fun v => (-B f v) • e + (B e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1
              map_add' := fun x y => by simp [add_smul]; abel
              map_smul' := fun c x => by simp [smul_add, smul_smul]
              left_inv := fun v => by
                have hu1 : B e (eU (Lg (eU.symm (projU v)))).1 = 0 := (eU _).2.1
                have hu2 : B f (eU (Lg (eU.symm (projU v)))).1 = 0 := (eU _).2.2
                have hbf : B f ((-B f v) • e + (B e v) • f + (eU (Lg (eU.symm (projU v)))).1) = B f v := by
                  simp only [map_add, map_smul, smul_eq_mul, hBa f, hfe, hu2, mul_zero, mul_neg,
                    mul_one, neg_neg, add_zero, zero_add]
                have hbe : B e ((-B f v) • e + (B e v) • f + (eU (Lg (eU.symm (projU v)))).1) = B e v := by
                  simp only [map_add, map_smul, smul_eq_mul, hBa e, hef, hu1, mul_zero, mul_one,
                    add_zero, zero_add]
                have hpr : projU ((-B f v) • e + (B e v) • f + (eU (Lg (eU.symm (projU v)))).1) =
                    eU (Lg (eU.symm (projU v))) := Subtype.ext (by
                      change (_ + _ + _) - ((-_) • e + _ • f) = _
                      rw [hbf, hbe]; abel)
                change (-_) • e + _ • f + (eU (Lg.symm (eU.symm (projU _)))).1 = v
                rw [hbf, hbe, hpr, eU.symm_apply_apply, Lg.symm_apply_apply, eU.apply_symm_apply]
                change (-B f v) • e + (B e v) • f + (v - ((-B f v) • e + (B e v) • f)) = v; abel
              right_inv := fun v => by
                have hu1 : B e (eU (Lg.symm (eU.symm (projU v)))).1 = 0 := (eU _).2.1
                have hu2 : B f (eU (Lg.symm (eU.symm (projU v)))).1 = 0 := (eU _).2.2
                have hbf : B f ((-B f v) • e + (B e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) = B f v := by
                  simp only [map_add, map_smul, smul_eq_mul, hBa f, hfe, hu2, mul_zero, mul_neg,
                    mul_one, neg_neg, add_zero, zero_add]
                have hbe : B e ((-B f v) • e + (B e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) = B e v := by
                  simp only [map_add, map_smul, smul_eq_mul, hBa e, hef, hu1, mul_zero, mul_one,
                    add_zero, zero_add]
                have hpr : projU ((-B f v) • e + (B e v) • f + (eU (Lg.symm (eU.symm (projU v)))).1) =
                    eU (Lg.symm (eU.symm (projU v))) := Subtype.ext (by
                      change (_ + _ + _) - ((-_) • e + _ • f) = _
                      rw [hbf, hbe]; abel)
                change (-_) • e + _ • f + (eU (Lg (eU.symm (projU _)))).1 = v
                rw [hbf, hbe, hpr, eU.symm_apply_apply, Lg.apply_symm_apply, eU.apply_symm_apply]
                change (-B f v) • e + (B e v) • f + (v - ((-B f v) • e + (B e v) • f)) = v; abel }
          have hBL : ∀ x y, B (L x) (L y) = B x y := fun x y => by
            have hBexp : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U),
                B (a₁ • e + b₁ • f + u₁.1) (a₂ • e + b₂ • f + u₂.1) = a₁ * b₂ - b₁ * a₂ + B u₁.1 u₂.1 := by
              intro a₁ b₁ a₂ b₂ u₁ u₂
              have hu1e : B u₁.1 e = 0 := by rw [← hBa.neg_eq e u₁.1, u₁.2.1, neg_zero]
              have hu1f : B u₁.1 f = 0 := by rw [← hBa.neg_eq f u₁.1, u₁.2.2, neg_zero]
              have hu2e : B e u₂.1 = 0 := u₂.2.1
              have hu2f : B f u₂.1 = 0 := u₂.2.2
              simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
                hBa e, hBa f, hef, hfe, hu2e, hu2f, hu1e, hu1f]; ring
            change B (_ + _ + (eU (Lg (eU.symm (projU x)))).1) (_ + _ + (eU (Lg (eU.symm (projU y)))).1) = B x y
            rw [hBexp]
            have hlu : B (eU (Lg (eU.symm (projU x)))).1 (eU (Lg (eU.symm (projU y)))).1 =
                B (projU x).1 (projU y).1 := by
              have h := hLg.1 (eU.symm (projU x)) (eU.symm (projU y))
              change B (eU (Lg (eU.symm (projU x)))).1 (eU (Lg (eU.symm (projU y)))).1 =
                B (eU (eU.symm (projU x))).1 (eU (eU.symm (projU y))).1 at h
              rwa [eU.apply_symm_apply, eU.apply_symm_apply] at h
            rw [hlu]
            conv_rhs => rw [show x = (-B f x) • e + (B e x) • f + (projU x).1 by change x = _ + (x - _); abel,
              show y = (-B f y) • e + (B e y) • f + (projU y).1 by change y = _ + (y - _); abel, hBexp]
          ⟨⟨linearToPerm K V L, L, hBL, rfl⟩,
            by
              have hp0 : projU e = 0 := Subtype.ext (by
                change e - ((-B f e) • e + (B e e) • f) = 0; rw [hfe, hBa e]; simp)
              change (-B f e) • e + (B e e) • f + (eU (Lg (eU.symm (projU e)))).1 = e
              rw [hfe, hBa e, hp0, map_zero, map_zero, map_zero]; simp,
            by
              have hp0 : projU f = 0 := Subtype.ext (by
                change f - ((-B f f) • e + (B e f) • f) = 0; rw [hBa f, hef]; simp)
              change (-B f f) • e + (B e f) • f + (eU (Lg (eU.symm (projU f)))).1 = f
              rw [hBa f, hef, hp0, map_zero, map_zero, map_zero]; simp⟩
        refine Nat.card_le_card_of_injective lift fun g₁ g₂ h => Subtype.ext (Equiv.ext fun x => ?_)
        have hval := congrArg (fun z : StabEF => z.1.1 (eU x).1) h
        have hpr : projU (eU x).1 = eU x := Subtype.ext (by
          change (eU x).1 - ((-B f (eU x).1) • e + (B e (eU x).1) • f) = (eU x).1
          rw [(eU x).2.1, (eU x).2.2]; simp)
        change (-B f (eU x).1) • e + (B e (eU x).1) • f +
            (eU ((Classical.choose g₁.2) (eU.symm (projU (eU x).1)))).1 =
          (-B f (eU x).1) • e + (B e (eU x).1) • f +
            (eU ((Classical.choose g₂.2) (eU.symm (projU (eU x).1)))).1 at hval
        rw [(eU x).2.1, (eU x).2.2, neg_zero, zero_smul, zero_smul, add_zero, zero_add, zero_add,
          hpr, eU.symm_apply_apply] at hval
        have heq := eU.injective (Subtype.ext hval)
        rw [← (Classical.choose_spec g₁.2).2, ← (Classical.choose_spec g₂.2).2]
        exact heq
      -- Count pairs `(e', f')` with `B e' f' = 1`: `(q^d - 1) * q^(d - 1) ≥ q^(2d - 4)`.
      let Hyp := {p : V × V // B p.1 p.2 = 1}
      have hHyp_ge : (Fintype.card K) ^ (2 * d - 4) ≤ Nat.card Hyp := by
        let _ : Fintype {w : V // w ≠ 0} := Fintype.ofFinite _
        have hsig : Nat.card (Σ e' : {w : V // w ≠ 0}, {f' : V // B e'.1 f' = 1}) ≤ Nat.card Hyp :=
          Nat.card_le_card_of_injective (fun p => ⟨(p.1.1, p.2.1), p.2.2⟩) fun p₁ p₂ h => by
            have h1 : p₁.1.1 = p₂.1.1 := congrArg (fun z : Hyp => z.1.1) h
            have h2 : p₁.2.1 = p₂.2.1 := congrArg (fun z : Hyp => z.1.2) h
            have hp1 : p₁.1 = p₂.1 := Subtype.ext h1
            cases p₁; cases p₂; dsimp only at hp1 h2; subst hp1; congr; exact Subtype.ext h2
        rw [Nat.card_sigma] at hsig
        have hfib : ∀ e' : {w : V // w ≠ 0}, Nat.card {f' : V // B e'.1 f' = 1} = (Fintype.card K) ^ (d - 1) := by
          intro e'
          obtain ⟨w₁, hw₁⟩ : ∃ w, B e'.1 w ≠ 0 := by
            by_contra hall; push Not at hall; exact e'.2 (hBnd.1 e'.1 hall)
          let f₁ : V := (B e'.1 w₁)⁻¹ • w₁
          have hf₁ : B e'.1 f₁ = 1 := by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₁]
          have hker_dim : Module.finrank K (LinearMap.ker (B e'.1)) = d - 1 := by
            have hsurj : Function.Surjective (B e'.1) := fun c =>
              ⟨c • f₁, by rw [map_smul, smul_eq_mul, hf₁, mul_one]⟩
            have hrn := LinearMap.finrank_range_add_finrank_ker (B e'.1)
            rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
            omega
          have heq_card : Nat.card {f' : V // B e'.1 f' = 1} = Nat.card (LinearMap.ker (B e'.1)) :=
            Nat.card_congr
              { toFun := fun x => ⟨x.1 - f₁, by change B e'.1 (x.1 - f₁) = 0; rw [map_sub, x.2, hf₁, sub_self]⟩
                invFun := fun u => ⟨f₁ + u.1, by rw [map_add, hf₁, u.2, add_zero]⟩
                left_inv := fun x => Subtype.ext (by change f₁ + (x.1 - f₁) = x.1; abel)
                right_inv := fun u => Subtype.ext (by change (f₁ + u.1) - f₁ = u.1; abel) }
          rw [heq_card, Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (B e'.1)),
            Nat.card_eq_fintype_card, hker_dim]
        have hne0 : Nat.card {w : V // w ≠ 0} = (Fintype.card K) ^ d - 1 := by
          have hz : Fintype.card {w : V // w = 0} = 1 :=
            Fintype.card_eq_one_iff.2 ⟨⟨0, rfl⟩, fun ⟨_, hx⟩ => Subtype.ext hx⟩
          have hcompl : Fintype.card {w : V // w ≠ 0} = Fintype.card V - 1 := by
            have h1 := Fintype.card_subtype_compl (fun w : V => w = 0)
            rw [hz] at h1; exact h1
          have hV : Fintype.card V = (Fintype.card K) ^ d := by
            dsimp only [V]; rw [Fintype.card_fun, Fintype.card_fin]
          rw [Nat.card_eq_fintype_card, hcompl, hV]
        have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
        have hge : (Fintype.card K) ^ (d - 3) ≤ (Fintype.card K) ^ d - 1 := by
          have : (Fintype.card K) ^ (d - 3) < (Fintype.card K) ^ d :=
            Nat.pow_lt_pow_right hq2 (by omega)
          omega
        calc (Fintype.card K) ^ (2 * d - 4)
            = (Fintype.card K) ^ (d - 3) * (Fintype.card K) ^ (d - 1) := by
              rw [← pow_add, show d - 3 + (d - 1) = 2 * d - 4 by omega]
          _ ≤ ((Fintype.card K) ^ d - 1) * (Fintype.card K) ^ (d - 1) := Nat.mul_le_mul_right _ hge
          _ = ∑ e' : {w : V // w ≠ 0}, Nat.card {f' : V // B e'.1 f' = 1} := by
              rw [Finset.sum_congr rfl fun e' _ => hfib e', Finset.sum_const, Finset.card_univ,
                smul_eq_mul, ← Nat.card_eq_fintype_card (α := {w : V // w ≠ 0}), hne0]
          _ ≤ Nat.card Hyp := hsig
      -- Transitivity of `Sp` on symplectic pairs via `hsymp_equiv` on `H^⊥ ≃ H'^⊥`.
      have hSp_pair : ∀ p : Hyp, ∃ g : Sp K V B, g.1 e = p.1.1 ∧ g.1 f = p.1.2 := by
        intro ⟨⟨e', f'⟩, hef'⟩
        have hfe' : B f' e' = -1 := by rw [← hBa.neg_eq e' f', hef']
        let U' : Submodule K V := LinearMap.ker (B e') ⊓ LinearMap.ker (B f')
        have hmemU' : ∀ v : V, v - ((-B f' v) • e' + (B e' v) • f') ∈ U' := fun v => by
          constructor <;> change B _ _ = 0 <;>
            simp only [map_sub, map_add, map_smul, smul_eq_mul, hBa e', hBa f', hef', hfe',
              mul_zero, mul_one, mul_neg, neg_neg, add_zero, zero_add, sub_self]
        have hU'dim : Module.finrank K U' = d - 2 := by
          let H' : Submodule K V := K ∙ e' ⊔ K ∙ f'
          have hdisj' : Disjoint H' U' := by
            rw [Submodule.disjoint_def]; intro x hxH hxU
            obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
            obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
            obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
            have h1 : B e' (c₁ • e' + c₂ • f') = 0 := hxU.1
            have h2 : B f' (c₁ • e' + c₂ • f') = 0 := hxU.2
            simp only [map_add, map_smul, smul_eq_mul, hBa e', hBa f', hef', hfe',
              mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_eq_zero] at h1 h2
            rw [h1, h2, zero_smul, zero_smul, add_zero]
          have hsup' : H' ⊔ U' = ⊤ := by
            rw [eq_top_iff]; intro v _
            have hH'mem : (-B f' v) • e' + (B e' v) • f' ∈ H' :=
              Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e'))
                (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f'))
            have hmem : (-B f' v) • e' + (B e' v) • f' + (v - ((-B f' v) • e' + (B e' v) • f')) ∈ H' ⊔ U' :=
              Submodule.add_mem_sup hH'mem (hmemU' v)
            simpa only [add_sub_cancel] using hmem
          have hH'dim : Module.finrank K H' = 2 := by
            have hli : LinearIndependent K ![e', f'] := LinearIndependent.pair_iff.2 fun s t hst => by
              have h1 := congrArg (B e') hst; have h2 := congrArg (B f') hst
              simp only [map_add, map_smul, map_zero, smul_eq_mul, hBa e', hBa f', hef', hfe',
                mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_eq_zero] at h1 h2
              exact ⟨h2, h1⟩
            have hsp : Submodule.span K (Set.range ![e', f']) = H' := by
              have hr : Set.range ![e', f'] = {e', f'} := by
                ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
              rw [hr, Submodule.span_insert]
            rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq H' U'
          rw [hsup', hdisj'.eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun, hH'dim] at h1
          omega
        let eU' : (Fin (d - 2) → K) ≃ₗ[K] U' :=
          (LinearEquiv.funCongrLeft K K (finCongr hU'dim)).trans (Module.finBasis K U').equivFun.symm
        let BU' : LinearMap.BilinForm K (Fin (d - 2) → K) :=
          B.comp (U'.subtype.comp eU'.toLinearMap) (U'.subtype.comp eU'.toLinearMap)
        have hBU'a : BU'.IsAlt := fun x => hBa (eU' x).1
        have hBU'nd : BU'.Nondegenerate := by
          have hsep : BU'.SeparatingLeft := fun u hu => by
            have hu0 : (eU' u).1 = 0 := hBnd.1 (eU' u).1 fun w => by
              have hw : w = (-B f' w) • e' + (B e' w) • f' + (w - ((-B f' w) • e' + (B e' w) • f')) := by abel
              have hue : B (eU' u).1 e' = 0 := by rw [← hBa.neg_eq e' (eU' u).1, (eU' u).2.1, neg_zero]
              have huf : B (eU' u).1 f' = 0 := by rw [← hBa.neg_eq f' (eU' u).1, (eU' u).2.2, neg_zero]
              have h2 : B (eU' u).1 (w - ((-B f' w) • e' + (B e' w) • f')) = 0 := by
                have := hu (eU'.symm ⟨_, hmemU' w⟩)
                change B (eU' u).1 (eU' (eU'.symm ⟨_, hmemU' w⟩)).1 = 0 at this
                rwa [eU'.apply_symm_apply] at this
              calc B (eU' u).1 w = B (eU' u).1 ((-B f' w) • e' + (B e' w) • f' + (w - ((-B f' w) • e' + (B e' w) • f'))) :=
                    congrArg (B (eU' u).1) hw
                _ = (-B f' w) * B (eU' u).1 e' + (B e' w) * B (eU' u).1 f' + B (eU' u).1 (w - ((-B f' w) • e' + (B e' w) • f')) := by
                    simp only [map_add, map_smul, smul_eq_mul]
                _ = 0 := by rw [hue, huf, h2, mul_zero, mul_zero, add_zero, add_zero]
            exact eU'.injective (Subtype.ext (hu0.trans (congrArg Subtype.val (map_zero eU')).symm))
          exact ⟨hsep, fun u hu => hsep u fun w => by rw [← hBU'a.neg_eq w u, hu w, neg_zero]⟩
        obtain ⟨LU, hLU⟩ := symp_equiv_fin (d - 2) BU BU' hBUa hBUnd hBU'a hBU'nd
        let pU : V →ₗ[K] U :=
          { toFun := fun v => ⟨v - ((-B f v) • e + (B e v) • f), hmemU v⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        let pU' : V →ₗ[K] U' :=
          { toFun := fun v => ⟨v - ((-B f' v) • e' + (B e' v) • f'), hmemU' v⟩
            map_add' := fun x y => Subtype.ext (by simp [add_smul]; abel)
            map_smul' := fun c x => Subtype.ext (by simp [smul_add, smul_smul, smul_sub]) }
        let L : V ≃ₗ[K] V :=
          { toFun := fun v => (-B f v) • e' + (B e v) • f' + (eU' (LU (eU.symm (pU v)))).1
            invFun := fun v => (-B f' v) • e + (B e' v) • f + (eU (LU.symm (eU'.symm (pU' v)))).1
            map_add' := fun x y => by simp [add_smul]; abel
            map_smul' := fun c x => by simp [smul_add, smul_smul]
            left_inv := fun v => by
              have hu1 : B e' (eU' (LU (eU.symm (pU v)))).1 = 0 := (eU' _).2.1
              have hu2 : B f' (eU' (LU (eU.symm (pU v)))).1 = 0 := (eU' _).2.2
              have hbf : B f' ((-B f v) • e' + (B e v) • f' + (eU' (LU (eU.symm (pU v)))).1) = B f v := by
                simp only [map_add, map_smul, smul_eq_mul, hBa f', hfe', hu2, mul_zero, mul_neg,
                  mul_one, neg_neg, add_zero, zero_add]
              have hbe : B e' ((-B f v) • e' + (B e v) • f' + (eU' (LU (eU.symm (pU v)))).1) = B e v := by
                simp only [map_add, map_smul, smul_eq_mul, hBa e', hef', hu1, mul_zero, mul_one,
                  add_zero, zero_add]
              have hpr : pU' ((-B f v) • e' + (B e v) • f' + (eU' (LU (eU.symm (pU v)))).1) =
                  eU' (LU (eU.symm (pU v))) := Subtype.ext (by
                    change (_ + _ + _) - ((-_) • e' + _ • f') = _
                    rw [hbf, hbe]; abel)
              change (-_) • e + _ • f + (eU (LU.symm (eU'.symm (pU' _)))).1 = v
              rw [hbf, hbe, hpr, eU'.symm_apply_apply, LU.symm_apply_apply, eU.apply_symm_apply]
              change (-B f v) • e + (B e v) • f + (v - ((-B f v) • e + (B e v) • f)) = v; abel
            right_inv := fun v => by
              have hu1 : B e (eU (LU.symm (eU'.symm (pU' v)))).1 = 0 := (eU _).2.1
              have hu2 : B f (eU (LU.symm (eU'.symm (pU' v)))).1 = 0 := (eU _).2.2
              have hbf : B f ((-B f' v) • e + (B e' v) • f + (eU (LU.symm (eU'.symm (pU' v)))).1) = B f' v := by
                simp only [map_add, map_smul, smul_eq_mul, hBa f, hfe, hu2, mul_zero, mul_neg,
                  mul_one, neg_neg, add_zero, zero_add]
              have hbe : B e ((-B f' v) • e + (B e' v) • f + (eU (LU.symm (eU'.symm (pU' v)))).1) = B e' v := by
                simp only [map_add, map_smul, smul_eq_mul, hBa e, hef, hu1, mul_zero, mul_one,
                  add_zero, zero_add]
              have hpr : pU ((-B f' v) • e + (B e' v) • f + (eU (LU.symm (eU'.symm (pU' v)))).1) =
                  eU (LU.symm (eU'.symm (pU' v))) := Subtype.ext (by
                    change (_ + _ + _) - ((-_) • e + _ • f) = _
                    rw [hbf, hbe]; abel)
              change (-_) • e' + _ • f' + (eU' (LU (eU.symm (pU _)))).1 = v
              rw [hbf, hbe, hpr, eU.symm_apply_apply, LU.apply_symm_apply, eU'.apply_symm_apply]
              change (-B f' v) • e' + (B e' v) • f' + (v - ((-B f' v) • e' + (B e' v) • f')) = v; abel }
        have hBL : ∀ x y, B (L x) (L y) = B x y := fun x y => by
          have hBexp' : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U'),
              B (a₁ • e' + b₁ • f' + u₁.1) (a₂ • e' + b₂ • f' + u₂.1) = a₁ * b₂ - b₁ * a₂ + B u₁.1 u₂.1 := by
            intro a₁ b₁ a₂ b₂ u₁ u₂
            have hu1e : B u₁.1 e' = 0 := by rw [← hBa.neg_eq e' u₁.1, u₁.2.1, neg_zero]
            have hu1f : B u₁.1 f' = 0 := by rw [← hBa.neg_eq f' u₁.1, u₁.2.2, neg_zero]
            have hu2e : B e' u₂.1 = 0 := u₂.2.1
            have hu2f : B f' u₂.1 = 0 := u₂.2.2
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hBa e', hBa f', hef', hfe', hu2e, hu2f, hu1e, hu1f]; ring
          have hBexp : ∀ (a₁ b₁ a₂ b₂ : K) (u₁ u₂ : U),
              B (a₁ • e + b₁ • f + u₁.1) (a₂ • e + b₂ • f + u₂.1) = a₁ * b₂ - b₁ * a₂ + B u₁.1 u₂.1 := by
            intro a₁ b₁ a₂ b₂ u₁ u₂
            have hu1e : B u₁.1 e = 0 := by rw [← hBa.neg_eq e u₁.1, u₁.2.1, neg_zero]
            have hu1f : B u₁.1 f = 0 := by rw [← hBa.neg_eq f u₁.1, u₁.2.2, neg_zero]
            have hu2e : B e u₂.1 = 0 := u₂.2.1
            have hu2f : B f u₂.1 = 0 := u₂.2.2
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
              hBa e, hBa f, hef, hfe, hu2e, hu2f, hu1e, hu1f]; ring
          change B (_ + _ + (eU' (LU (eU.symm (pU x)))).1) (_ + _ + (eU' (LU (eU.symm (pU y)))).1) = B x y
          rw [hBexp']
          have hlu : B (eU' (LU (eU.symm (pU x)))).1 (eU' (LU (eU.symm (pU y)))).1 =
              B (pU x).1 (pU y).1 := by
            have h := hLU (eU.symm (pU x)) (eU.symm (pU y))
            change B (eU' (LU (eU.symm (pU x)))).1 (eU' (LU (eU.symm (pU y)))).1 =
              B (eU (eU.symm (pU x))).1 (eU (eU.symm (pU y))).1 at h
            rwa [eU.apply_symm_apply, eU.apply_symm_apply] at h
          rw [hlu]
          conv_rhs => rw [show x = (-B f x) • e + (B e x) • f + (pU x).1 by change x = _ + (x - _); abel,
            show y = (-B f y) • e + (B e y) • f + (pU y).1 by change y = _ + (y - _); abel, hBexp]
        refine ⟨⟨linearToPerm K V L, L, hBL, rfl⟩, ?_, ?_⟩
        · have hp0 : pU e = 0 := Subtype.ext (by
            change e - ((-B f e) • e + (B e e) • f) = 0; rw [hfe, hBa e]; simp)
          change (-B f e) • e' + (B e e) • f' + (eU' (LU (eU.symm (pU e)))).1 = e'
          rw [hfe, hBa e, hp0, map_zero, map_zero, map_zero]; simp
        · have hp0 : pU f = 0 := Subtype.ext (by
            change f - ((-B f f) • e + (B e f) • f) = 0; rw [hBa f, hef]; simp)
          change (-B f f) • e' + (B e f) • f' + (eU' (LU (eU.symm (pU f)))).1 = f'
          rw [hBa f, hef, hp0, map_zero, map_zero, map_zero]; simp
      have hQuot_ge : Nat.card Hyp ≤ Nat.card (Sp K V B ⧸ StabEF) :=
        Nat.card_le_card_of_injective
            (fun p : Hyp => QuotientGroup.mk (s := StabEF) (Classical.choose (hSp_pair p)))
          fun p₁ p₂ h => by
            have hmem : (Classical.choose (hSp_pair p₁))⁻¹ * Classical.choose (hSp_pair p₂) ∈ StabEF :=
              QuotientGroup.eq.1 h
            have h1 := Classical.choose_spec (hSp_pair p₁)
            have h2 := Classical.choose_spec (hSp_pair p₂)
            have heq1 : p₁.1.1 = p₂.1.1 := by
              have := congrArg (Classical.choose (hSp_pair p₁)).1 hmem.1; simpa [h1.1, h2.1] using this.symm
            have heq2 : p₁.1.2 = p₂.1.2 := by
              have := congrArg (Classical.choose (hSp_pair p₁)).1 hmem.2; simpa [h1.2, h2.2] using this.symm
            exact Subtype.ext (Prod.ext heq1 heq2)
      have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup StabEF
      have hexp : d * (d - 2) / 2 ≤ 2 * d - 4 + (d - 2) * (d - 2 - 2) / 2 := by
        have haux : ∀ m : ℕ, 3 ≤ m → m * (m - 2) / 2 ≤ 2 * m - 4 + (m - 2) * (m - 2 - 2) / 2 := fun m hm => by
          rcases Nat.eq_or_lt_of_le hm with rfl | hm4
          · norm_num
          · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
            have h2 : (k + 4) * (k + 2) = (k + 2) * k + 2 * (2 * k + 4) := by ring
            rw [show k + 4 - 2 = k + 2 by omega, show k + 2 - 2 = k by omega,
              show 2 * (k + 4) - 4 = 2 * k + 4 by omega, h2, Nat.add_mul_div_left _ _ (by norm_num)]
            omega
        exact haux d h3
      calc (Fintype.card K) ^ (d * (d - 2) / 2)
          ≤ (Fintype.card K) ^ (2 * d - 4 + (d - 2) * (d - 2 - 2) / 2) :=
            Nat.pow_le_pow_right Fintype.card_pos hexp
        _ = (Fintype.card K) ^ (2 * d - 4) * (Fintype.card K) ^ ((d - 2) * (d - 2 - 2) / 2) :=
            pow_add _ _ _
        _ ≤ Nat.card Hyp * Nat.card (Sp K (Fin (d - 2) → K) BU) := Nat.mul_le_mul hHyp_ge hIH
        _ ≤ Nat.card (Sp K V B ⧸ StabEF) * Nat.card StabEF := Nat.mul_le_mul hQuot_ge hStab_ge
        _ = Nat.card (Sp K V B) := hlag.symm


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

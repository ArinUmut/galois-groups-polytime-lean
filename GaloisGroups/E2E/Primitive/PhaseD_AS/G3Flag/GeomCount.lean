import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.Geom

/-!
# Family `G3` Grassmannian & Flag Counting (`GaloisGroups.E2E.Primitive.PhaseD_AS.G3Flag.GeomCount`)

Grassmannian cardinality `card_grassmann_eq_qBinom`, projective cardinality `card_PG_eq_qBinom`,
`card_flagGeom_eq`, `3 * [d]_q ≤ |FlagGeom|`, `q^(2d - 3) ≤ |FlagGeom|`, and the small-dimension
bound `3 ≤ d ≤ 8 → |FlagPGammaLGamma| ≤ |FlagGeom|^8`.
-/

set_option autoImplicit false

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization Matrix

/-! ## 3. Grassmannian Cardinality, `3 * M ≤ n`, and Small-Dimension Bound (`3 ≤ d ≤ 8`) -/

section Counting

private theorem finrank_map_of_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {f : V →ₗ[K] W} (hf : Function.Injective f) (U : Submodule K V) :
    Module.finrank K (Submodule.map f U) = Module.finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

private def lastZeroH (K : Type*) [Field K] (d : ℕ) : Submodule K (Fin (d + 1) → K) :=
  LinearMap.ker (LinearMap.proj (Fin.last d) : (Fin (d + 1) → K) →ₗ[K] K)

private def snocEmb (K : Type*) [Field K] (d : ℕ) : (Fin d → K) →ₗ[K] (Fin (d + 1) → K) where
  toFun v := Fin.snoc v 0
  map_add' _ _ := by ext i; cases i using Fin.lastCases <;> simp
  map_smul' _ _ := by ext i; cases i using Fin.lastCases <;> simp

private theorem snocEmb_inj (K : Type*) [Field K] (d : ℕ) : Function.Injective (snocEmb K d) :=
  fun _ _ h => by ext i; simpa [snocEmb] using congrFun h i.castSucc

private theorem snocEmb_range (K : Type*) [Field K] (d : ℕ) :
    LinearMap.range (snocEmb K d) = lastZeroH K d := by
  ext v
  simp only [LinearMap.mem_range, lastZeroH, LinearMap.mem_ker, LinearMap.proj_apply]
  exact ⟨fun ⟨_, hu⟩ => by rw [← hu]; simp [snocEmb], fun hv => ⟨Fin.init v, by
    ext i; cases i using Fin.lastCases <;> simp [snocEmb, hv, Fin.init]⟩⟩

private theorem finrank_lastZeroH (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (lastZeroH K d) = d := by
  rw [← ((LinearEquiv.ofInjective (snocEmb K d) (snocEmb_inj K d)).trans
    (LinearEquiv.ofEq _ _ (snocEmb_range K d))).finrank_eq, Module.finrank_fin_fun]

private theorem card_grassmann_in (K : Type*) [Field K] (d k : ℕ) :
    Nat.card { U : { U : Submodule K (Fin (d + 1) → K) // Module.finrank K U = k + 1 } //
        U.1 ≤ lastZeroH K d } =
      Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = k + 1 } := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1.comap (snocEmb K d), ?_⟩
      invFun := fun W => ⟨⟨Submodule.map (snocEmb K d) W.1, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hmap : Submodule.map (snocEmb K d) (x.1.1.comap (snocEmb K d)) = x.1.1 := by
      rw [Submodule.map_comap_eq, snocEmb_range]; exact inf_eq_right.2 x.2
    have hfr := finrank_map_of_inj (snocEmb_inj K d) (x.1.1.comap (snocEmb K d))
    rw [hmap, x.1.2] at hfr; exact hfr.symm
  · rw [finrank_map_of_inj (snocEmb_inj K d), W.2]
  · rintro y ⟨v, _, rfl⟩
    rw [← snocEmb_range]; exact ⟨v, rfl⟩
  · rintro ⟨⟨U, _⟩, hUH⟩
    apply Subtype.ext; apply Subtype.ext
    change Submodule.map (snocEmb K d) (U.comap (snocEmb K d)) = U
    rw [Submodule.map_comap_eq, snocEmb_range]; exact inf_eq_right.2 hUH
  · rintro ⟨W, _⟩
    exact Subtype.ext (Submodule.comap_map_eq_of_injective (snocEmb_inj K d) W)

private theorem card_grassmann_fiber (K : Type*) [Field K] [Fintype K] (d k : ℕ)
    (W : Submodule K (Fin d → K)) (hW : Module.finrank K W = k) :
    Nat.card { U : Submodule K (Fin (d + 1) → K) //
        Module.finrank K U = k + 1 ∧ ¬ U ≤ lastZeroH K d ∧ U.comap (snocEmb K d) = W } =
      Fintype.card K ^ (d - k) := by
  classical
  have hsnoc_ne : ∀ v : Fin d → K, (Fin.snoc v (1 : K) : Fin (d + 1) → K) ≠ 0 := fun v h =>
    one_ne_zero (α := K) (by
      have h1 := congrFun h (Fin.last d)
      simp only [Fin.snoc_last, Pi.zero_apply] at h1; exact h1)
  have hdisj : ∀ v : Fin d → K,
      Submodule.map (snocEmb K d) W ⊓ (K ∙ Fin.snoc v (1 : K)) = ⊥ := fun v => by
    rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨w, _, hw⟩, hxE⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxE
    have hlast : (c • Fin.snoc v (1 : K)) (Fin.last d) = 0 := by
      simpa [snocEmb] using (congrFun hw (Fin.last d)).symm
    simp only [Pi.smul_apply, smul_eq_mul, Fin.snoc_last, mul_one] at hlast
    simp [hlast]
  let Fib := { U : Submodule K (Fin (d + 1) → K) //
    Module.finrank K U = k + 1 ∧ ¬ U ≤ lastZeroH K d ∧ U.comap (snocEmb K d) = W }
  let mkU : ((Fin d → K) ⧸ W) → Fib := fun q =>
    ⟨Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q) (1 : K)), by
      refine ⟨?_, ?_, ?_⟩
      · have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map (snocEmb K d) W)
          (K ∙ Fin.snoc (Quotient.out q) (1 : K))
        rw [hdisj _, finrank_bot, add_zero, finrank_map_of_inj (snocEmb_inj K d), hW,
          finrank_span_singleton (hsnoc_ne _)] at h1
        exact h1
      · intro h
        exact one_ne_zero (α := K) (by
          simpa [lastZeroH] using h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
      · ext u
        simp only [Submodule.mem_comap, Submodule.mem_sup, Submodule.mem_map,
          Submodule.mem_span_singleton]
        refine ⟨?_, fun hu => ⟨snocEmb K d u, ⟨u, hu, rfl⟩, 0, ⟨0, zero_smul _ _⟩, add_zero _⟩⟩
        rintro ⟨_, ⟨w, hw, rfl⟩, _, ⟨c, rfl⟩, heq⟩
        have hlast := congrFun heq (Fin.last d)
        simp only [Pi.add_apply, snocEmb, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last,
          Pi.smul_apply, smul_eq_mul, mul_one, zero_add] at hlast
        rw [hlast, zero_smul, add_zero] at heq
        rwa [← snocEmb_inj K d heq]⟩
  have hmkU_bij : Function.Bijective mkU := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      have hUeq : Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q₁) (1 : K)) =
          Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q₂) (1 : K)) :=
        congrArg Subtype.val hq
      have hmem : Fin.snoc (Quotient.out q₁) (1 : K) ∈
          Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q₂) (1 : K)) := by
        rw [← hUeq]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      obtain ⟨_, ⟨w, hw, rfl⟩, _, hy, heq⟩ := Submodule.mem_sup.1 hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hc : c = 1 := by simpa [snocEmb] using congrFun heq (Fin.last d)
      rw [hc, one_smul] at heq
      have hdiff : Quotient.out q₁ - Quotient.out q₂ = w := by
        ext i
        have hi := congrFun heq i.castSucc
        simp only [Pi.add_apply, snocEmb, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc] at hi
        simp only [Pi.sub_apply]
        rw [← hi, add_sub_cancel_right]
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      change Submodule.Quotient.mk (p := W) (Quotient.out q₁) =
        Submodule.Quotient.mk (p := W) (Quotient.out q₂)
      rw [Submodule.Quotient.eq, hdiff]; exact hw
    · rintro ⟨U, hU, hUnot, hUW⟩
      have hex : ∃ u ∈ U, u (Fin.last d) ≠ 0 := by
        by_contra h; push Not at h; exact hUnot fun u hu => by simp [lastZeroH, h u hu]
      obtain ⟨u, huU, hu0⟩ := hex
      let u' := (u (Fin.last d))⁻¹ • u
      have hu'_last : u' (Fin.last d) = 1 := by simp [u', inv_mul_cancel₀ hu0]
      let q := Submodule.Quotient.mk (p := W) (Fin.init u')
      refine ⟨q, Subtype.ext ?_⟩
      change Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q) (1 : K)) = U
      have hdiff : Quotient.out q - Fin.init u' ∈ W := by
        rw [← Submodule.Quotient.eq]; exact Quotient.out_eq q
      have hv_mem : Fin.snoc (Quotient.out q) (1 : K) ∈ U := by
        have h1 : Fin.snoc (Quotient.out q) (1 : K) = snocEmb K d (Quotient.out q - Fin.init u') + u' := by
          ext i; cases i using Fin.lastCases <;> simp [snocEmb, hu'_last, Fin.init]
        rw [h1]
        exact U.add_mem (by rwa [← Submodule.mem_comap, hUW]) (U.smul_mem _ huU)
      have hle : Submodule.map (snocEmb K d) W ⊔ (K ∙ Fin.snoc (Quotient.out q) (1 : K)) ≤ U :=
        sup_le (by rw [← hUW, Submodule.map_comap_eq]; exact inf_le_right)
          ((Submodule.span_singleton_le_iff_mem _ _).2 hv_mem)
      apply Submodule.eq_of_le_of_finrank_eq hle
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map (snocEmb K d) W)
        (K ∙ Fin.snoc (Quotient.out q) (1 : K))
      rw [hdisj _, finrank_bot, add_zero, finrank_map_of_inj (snocEmb_inj K d), hW,
        finrank_span_singleton (hsnoc_ne _)] at h1
      rw [h1, hU]
  rw [← Nat.card_congr (Equiv.ofBijective mkU hmkU_bij), Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := K)]
  have hqdim := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fin_fun, hW] at hqdim
  congr 1; omega

/-- Inductive step for Grassmannian cardinality:
`|Gr_{k+1}(K^{d+1})| = |Gr_{k+1}(K^d)| + |K|^{d - k} * |Gr_k(K^d)|`. -/
private theorem card_grassmann_succ (K : Type*) [Field K] [Fintype K] (d k : ℕ) :
    Nat.card { U : Submodule K (Fin (d + 1) → K) // Module.finrank K U = k + 1 } =
      Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = k + 1 } +
      Fintype.card K ^ (d - k) * Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = k } := by
  classical
  let T := { U : Submodule K (Fin (d + 1) → K) // Module.finrank K U = k + 1 }
  let T_in := { U : T // U.1 ≤ lastZeroH K d }
  let T_out := { U : T // ¬ U.1 ≤ lastZeroH K d }
  have hsplit : Nat.card T = Nat.card T_in + Nat.card T_out := by
    let _ : Fintype T := Fintype.ofFinite T
    dsimp only [T_in, T_out]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have h1 := Fintype.card_subtype_compl (fun U : T => U.1 ≤ lastZeroH K d)
    have h2 := Fintype.card_subtype_le (fun U : T => U.1 ≤ lastZeroH K d)
    omega
  have hcard_out : Nat.card T_out =
      Fintype.card K ^ (d - k) * Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = k } := by
    by_cases hkd : k ≤ d
    · let Grk := { W : Submodule K (Fin d → K) // Module.finrank K W = k }
      let proj : T_out → Grk := fun ⟨⟨U, hU⟩, hUnot⟩ =>
        ⟨U.comap (snocEmb K d), by
          have hsup : U ⊔ lastZeroH K d = ⊤ := by
            have hlt : lastZeroH K d < U ⊔ lastZeroH K d :=
              lt_of_le_of_ne le_sup_right fun h => hUnot (h ▸ le_sup_left)
            have hgt := Submodule.finrank_lt_finrank_of_lt hlt
            have hle : Module.finrank K (U ⊔ lastZeroH K d : Submodule K (Fin (d + 1) → K)) ≤ d + 1 := by
              simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U ⊔ lastZeroH K d)
            rw [finrank_lastZeroH] at hgt
            exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
          have hinf_dim : Module.finrank K (U ⊓ lastZeroH K d : Submodule K (Fin (d + 1) → K)) = k := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (lastZeroH K d)
            rw [hsup, finrank_top, Module.finrank_fin_fun, hU, finrank_lastZeroH] at h1
            omega
          have hmap : Submodule.map (snocEmb K d) (U.comap (snocEmb K d)) = U ⊓ lastZeroH K d := by
            rw [Submodule.map_comap_eq, snocEmb_range, inf_comm]
          have hfr := finrank_map_of_inj (snocEmb_inj K d) (U.comap (snocEmb K d))
          rw [hmap, hinf_dim] at hfr; exact hfr.symm⟩
      let _ : Fintype T_out := Fintype.ofFinite T_out
      let _ : Fintype Grk := Fintype.ofFinite Grk
      have hfiber : ∀ W : Grk, Fintype.card { x : T_out // proj x = W } = Fintype.card K ^ (d - k) := fun W => by
        rw [← Nat.card_eq_fintype_card, ← card_grassmann_fiber K d k W.1 W.2]
        refine Nat.card_congr
          { toFun := fun ⟨⟨⟨U, hU⟩, hUnot⟩, hUW⟩ => ⟨U, hU, hUnot, congrArg Subtype.val hUW⟩
            invFun := fun ⟨U, hU, hUnot, hUW⟩ => ⟨⟨⟨U, hU⟩, hUnot⟩, Subtype.ext hUW⟩
            left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← Fintype.card_congr (Equiv.sigmaFiberEquiv proj), Fintype.card_sigma,
        Finset.sum_congr rfl fun W _ => hfiber W, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm]
    · have hTout0 : Nat.card T_out = 0 :=
        Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨⟨U, hU⟩, _⟩ => by
          have : Module.finrank K U ≤ d + 1 := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
          omega⟩)
      have hGr0 : Nat.card { W : Submodule K (Fin d → K) // Module.finrank K W = k } = 0 :=
        Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨W, hW⟩ => by
          have : Module.finrank K W ≤ d := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
          omega⟩)
      rw [hTout0, hGr0, mul_zero]
  rw [hsplit, card_grassmann_in, hcard_out]

/-- Number of `k`-dimensional subspaces of `Fin d → K` equals `qBinom (Fintype.card K) d k`. -/
theorem card_grassmann_eq_qBinom (K : Type*) [Field K] [Fintype K] :
    ∀ d k : ℕ, Nat.card { U : Submodule K (Fin d → K) // Module.finrank K U = k } =
      qBinom (Fintype.card K) d k
  | _, 0 => by
    simp only [qBinom]
    exact @Nat.card_unique _ ⟨⟨⊥, finrank_bot K _⟩⟩
      ⟨fun ⟨U₁, h1⟩ ⟨U₂, h2⟩ => Subtype.ext ((Submodule.finrank_eq_zero.1 h1).trans (Submodule.finrank_eq_zero.1 h2).symm)⟩
  | 0, k + 1 => by
    simp only [qBinom]
    exact Nat.card_eq_zero.2 (Or.inl ⟨fun ⟨U, hU⟩ => by
      have : Module.finrank K U ≤ 0 := by simpa [Module.finrank_fin_fun] using Submodule.finrank_le U
      omega⟩)
  | d + 1, k + 1 => by
    rw [card_grassmann_succ K d k, card_grassmann_eq_qBinom K d (k + 1), card_grassmann_eq_qBinom K d k]; rfl

theorem card_PG_eq_qBinom (K : Type*) [Field K] [Fintype K] (d : ℕ) :
    Nat.card (ℙ K (Fin d → K)) = qBinom (Fintype.card K) d 1 := by
  rw [← card_grassmann_eq_qBinom K d 1]
  refine Nat.card_congr
    { toFun := fun p => ⟨p.submodule, by rw [Projectivization.submodule_eq]; exact finrank_span_singleton p.rep_ne_zero⟩
      invFun := fun ⟨U, hU⟩ =>
        have hne : ∃ v ∈ U, v ≠ 0 := by
          by_contra h; push Not at h
          rw [(Submodule.eq_bot_iff U).2 h, finrank_bot] at hU; omega
        Projectivization.mk K (Classical.choose hne) (Classical.choose_spec hne).2
      left_inv := fun p => by
        dsimp only
        have hne : ∃ v ∈ p.submodule, v ≠ 0 :=
          ⟨p.rep, by rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _, p.rep_ne_zero⟩
        set v := Classical.choose hne
        have hv1 : v ∈ p.submodule := (Classical.choose_spec hne).1
        have hv0 : v ≠ 0 := (Classical.choose_spec hne).2
        rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hv1
        obtain ⟨c, hc⟩ := hv1
        have hc0 : c ≠ 0 := fun h => hv0 (by rw [← hc, h, zero_smul])
        rw [← Projectivization.mk_rep p, Projectivization.mk_eq_mk_iff]
        exact ⟨Units.mk0 c hc0, by simpa [v] using hc⟩
      right_inv := fun ⟨U, hU⟩ => Subtype.ext (by
        dsimp only
        have hne : ∃ v ∈ U, v ≠ 0 := by
          by_contra h; push Not at h
          rw [(Submodule.eq_bot_iff U).2 h, finrank_bot] at hU; omega
        have hv := Classical.choose_spec hne
        rw [Projectivization.submodule_mk]
        exact Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2 hv.1)
          (by rw [finrank_span_singleton hv.2, hU])) }

theorem qBinom_one_eq_sum (q : ℕ) : ∀ d : ℕ, qBinom q d 1 = ∑ j ∈ Finset.range d, q ^ j
  | 0 => by simp [qBinom]
  | d + 1 => by simp only [qBinom, Finset.sum_range_succ, Nat.sub_zero, mul_one]; rw [qBinom_one_eq_sum q d]

theorem qBinom_one_mul_sub (q d : ℕ) (hq : 1 ≤ q) :
    qBinom q d 1 * (q - 1) + 1 = q ^ d := by
  rw [qBinom_one_eq_sum]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (q ^ d * (q - 1)) 1, ← add_assoc, ih]
    have h1 : q ^ d ≤ q ^ d * q := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    omega

theorem qBinom_ge_pow (q : ℕ) (hq : 2 ≤ q) :
    ∀ d k : ℕ, k ≤ d → q ^ (k * (d - k)) ≤ qBinom q d k
  | _, 0, _ => by simp [qBinom]
  | 0, _ + 1, hk => by omega
  | d + 1, k + 1, hk => by
    simp only [qBinom]
    have hexp : (k + 1) * (d + 1 - (k + 1)) = (d - k) + k * (d - k) := by
      rw [show d + 1 - (k + 1) = d - k by omega]; ring
    rw [hexp, pow_add]
    exact (Nat.mul_le_mul_left (q ^ (d - k)) (qBinom_ge_pow q hq d k (by omega))).trans (Nat.le_add_left _ _)

/-- Exact cardinality of `FlagGeom K d k isAnti`:
flags have `qBinom q d k * qBinom q (d - k) k`, antiflags have `qBinom q d k * q^(k*(d - k))`. -/
theorem card_flagGeom_eq (K : Type*) [Field K] [Fintype K] {d k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool) :
    Nat.card (FlagGeom K d k isAnti) =
      qBinom (Fintype.card K) d k *
        (if isAnti then Fintype.card K ^ (k * (d - k))
         else qBinom (Fintype.card K) (d - k) k) := by
  classical
  let Grk := { U : Submodule K (Fin d → K) // Module.finrank K U = k }
  let _ : Fintype (FlagGeom K d k isAnti) := Fintype.ofFinite _
  let _ : Fintype Grk := Fintype.ofFinite _
  let proj : FlagGeom K d k isAnti → Grk := fun p => ⟨p.1.1, p.2.1⟩
  have hfiber : ∀ U : Grk,
      Fintype.card { p : FlagGeom K d k isAnti // proj p = U } =
        if isAnti then Fintype.card K ^ (k * (d - k))
        else qBinom (Fintype.card K) (d - k) k := fun U => by
    cases isAnti
    · have hdim_perp : Module.finrank K (dotPerp U.1) = d - k := by rw [finrank_dotPerp, U.2]
      let eV : (Fin (d - k) → K) ≃ₗ[K] dotPerp U.1 :=
        LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdim_perp])
      let GrSub := { S : Submodule K (Fin (d - k) → K) // Module.finrank K S = k }
      let _ : Fintype GrSub := Fintype.ofFinite _
      have heq : Fintype.card { p : FlagGeom K d k false // proj p = U } = Fintype.card GrSub := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨⟨U', W⟩, _, hW, hle⟩, hUU⟩ =>
              have hUU' : U' = U.1 := congrArg Subtype.val hUU
              have hWperp_le : dotPerp W ≤ dotPerp U.1 := dotPerp_antitone (hUU' ▸ hle)
              ⟨((dotPerp W).comap (dotPerp U.1).subtype).comap eV.toLinearMap, by
                have h1 : Module.finrank K ((dotPerp W).comap (dotPerp U.1).subtype) =
                    Module.finrank K (dotPerp W) := by
                  have hmap : Submodule.map (dotPerp U.1).subtype
                      ((dotPerp W).comap (dotPerp U.1).subtype) = dotPerp W := by
                    rw [Submodule.map_comap_eq, Submodule.range_subtype]
                    exact inf_eq_right.2 hWperp_le
                  have hfr := finrank_map_of_inj (Submodule.injective_subtype _)
                    ((dotPerp W).comap (dotPerp U.1).subtype)
                  rw [hmap] at hfr; exact hfr.symm
                have h2 : Module.finrank K (((dotPerp W).comap (dotPerp U.1).subtype).comap eV.toLinearMap) =
                    Module.finrank K ((dotPerp W).comap (dotPerp U.1).subtype) := by
                  have hfr := finrank_map_of_inj eV.injective
                    (((dotPerp W).comap (dotPerp U.1).subtype).comap eV.toLinearMap)
                  rw [Submodule.map_comap_eq_of_surjective eV.surjective] at hfr; exact hfr.symm
                rw [h2, h1, finrank_dotPerp, hW]; omega⟩
            invFun := fun ⟨S, hS⟩ =>
              let S' : Submodule K (Fin d → K) :=
                Submodule.map (dotPerp U.1).subtype (Submodule.map eV.toLinearMap S)
              have hS'_le : S' ≤ dotPerp U.1 := by rintro _ ⟨v, _, rfl⟩; exact v.2
              have hS'_dim : Module.finrank K S' = k := by
                rw [finrank_map_of_inj (Submodule.injective_subtype _),
                  finrank_map_of_inj eV.injective, hS]
              ⟨⟨⟨U.1, dotPerp S'⟩, U.2, by rw [finrank_dotPerp, hS'_dim],
                by rw [← dotPerp_dotPerp U.1]; exact dotPerp_antitone hS'_le⟩, rfl⟩
            left_inv := fun ⟨⟨⟨U', W⟩, _, _, hle⟩, hUU⟩ => by
              have hUU' : U' = U.1 := congrArg Subtype.val hUU
              subst hUU'
              dsimp only; apply Subtype.ext; apply Subtype.ext; dsimp only; refine Prod.ext rfl ?_; dsimp only
              rw [Submodule.map_comap_eq_of_surjective eV.surjective, Submodule.map_comap_eq,
                Submodule.range_subtype, inf_eq_right.2 (dotPerp_antitone hle), dotPerp_dotPerp]
            right_inv := fun ⟨S, _⟩ => Subtype.ext (by
              dsimp only
              rw [dotPerp_dotPerp, Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _),
                Submodule.comap_map_eq_of_injective eV.injective]) }
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        heq.trans (by rw [← Nat.card_eq_fintype_card, card_grassmann_eq_qBinom])
    · obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl U.1
      have hW₀_dim : Module.finrank K W₀ = d - k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq U.1 W₀
        rw [hW₀.sup_eq_top, hW₀.inf_eq_bot, finrank_top, finrank_bot, Module.finrank_fin_fun,
          U.2, add_zero] at h1
        omega
      have _ : Finite (W₀ →ₗ[K] U.1) :=
        Finite.of_injective (fun φ : W₀ →ₗ[K] U.1 => (φ : W₀ → U.1)) DFunLike.coe_injective
      let _ : Fintype (W₀ →ₗ[K] U.1) := Fintype.ofFinite _
      have hcompl_of : ∀ (W : Submodule K (Fin d → K)),
          Module.finrank K W = d - k → U.1 ⊓ W = ⊥ → IsCompl U.1 W := fun W hW hinf =>
        ⟨disjoint_iff.2 hinf, codisjoint_iff.2 (by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq U.1 W
          rw [hinf, finrank_bot, add_zero, U.2, hW] at h1
          exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))⟩
      let mkF : (W₀ →ₗ[K] U.1) → { p : FlagGeom K d k true // proj p = U } := fun φ =>
        let g : W₀ →ₗ[K] (Fin d → K) := W₀.subtype - U.1.subtype.comp φ
        have hginj : Function.Injective g := fun w₁ w₂ h => by
          have hdiff : w₁.1 - w₂.1 = (φ w₁).1 - (φ w₂).1 := by
            ext i; have hi := congrFun h i
            simp only [g, LinearMap.sub_apply, Submodule.coe_subtype, LinearMap.comp_apply,
              Pi.sub_apply] at hi ⊢
            linear_combination hi
          have hmem : w₁.1 - w₂.1 ∈ W₀ ⊓ U.1 :=
            ⟨W₀.sub_mem w₁.2 w₂.2, hdiff ▸ U.1.sub_mem (φ w₁).2 (φ w₂).2⟩
          rw [inf_comm, hW₀.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
          exact Subtype.ext hmem
        have hinf : U.1 ⊓ LinearMap.range g = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨hxU, ⟨w, rfl⟩⟩
          have hwU : w.1 ∈ U.1 := by
            have : w.1 = (w.1 - (φ w).1) + (φ w).1 := by abel
            rw [this]; exact U.1.add_mem hxU (φ w).2
          have hwz : w = 0 := Subtype.ext (by
            have hmem : w.1 ∈ U.1 ⊓ W₀ := ⟨hwU, w.2⟩
            rwa [hW₀.inf_eq_bot, Submodule.mem_bot] at hmem)
          simp [g, hwz]
        ⟨⟨⟨U.1, LinearMap.range g⟩, U.2,
          by rw [LinearMap.finrank_range_of_inj hginj, hW₀_dim], hinf⟩, rfl⟩
      have hmkF_bij : Function.Bijective mkF := by
        constructor
        · intro φ₁ φ₂ hφ
          have hreq : LinearMap.range (W₀.subtype - U.1.subtype.comp φ₁) =
              LinearMap.range (W₀.subtype - U.1.subtype.comp φ₂) :=
            congrArg (fun p : { p : FlagGeom K d k true // proj p = U } => p.1.1.2) hφ
          apply LinearMap.ext; intro w
          have hmem : w.1 - (φ₁ w).1 ∈ LinearMap.range (W₀.subtype - U.1.subtype.comp φ₂) := by
            rw [← hreq]; exact ⟨w, rfl⟩
          obtain ⟨w', hw'⟩ := hmem
          have hw_eq : w'.1 - w.1 = (φ₂ w').1 - (φ₁ w).1 := by
            ext i; have hi := congrFun hw' i
            simp only [LinearMap.sub_apply, Submodule.coe_subtype, LinearMap.comp_apply,
              Pi.sub_apply] at hi ⊢
            linear_combination hi
          have h0 : w'.1 - w.1 = 0 := by
            have hmem0 : w'.1 - w.1 ∈ W₀ ⊓ U.1 :=
              ⟨W₀.sub_mem w'.2 w.2, hw_eq ▸ U.1.sub_mem (φ₂ w').2 (φ₁ w).2⟩
            rwa [inf_comm, hW₀.inf_eq_bot, Submodule.mem_bot] at hmem0
          have hww' : w' = w := Subtype.ext (sub_eq_zero.1 h0)
          subst hww'
          apply Subtype.ext
          rw [sub_self] at hw_eq
          exact (sub_eq_zero.1 hw_eq.symm).symm
        · rintro ⟨⟨⟨U', W⟩, _, hW, hinf⟩, hUU⟩
          have hUU' : U' = U.1 := congrArg Subtype.val hUU
          subst hUU'
          have hcompl : IsCompl U.1 W := hcompl_of W hW hinf
          let pr := U.1.projectionOnto W hcompl
          refine ⟨pr.comp W₀.subtype, Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
          dsimp only [mkF]
          ext x
          simp only [LinearMap.mem_range, LinearMap.sub_apply, Submodule.coe_subtype,
            LinearMap.comp_apply]
          constructor
          · rintro ⟨w, rfl⟩
            have hdec := Submodule.projection_add_projection_eq_self hcompl w.1
            have hsub : w.1 - (pr w.1).1 = W.projection U.1 hcompl.symm w.1 := by
              ext i; have hi := congrFun hdec i
              simp only [pr, Submodule.coe_projectionOnto_apply, Pi.add_apply, Pi.sub_apply] at hi ⊢
              linear_combination -hi
            rw [hsub]; exact Submodule.projection_apply_mem _ _
          · intro hxW
            let w0 := W₀.projectionOnto U.1 hW₀.symm x
            refine ⟨w0, ?_⟩
            have hdec := Submodule.projection_add_projection_eq_self hW₀.symm x
            have hu_eq : w0.1 - x = -(U.1.projectionOnto W₀ hW₀ x).1 := by
              ext i; have hi := congrFun hdec i
              simp only [w0, Submodule.coe_projectionOnto_apply, Pi.add_apply, Pi.sub_apply,
                Pi.neg_apply] at hi ⊢
              linear_combination hi
            have hpr_w0 : (pr w0.1).1 = w0.1 - x := by
              have h1 : w0.1 = (-(U.1.projectionOnto W₀ hW₀ x)).1 + x := by
                ext i; have hi := congrFun hu_eq i
                simp only [Submodule.coe_neg, Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
                linear_combination hi
              have h2 : pr w0.1 = -(U.1.projectionOnto W₀ hW₀ x) := by
                conv_lhs => rw [h1]
                rw [map_add, Submodule.projectionOnto_apply_left,
                  Submodule.projectionOnto_apply_right _ ⟨x, hxW⟩, add_zero]
              rw [h2, Submodule.coe_neg]; exact hu_eq.symm
            rw [hpr_w0]; abel
      simpa only [↓reduceIte] using (Fintype.card_congr (Equiv.ofBijective mkF hmkF_bij)).symm.trans (by
        rw [Module.card_eq_pow_finrank (K := K), Module.finrank_linearMap, hW₀_dim, U.2, mul_comm])
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv proj),
    Fintype.card_sigma, Finset.sum_congr rfl fun U _ => hfiber U, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card, card_grassmann_eq_qBinom]

theorem qBinom_le_of_le_half (q : ℕ) (hq : 2 ≤ q) {d k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < d) :
    qBinom q d 1 ≤ qBinom q d k := by
  have h1 : qBinom q d 1 ≤ q ^ d := by
    have hmul := qBinom_one_mul_sub q d (by omega)
    have hq1 : 1 ≤ q - 1 := by omega
    nlinarith
  by_cases hk1 : k = 1
  · subst hk1; exact le_rfl
  · have hkd : d ≤ k * (d - k) := by
      have hk2 : 2 ≤ k := by omega
      have hdk : k + 1 ≤ d - k := by omega
      have hsum : d = k + (d - k) := by omega
      nlinarith
    exact h1.trans ((Nat.pow_le_pow_right (by omega) hkd).trans (qBinom_ge_pow q hq d k (by omega)))

/-- `3 * |PG(d - 1, q)| ≤ |FlagGeom K d k isAnti|` for all `1 ≤ k < d / 2`
(aligned with `Omega2fSLP.flagK_flag_common_nbr_and_third_bound`). -/
theorem three_mul_card_PG_le_card_flagGeom (K : Type*) [Field K] [Fintype K] {d k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool) :
    3 * Nat.card (ℙ K (Fin d → K)) ≤ Nat.card (FlagGeom K d k isAnti) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [card_PG_eq_qBinom, card_flagGeom_eq K hk h2k isAnti]
  have h3 : 3 ≤ if isAnti then Fintype.card K ^ (k * (d - k))
      else qBinom (Fintype.card K) (d - k) k := by
    cases isAnti
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 + Fintype.card K ≤ qBinom (Fintype.card K) (d - k) 1 := by
        rw [qBinom_one_eq_sum]
        calc 1 + Fintype.card K = ∑ j ∈ Finset.range 2, Fintype.card K ^ j := by
              simp [Finset.sum_range_succ]
          _ ≤ ∑ j ∈ Finset.range (d - k), Fintype.card K ^ j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      have h2 : qBinom (Fintype.card K) (d - k) 1 ≤ qBinom (Fintype.card K) (d - k) k := by
        by_cases hk1 : k = 1
        · subst hk1; exact le_rfl
        · by_cases hdk2 : d - k = k + 1
          · have hsym : qBinom (Fintype.card K) (k + 1) k = qBinom (Fintype.card K) (k + 1) 1 := by
              rw [← card_grassmann_eq_qBinom K (k + 1) k, ← card_grassmann_eq_qBinom K (k + 1) 1]
              exact Nat.card_congr
                { toFun := fun ⟨U, hU⟩ => ⟨dotPerp U, by rw [finrank_dotPerp, hU]; omega⟩
                  invFun := fun ⟨W, hW⟩ => ⟨dotPerp W, by rw [finrank_dotPerp, hW]; omega⟩
                  left_inv := fun ⟨U, _⟩ => Subtype.ext (dotPerp_dotPerp U)
                  right_inv := fun ⟨W, _⟩ => Subtype.ext (dotPerp_dotPerp W) }
            rw [hdk2, hsym]
          · have hle : d - k ≤ k * (d - k - k) := by
              have hk2 : 2 ≤ k := by omega
              have hrem : 2 ≤ d - k - k := by omega
              have hsum : d - k = k + (d - k - k) := by omega
              nlinarith
            have hpow : qBinom (Fintype.card K) (d - k) 1 ≤ Fintype.card K ^ (d - k) := by
              have hmul := qBinom_one_mul_sub (Fintype.card K) (d - k) (by omega)
              have hq1 : 1 ≤ Fintype.card K - 1 := by omega
              nlinarith
            exact hpow.trans ((Nat.pow_le_pow_right (by omega) hle).trans
              (qBinom_ge_pow (Fintype.card K) hq (d - k) k (by omega)))
      omega
    · simp only [↓reduceIte]
      have hexp : 2 ≤ k * (d - k) := by
        have hdk : 2 ≤ d - k := by omega
        nlinarith
      exact (show 3 ≤ 2 ^ 2 by norm_num).trans
        ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right (by omega) hexp))
  rw [mul_comm 3]
  exact Nat.mul_le_mul (qBinom_le_of_le_half (Fintype.card K) hq hk h2k) h3

/-- Lower bound `q^(2 * d - 3) ≤ |FlagGeom K d k isAnti|` for all `1 ≤ k < d / 2`. -/
theorem pow_le_card_flagGeom (K : Type*) [Field K] [Fintype K] {d k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool) :
    Fintype.card K ^ (2 * d - 3) ≤ Nat.card (FlagGeom K d k isAnti) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rw [card_flagGeom_eq K hk h2k isAnti]
  have h2 : Fintype.card K ^ (k * (d - 2 * k)) ≤
      if isAnti then Fintype.card K ^ (k * (d - k)) else qBinom (Fintype.card K) (d - k) k := by
    cases isAnti
    · simpa [show d - k - k = d - 2 * k by omega] using
        qBinom_ge_pow (Fintype.card K) hq (d - k) k (by omega)
    · exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k (by omega))
  have hexp : 2 * d - 3 ≤ k * (d - k) + k * (d - 2 * k) := by
    by_cases hk1 : k = 1
    · subst hk1; omega
    · have hk2 : 2 ≤ k := by omega
      have hrem : 1 ≤ d - 2 * k := by omega
      have hsum : d - k = k + (d - 2 * k) := by omega
      have hd_eq : d = 2 * k + (d - 2 * k) := by omega
      have haux : 2 * d ≤ k * (d - k) + k * (d - 2 * k) + 3 := by nlinarith
      omega
  calc Fintype.card K ^ (2 * d - 3)
      ≤ Fintype.card K ^ (k * (d - k) + k * (d - 2 * k)) := Nat.pow_le_pow_right (by omega) hexp
    _ = Fintype.card K ^ (k * (d - k)) * Fintype.card K ^ (k * (d - 2 * k)) := pow_add _ _ _
    _ ≤ _ := Nat.mul_le_mul (qBinom_ge_pow (Fintype.card K) hq d k (by omega)) h2

/-- Small-dimension order bound: for `3 ≤ d ≤ 8` and ANY `1 ≤ k < d / 2`,
`|FlagPGammaLGamma| ≤ |FlagGeom|^8`, so `FrontEnd.frontEndP` solves all `3 ≤ d ≤ 8` QRH-free. -/
theorem card_flagPGammaLGamma_le_pow_eight_of_le_eight (p : ℕ) [Fact p.Prime] {e d k : ℕ} [NeZero d]
    (he : 1 ≤ e) (hd3 : 3 ≤ d) (hd8 : d ≤ 8) (hk : 1 ≤ k) (h2k : 2 * k < d) (isAnti : Bool) :
    Nat.card (FlagPGammaLGamma (GaloisField p e) d k (by omega) isAnti) ≤
      Nat.card (FlagGeom (GaloisField p e) d k isAnti) ^ 8 := by
  let K := GaloisField p e
  let _ : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p e (by omega)
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have he_le_q : e ≤ Fintype.card K := by
    rw [hq]
    exact (Nat.lt_two_pow_self (n := e)).le.trans (Nat.pow_le_pow_left (Fact.out (p := p.Prime)).two_le e)
  have hcard_GL : Nat.card (GLV K (Fin d → K)) ≤ Fintype.card K ^ (d * d) := by
    rw [card_GLV]
    calc ∏ i : Fin d, (Fintype.card K ^ d - Fintype.card K ^ i.1)
        ≤ ∏ _i : Fin d, Fintype.card K ^ d := Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
      _ = (Fintype.card K ^ d) ^ d := by simp
      _ = Fintype.card K ^ (d * d) := by rw [← pow_mul]
  have hcard_Ap : Nat.card (FlagPGammaL K d k isAnti) ≤ Fintype.card K ^ (d * d) * e := by
    have h1 : Nat.card (FlagPGammaL K d k isAnti) ≤ Nat.card (GammaL K (Fin d → K)) :=
      Nat.card_le_card_of_surjective (flagGammaLHom K d k isAnti).rangeRestrict
        (MonoidHom.rangeRestrict_surjective _)
    rw [card_GammaL, card_ringAut_galoisField p he] at h1
    exact h1.trans (Nat.mul_le_mul_right e hcard_GL)
  have hcard_A := (card_flagPGammaLGamma_le_two_mul (K := K) (by omega) isAnti).trans
    (Nat.mul_le_mul_left 2 hcard_Ap)
  have hpow_n : Fintype.card K ^ (8 * (2 * d - 3)) ≤ Nat.card (FlagGeom K d k isAnti) ^ 8 := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (pow_le_card_flagGeom K hk h2k isAnti) 8
  have hexp : d * d + 2 ≤ 8 * (2 * d - 3) := by zify [show 3 ≤ 2 * d by omega]; nlinarith
  calc Nat.card (FlagPGammaLGamma K d k (by omega) isAnti)
      ≤ 2 * (Fintype.card K ^ (d * d) * e) := hcard_A
    _ ≤ Fintype.card K * (Fintype.card K ^ (d * d) * Fintype.card K) :=
        Nat.mul_le_mul hq2 (Nat.mul_le_mul_left _ he_le_q)
    _ = Fintype.card K ^ (d * d + 2) := by ring
    _ ≤ Fintype.card K ^ (8 * (2 * d - 3)) := Nat.pow_le_pow_right (by omega) hexp
    _ ≤ Nat.card (FlagGeom K d k isAnti) ^ 8 := hpow_n

end Counting

end GaloisGroups.E2E.Primitive

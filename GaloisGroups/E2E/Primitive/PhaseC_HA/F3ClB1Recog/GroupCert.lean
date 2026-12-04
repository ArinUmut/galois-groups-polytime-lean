import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.OrbitGeom

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical TensorProduct

/-! # Classical Group Membership & Aschbacher Class Eliminations
Form-preservation (`G₀ ≤ ΓO/ΓU`), Aschbacher `C₁`–`C₇`/`S` eliminators, and `Ω(V, Q), SU(V, B) ≤ G₀`. -/

noncomputable section

/-! ### 1. Form-preservation certification (`G₀ ≤ ΓO` and `G₀ ≤ ΓU`) -/

/-- If `Z ⊆ V` is `G₀`-invariant (`G₀ ≤ ΓL(V)`) and `Q` is a nondegenerate quadratic form such
that every quadratic form vanishing on `Z` is a `K`-multiple of `Q`, then `G₀ ≤ ΓO(V, Q)`. -/
theorem g0_le_GammaOV_of_unique_vanish {K : Type*} [Field K] {a0 : ℕ} (ha0 : 1 ≤ a0)
    (Q : QuadraticForm K (Fin a0 → K)) (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G₀ : Subgroup (Perm (Fin a0 → K))} (hG₀ : G₀ ≤ GammaL K (Fin a0 → K))
    (Z : Set (Fin a0 → K)) (hZinv : ∀ g ∈ G₀, ∀ z ∈ Z, g z ∈ Z)
    (hQ0 : ∀ z ∈ Z, Q z = 0)
    (hQuniq : ∀ Q' : QuadraticForm K (Fin a0 → K), (∀ z ∈ Z, Q' z = 0) →
      ∃ c : K, ∀ v, Q' v = c * Q v) :
    G₀ ≤ GammaOV K (Fin a0 → K) Q := by
  let V := Fin a0 → K
  intro g hg
  obtain ⟨σ, hadd, hsmul⟩ := hG₀ hg
  let Q' : QuadraticForm K V :=
    { toFun := fun v => σ.symm (Q (g v))
      toFun_smul := fun a v => by
        rw [hsmul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          RingEquiv.symm_apply_apply]
      exists_companion' := by
        refine ⟨{
          toFun := fun u =>
            { toFun := fun v => σ.symm (QuadraticMap.polarBilin Q (g u) (g v))
              map_add' := fun v₁ v₂ => by rw [hadd, map_add, map_add]
              map_smul' := fun a v => by
                rw [hsmul, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]; rfl }
          map_add' := fun u₁ u₂ => LinearMap.ext fun v => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hadd, map_add]
          map_smul' := fun a u => LinearMap.ext fun v => by
            change σ.symm (QuadraticMap.polarBilin Q (g (a • u)) (g v)) =
              a * σ.symm (QuadraticMap.polarBilin Q (g u) (g v))
            rw [hsmul, LinearMap.map_smul₂, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply] },
          fun u v => ?_⟩
        change σ.symm (Q (g (u + v))) =
          σ.symm (Q (g u)) + σ.symm (Q (g v)) + σ.symm (QuadraticMap.polarBilin Q (g u) (g v))
        rw [hadd, QuadraticMap.map_add Q, map_add, map_add, QuadraticMap.polarBilin_apply_apply] }
  obtain ⟨c, hc⟩ := hQuniq Q' fun z hz => by
    change σ.symm (Q (g z)) = 0
    rw [hQ0 (g z) (hZinv g hg z hz), map_zero]
  have hQg : ∀ v, Q (g v) = σ c * σ (Q v) := fun v => by
    have h1 := congrArg σ (hc v)
    simpa [Q', map_mul] using h1
  have hσc_ne : σ c ≠ 0 := by
    intro h0
    have hQzero : ∀ w : V, Q w = 0 := fun w => by
      have := hQg (g.symm w)
      simpa [h0] using this
    have he0 : Pi.single (⟨0, ha0⟩ : Fin a0) (1 : K) = 0 := hQnd.1 _ fun w => by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQzero, hQzero, hQzero]; ring
    have h1 := congrFun he0 ⟨0, ha0⟩
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨hG₀ hg, σ, σ c, hσc_ne, hsmul, hQg⟩

/-- If `Z ⊆ V` is `G₀`-invariant (`G₀ ≤ ΓL(V)`) over a finite field `K` and `B` is a nondegenerate
`σ`-Hermitian form such that every nondegenerate `σ`-Hermitian form vanishing on `Z` is a
`Fix(σ)`-multiple of `B`, then `G₀ ≤ ΓU(V, B)`. -/
theorem g0_le_GammaUV_of_unique_vanish {K : Type*} [Field K] [Fintype K] {a0 : ℕ} (ha0 : 1 ≤ a0)
    {σ : K ≃+* K} {B : (Fin a0 → K) → (Fin a0 → K) → K} (hB : IsHermitianForm σ B)
    {G₀ : Subgroup (Perm (Fin a0 → K))} (hG₀ : G₀ ≤ GammaL K (Fin a0 → K))
    (Z : Set (Fin a0 → K)) (hZinv : ∀ g ∈ G₀, ∀ z ∈ Z, g z ∈ Z)
    (hB0 : ∀ z ∈ Z, B z z = 0)
    (hBuniq : ∀ B' : (Fin a0 → K) → (Fin a0 → K) → K,
      IsHermitianForm σ B' → (∀ z ∈ Z, B' z z = 0) →
      ∃ c : K, σ c = c ∧ ∀ u v, B' u v = c * B u v) :
    G₀ ≤ GammaUV K (Fin a0 → K) B := by
  let V := Fin a0 → K
  intro g hg
  obtain ⟨τ, hadd, hsmul⟩ := hG₀ hg
  have hg0 : g 0 = 0 := by
    have := hsmul 0 (0 : V); simpa using this
  let B' : V → V → K := fun u v => τ.symm (B (g u) (g v))
  have hcomm : ∀ x : K, τ.symm (σ x) = σ (τ.symm x) := fun x => by
    have h := congrArg (fun f : K ≃+* K => f x) (finite_ringAut_comm K σ τ.symm)
    simpa [RingEquiv.trans_apply] using h
  have hB' : IsHermitianForm σ B' :=
    ⟨fun x y z => by simp only [B', hadd, hB.1, map_add],
     fun a x y => by simp only [B', hsmul, hB.2.1, map_mul, RingEquiv.symm_apply_apply],
     fun x y => by simp only [B']; rw [hB.2.2.1 (g x) (g y), hcomm],
     fun u hu => g.injective (by
       rw [hg0]
       exact hB.2.2.2 (g u) fun w => by
         have h := hu (g⁻¹ w)
         simp only [B', perm_apply_inv_self, map_eq_zero] at h
         exact h)⟩
  obtain ⟨c, -, hc⟩ := hBuniq B' hB'
    (fun z hz => by simp only [B', hB0 (g z) (hZinv g hg z hz), map_zero])
  have hBg : ∀ u v, B (g u) (g v) = τ c * τ (B u v) := fun u v => by
    have h1 := congrArg τ (hc u v)
    simpa [B', map_mul] using h1
  have hτc_ne : τ c ≠ 0 := by
    intro h0
    have hBzero : ∀ u v : V, B u v = 0 := fun u v => by
      have := hBg (g.symm u) (g.symm v)
      simpa [h0] using this
    have he0 : Pi.single (⟨0, ha0⟩ : Fin a0) (1 : K) = 0 := hB.2.2.2 _ fun w => hBzero _ w
    have h1 := congrFun he0 ⟨0, ha0⟩
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨hG₀ hg, τ, τ c, hτc_ne, hsmul, hBg⟩

/-! ### 2. Parameterized Aschbacher eliminators (`C₁`, `C₂`, `C₄`, `C₅`, `C₆`, `C₇`, `S`, `C₃`) -/

private def perpSubG {K : Type*} [Field K] {a0 : ℕ}
    (B : (Fin a0 → K) → (Fin a0 → K) → K)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : K) y, B x (c • y) = c * B x y)
    (W : Submodule K (Fin a0 → K)) : Submodule K (Fin a0 → K) where
  carrier := {v | ∀ w ∈ W, B w v = 0}
  add_mem' := fun hx hy w hw => by rw [haddR, hx w hw, hy w hw, add_zero]
  zero_mem' := fun w _ => by have h := hsmulR w 0 0; simpa using h
  smul_mem' := fun c _ hx w hw => by rw [hsmulR, hx w hw, mul_zero]

private theorem perp_dim_add_eq {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    (B : (Fin a0 → K) → (Fin a0 → K) → K)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : K) y, B x (c • y) = c * B x y)
    (hsmulL_zero : ∀ (c : K) x y, B x y = 0 → B (c • x) y = 0)
    (hsym0 : ∀ x y, B x y = 0 ↔ B y x = 0)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    (W : Submodule K (Fin a0 → K)) :
    Module.finrank K (perpSubG B haddR hsmulR W) + Module.finrank K W = a0 := by
  let V := Fin a0 → K
  have h0R : ∀ x : V, B x 0 = 0 := fun x => by have h := hsmulR x 0 0; simpa using h
  have h0L : ∀ y : V, B 0 y = 0 := fun y => (hsym0 0 y).2 (h0R y)
  have hsumL_zero : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → V) (y : V),
      (∀ i ∈ s, B (f i) y = 0) → B (∑ i ∈ s, f i) y = 0 := by
    intro m s f y hf
    induction s using Finset.induction_on with
    | empty => simp [h0L]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, haddL, hf a (Finset.mem_insert_self a s),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), add_zero]
  have hspan_zero : ∀ (M : Submodule K V) (v : V),
      (∀ i, B ((Module.finBasis K M) i).1 v = 0) → ∀ w ∈ M, B w v = 0 := by
    intro M v hv w hw
    have hrepr := (Module.finBasis K M).sum_repr ⟨w, hw⟩
    have hw_eq : w = ∑ i, ((Module.finBasis K M).repr ⟨w, hw⟩ i) • ((Module.finBasis K M) i).1 := by
      calc w = M.subtype (∑ i, ((Module.finBasis K M).repr ⟨w, hw⟩ i) • (Module.finBasis K M) i) :=
            congrArg Subtype.val hrepr.symm
        _ = _ := by rw [map_sum]; rfl
    rw [hw_eq]
    exact hsumL_zero Finset.univ _ v fun i _ => hsmulL_zero _ _ _ (hv i)
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let b := Module.finBasis K W; let b' := Module.finBasis K W'
  let E : V →ₗ[K] (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) :=
    { toFun := fun v x => Sum.elim (fun i => B (b i).1 v) (fun j => B (b' j).1 v) x
      map_add' := fun u v => funext fun x => by cases x <;> simp [haddR]
      map_smul' := fun c u => funext fun x => by cases x <;> simp [hsmulR] }
  have hkerE : LinearMap.ker E = ⊥ := by
    rw [eq_bot_iff]; intro v hv; rw [Submodule.mem_bot]
    have hv1 : ∀ w ∈ W, B w v = 0 := hspan_zero W v fun i => by
      have := congrFun hv (Sum.inl i); simpa [E] using this
    have hv2 : ∀ w' ∈ W', B w' v = 0 := hspan_zero W' v fun j => by
      have := congrFun hv (Sum.inr j); simpa [E] using this
    refine hnd v fun x => (hsym0 v x).2 ?_
    obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.1 (show x ∈ W ⊔ W' by rw [hW'.sup_eq_top]; trivial)
    rw [haddL, hv1 w hw, hv2 w' hw', add_zero]
  have hW_add : Module.finrank K W + Module.finrank K W' = a0 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hW'.sup_eq_top, hW'.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h.symm
  have hE_surj : Function.Surjective E := by
    rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker E
    rw [hkerE, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    have hcod : Module.finrank K (Fin (Module.finrank K W) ⊕ Fin (Module.finrank K W') → K) = a0 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hW_add]
    omega
  let evalW : V →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun v i => B (b i).1 v
      map_add' := fun u v => funext fun i => haddR _ u v
      map_smul' := fun c u => funext fun i => hsmulR _ c u }
  have hkerW : LinearMap.ker evalW = perpSubG B haddR hsmulR W := by
    ext v; constructor
    · intro hv; exact hspan_zero W v fun i => congrFun hv i
    · intro hv; funext i; exact hv (b i).1 (b i).2
  have hsurjW : Function.Surjective evalW := fun g => by
    obtain ⟨v, hv⟩ := hE_surj (Sum.elim g 0)
    refine ⟨v, funext fun i => ?_⟩
    have := congrFun hv (Sum.inl i); simpa [E, evalW] using this
  have hrn := LinearMap.finrank_range_add_finrank_ker evalW
  rw [hkerW, LinearMap.range_eq_top.2 hsurjW, finrank_top, Module.finrank_fin_fun] at hrn
  have hdimV : Module.finrank K V = a0 := Module.finrank_fin_fun K
  rw [hdimV] at hrn
  have hEq : Module.finrank K W + Module.finrank K (perpSubG B haddR hsmulR W) = a0 := hrn
  omega

/-- Eliminates `C₁` whenever `M` preserves orthogonality of a nondegenerate form `B` and every
nonzero `M`-orbit satisfies `q^a0 ≤ C_orb * |M · v|` with `C_orb * q^(a0 / 2) ≤ q^a0`. -/
theorem not_C1_of_form_and_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (B : (Fin a0 → GaloisField p e) → (Fin a0 → GaloisField p e) → GaloisField p e)
    (haddL : ∀ x y z, B (x + y) z = B x z + B y z)
    (haddR : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmulR : ∀ x (c : GaloisField p e) y, B x (c • y) = c * B x y)
    (hsmulL_zero : ∀ (c : GaloisField p e) x y, B x y = 0 → B (c • x) y = 0)
    (hsym0 : ∀ x y, B x y = 0 ↔ B y x = 0)
    (hnd : ∀ v, (∀ w, B v w = 0) → v = 0)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hBinv : ∀ g ∈ M, ∀ x y, B x y = 0 → B (g x) (g y) = 0)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : C_orb * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0) :
    ¬ IsAschbacherC1 (K := GaloisField p e) M := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hqpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  rintro ⟨W, hWne0, hWnetop, hWinv⟩
  let Wp : Submodule K V := perpSubG B haddR hsmulR W
  have hdim_sum : Module.finrank K Wp + Module.finrank K W = a0 :=
    perp_dim_add_eq B haddL haddR hsmulR hsmulL_zero hsym0 hnd W
  have hW_pos : 1 ≤ Module.finrank K W := by
    by_contra h0; push Not at h0
    have hfin0 : Module.finrank K W = 0 := by omega
    exact hWne0 (Submodule.finrank_eq_zero.1 hfin0)
  have hW_lt : Module.finrank K W < a0 := by
    by_contra hge; push Not at hge
    have hle : Module.finrank K W ≤ a0 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
    have heq : Module.finrank K W = a0 := le_antisymm hle hge
    exact hWnetop (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq))
  have hWp_inv : ∀ g ∈ M, g '' (Wp : Set V) = (Wp : Set V) := by
    intro g hg
    have hsub : ∀ h ∈ M, h '' (Wp : Set V) ⊆ (Wp : Set V) := by
      rintro h hh _ ⟨v, hv, rfl⟩ w hw
      have hw' : h⁻¹ w ∈ (W : Set V) := by
        have h1 := hWinv h⁻¹ (M.inv_mem hh)
        rw [← h1]; exact ⟨w, hw, rfl⟩
      have h0 : B (h⁻¹ w) v = 0 := hv (h⁻¹ w) hw'
      have h1 := hBinv h hh (h⁻¹ w) v h0
      simpa using h1
    refine Set.Subset.antisymm (hsub g hg) fun x hx => ⟨g⁻¹ x, hsub g⁻¹ (M.inv_mem hg) ⟨x, hx, rfl⟩, by simp⟩
  have hchoice : ∃ W₀ : Submodule K V, 1 ≤ Module.finrank K W₀ ∧ Module.finrank K W₀ ≤ a0 / 2 ∧
      ∀ g ∈ M, g '' (W₀ : Set V) = (W₀ : Set V) := by
    set dW := Module.finrank K W
    set dWp := Module.finrank K Wp
    have hds : dWp + dW = a0 := hdim_sum
    have hlt : dW < a0 := hW_lt
    by_cases hle : dW ≤ dWp
    · exact ⟨W, hW_pos, show dW ≤ a0 / 2 by omega, hWinv⟩
    · exact ⟨Wp, show 1 ≤ dWp by omega, show dWp ≤ a0 / 2 by omega, hWp_inv⟩
  obtain ⟨W₀, hW₀pos, hW₀le, hW₀inv⟩ := hchoice
  have hW₀ne : W₀ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hW₀pos; omega
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₀ne
  have horb_sub : ∀ w : MulAction.orbit M v, w.1 ∈ W₀ ∧ w.1 ≠ 0 := by
    rintro ⟨w, ⟨g, hg⟩, rfl⟩
    have hg0 : g 0 = 0 := by
      refine hnd (g 0) fun u => ?_
      have h0 : B 0 (g⁻¹ u) = 0 := (hsym0 0 (g⁻¹ u)).2 (by have h := hsmulR (g⁻¹ u) 0 0; simpa using h)
      have h1 := hBinv g hg 0 (g⁻¹ u) h0
      simpa using h1
    refine ⟨by rw [← SetLike.mem_coe, ← hW₀inv g hg]; exact ⟨v, hvW, rfl⟩,
      fun h0 => hv0 (g.injective (h0.trans hg0.symm))⟩
  have hcard_orb : Nat.card (MulAction.orbit M v) < (p ^ e) ^ (a0 / 2) := by
    have hlt_W₀ : Nat.card (MulAction.orbit M v) < Nat.card W₀ := by
      let f : MulAction.orbit M v → {x : W₀ // x.1 ≠ 0} :=
        fun w => ⟨⟨w.1, (horb_sub w).1⟩, (horb_sub w).2⟩
      have hinj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h)
      have hle1 : Nat.card (MulAction.orbit M v) ≤ Nat.card {x : W₀ // x.1 ≠ 0} :=
        Nat.card_le_card_of_injective f hinj
      have hlt2 : Nat.card {x : W₀ // x.1 ≠ 0} < Nat.card W₀ := by
        let _ : Fintype W₀ := Fintype.ofFinite W₀
        have hzero_card : Fintype.card {x : W₀ // x.1 = 0} = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext (Subtype.ext hx)⟩
        have hcompl : Fintype.card {x : W₀ // x.1 ≠ 0} = Fintype.card W₀ - 1 := by
          have h1 := Fintype.card_subtype_compl (fun x : W₀ => x.1 = 0)
          rw [hzero_card] at h1; exact h1
        have hW0pos : 0 < Fintype.card W₀ := Fintype.card_pos_iff.2 ⟨0⟩
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcompl]
        omega
      exact lt_of_le_of_lt hle1 hlt2
    have hW₀card : Nat.card W₀ ≤ (p ^ e) ^ (a0 / 2) := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := W₀), GaloisField.card p e (by omega)]
      exact Nat.pow_le_pow_right hqpos hW₀le
    exact lt_of_lt_of_le hlt_W₀ hW₀card
  have h1 := horb v hv0
  have hCpos : 0 < C_orb := by
    by_contra h0; push Not at h0
    have hC0 : C_orb = 0 := by omega
    rw [hC0, zero_mul] at h1
    have : 0 < (p ^ e) ^ a0 := pow_pos hqpos a0
    omega
  have h2 : C_orb * Nat.card (MulAction.orbit M v) < C_orb * (p ^ e) ^ (a0 / 2) :=
    Nat.mul_lt_mul_of_pos_left hcard_orb hCpos
  omega

/-- Eliminates `C₁` for `M ≤ ΓO(V, Q)`. -/
theorem not_C1_of_GammaOV_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hM : M ≤ GammaOV (GaloisField p e) (Fin a0 → GaloisField p e) Q)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : C_orb * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0) :
    ¬ IsAschbacherC1 (K := GaloisField p e) M :=
  not_C1_of_form_and_orbit he (fun x y => QuadraticMap.polarBilin Q x y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ h => by simp [h])
    (fun _ _ => by rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      ← QuadraticMap.polarBilin_apply_apply])
    (fun v hv => hQnd.1 v hv)
    (fun g hg x y hxy => by
      obtain ⟨⟨_, hadd, _⟩, σ, c, _, _, hq⟩ := hM hg
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, ← hadd, hq, hq, hq,
        ← mul_sub, ← mul_sub, ← map_sub, ← map_sub]
      have : Q (x + y) - Q x - Q y = 0 := by
        simpa [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar] using hxy
      rw [this, map_zero, mul_zero])
    horb hC

/-- Eliminates `C₁` for `M ≤ ΓU(V, B)`. -/
theorem not_C1_of_GammaUV_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    {σ : GaloisField p e ≃+* GaloisField p e}
    {B : (Fin a0 → GaloisField p e) → (Fin a0 → GaloisField p e) → GaloisField p e}
    (hB : IsHermitianForm σ B)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hM : M ≤ GammaUV (GaloisField p e) (Fin a0 → GaloisField p e) B)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : C_orb * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0) :
    ¬ IsAschbacherC1 (K := GaloisField p e) M :=
  not_C1_of_form_and_orbit he B
    (fun x y z => hermitian_add_left hB x y z) (fun x y z => hB.1 x y z)
    (fun x c y => hB.2.1 c x y) (fun c x y h => by rw [hermitian_smul_left hB, h, mul_zero])
    (fun x y => by rw [hB.2.2.1 x y, map_eq_zero]) (fun v hv => hB.2.2.2 v hv)
    (fun g hg x y hxy => by
      obtain ⟨_, τ, c, _, _, hb⟩ := hM hg
      rw [hb, hxy, map_zero, mul_zero])
    horb hC

/-- Eliminates `C₁` for `M ≤ ΓSp(V, B)`. -/
theorem not_C1_of_GammaSp_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hBa : B.IsAlt) (hBnd : B.Nondegenerate)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hM : M ≤ GammaSp (GaloisField p e) (Fin a0 → GaloisField p e) B)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : C_orb * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ a0) :
    ¬ IsAschbacherC1 (K := GaloisField p e) M :=
  not_C1_of_form_and_orbit he (fun x y => B x y)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ h => by simp [h])
    (fun x y => by
      have hskew : B y x = -B x y := (hBa.neg_eq x y).symm
      rw [hskew, neg_eq_zero])
    (fun v hv => hBnd.1 v hv)
    (fun g hg x y hxy => by
      obtain ⟨τ, c, _, _, _, hb⟩ := hM hg
      rw [hb, hxy, map_zero, mul_zero])
    horb hC

/-- Eliminates `C₂` (and `C₂Form`) from the orbit bound. -/
theorem not_C2_of_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC1 : C_orb * (a0 * (p ^ e - 1)) < (p ^ e) ^ a0)
    (hC2 : C_orb * ((a0 / 2) * (p ^ e) ^ (a0 / 2)) ≤ (p ^ e) ^ a0) :
    ¬ IsAschbacherC2 (K := GaloisField p e) M := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hqpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  rintro ⟨l, W, hl2, hWne, hWdim, hWsup, hWdisj, hWperm⟩
  have h0lt : 0 < l := by omega
  let k := Module.finrank K (W ⟨0, h0lt⟩)
  have hlk : l * k = a0 := by
    have hsum_finset : ∀ S : Finset (Fin l),
        Module.finrank K (↥(⨆ i ∈ S, W i)) = ∑ i ∈ S, Module.finrank K (W i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.iSup_insert]
        have hdisj_a : Disjoint (W a) (⨆ i ∈ S, W i) :=
          (hWdisj a).mono_right (iSup₂_le fun i hi =>
            le_iSup_of_le i (le_iSup_of_le (fun (h : i = a) => ha (h ▸ hi)) le_rfl))
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ S, W i)
        rw [hdisj_a.eq_bot, finrank_bot, add_zero] at hadd
        rw [hadd, ih]
    have hsum := hsum_finset Finset.univ
    have huniv : (⨆ i ∈ (Finset.univ : Finset (Fin l)), W i) = ⨆ i, W i := by simp
    rw [huniv, hWsup, finrank_top, Module.finrank_fin_fun] at hsum
    have hconst : ∑ i : Fin l, Module.finrank K (W i) = l * k := by
      rw [Finset.sum_congr rfl fun i _ => hWdim i ⟨0, h0lt⟩, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hconst] at hsum
    exact hsum.symm
  have hk_pos : 1 ≤ k := by
    by_contra h0; push Not at h0
    exact hWne ⟨0, h0lt⟩ (Submodule.finrank_eq_zero.1 (show Module.finrank K (W ⟨0, h0lt⟩) = 0 by
      dsimp only [k] at h0; omega))
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hWne ⟨0, h0lt⟩)
  have hcard_Wi : ∀ i : Fin l, Nat.card {x : W i // x.1 ≠ 0} = (p ^ e) ^ k - 1 := by
    intro i
    let _ : Fintype (W i) := Fintype.ofFinite (W i)
    have hWcard : Fintype.card (W i) = (p ^ e) ^ k := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := K) (V := W i),
        GaloisField.card p e (by omega), hWdim i ⟨0, h0lt⟩]
    have hz : Fintype.card {x : W i // x.1 = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext (Subtype.ext hx)⟩
    have hcompl : Fintype.card {x : W i // x.1 ≠ 0} = Fintype.card (W i) - 1 := by
      have h1 := Fintype.card_subtype_compl (fun x : W i => x.1 = 0)
      rw [hz] at h1; exact h1
    rw [Nat.card_eq_fintype_card, hcompl, hWcard]
  have horb_in : ∀ w : MulAction.orbit M v, ∃ i : Fin l, w.1 ∈ W i ∧ w.1 ≠ 0 := by
    rintro ⟨w, ⟨g, hg⟩, rfl⟩
    obtain ⟨τ, hτ⟩ := hWperm g hg
    refine ⟨τ ⟨0, h0lt⟩, ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hτ ⟨0, h0lt⟩]; exact ⟨v, hvW, rfl⟩
    · intro h0
      have h0_mem : g 0 ∈ W (τ ⟨0, h0lt⟩) := by
        rw [← SetLike.mem_coe, ← hτ ⟨0, h0lt⟩]; exact ⟨0, (W ⟨0, h0lt⟩).zero_mem, rfl⟩
      have h1lt : 1 < l := by omega
      have hne01 : (⟨0, h0lt⟩ : Fin l) ≠ ⟨1, h1lt⟩ := by simp
      have hg0_0 : g 0 ∈ W (τ ⟨0, h0lt⟩) := h0_mem
      have hg0_1 : g 0 ∈ W (τ ⟨1, h1lt⟩) := by
        rw [← SetLike.mem_coe, ← hτ ⟨1, h1lt⟩]; exact ⟨0, (W ⟨1, h1lt⟩).zero_mem, rfl⟩
      have hdisj0 := hWdisj (τ ⟨0, h0lt⟩)
      have hmem_sup : g 0 ∈ ⨆ j ≠ τ ⟨0, h0lt⟩, W j :=
        Submodule.mem_iSup_of_mem (τ ⟨1, h1lt⟩) (Submodule.mem_iSup_of_mem (τ.injective.ne hne01.symm) hg0_1)
      have hg0 : g 0 = 0 := Submodule.disjoint_def.1 hdisj0 (g 0) hg0_0 hmem_sup
      exact hv0 (g.injective (h0.trans hg0.symm))
  have horb_le : Nat.card (MulAction.orbit M v) ≤ l * ((p ^ e) ^ k - 1) := by
    let f : MulAction.orbit M v → Σ i : Fin l, {x : W i // x.1 ≠ 0} := fun w =>
      let i := Classical.choose (horb_in w)
      have hi := Classical.choose_spec (horb_in w)
      ⟨i, ⟨w.1, hi.1⟩, hi.2⟩
    have hinj : Function.Injective f := fun w₁ w₂ h => by
      have hval : w₁.1 = w₂.1 := by
        have h1 : (f w₁).2.1.1 = w₁.1 := rfl
        have h2 : (f w₂).2.1.1 = w₂.1 := rfl
        rw [← h1, ← h2, h]
      exact Subtype.ext hval
    have hle := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_sigma, Finset.sum_congr rfl fun i _ => hcard_Wi i] at hle
    simpa using hle
  have h1 := horb v hv0
  rcases eq_or_lt_of_le hk_pos with hk1 | hk2
  · have hl_eq : l = a0 := by rw [← hk1, mul_one] at hlk; exact hlk
    rw [← hk1, hl_eq, pow_one] at horb_le
    have := Nat.mul_le_mul_left C_orb horb_le
    omega
  · have hk_le : k ≤ a0 / 2 := by
      have : 2 * k ≤ l * k := Nat.mul_le_mul_right k hl2
      omega
    have hl_le : l ≤ a0 / 2 := by
      have : l * 2 ≤ l * k := Nat.mul_le_mul_left l hk2
      omega
    have hlt2 : l * ((p ^ e) ^ k - 1) < (a0 / 2) * (p ^ e) ^ (a0 / 2) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (pow_pos hqpos k) one_pos) h0lt)
        (Nat.mul_le_mul hl_le (Nat.pow_le_pow_right hqpos hk_le))
    have hCpos : 0 < C_orb := by
      by_contra h0; push Not at h0; have hC0 : C_orb = 0 := by omega
      rw [hC0, zero_mul] at h1; have : 0 < (p ^ e) ^ a0 := pow_pos hqpos a0; omega
    have := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt horb_le hlt2) hCpos
    omega

theorem isAschbacherC2_of_C2Form {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V → V → K} {M : Subgroup (Perm V)} (h : IsAschbacherC2Form B M) :
    IsAschbacherC2 (K := K) M := by
  obtain ⟨l, W, h1, h2, h3, h4, h5, -, h6⟩ := h
  exact ⟨l, W, h1, h2, h3, h4, h5, h6⟩

theorem isAschbacherC4_of_C4O {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {M : Subgroup (Perm V)} (h : IsAschbacherC4O Q M) :
    IsAschbacherC4 (K := K) M := by
  obtain ⟨A, B₀, _, _, _, _, ι, hA, hB, -, hact⟩ := h
  exact ⟨A, B₀, inferInstance, inferInstance, inferInstance, inferInstance, ι, hA, hB, hact⟩

theorem isAschbacherC4_of_C4U {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} {M : Subgroup (Perm V)} (h : IsAschbacherC4U σ B M) :
    IsAschbacherC4 (K := K) M := by
  obtain ⟨A, B₀, _, _, _, _, ι, hA, hB, -, hact⟩ := h
  exact ⟨A, B₀, inferInstance, inferInstance, inferInstance, inferInstance, ι, hA, hB, hact⟩

theorem isAschbacherC5_of_C5O {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {M : Subgroup (Perm V)} (h : IsAschbacherC5O Q M) :
    IsAschbacherC5 (K := K) M := by
  obtain ⟨K₀, V₀, h1, h2, h3, -, h4⟩ := h
  exact ⟨K₀, V₀, h1, h2, h3, h4⟩

theorem isAschbacherC5_of_C5U {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : V → V → K} {M : Subgroup (Perm V)} (h : IsAschbacherC5U B M) :
    IsAschbacherC5 (K := K) M := by
  obtain ⟨K₀, V₀, h1, h2, h3, -, h4⟩ := h
  exact ⟨K₀, V₀, h1, h2, h3, h4⟩

private theorem exists_linearMap_apply_eq_one {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] {x : M} (hx : x ≠ 0) :
    ∃ f : M →ₗ[K] K, f x = 1 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (K ∙ x)
  refine ⟨(LinearEquiv.toSpanNonzeroSingleton K M x hx).symm.toLinearMap.comp
      (Submodule.projectionOnto (K ∙ x) W hW), ?_⟩
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Submodule.projectionOnto_apply_left hW ⟨x, Submodule.mem_span_singleton_self x⟩]
  apply (LinearEquiv.toSpanNonzeroSingleton K M x hx).injective
  rw [LinearEquiv.apply_symm_apply]; ext; simp [LinearEquiv.toSpanNonzeroSingleton]

private theorem tmul_ne_zero_of_ne_zero {K A B : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[K] b ≠ 0 := by
  intro h0
  obtain ⟨φ, hφa⟩ := exists_linearMap_apply_eq_one (K := K) ha
  obtain ⟨ψ, hψb⟩ := exists_linearMap_apply_eq_one (K := K) hb
  let bil : A →ₗ[K] B →ₗ[K] K := LinearMap.mk₂ K (fun x y => φ x * ψ y)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp [mul_left_comm])
  have h1 : TensorProduct.lift bil (a ⊗ₜ[K] b) = 1 := by
    rw [TensorProduct.lift.tmul]; change φ a * ψ b = 1; rw [hφa, hψb, mul_one]
  rw [h0, map_zero] at h1; exact zero_ne_one h1

/-- Eliminates `C₄` from the orbit bound via pure tensors `u ⊗ w`. -/
theorem not_C4_of_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : C_orb * (p ^ e) ^ (2 + a0 / 2) < (p ^ e) ^ a0) :
    ¬ IsAschbacherC4 (K := GaloisField p e) M := by
  let K := GaloisField p e; let V := Fin a0 → K
  have hqpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  rintro ⟨A, B, _, _, _, _, ι, hA2, hB2, hact⟩
  have hA2' : 2 ≤ Module.finrank K A := hA2
  have hB2' : 2 ≤ Module.finrank K B := hB2
  have hfin_tens : Finite (TensorProduct K A B) := Finite.of_equiv V ι.toEquiv
  have hA_nt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hB_nt : Nontrivial B := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨a₁, ha₁⟩ := exists_ne (0 : A)
  obtain ⟨b₁, hb₁⟩ := exists_ne (0 : B)
  have hfinA : Finite A := Finite.of_injective (fun a : A => a ⊗ₜ[K] b₁) fun x y h => by
    dsimp only at h
    have hsub : (x - y) ⊗ₜ[K] b₁ = 0 := by rw [TensorProduct.sub_tmul, h, sub_self]
    by_contra hne
    exact tmul_ne_zero_of_ne_zero (sub_ne_zero.2 hne) hb₁ hsub
  have hfinB : Finite B := Finite.of_injective (fun b : B => a₁ ⊗ₜ[K] b) fun x y h => by
    dsimp only at h
    have hsub : a₁ ⊗ₜ[K] (x - y) = 0 := by rw [TensorProduct.tmul_sub, h, sub_self]
    by_contra hne
    exact tmul_ne_zero_of_ne_zero ha₁ (sub_ne_zero.2 hne) hsub
  let _ : Module.Finite K A := Module.Finite.of_finite
  let _ : Module.Finite K B := Module.Finite.of_finite
  have hAB_mul : Module.finrank K A * Module.finrank K B = a0 := by
    have h1 := LinearEquiv.finrank_eq ι
    rw [Module.finrank_fin_fun, Module.finrank_tensorProduct] at h1
    exact h1.symm
  let v : V := ι.symm (a₁ ⊗ₜ[K] b₁)
  have hv0 : v ≠ 0 := fun h0 => by
    have h1 : a₁ ⊗ₜ[K] b₁ = 0 := by
      have := congrArg ι h0; simpa [v] using this
    exact tmul_ne_zero_of_ne_zero ha₁ hb₁ h1
  have horb_pure : ∀ w : MulAction.orbit M v, ∃ p : A × B, w.1 = ι.symm (p.1 ⊗ₜ[K] p.2) := by
    rintro ⟨w, ⟨g, hg⟩, rfl⟩
    obtain ⟨_, gA, gB, _, _, _, _, hten⟩ := hact g hg
    refine ⟨(gA a₁, gB b₁), ?_⟩
    apply ι.injective; rw [LinearEquiv.apply_symm_apply]; exact hten a₁ b₁
  have horb_le : Nat.card (MulAction.orbit M v) ≤ Nat.card (A × B) :=
    Nat.card_le_card_of_injective (fun w => Classical.choose (horb_pure w)) fun w₁ w₂ h => by
      dsimp only at h
      have h1 := Classical.choose_spec (horb_pure w₁)
      have h2 := Classical.choose_spec (horb_pure w₂)
      exact Subtype.ext (by rw [h1, h2, h])
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := A),
    Module.natCard_eq_pow_finrank (K := K) (V := B), GaloisField.card p e (by omega), ← pow_add] at horb_le
  have hsum_le : Module.finrank K A + Module.finrank K B ≤ 2 + a0 / 2 := by
    set a := Module.finrank K A; set b := Module.finrank K B
    obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hA2'
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le hB2'
    have h2ab : 2 * (a + b) ≤ a * b + 4 := by nlinarith
    omega
  have h1 := horb v hv0
  have h2 : Nat.card (MulAction.orbit M v) ≤ (p ^ e) ^ (2 + a0 / 2) :=
    horb_le.trans (Nat.pow_le_pow_right hqpos hsum_le)
  have := Nat.mul_le_mul_left C_orb h2
  omega

/-- Order bound for Aschbacher class `C₄`: `|M| ≤ e * q^(4 + (a0 / 2)^2)` when `a0 ≥ 4`. -/
theorem card_le_of_isAschbacherC4 {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))} (hM : M ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hC4 : IsAschbacherC4 (K := GaloisField p e) M) :
    Nat.card M ≤ e * (p ^ e) ^ (4 + (a0 / 2) ^ 2) := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
  have hqpos : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨A, B, _, _, _, _, ι, hA2, hB2, hact⟩ := hC4
  have hA2' : 2 ≤ Module.finrank K A := hA2
  have hB2' : 2 ≤ Module.finrank K B := hB2
  have hA_nt : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  have hB_nt : Nontrivial B := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨a₁, ha₁⟩ := exists_ne (0 : A)
  obtain ⟨b₁, hb₁⟩ := exists_ne (0 : B)
  have hfin_tens : Finite (TensorProduct K A B) := Finite.of_equiv V ι.toEquiv
  have hfinA : Finite A := Finite.of_injective (fun a : A => a ⊗ₜ[K] b₁) fun x y h => by
    dsimp only at h
    have hsub : (x - y) ⊗ₜ[K] b₁ = 0 := by rw [TensorProduct.sub_tmul, h, sub_self]
    by_contra hne
    exact tmul_ne_zero_of_ne_zero (sub_ne_zero.2 hne) hb₁ hsub
  have hfinB : Finite B := Finite.of_injective (fun b : B => a₁ ⊗ₜ[K] b) fun x y h => by
    dsimp only at h
    have hsub : a₁ ⊗ₜ[K] (x - y) = 0 := by rw [TensorProduct.tmul_sub, h, sub_self]
    by_contra hne
    exact tmul_ne_zero_of_ne_zero ha₁ (sub_ne_zero.2 hne) hsub
  let _ : Module.Finite K A := Module.Finite.of_finite
  let _ : Module.Finite K B := Module.Finite.of_finite
  have hAB_mul : Module.finrank K A * Module.finrank K B = a0 := by
    have h1 := LinearEquiv.finrank_eq ι
    rw [Module.finrank_fin_fun, Module.finrank_tensorProduct] at h1; exact h1.symm
  let bA := Module.finBasis K A
  let bB := Module.finBasis K B
  let bT := (bA.tensorProduct bB).map ι.symm
  let φ : M → (K ≃+* K) × (Fin (Module.finrank K A) → A) × (Fin (Module.finrank K B) → B) := fun g =>
    let σ := Classical.choose (hact g.1 g.2)
    let gA := Classical.choose (Classical.choose_spec (hact g.1 g.2))
    let gB := Classical.choose (Classical.choose_spec (Classical.choose_spec (hact g.1 g.2)))
    (σ, fun i => gA (bA i), fun j => gB (bB j))
  have hinj : Function.Injective φ := by
    intro g₁ g₂ hφ
    have hσeq : Classical.choose (hact g₁.1 g₁.2) = Classical.choose (hact g₂.1 g₂.2) :=
      congrArg Prod.fst hφ
    have hAeq : ∀ i, Classical.choose (Classical.choose_spec (hact g₁.1 g₁.2)) (bA i) =
        Classical.choose (Classical.choose_spec (hact g₂.1 g₂.2)) (bA i) :=
      fun i => congrFun (congrArg (fun p => p.2.1) hφ) i
    have hBeq : ∀ j, Classical.choose (Classical.choose_spec (Classical.choose_spec (hact g₁.1 g₁.2))) (bB j) =
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hact g₂.1 g₂.2))) (bB j) :=
      fun j => congrFun (congrArg (fun p => p.2.2) hφ) j
    have hs1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hact g₁.1 g₁.2)))
    have hs2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hact g₂.1 g₂.2)))
    obtain ⟨σ₁, ha1, hm1⟩ := hM g₁.2
    obtain ⟨σ₂, ha2, hm2⟩ := hM g₂.2
    have hbT_eq : ∀ i j, bT (i, j) = ι.symm (bA i ⊗ₜ[K] bB j) := fun i j => by
      simp [bT]
    have hbase : ∀ p : Fin (Module.finrank K A) × Fin (Module.finrank K B),
        g₁.1 (bT p) = g₂.1 (bT p) := by
      rintro ⟨i, j⟩
      apply ι.injective
      rw [hbT_eq i j, hs1.2.2.2.2, hs2.2.2.2.2, hAeq i, hBeq j]
    let i0 : Fin (Module.finrank K A) := ⟨0, by omega⟩
    let j0 : Fin (Module.finrank K B) := ⟨0, by omega⟩
    have hσ1_eq : σ₁ = Classical.choose (hact g₁.1 g₁.2) := by
      ext c
      have h1 := hm1 c (bT (i0, j0))
      have h2 : g₁.1 (c • bT (i0, j0)) =
          (Classical.choose (hact g₁.1 g₁.2) c) • g₁.1 (bT (i0, j0)) := by
        apply ι.injective
        rw [hbT_eq i0 j0, ← map_smul, TensorProduct.smul_tmul', hs1.2.2.2.2, hs1.2.1,
          ← TensorProduct.smul_tmul', map_smul, hs1.2.2.2.2]
      have hne0 : g₁.1 (bT (i0, j0)) ≠ 0 := by
        intro h0
        have hb0 : bT (i0, j0) = 0 := by
          have hg0 : g₁.1 0 = 0 := by have := hm1 0 0; simpa using this
          exact g₁.1.injective (h0.trans hg0.symm)
        exact bT.ne_zero _ hb0
      exact smul_left_injective K hne0 (h1.symm.trans h2)
    have hσ2_eq : σ₂ = Classical.choose (hact g₂.1 g₂.2) := by
      ext c
      have h1 := hm2 c (bT (i0, j0))
      have h2 : g₂.1 (c • bT (i0, j0)) =
          (Classical.choose (hact g₂.1 g₂.2) c) • g₂.1 (bT (i0, j0)) := by
        apply ι.injective
        rw [hbT_eq i0 j0, ← map_smul, TensorProduct.smul_tmul', hs2.2.2.2.2, hs2.2.1,
          ← TensorProduct.smul_tmul', map_smul, hs2.2.2.2.2]
      have hne0 : g₂.1 (bT (i0, j0)) ≠ 0 := by
        intro h0
        have hb0 : bT (i0, j0) = 0 := by
          have hg0 : g₂.1 0 = 0 := by have := hm2 0 0; simpa using this
          exact g₂.1.injective (h0.trans hg0.symm)
        exact bT.ne_zero _ hb0
      exact smul_left_injective K hne0 (h1.symm.trans h2)
    have hσ12 : σ₁ = σ₂ := hσ1_eq.trans (hσeq.trans hσ2_eq.symm)
    have hsum_add : ∀ {idx : Type} (s : Finset idx) (f : idx → Fin a0 → GaloisField p e),
        g₁.1 (∑ p ∈ s, f p) = ∑ p ∈ s, g₁.1 (f p) ∧ g₂.1 (∑ p ∈ s, f p) = ∑ p ∈ s, g₂.1 (f p) := by
      intro idx s f
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨by have := hm1 0 0; simpa using this, by have := hm2 0 0; simpa using this⟩
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ha1, ha2, ih.1, ih.2]
        exact ⟨rfl, rfl⟩
    apply Subtype.ext; apply Equiv.ext; intro v
    have hv : v = ∑ p : Fin (Module.finrank K A) × Fin (Module.finrank K B), (bT.repr v p) • bT p :=
      (bT.sum_repr v).symm
    rw [hv]
    have hs := hsum_add Finset.univ (fun p : Fin (Module.finrank K A) × Fin (Module.finrank K B) => (bT.repr v p) • bT p)
    rw [hs.1, hs.2]
    exact Finset.sum_congr rfl fun p _ => by rw [hm1, hm2, hσ12, hbase p]
  have hle := Nat.card_le_card_of_injective φ hinj
  set q := p ^ e
  have hncK : Nat.card K = q := GaloisField.card p e (by omega)
  have hcardAut : Nat.card (K ≃+* K) = e := card_ringAut_galoisField p (by omega : e ≠ 0)
  simp only [Nat.card_prod, hcardAut, Nat.card_fun, Nat.card_fin,
    Module.natCard_eq_pow_finrank (K := K) (V := A), Module.natCard_eq_pow_finrank (K := K) (V := B),
    hncK, ← pow_mul, ← pow_add] at hle
  have hsq : Module.finrank K A * Module.finrank K A + Module.finrank K B * Module.finrank K B ≤
      4 + (a0 / 2) ^ 2 := by
    set a := Module.finrank K A; set b := Module.finrank K B
    have ha_le : a ≤ a0 / 2 := by have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hB2'; omega
    have hb_le : b ≤ a0 / 2 := by have : 2 * b ≤ a * b := Nat.mul_le_mul_right b hA2'; omega
    have hsum : a + b ≤ 2 + a0 / 2 := by
      obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le hA2'
      obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le hB2'
      have h2ab : 2 * (a + b) ≤ a * b + 4 := by nlinarith
      omega
    have h2 : a * a + b * b + 2 * a0 = (a + b) * (a + b) := by nlinarith
    have h3 : (a + b) * (a + b) ≤ (2 + a0 / 2) * (2 + a0 / 2) := Nat.mul_le_mul hsum hsum
    have h4 : 4 * (a0 / 2) ≤ 2 * a0 := by omega
    nlinarith
  exact hle.trans (Nat.mul_le_mul_left e (Nat.pow_le_pow_right hqpos hsq))

/-- Eliminates `C₅` (and `C₅O`/`C₅U`) from the orbit bound via squaring `(C_orb * (q - 1))^2 < q^a0`. -/
theorem not_C5_of_orbit {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 1 ≤ a0)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC : 2 ≤ e → (C_orb * (p ^ e - 1)) ^ 2 < (p ^ e) ^ a0) :
    ¬ IsAschbacherC5 (K := GaloisField p e) M := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  rintro ⟨K₀, V₀, hK₀ne, -, hV₀dim, hV₀inv⟩
  obtain ⟨e₀, he₀1, he₀dvd, he₀lt_imp, hcardK₀, -⟩ := subfield_card_galoisField he K₀
  have he₀lt : e₀ < e := he₀lt_imp hK₀ne
  have he2 : 2 ≤ e := by omega
  have h2e₀ : 2 * e₀ ≤ e := by
    obtain ⟨m, hm⟩ := he₀dvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · omega
    nlinarith
  have hV₀pos : 1 ≤ Module.finrank K₀ V₀ := by
    rw [hV₀dim, Module.finrank_fin_fun]; exact ha0
  have hV₀ne : V₀ ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at hV₀pos; omega
  obtain ⟨v, hvV₀, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV₀ne
  have horb_in : ∀ w : MulAction.orbit M v, ∃ p : Kˣ × V₀, w.1 = (p.1 : K) • p.2.1 := by
    rintro ⟨w, ⟨g, hg⟩, rfl⟩
    obtain ⟨c, hc⟩ := hV₀inv g hg
    have hmem : g v ∈ (fun u => (c : K) • u) '' (V₀ : Set V) := by
      rw [← hc]; exact ⟨v, hvV₀, rfl⟩
    obtain ⟨u, hu, hcu⟩ := hmem
    exact ⟨(c, ⟨u, hu⟩), hcu.symm⟩
  have horb_le : Nat.card (MulAction.orbit M v) ≤ (p ^ e - 1) * (p ^ e₀) ^ a0 := by
    have hle := Nat.card_le_card_of_injective (fun w => Classical.choose (horb_in w)) fun w₁ w₂ h => by
      dsimp only at h
      have h1 := Classical.choose_spec (horb_in w₁)
      have h2 := Classical.choose_spec (horb_in w₂)
      exact Subtype.ext (by rw [h1, h2, h])
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Kˣ), Fintype.card_units, hcardK,
      Module.natCard_eq_pow_finrank (K := K₀) (V := V₀), hcardK₀, hV₀dim,
      Module.finrank_fin_fun] at hle
    exact hle
  have h1 := horb v hv0
  have h2 : (p ^ e) ^ a0 ≤ C_orb * (p ^ e - 1) * (p ^ e₀) ^ a0 := by
    calc (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v) := h1
      _ ≤ C_orb * ((p ^ e - 1) * (p ^ e₀) ^ a0) := Nat.mul_le_mul_left C_orb horb_le
      _ = C_orb * (p ^ e - 1) * (p ^ e₀) ^ a0 := by ring
  have hsq1 : ((p ^ e) ^ a0) ^ 2 ≤ (C_orb * (p ^ e - 1)) ^ 2 * ((p ^ e₀) ^ a0) ^ 2 := by
    calc ((p ^ e) ^ a0) ^ 2 ≤ (C_orb * (p ^ e - 1) * (p ^ e₀) ^ a0) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (C_orb * (p ^ e - 1)) ^ 2 * ((p ^ e₀) ^ a0) ^ 2 := by ring
  have hsq_le : ((p ^ e₀) ^ a0) ^ 2 ≤ (p ^ e) ^ a0 := by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by nlinarith)
  have h3 : (p ^ e) ^ a0 * (p ^ e) ^ a0 ≤ (C_orb * (p ^ e - 1)) ^ 2 * (p ^ e) ^ a0 := by
    calc (p ^ e) ^ a0 * (p ^ e) ^ a0 = ((p ^ e) ^ a0) ^ 2 := (sq _).symm
      _ ≤ (C_orb * (p ^ e - 1)) ^ 2 * ((p ^ e₀) ^ a0) ^ 2 := hsq1
      _ ≤ (C_orb * (p ^ e - 1)) ^ 2 * (p ^ e) ^ a0 := Nat.mul_le_mul_left _ hsq_le
  have h4 := Nat.le_of_mul_le_mul_right h3 (pow_pos (pow_pos (Fact.out : p.Prime).pos e) a0)
  have h5 := hC he2
  omega

private theorem pow_r_le_two_pow_five_rk {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (h14 : 14 ≤ r ^ k) :
    r ^ (4 * k * k + 2 * k) ≤ 2 ^ (5 * r ^ k) := by
  have h2pow : ∀ n : ℕ, 6 ≤ n → n ≤ 2 ^ (n / 2) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.lt_or_ge n 10 with hlt | hge
      · interval_cases n <;> norm_num
      · have h1 := ih (n - 2) (by omega) (by omega)
        have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
        rw [hdiv, pow_succ]; omega
  have hlin_pow : ∀ n : ℕ, n ≤ 2 ^ n := fun n => by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      omega
  have hquad_2 : ∀ n : ℕ, 4 ≤ n → 4 * n * n + 2 * n ≤ 5 * 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ]
      have hstep : 4 * (m + 1) * (m + 1) + 2 * (m + 1) ≤ 2 * (4 * m * m + 2 * m) := by nlinarith
      omega
  have hquad_3 : ∀ n : ℕ, 4 ≤ n → 4 * n * n + 2 * n ≤ 5 * 3 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ]
      have hstep : 4 * (m + 1) * (m + 1) + 2 * (m + 1) ≤ 2 * (4 * m * m + 2 * m) := by nlinarith
      omega
  rcases Nat.lt_or_ge k 4 with hklt | hk4
  · interval_cases k
    · -- `k = 1`, `r ≥ 14`
      have hr14 : 14 ≤ r := by simpa using h14
      have h1 : r ≤ 2 ^ (r / 2) := h2pow r (by omega)
      calc r ^ (4 * 1 * 1 + 2 * 1) = r ^ 6 := by norm_num
        _ ≤ (2 ^ (r / 2)) ^ 6 := Nat.pow_le_pow_left h1 6
        _ = 2 ^ (r / 2 * 6) := (pow_mul 2 _ 6).symm
        _ ≤ 2 ^ (5 * r ^ 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega)
    · -- `k = 2`, `r^2 ≥ 14` so `r ≥ 4`
      have hr4 : 4 ≤ r := by nlinarith
      rcases Nat.lt_or_ge r 6 with hrlt | hr6
      · interval_cases r <;> norm_num
      · have h1 : r ≤ 2 ^ (r / 2) := h2pow r hr6
        have hexp : r / 2 * 20 ≤ 5 * r ^ 2 := by
          have : r / 2 * 20 ≤ 10 * r := by omega
          nlinarith
        calc r ^ (4 * 2 * 2 + 2 * 2) = r ^ 20 := by norm_num
          _ ≤ (2 ^ (r / 2)) ^ 20 := Nat.pow_le_pow_left h1 20
          _ = 2 ^ (r / 2 * 20) := (pow_mul 2 _ 20).symm
          _ ≤ 2 ^ (5 * r ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
    · -- `k = 3`, `r^3 ≥ 14` so `r ≥ 3`
      have hr3 : 3 ≤ r := by
        by_contra hlt; push Not at hlt
        have : r = 2 := by omega
        subst this; norm_num at h14
      have h1 : r ≤ 2 ^ r := hlin_pow r
      have hexp : r * 42 ≤ 5 * r ^ 3 := by
        have hrr : r ^ 3 = r * r * r := by ring
        have h9 : 9 ≤ r * r := by nlinarith
        nlinarith
      calc r ^ (4 * 3 * 3 + 2 * 3) = r ^ 42 := by norm_num
        _ ≤ (2 ^ r) ^ 42 := Nat.pow_le_pow_left h1 42
        _ = 2 ^ (r * 42) := (pow_mul 2 r 42).symm
        _ ≤ 2 ^ (5 * r ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp
  · rcases eq_or_lt_of_le hr with rfl | hr3
    · exact Nat.pow_le_pow_right (by norm_num) (hquad_2 k hk4)
    · have h1 : r ≤ 2 ^ r := hlin_pow r
      have h2 : 4 * k * k + 2 * k ≤ 5 * r ^ (k - 1) :=
        (hquad_3 k hk4).trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hr3 (k - 1)))
      have h3 : r * (4 * k * k + 2 * k) ≤ 5 * r ^ k := by
        calc r * (4 * k * k + 2 * k) ≤ r * (5 * r ^ (k - 1)) := Nat.mul_le_mul_left r h2
          _ = 5 * (r ^ (k - 1) * r) := by ring
          _ = 5 * r ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      calc r ^ (4 * k * k + 2 * k) ≤ (2 ^ r) ^ (4 * k * k + 2 * k) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (r * (4 * k * k + 2 * k)) := (pow_mul 2 _ _).symm
        _ ≤ 2 ^ (5 * r ^ k) := Nat.pow_le_pow_right (by norm_num) h3

/-- Eliminates `C₆` whenever `(p^e)^(6 * a0) < |M|` and `a0 ≥ 14`. -/
theorem not_C6_of_card {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hM : M ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hcard : (p ^ e) ^ (6 * a0) < Nat.card M) :
    ¬ IsAschbacherC6 p (K := GaloisField p e) a0 M := by
  intro hC6
  obtain ⟨r, k, hr, -, hk, hdr, hle, -⟩ := card_le_of_isAschbacherC6 he hM hC6
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e :=
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < p ^ e := by
    have : e < 2 ^ e := Nat.lt_two_pow_self
    exact lt_of_lt_of_le this (Nat.pow_le_pow_left hp2 e)
  have h1 : r ^ (4 * k * k + 2 * k) ≤ (p ^ e) ^ (5 * a0) := by
    rw [hdr]
    exact (pow_r_le_two_pow_five_rk hr.two_le hk (hdr ▸ ha0)).trans (Nat.pow_le_pow_left hq2 _)
  have h2 : e * (p ^ e - 1) ≤ (p ^ e) ^ 2 := by
    calc e * (p ^ e - 1) ≤ p ^ e * p ^ e := Nat.mul_le_mul he_lt_q.le (Nat.sub_le _ 1)
      _ = (p ^ e) ^ 2 := (sq _).symm
  have h3 : Nat.card M ≤ (p ^ e) ^ (6 * a0) := by
    calc Nat.card M ≤ e * (p ^ e - 1) * r ^ (4 * k * k + 2 * k) := hle
      _ ≤ (p ^ e) ^ 2 * (p ^ e) ^ (5 * a0) := Nat.mul_le_mul h2 h1
      _ = (p ^ e) ^ (5 * a0 + 2) := by rw [← pow_add]; ring_nf
      _ ≤ (p ^ e) ^ (6 * a0) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Eliminates `C₇` whenever `(p^e)^(6 * a0) < |M|` and `a0 ≥ 14`. -/
theorem not_C7_of_card {p e a0 : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {M : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hM : M ≤ GammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hcard : (p ^ e) ^ (6 * a0) < Nat.card M) :
    ¬ IsAschbacherC7 (K := GaloisField p e) a0 M := by
  intro hC7
  obtain ⟨t, a₁, ht2, ha₁2, hpow, hlt⟩ := card_le_of_isAschbacherC7 he hM hC7
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e :=
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
  have ht_mul : t * (a₁ * a₁) ≤ 2 * a0 := by
    rw [← hpow]
    have haux : ∀ n : ℕ, 2 ≤ n → n ≤ 2 * a₁ ^ (n - 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
        have : 2 * (a₁ ^ (m - 2) * a₁) ≥ 2 * (2 * a₁ ^ (m - 2)) := by
          have := Nat.mul_le_mul_left (a₁ ^ (m - 2)) ha₁2; nlinarith
        omega
    calc t * (a₁ * a₁) ≤ (2 * a₁ ^ (t - 2)) * (a₁ * a₁) := Nat.mul_le_mul_right _ (haux t ht2)
      _ = 2 * (a₁ ^ (t - 2) * a₁ ^ 2) := by ring
      _ = 2 * a₁ ^ t := by rw [← pow_add, show t - 2 + 2 = t by omega]
  have hfact : t.factorial ≤ (p ^ e) ^ (2 * a0) := by
    have h1 : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
    have h2 : t ≤ 2 ^ t := le_of_lt Nat.lt_two_pow_self
    have h3 : t * t ≤ 2 * 2 ^ t := by
      have h3g : ∀ n : ℕ, 2 ≤ n → n * n ≤ 2 * 2 ^ n := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [pow_succ]
          rcases eq_or_lt_of_le hm with rfl | hm3
          · norm_num
          · calc (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
              _ ≤ 2 * (2 * 2 ^ m) := Nat.mul_le_mul_left 2 ih
              _ = 2 * (2 ^ m * 2) := by ring
      exact h3g t ht2
    have h4 : 2 ^ t ≤ a0 := by rw [← hpow]; exact Nat.pow_le_pow_left ha₁2 t
    calc t.factorial ≤ t ^ t := h1
      _ ≤ (2 ^ t) ^ t := Nat.pow_le_pow_left h2 t
      _ = 2 ^ (t * t) := (pow_mul 2 t t).symm
      _ ≤ 2 ^ (2 * a0) := Nat.pow_le_pow_right (by norm_num) (h3.trans (Nat.mul_le_mul_left 2 h4))
      _ ≤ (p ^ e) ^ (2 * a0) := Nat.pow_le_pow_left hq2 _
  have hbound : Nat.card M < (p ^ e) ^ (6 * a0) := by
    calc Nat.card M < e * t.factorial * (p ^ e) ^ (t * (a₁ * a₁)) := hlt
      _ ≤ (p ^ e) * (p ^ e) ^ (2 * a0) * (p ^ e) ^ (2 * a0) :=
          Nat.mul_le_mul (Nat.mul_le_mul he_lt_q.le hfact) (Nat.pow_le_pow_right (by omega) ht_mul)
      _ = (p ^ e) ^ (4 * a0 + 1) := by rw [← pow_succ', ← pow_add]; congr 1; omega
      _ ≤ (p ^ e) ^ (6 * a0) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Eliminates Aschbacher class `S` from `(p^e)^(6 * a0) < |M|` + orbit bound on `e = 1`. -/
theorem not_ClassS_of_card_and_orbit (hLiebeck : Liebeck1985ClassS)
    {p e a0 C_orb : ℕ} [Fact p.Prime] (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {M M_S : Subgroup (Perm (Fin a0 → GaloisField p e))} (hMM : M ≤ M_S)
    (hS : IsAschbacherClassS p e a0 M_S)
    (hcard : (p ^ e) ^ (6 * a0) < Nat.card M)
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ C_orb * Nat.card (MulAction.orbit M v))
    (hC1 : e = 1 → C_orb * ((p - 1) * ((a0 + 2) * (a0 + 2))) < p ^ a0) : False := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e :=
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hcardMS : (p ^ e) ^ (6 * a0) < Nat.card M_S :=
    lt_of_lt_of_le hcard (Nat.card_le_card_of_injective (fun g => ⟨g.1, hMM g.2⟩)
      fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  rcases hLiebeck p e a0 M_S he (by omega) hS with hsmall | ⟨rfl, c, hc5, hcd, S_mat, hS_le, hS_norm, φ, eV, hφ⟩
  · let _ : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have hM_GL : M_S ≤ GammaL K V := hS.2.choose_spec.1
    have hle := card_subgroup_GammaL_le_mul_proj (by rw [Module.finrank_fin_fun]; omega) hM_GL
    rw [hcardK] at hle
    have hlt1 : Nat.card M_S < (p ^ e - 1) * (p ^ e) ^ (3 * a0) :=
      lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left hsmall (by omega))
    have hbound : (p ^ e - 1) * (p ^ e) ^ (3 * a0) ≤ (p ^ e) ^ (6 * a0) := by
      calc (p ^ e - 1) * (p ^ e) ^ (3 * a0) ≤ (p ^ e) * (p ^ e) ^ (3 * a0) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        _ = (p ^ e) ^ (3 * a0 + 1) := (pow_succ' _ _).symm
        _ ≤ (p ^ e) ^ (6 * a0) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · -- `e = 1`, `A_c` on deleted permutation module (`c ≤ a0 + 2`, `c ≥ 15 ≥ 7`).
    have hc_le : c ≤ a0 + 2 := by rcases hcd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hc7 : 7 ≤ c := by rcases hcd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hM_GLV : M_S ≤ GLV (GaloisField p 1) (Fin a0 → GaloisField p 1) := by
      have hGL := hS.2.choose_spec.1
      rwa [gammaL_basePrime_eq_GLV] at hGL
    let i0 : Fin c := ⟨0, by omega⟩
    let i1 : Fin c := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let v : Fin a0 → GaloisField p 1 := eV.symm (mk_e (GaloisField p 1) c i0 i1)
    have hv0 : v ≠ 0 := fun h0 =>
      mk_e_ne_zero (by omega) hi01 (by have := congrArg eV h0; simpa [v] using this)
    have horb_in : ∀ w : MulAction.orbit M v,
        ∃ t : (GaloisField p 1)ˣ × Fin c × Fin c,
          w.1 = (t.1 : GaloisField p 1) • eV.symm (mk_e (GaloisField p 1) c t.2.1 t.2.2) := by
      rintro ⟨w, ⟨g, hg⟩, rfl⟩
      obtain ⟨Lg, hLg⟩ := hM_GLV (hMM hg)
      have hLg_app : ∀ x, Lg x = g x := fun x => by
        have := congrFun (congrArg DFunLike.coe hLg) x
        exact this
      let L : DeletedPermModule (GaloisField p 1) c ≃ₗ[GaloisField p 1]
          DeletedPermModule (GaloisField p 1) c := (eV.symm.trans Lg).trans eV
      have hnormL : ∀ τ : alternatingGroup (Fin c), ∃ τ' : alternatingGroup (Fin c),
          L.toLinearMap.comp ((deletedPermLinear (GaloisField p 1) c (τ : Perm (Fin c))).toLinearMap.comp
            L.symm.toLinearMap) = (deletedPermLinear (GaloisField p 1) c (τ' : Perm (Fin c))).toLinearMap := by
        intro τ
        let s : S_mat := φ.symm τ
        have hconj : g * s.1 * g⁻¹ ∈ S_mat := by
          have := hS_norm.conj_mem ⟨s.1, (hS_le s.2).1⟩ s.2 ⟨g, hMM hg⟩
          simpa [Subgroup.mem_subgroupOf] using this
        refine ⟨φ ⟨g * s.1 * g⁻¹, hconj⟩, LinearMap.ext fun x => ?_⟩
        change eV (Lg (eV.symm (deletedPermLinear (GaloisField p 1) c (τ : Perm (Fin c)) (eV (Lg.symm (eV.symm x)))))) = _
        have hs1 := hφ s (Lg.symm (eV.symm x))
        rw [MulEquiv.apply_symm_apply] at hs1
        rw [← hs1, eV.symm_apply_apply]
        have hs2 := hφ ⟨g * s.1 * g⁻¹, hconj⟩ (eV.symm x)
        rw [eV.apply_symm_apply] at hs2
        simp only [LinearEquiv.coe_coe]
        rw [← hs2]
        congr 1
        have hLg_inv : ∀ y, Lg.symm y = g⁻¹ y := fun y => g.injective (by rw [perm_apply_inv_self, ← hLg_app]; exact Lg.apply_symm_apply y)
        change Lg (s.1 (Lg.symm (eV.symm x))) = (g * s.1 * g⁻¹) (eV.symm x)
        rw [hLg_inv, hLg_app]; rfl
      obtain ⟨u, σc, hL⟩ := deletedPerm_normalizer_hom hc7 L hnormL
      refine ⟨(u, σc i0, σc i1), ?_⟩
      apply eV.injective
      change eV (g (eV.symm (mk_e (GaloisField p 1) c i0 i1))) =
        eV ((u : GaloisField p 1) • eV.symm (mk_e (GaloisField p 1) c (σc i0) (σc i1)))
      rw [← hLg_app, map_smul, eV.apply_symm_apply]
      change L (mk_e (GaloisField p 1) c i0 i1) = _
      rw [hL, deletedPermLinear_mk_e]
    have horb_le : Nat.card (MulAction.orbit M v) ≤ (p - 1) * (c * c) := by
      have hle := Nat.card_le_card_of_injective (fun w => Classical.choose (horb_in w)) fun w₁ w₂ h => by
        dsimp only at h
        have h1 := Classical.choose_spec (horb_in w₁)
        have h2 := Classical.choose_spec (horb_in w₂)
        exact Subtype.ext (by rw [h1, h2, h])
      rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := (GaloisField p 1)ˣ),
        Fintype.card_units, hcardK, pow_one, Nat.card_eq_fintype_card (α := Fin c), Fintype.card_fin] at hle
      exact hle
    have h1 := horb v hv0
    rw [pow_one] at h1
    have h2 : Nat.card (MulAction.orbit M v) ≤ (p - 1) * ((a0 + 2) * (a0 + 2)) :=
      horb_le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hc_le hc_le))
    have h3 := Nat.mul_le_mul_left C_orb h2
    have h4 := hC1 rfl
    omega

/-- Eliminates any `C₃` field-extension structure `G' ≤ AGammaL K' V` (`[K' : K] = r ≥ 2` prime,
`a0 ≥ 14`) whenever every triple in `Cstar G'` is `K`-collinear (which holds both when
`Cstar G' = AffOnLine_K` for `q ≥ 3` and vacuously when `Cstar G' = ∅` for `q = 2`). -/
theorem not_C3_of_AGammaL_cstar {p e a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)]
    (he : 1 ≤ e) (ha0 : 14 ≤ a0)
    {G' : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z)
    (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
    [Module K' (Fin a0 → GaloisField p e)] [IsScalarTower (GaloisField p e) K' (Fin a0 → GaloisField p e)]
    {r : ℕ} (hr : r.Prime) (hfin : Module.finrank (GaloisField p e) K' = r)
    (hAGL : G' ≤ AGammaL K' (Fin a0 → GaloisField p e)) : False := by
  let K := GaloisField p e; let V := Fin a0 → K
  let _ : Fintype K' := Fintype.ofFinite K'
  let _ : Finite (K' ≃+* K') := Finite.of_injective _ DFunLike.coe_injective
  have hcardK : Fintype.card K = p ^ e := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p e (by omega)]
  have hcardV : Fintype.card V = (p ^ e) ^ a0 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin a0),
      Fintype.card_fin, GaloisField.card p e (by omega)]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hr2 : 2 ≤ r := hr.two_le
  -- `r ≤ a0` since `dim_K V = [K' : K] * dim_{K'} V`.
  have hr_le_a0 : r ≤ a0 := by
    have hmul := Module.finrank_mul_finrank K K' V
    rw [hfin, Module.finrank_fin_fun] at hmul
    have hpos : 1 ≤ Module.finrank K' V := by
      by_contra h0; push Not at h0
      have : Module.finrank K' V = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    nlinarith
  -- `|Aut(K')| = e * r`.
  have hcardAut : Nat.card (K' ≃+* K') = e * r := by
    have hchar : CharP K' p :=
      charP_of_injective_algebraMap (algebraMap K K').injective p
    let _ : Algebra (ZMod p) K' := ZMod.algebra K' p
    have hsc : IsScalarTower (ZMod p) (GaloisField p e) K' := IsScalarTower.of_algebraMap_eq fun z => by
      have : (algebraMap (GaloisField p e) K').comp (algebraMap (ZMod p) (GaloisField p e)) = algebraMap (ZMod p) K' :=
        Subsingleton.elim _ _
      exact (RingHom.congr_fun this z).symm
    rw [card_ringAut K' p, ← Module.finrank_mul_finrank (ZMod p) (GaloisField p e) K',
      GaloisField.finrank p (by omega : e ≠ 0), hfin]
  -- Pick `α ∈ K' \ K`.
  have hex_α : ∃ α : K', ∀ c : K, algebraMap K K' c ≠ α := by
    by_contra hall; push Not at hall
    have hsurj : Function.Surjective (algebraMap K K') := hall
    have hle : Nat.card K' ≤ Nat.card K := Nat.card_le_card_of_surjective _ hsurj
    rw [Module.natCard_eq_pow_finrank (K := K) (V := K'), hfin, GaloisField.card p e (by omega)] at hle
    have hq2 : 2 ≤ p ^ e :=
      calc 2 ≤ p ^ 1 := by simpa using hp2
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have hlt : p ^ e < (p ^ e) ^ r := by
      calc p ^ e = (p ^ e) ^ 1 := (pow_one _).symm
        _ < (p ^ e) ^ r := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨α, hα⟩ := hex_α
  have hα0 : α ≠ 0 := fun h => hα 0 (by rw [map_zero, h])
  have hα1 : α ≠ 1 := fun h => hα 1 (by rw [map_one, h])
  let v : V := fun _ => 1
  have hv0 : v ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)
  let w : V := α • v
  have hw0 : w ≠ 0 := fun h => (smul_eq_zero.1 h).elim hα0 hv0
  have hwv : w ≠ v := fun h => hα1 (smul_left_injective K' hv0 (h.trans (one_smul K' v).symm))
  have hnot_col : ¬ AffOnLine (K := K) 0 v w := by
    rintro ⟨t, ht⟩
    simp only [zero_add, sub_zero] at ht
    have h1 : (algebraMap K K' t) • v = α • v := by rw [algebraMap_smul K' t v]; exact ht.symm
    exact hα t (smul_left_injective K' hv0 h1)
  -- Bound `sNum G' {0, v, w} 0 v ≤ 6 * (e * r)`.
  have hsNum_le : Geometry.sNum G' ({0, v, w} : Finset V) 0 v ≤ 6 * (e * r) := by
    let S := {z : V // z ≠ 0 ∧ z ≠ v ∧ ({0, v, z} : Finset V) ∈ Geometry.orbit3 G' {0, v, w}}
    let ratio : Fin 6 → K' := fun idx =>
      match idx.1 with
      | 0 => α
      | 1 => 1 - α
      | 2 => α⁻¹
      | 3 => (α - 1) / α
      | 4 => 1 / (1 - α)
      | _ => α / (α - 1)
    have hhit : ∀ z : S, ∃ p : Fin 6 × (K' ≃+* K'), z.1 = p.2 (ratio p.1) • v := by
      rintro ⟨z, hz0, hzv, g, hg, hgmap⟩
      obtain ⟨L, ⟨τ, hLadd, hLsmul⟩, b, hgb⟩ := hAGL hg
      have hLsub : ∀ x y : V, g x - g y = L (x - y) := fun x y => by
        rw [hgb, hgb, add_sub_add_right_eq_sub]
        have := hLadd (x - y) y; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
      have haff : ∀ (c₁ c₂ c₃ : K'), c₁ ≠ c₂ →
          g (c₁ • v) = 0 → g (c₂ • v) = v → g (c₃ • v) = z →
          z = τ ((c₃ - c₁) / (c₂ - c₁)) • v := by
        intro c₁ c₂ c₃ h12 h1 h2 h3
        have hlin : c₃ • v - c₁ • v = ((c₃ - c₁) / (c₂ - c₁)) • (c₂ • v - c₁ • v) := by
          rw [← sub_smul, ← sub_smul, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 h12.symm)]
        have := hLsub (c₃ • v) (c₁ • v)
        rw [h3, h1, sub_zero, hlin, hLsmul, ← hLsub, h2, h1, sub_zero] at this
        exact this
      have hset : ({g 0, g v, g w} : Finset V) = {0, v, z} := by
        rwa [Geometry.map_triple] at hgmap
      have h0m : (0 : V) ∈ ({g 0, g v, g w} : Finset V) := by rw [hset]; simp
      have hvm : v ∈ ({g 0, g v, g w} : Finset V) := by rw [hset]; simp
      have hzm : z ∈ ({g 0, g v, g w} : Finset V) := by rw [hset]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0m hvm hzm
      have h0s : (0 : V) = (0 : K') • v := (zero_smul K' v).symm
      have h1s : v = (1 : K') • v := (one_smul K' v).symm
      rcases h0m with h0 | h0 | h0 <;> rcases hvm with h1 | h1 | h1
      · exact absurd (h0.trans h1.symm) hv0.symm
      · have hz : g w = z := by rcases hzm with h | h | h; exact absurd (h.trans h0.symm) hz0; exact absurd (h.trans h1.symm) hzv; exact h.symm
        refine ⟨(⟨0, by omega⟩, τ), ?_⟩
        have := haff 0 1 α zero_ne_one (by simpa [← h0s] using h0.symm) (by simpa [← h1s] using h1.symm) hz
        simpa [ratio] using this
      · have hz : g v = z := by rcases hzm with h | h | h; exact absurd (h.trans h0.symm) hz0; exact h.symm; exact absurd (h.trans h1.symm) hzv
        refine ⟨(⟨2, by omega⟩, τ), ?_⟩
        have := haff 0 α 1 hα0.symm (by simpa [← h0s] using h0.symm) h1.symm (by simpa [← h1s] using hz)
        simpa [ratio] using this
      · have hz : g w = z := by rcases hzm with h | h | h; exact absurd (h.trans h1.symm) hzv; exact absurd (h.trans h0.symm) hz0; exact h.symm
        refine ⟨(⟨1, by omega⟩, τ), ?_⟩
        have := haff 1 0 α one_ne_zero (by simpa [← h1s] using h0.symm) (by simpa [← h0s] using h1.symm) hz
        have hrat : (α - 1) / (0 - 1) = 1 - α := by ring
        rw [hrat] at this; exact this
      · exact absurd (h0.trans h1.symm) hv0.symm
      · have hz : g 0 = z := by rcases hzm with h | h | h; exact h.symm; exact absurd (h.trans h0.symm) hz0; exact absurd (h.trans h1.symm) hzv
        refine ⟨(⟨4, by omega⟩, τ), ?_⟩
        have := haff 1 α 0 hα1.symm (by simpa [← h1s] using h0.symm) h1.symm (by simpa [← h0s] using hz)
        have hrat : (0 - 1) / (α - 1) = 1 / (1 - α) := by
          have : α - 1 ≠ 0 := sub_ne_zero.2 hα1; field_simp; ring
        rw [hrat] at this; exact this
      · have hz : g v = z := by rcases hzm with h | h | h; exact absurd (h.trans h1.symm) hzv; exact h.symm; exact absurd (h.trans h0.symm) hz0
        refine ⟨(⟨3, by omega⟩, τ), ?_⟩
        have := haff α 0 1 hα0 h0.symm (by simpa [← h0s] using h1.symm) (by simpa [← h1s] using hz)
        have hrat : (1 - α) / (0 - α) = (α - 1) / α := by field_simp [hα0]; ring
        rw [hrat] at this; exact this
      · have hz : g 0 = z := by rcases hzm with h | h | h; exact h.symm; exact absurd (h.trans h1.symm) hzv; exact absurd (h.trans h0.symm) hz0
        refine ⟨(⟨5, by omega⟩, τ), ?_⟩
        have := haff α 1 0 hα1 h0.symm (by simpa [← h1s] using h1.symm) (by simpa [← h0s] using hz)
        have hrat : (0 - α) / (1 - α) = α / (α - 1) := by
          have : α - 1 ≠ 0 := sub_ne_zero.2 hα1; field_simp; ring
        rw [hrat] at this; exact this
      · exact absurd (h0.trans h1.symm) hv0.symm
    change Nat.card S ≤ 6 * (e * r)
    have hle := Nat.card_le_card_of_injective (fun z : S => Classical.choose (hhit z)) fun z₁ z₂ h => by
      dsimp only at h
      have h1 := Classical.choose_spec (hhit z₁)
      have h2 := Classical.choose_spec (hhit z₂)
      exact Subtype.ext (by rw [h1, h2, h])
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 6), Fintype.card_fin, hcardAut] at hle
    exact hle
  -- Check `(6 * (e * r))^2 < (p^e)^a0` for all `p ≥ 2, e ≥ 1, r ≤ a0, a0 ≥ 14`.
  have hsq_lt : (6 * (e * r)) ^ 2 < Fintype.card V := by
    rw [hcardV]
    have h36 : ∀ n : ℕ, 14 ≤ n → 36 * n ^ 2 < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [pow_succ]
        calc 36 * (m + 1) ^ 2 ≤ 2 * (36 * m ^ 2) := by nlinarith
          _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by norm_num)
          _ = 2 ^ m * 2 := mul_comm _ _
    rcases eq_or_lt_of_le he with rfl | he2
    · rw [one_mul, pow_one]
      calc (6 * r) ^ 2 = 36 * r ^ 2 := by ring
        _ ≤ 36 * a0 ^ 2 := Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left hr_le_a0 2)
        _ < 2 ^ a0 := h36 a0 ha0
        _ ≤ p ^ a0 := Nat.pow_le_pow_left hp2 a0
    · have hq4 : 4 ≤ p ^ e := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
      have he_lt_q : e < p ^ e := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp2 e)
      have h36_a0 : 36 * a0 ^ 2 < (p ^ e) ^ (a0 - 2) := by
        have h2a : 36 * a0 ^ 2 < 2 ^ a0 := h36 a0 ha0
        have hpow_le : 2 ^ a0 ≤ 4 ^ (a0 - 2) := by
          have : 4 ^ (a0 - 2) = 2 ^ (2 * (a0 - 2)) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          rw [this]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le (lt_of_lt_of_le h2a hpow_le) (Nat.pow_le_pow_left hq4 _)
      have hpow_split : (p ^ e) ^ (a0 - 2) * (p ^ e) ^ 2 = (p ^ e) ^ a0 := by
        rw [← pow_add, show a0 - 2 + 2 = a0 by omega]
      calc (6 * (e * r)) ^ 2 = (36 * r ^ 2) * e ^ 2 := by ring
        _ ≤ (36 * a0 ^ 2) * e ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left hr_le_a0 2))
        _ < (p ^ e) ^ (a0 - 2) * (p ^ e) ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_le h36_a0 (Nat.pow_le_pow_left he_lt_q.le 2) (pow_pos (by omega) 2)
        _ = (p ^ e) ^ a0 := hpow_split
  have hcstar_mem : ({0, v, w} : Finset V) ∈ Geometry.Cstar G' := by
    refine ⟨?_, 0, by simp, v, by simp, hv0.symm, lt_of_le_of_lt (Nat.pow_le_pow_left hsNum_le 2) hsq_lt⟩
    rw [Finset.card_insert_of_notMem, Finset.card_pair hwv.symm]
    simp [hv0.symm, hw0.symm]
  exact hnot_col (hcstar 0 v w hv0.symm hw0.symm hwv.symm hcstar_mem)

/-! ### 3. Main classical-group certifications (`Ω(V, Q) ≤ G₀` and `SU(V, B) ≤ G₀`) -/

private theorem vtrans_and_gammaL_implies_AGammaL {K K' : Type*} [Field K] [Field K']
    [Algebra K K'] {a0 : ℕ} [Module K' (Fin a0 → K)] [IsScalarTower K K' (Fin a0 → K)]
    {G' : Subgroup (Perm (Fin a0 → K))}
    (hAGL_K : G' ≤ AGammaL K (Fin a0 → K))
    (hVT : VTrans K a0 ≤ G')
    (hG0_K' : (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)) ≤
      GammaL K' (Fin a0 → K)) :
    G' ≤ AGammaL K' (Fin a0 → K) := by
  intro g hg
  obtain ⟨L, hL, b, hgb⟩ := hAGL_K hg
  have ht_mem : Equiv.addRight (-b) ∈ G' := hVT ⟨-b, rfl⟩
  let g₀ : Perm (Fin a0 → K) := Equiv.addRight (-b) * g
  have hg₀_mem : g₀ ∈ G' := G'.mul_mem ht_mem hg
  have hg₀_eq : g₀ = L := Equiv.ext fun x => by
    change g x + (-b) = L x
    rw [hgb]; abel
  have hg₀_fix : g₀ 0 = 0 := by
    rw [hg₀_eq]
    obtain ⟨σ, hadd, hsmul⟩ := hL
    have := hsmul 0 0; simpa using this
  have hL_K' : L ∈ GammaL K' (Fin a0 → K) := by
    rw [← hg₀_eq]; exact hG0_K' ⟨hg₀_mem, hg₀_fix⟩
  exact ⟨L, hL_K', b, hgb⟩

/-- Orthogonal group certification (`a0 ≥ 15`): once `VTrans ≤ G' ≤ AGammaL` and `G₀ ≤ ΓO(V, Q)`
with `|G₀| > q^(7 a0)`, orbit bound `q^a0 ≤ 4 q^2 |G₀ · v|`, and `Cstar G'` containing only
`K`-collinear triples, Aschbacher's theorem forces `Ω(V, Q) ≤ G₀`. -/
theorem omegaV_le_g0_of_vtrans_and_orbits (hPrimLit : PrimitiveLiterature)
    {p e a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p e)] (he : 1 ≤ e) (ha0 : 15 ≤ a0)
    (Q : QuadraticForm (GaloisField p e) (Fin a0 → GaloisField p e))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G' : Subgroup (Perm (Fin a0 → GaloisField p e))}
    (hAGL : G' ≤ AGammaL (GaloisField p e) (Fin a0 → GaloisField p e))
    (hVT : VTrans (GaloisField p e) a0 ≤ G')
    (hG0_Gam : (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) ≤
      GammaOV (GaloisField p e) (Fin a0 → GaloisField p e) Q)
    (hcard : (p ^ e) ^ (7 * a0) <
      Nat.card ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)))
    (horb : ∀ v : Fin a0 → GaloisField p e, v ≠ 0 →
      (p ^ e) ^ a0 ≤ 4 * (p ^ e) ^ 2 *
        Nat.card (MulAction.orbit ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p e, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p e)) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p e) x y z) :
    OmegaV (GaloisField p e) (Fin a0 → GaloisField p e) Q ≤
      (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p e)) (0 : Fin a0 → GaloisField p e)) := by
  let K := GaloisField p e; let V := Fin a0 → K
  let G₀ := G' ⊓ MulAction.stabilizer (Perm V) (0 : V)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ p ^ e :=
    calc 2 ≤ p ^ 1 := by simpa using hp2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have h4q2 : 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 4 := by
    have : 4 ≤ (p ^ e) ^ 2 := by nlinarith
    calc 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 2 * (p ^ e) ^ 2 := Nat.mul_le_mul_right _ this
      _ = (p ^ e) ^ 4 := by ring
  have hG0_GL : G₀ ≤ GammaL K V := hG0_Gam.trans fun _ h => h.1
  have hcard6 : (p ^ e) ^ (6 * a0) < Nat.card G₀ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hcard
  by_contra hnot
  rcases hPrimLit.aschbacher.2.2.2 p e a0 Q G₀ he (by omega) hQnd hG0_Gam hnot with
    hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M_S, hG0M, _, hS⟩
  · exact not_C1_of_GammaOV_orbit he Q hQnd hG0_Gam horb (by
      calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ 4 * (p ^ e) ^ (a0 / 2) :=
            Nat.mul_le_mul_right _ h4q2
        _ = (p ^ e) ^ (4 + a0 / 2) := (pow_add _ _ _).symm
        _ ≤ (p ^ e) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)) hC1
  · refine not_C2_of_orbit he horb ?_ ?_ (isAschbacherC2_of_C2Form hC2)
    · have h4a : 4 * a0 < 2 ^ (a0 - 3) := by
        have h4ag : ∀ n : ℕ, 15 ≤ n → 4 * n < 2 ^ (n - 3) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
        exact h4ag a0 ha0
      calc 4 * (p ^ e) ^ 2 * (a0 * (p ^ e - 1)) < 4 * a0 * (p ^ e) ^ 3 := by
            have : p ^ e - 1 < p ^ e := by omega
            have : 0 < 4 * (p ^ e) ^ 2 * a0 := by positivity
            nlinarith
        _ < (p ^ e) ^ (a0 - 3) * (p ^ e) ^ 3 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h4a (Nat.pow_le_pow_left hq2 _)) (by positivity)
        _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - 3 + 3 = a0 by omega]
    · have h2a : 2 * a0 < 2 ^ (a0 - a0 / 2 - 2) := by
        have haux : ∀ j : ℕ, 7 ≤ j → 4 * j + 2 < 2 ^ (j - 2) := fun j hj => by
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ r hr ihr => rw [show r + 1 - 2 = (r - 2) + 1 by omega, pow_succ]; omega
        exact lt_of_le_of_lt (by omega) (lt_of_lt_of_le (haux (a0 / 2) (by omega))
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      exact le_of_lt (by
        calc 4 * (p ^ e) ^ 2 * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
            = (4 * (a0 / 2)) * ((p ^ e) ^ (a0 / 2) * (p ^ e) ^ 2) := by ring
          _ ≤ 2 * a0 * (p ^ e) ^ (a0 / 2 + 2) := by rw [← pow_add]; exact Nat.mul_le_mul_right _ (by omega)
          _ < (p ^ e) ^ (a0 - a0 / 2 - 2) * (p ^ e) ^ (a0 / 2 + 2) :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h2a (Nat.pow_le_pow_left hq2 _)) (by positivity)
          _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 2 + (a0 / 2 + 2) = a0 by omega])
  · rcases hC3 with ⟨K', _, _, _, _, _, r, hr, hfin, _, -, -, hGam'⟩ |
      ⟨K', _, _, _, _, _, hfin, _, _, -, -, -, -, hGam'⟩
    · exact not_C3_of_AGammaL_cstar he (by omega) hcstar K' hr hfin
        (vtrans_and_gammaL_implies_AGammaL hAGL hVT (hGam'.trans fun _ h => h.1))
    · exact not_C3_of_AGammaL_cstar he (by omega) hcstar K' Nat.prime_two hfin
        (vtrans_and_gammaL_implies_AGammaL hAGL hVT (hGam'.trans fun _ h => h.1))
  · refine not_C4_of_orbit he horb ?_ (isAschbacherC4_of_C4O hC4)
    calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (2 + a0 / 2) ≤ (p ^ e) ^ 4 * (p ^ e) ^ (2 + a0 / 2) := Nat.mul_le_mul_right _ h4q2
      _ = (p ^ e) ^ (6 + a0 / 2) := by rw [← pow_add]; congr 1; omega
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · refine not_C5_of_orbit he (by omega) horb ?_ (isAschbacherC5_of_C5O hC5)
    intro he2
    have hq4 : 4 ≤ p ^ e := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
    calc (4 * (p ^ e) ^ 2 * (p ^ e - 1)) ^ 2 < ((p ^ e) ^ 4) ^ 2 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          calc 4 * (p ^ e) ^ 2 * (p ^ e - 1) ≤ (p ^ e) * (p ^ e) ^ 2 * (p ^ e - 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hq4)
            _ < (p ^ e) * (p ^ e) ^ 2 * (p ^ e) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = (p ^ e) ^ 4 := by ring
      _ = (p ^ e) ^ 8 := by ring
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · exact not_C6_of_card he (by omega) hG0_GL hcard6 hC6
  · exact not_C7_of_card he (by omega) hG0_GL hcard6 hC7
  · refine not_ClassS_of_card_and_orbit hPrimLit.liebeckClassS he (by omega) hG0M hS hcard6 horb ?_
    intro he1; subst he1; rw [pow_one]
    have h4a : 4 * (a0 + 2) * (a0 + 2) < 2 ^ (a0 - 3) := by
      have h4ag : ∀ n : ℕ, 15 ≤ n → 4 * (n + 2) * (n + 2) < 2 ^ (n - 3) := fun n hn => by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]
          have : 4 * (m + 1 + 2) * (m + 1 + 2) ≤ 2 * (4 * (m + 2) * (m + 2)) := by nlinarith
          omega
      exact h4ag a0 ha0
    calc 4 * p ^ 2 * ((p - 1) * ((a0 + 2) * (a0 + 2))) < (4 * (a0 + 2) * (a0 + 2)) * p ^ 3 := by
          have : p - 1 < p := by omega
          have : 0 < 4 * p ^ 2 * ((a0 + 2) * (a0 + 2)) := by positivity
          nlinarith
      _ < p ^ (a0 - 3) * p ^ 3 := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h4a (Nat.pow_le_pow_left hp2 _)) (by positivity)
      _ = p ^ a0 := by rw [← pow_add, show a0 - 3 + 3 = a0 by omega]

/-- Unitary group certification (`a0 ≥ 14`, `e = 2 * f0`): once `VTrans ≤ G' ≤ AGammaL` and
`G₀ ≤ ΓU(V, B)` with `|G₀| > q^(7 a0)`, orbit bound `q^a0 ≤ 4 q^2 |G₀ · v|`, and `Cstar G'`
containing only `K`-collinear triples, Aschbacher's theorem forces `SU(V, B) ≤ G₀`. -/
theorem suV_le_g0_of_vtrans_and_orbits (hPrimLit : PrimitiveLiterature)
    {p f0 a0 : ℕ} [Fact p.Prime] [Fintype (GaloisField p (2 * f0))] (hf0 : 1 ≤ f0) (ha0 : 14 ≤ a0)
    {σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0)}
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {B : (Fin a0 → GaloisField p (2 * f0)) → (Fin a0 → GaloisField p (2 * f0)) → GaloisField p (2 * f0)}
    (hB : IsHermitianForm σ B)
    {G' : Subgroup (Perm (Fin a0 → GaloisField p (2 * f0)))}
    (hAGL : G' ≤ AGammaL (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)))
    (hVT : VTrans (GaloisField p (2 * f0)) a0 ≤ G')
    (hG0_Gam : (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0))) (0 : Fin a0 → GaloisField p (2 * f0))) ≤
      GammaUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B)
    (hcard : (p ^ (2 * f0)) ^ (7 * a0) <
      Nat.card ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0))) (0 : Fin a0 → GaloisField p (2 * f0))))
    (horb : ∀ v : Fin a0 → GaloisField p (2 * f0), v ≠ 0 →
      (p ^ (2 * f0)) ^ a0 ≤ 4 * (p ^ (2 * f0)) ^ 2 *
        Nat.card (MulAction.orbit ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0))) (0 : Fin a0 → GaloisField p (2 * f0))) v))
    (hcstar : ∀ x y z : Fin a0 → GaloisField p (2 * f0), x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p (2 * f0))) ∈ Geometry.Cstar G' →
      AffOnLine (K := GaloisField p (2 * f0)) x y z) :
    SUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B ≤
      (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0))) (0 : Fin a0 → GaloisField p (2 * f0))) := by
  let e := 2 * f0
  let K := GaloisField p e; let V := Fin a0 → K
  let G₀ := G' ⊓ MulAction.stabilizer (Perm V) (0 : V)
  have he : 1 ≤ e := by omega
  have he2 : 2 ≤ e := by omega
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq4 : 4 ≤ p ^ e :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
  have h4q2 : 4 * (p ^ e) ^ 2 ≤ (p ^ e) ^ 3 := by
    calc 4 * (p ^ e) ^ 2 ≤ (p ^ e) * (p ^ e) ^ 2 := Nat.mul_le_mul_right _ hq4
      _ = (p ^ e) ^ 3 := by ring
  have hG0_GL : G₀ ≤ GammaL K V := hG0_Gam.trans fun _ h => h.1
  have hcard6 : (p ^ e) ^ (6 * a0) < Nat.card G₀ :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hcard
  by_contra hnot
  rcases hPrimLit.aschbacher.2.2.1 p f0 a0 σ B G₀ hf0 (by omega) hσ hne hB hG0_Gam hnot with
    hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M_S, hG0M, _, hS⟩
  · exact not_C1_of_GammaUV_orbit he hB hG0_Gam horb (by
      calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2) ≤ (p ^ e) ^ 3 * (p ^ e) ^ (a0 / 2) :=
            Nat.mul_le_mul_right _ h4q2
        _ = (p ^ e) ^ (3 + a0 / 2) := (pow_add _ _ _).symm
        _ ≤ (p ^ e) ^ a0 := Nat.pow_le_pow_right (by omega) (by omega)) hC1
  · refine not_C2_of_orbit he horb ?_ ?_ (isAschbacherC2_of_C2Form hC2)
    · have ha_lt : a0 < 4 ^ (a0 - 4) := by
        have hag : ∀ n : ℕ, 14 ≤ n → n < 4 ^ (n - 4) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ]; omega
        exact hag a0 ha0
      calc 4 * (p ^ e) ^ 2 * (a0 * (p ^ e - 1)) < a0 * (p ^ e) ^ 4 := by
            have : 4 * (p ^ e) ^ 2 * (p ^ e - 1) < (p ^ e) ^ 4 := by
              calc 4 * (p ^ e) ^ 2 * (p ^ e - 1) ≤ (p ^ e) ^ 3 * (p ^ e - 1) := Nat.mul_le_mul_right _ h4q2
                _ < (p ^ e) ^ 3 * (p ^ e) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
                _ = (p ^ e) ^ 4 := by ring
            have ha_pos : 0 < a0 := by omega
            nlinarith
        _ < (p ^ e) ^ (a0 - 4) * (p ^ e) ^ 4 :=
            Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_left hq4 _)) (by positivity)
        _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - 4 + 4 = a0 by omega]
    · have ha_lt : a0 / 2 < 4 ^ (a0 - a0 / 2 - 3) := by
        have h1 : ∀ n : ℕ, 7 ≤ n → n < 4 ^ (n - 3) := fun n hn => by
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [show m + 1 - 3 = (m - 3) + 1 by omega, pow_succ]; omega
        exact lt_of_lt_of_le (h1 (a0 / 2) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact le_of_lt (by
        calc 4 * (p ^ e) ^ 2 * ((a0 / 2) * (p ^ e) ^ (a0 / 2))
            = (a0 / 2) * (4 * (p ^ e) ^ 2 * (p ^ e) ^ (a0 / 2)) := by ring
          _ ≤ (a0 / 2) * ((p ^ e) ^ 3 * (p ^ e) ^ (a0 / 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4q2)
          _ = (a0 / 2) * (p ^ e) ^ (a0 / 2 + 3) := by rw [← pow_add, add_comm 3]
          _ < (p ^ e) ^ (a0 - a0 / 2 - 3) * (p ^ e) ^ (a0 / 2 + 3) :=
              Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_left hq4 _)) (by positivity)
          _ = (p ^ e) ^ a0 := by rw [← pow_add, show a0 - a0 / 2 - 3 + (a0 / 2 + 3) = a0 by omega])
  · obtain ⟨K', _, _, _, _, _, r, hr, -, hfin, _, _, -, -, -, -, -, hGam'⟩ := hC3
    exact not_C3_of_AGammaL_cstar he ha0 hcstar K' hr hfin
      (vtrans_and_gammaL_implies_AGammaL hAGL hVT (hGam'.trans fun _ h => h.1))
  · refine not_C4_of_orbit he horb ?_ (isAschbacherC4_of_C4U hC4)
    calc 4 * (p ^ e) ^ 2 * (p ^ e) ^ (2 + a0 / 2) ≤ (p ^ e) ^ 3 * (p ^ e) ^ (2 + a0 / 2) := Nat.mul_le_mul_right _ h4q2
      _ = (p ^ e) ^ (5 + a0 / 2) := by rw [← pow_add]; congr 1; omega
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · refine not_C5_of_orbit he (by omega) horb ?_ (isAschbacherC5_of_C5U hC5)
    intro _
    calc (4 * (p ^ e) ^ 2 * (p ^ e - 1)) ^ 2 < ((p ^ e) ^ 4) ^ 2 := by
          apply Nat.pow_lt_pow_left _ (by norm_num)
          calc 4 * (p ^ e) ^ 2 * (p ^ e - 1) ≤ (p ^ e) ^ 3 * (p ^ e - 1) := Nat.mul_le_mul_right _ h4q2
            _ < (p ^ e) ^ 3 * (p ^ e) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
            _ = (p ^ e) ^ 4 := by ring
      _ = (p ^ e) ^ 8 := by ring
      _ < (p ^ e) ^ a0 := Nat.pow_lt_pow_right (by omega) (by omega)
  · exact not_C6_of_card he ha0 hG0_GL hcard6 hC6
  · exact not_C7_of_card he ha0 hG0_GL hcard6 hC7
  · exact not_ClassS_of_card_and_orbit hPrimLit.liebeckClassS he ha0 hG0M hS hcard6 horb (fun _ => by omega)

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

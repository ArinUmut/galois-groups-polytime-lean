import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundLift

/-!
# Order Bounds and Normalizer Containment for `IsF3ClBGe2Gal`

Proves:
1. Unified triangular upper bound `c2_card_isometry_le_pow_tri`: any subgroup of `GL(a₀, K)`
   preserving a nondegenerate sesquilinear/bilinear form `Φ` has order `≤ |K|^(a₀(a₀+1)/2)`.
2. `c2_norm_Sp_le_GammaSp`, `c2_norm_SUV_le_GammaUV`, `c2_norm_OmegaV_le_GammaOV`: every
   `gA ∈ GammaL(A)` normalizing `X ∈ {Sp, SUV, OmegaV}` (`a₀ ≥ 14`) lies in `GammaSp / GammaUV / GammaOV`.
3. `c2_isF3ClBGe2_bounds`: from `IsF3ClBGe2Gal f ℓ`, proves `14 ≤ a₀ ∧ 6 * b ≤ a₀` for all 4 types,
   and `26 ≤ a₀ ∧ 12 * b ≤ a₀` together with `G''`-preservation of the polar form for `Sp, SU, Ω`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Polynomial LinearAlgebra.Projectivization
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 0: Dot-notation accessors for `IsHermitianForm` -/

lemma _root_.GaloisGroups.E2E.IsHermitianForm.add_right {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y z : V) : H x (y + z) = H x y + H x z := hH.1 x y z

lemma _root_.GaloisGroups.E2E.IsHermitianForm.smul_right {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x : V) (c : K) (y : V) : H x (c • y) = c * H x y := hH.2.1 c x y

lemma _root_.GaloisGroups.E2E.IsHermitianForm.herm_symm {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y : V) : H x y = σ (H y x) := hH.2.2.1 x y

lemma _root_.GaloisGroups.E2E.IsHermitianForm.conj_symm {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y : V) : σ (H x y) = H y x := (hH.2.2.1 y x).symm

lemma _root_.GaloisGroups.E2E.IsHermitianForm.nondeg {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x : V) (h : ∀ y, H x y = 0) : x = 0 := hH.2.2.2 x h

lemma _root_.GaloisGroups.E2E.IsHermitianForm.add_left {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y z : V) : H (x + y) z = H x z + H y z := by
  rw [hH.herm_symm, hH.add_right, map_add, ← hH.herm_symm, ← hH.herm_symm]

lemma _root_.GaloisGroups.E2E.IsHermitianForm.smul_left {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (c : K) (x y : V) : H (c • x) y = σ c * H x y := by
  rw [hH.herm_symm, hH.smul_right, map_mul, ← hH.herm_symm]

lemma _root_.GaloisGroups.E2E.IsHermitianForm.zero_right {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x : V) : H x 0 = 0 := by
  have h := hH.smul_right x 0 0; simpa using h

lemma _root_.GaloisGroups.E2E.IsHermitianForm.zero_left {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (y : V) : H 0 y = 0 := by
  rw [hH.herm_symm, hH.zero_right, map_zero]

lemma _root_.GaloisGroups.E2E.IsHermitianForm.neg_right {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y : V) : H x (-y) = -H x y := by
  have h := hH.smul_right x (-1) y; simpa using h

lemma _root_.GaloisGroups.E2E.IsHermitianForm.neg_left {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {σ : K ≃+* K} {H : V → V → K}
    (hH : IsHermitianForm σ H) (x y : V) : H (-x) y = -H x y := by
  rw [hH.herm_symm, hH.neg_right, map_neg, ← hH.herm_symm]

/-! ### Section 1: Unified triangular order bound `|Aut(V, Φ)| ≤ |K|^(a₀(a₀+1)/2)` -/

/-- For any finite field `K`, any automorphism `σ : K ≃+* K` with `σ.symm = σ`, and any
`σ`-sesquilinear nondegenerate form `Φ : (Fin a₀ → K) → (Fin a₀ → K) → K` (`K`-linear in the
second argument, `σ`-semilinear in the first), any subgroup `H ≤ GL(a₀, K)` preserving `Φ`
has cardinality `≤ (Fintype.card K)^(a₀ * (a₀ + 1) / 2)`. -/
lemma c2_card_isometry_le_pow_tri {K : Type*} [Field K] [Fintype K] {a₀ : ℕ}
    (σ : K ≃+* K) (hσ : σ.symm = σ)
    (Φ : (Fin a₀ → K) → (Fin a₀ → K) → K)
    (hadd₁ : ∀ u₁ u₂ v, Φ (u₁ + u₂) v = Φ u₁ v + Φ u₂ v)
    (hsmul₁ : ∀ c u v, Φ (c • u) v = σ c * Φ u v)
    (hadd₂ : ∀ u v₁ v₂, Φ u (v₁ + v₂) = Φ u v₁ + Φ u v₂)
    (hsmul₂ : ∀ u c v, Φ u (c • v) = c * Φ u v)
    (hnd : ∀ u, (∀ v, Φ u v = 0) → u = 0)
    (H : Subgroup (Perm (Fin a₀ → K)))
    (hH_lin : H ≤ GLV K (Fin a₀ → K))
    (hH_pres : ∀ g ∈ H, ∀ u v, Φ (g u) (g v) = Φ u v) :
    Nat.card H ≤ (Fintype.card K) ^ (a₀ * (a₀ + 1) / 2) := by
  classical
  let V := Fin a₀ → K
  let q := Fintype.card K
  let e : Fin a₀ → V := fun i => Pi.single i 1
  -- Embed `H` into tuples `v : Fin a₀ → V` via `g ↦ fun i => g (e i)` satisfying `Φ (v i) (v j) = Φ (e i) (e j)` and linear independence
  let T (k : ℕ) (hk : k ≤ a₀) : Set (Fin k → V) :=
    {v | LinearIndependent K v ∧ ∀ i j : Fin k, Φ (v i) (v j) = Φ (e ⟨i.1, by omega⟩) (e ⟨j.1, by omega⟩)}
  have hT_card : ∀ (k : ℕ) (hk : k ≤ a₀),
      Nat.card (T k hk) ≤ q ^ (∑ i : Fin k, (a₀ - i.1)) := by
    intro k; induction k with
    | zero =>
      intro hk
      haveI : Fintype (T 0 hk) := Fintype.ofFinite _
      have hsub : Subsingleton (T 0 hk) := ⟨fun a b => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      have hle : Nat.card (T 0 hk) ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.2 hsub
      simpa using hle
    | succ k ih =>
      intro hk
      let proj : T (k + 1) hk → T k (by omega) := fun v =>
        ⟨fun i => v.1 i.castSucc, v.2.1.comp Fin.castSucc (Fin.castSucc_injective k),
          fun i j => v.2.2 i.castSucc j.castSucc⟩
      have hfib : ∀ w : T k (by omega), Nat.card {v : T (k + 1) hk // proj v = w} ≤ q ^ (a₀ - k) := by
        intro w
        -- Any `v` in the fiber over `w` is determined by `v.1 (Fin.last k)`, which satisfies `L_w (v.1 last) = rhs`
        let L : V →ₗ[K] (Fin k → K) :=
          { toFun := fun x j => Φ (w.1 j) x
            map_add' := fun x y => funext fun j => hadd₂ (w.1 j) x y
            map_smul' := fun c x => funext fun j => hsmul₂ (w.1 j) c x }
        have hL_surj : Function.Surjective L := by
          -- Equivalently, `Module.finrank K (LinearMap.range L) = k` via complementary projection
          by_contra hns
          have hne_top : LinearMap.range L ≠ ⊤ := fun htop => hns fun y => LinearMap.mem_range.1 (htop ▸ trivial)
          obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.range L)
          have hU_ne : U ≠ ⊥ := fun hbot => hne_top (by have := hU.sup_eq_top; rwa [hbot, sup_bot_eq] at this)
          obtain ⟨u0, hu0U, hu0_nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
          obtain ⟨j0, hj0⟩ : ∃ j0 : Fin k, u0 j0 ≠ 0 := by by_contra h; push Not at h; exact hu0_nz (funext h)
          let pU := Submodule.linearProjOfIsCompl U (LinearMap.range L) hU.symm
          let φ : (Fin k → K) →ₗ[K] K := (LinearMap.proj j0).comp (U.subtype.comp pU)
          let cs : Fin k → K := fun j => φ (Pi.single j 1)
          have hcs_nz : cs ≠ 0 := fun h0 => hj0 (by
            have h1 : φ u0 = u0 j0 := by
              change ((U.subtype (pU u0)) j0) = u0 j0
              rw [show pU u0 = ⟨u0, hu0U⟩ from Submodule.linearProjOfIsCompl_apply_left hU.symm ⟨u0, hu0U⟩]; rfl
            have hu_exp : u0 = ∑ j : Fin k, u0 j • Pi.single j (1 : K) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
            have h2 : φ u0 = 0 := by
              rw [hu_exp, map_sum]; exact Finset.sum_eq_zero fun j _ => by
                rw [map_smul, smul_eq_mul, show φ (Pi.single j 1) = 0 from congrFun h0 j, mul_zero]
            exact h1.symm.trans h2)
          have horth : ∀ x : V, Φ (∑ j : Fin k, σ (cs j) • w.1 j) x = 0 := fun x => by
            have h1 : Φ (∑ j : Fin k, σ (cs j) • w.1 j) x = ∑ j : Fin k, cs j * Φ (w.1 j) x := by
              have hsum : ∀ (s : Finset (Fin k)) (g : Fin k → V),
                  Φ (∑ j ∈ s, g j) x = ∑ j ∈ s, Φ (g j) x := fun s g => by
                induction s using Finset.induction_on with
                | empty =>
                  have h0 := hadd₁ 0 0 x; rw [add_zero] at h0
                  simpa using (add_left_cancel (a := Φ 0 x) (by rw [add_zero]; exact h0.symm))
                | insert a s ha ihs => rw [Finset.sum_insert ha, hadd₁, ihs, Finset.sum_insert ha]
              rw [hsum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [hsmul₁]; congr 1
              have hss : σ (σ (cs j)) = cs j := by
                have := RingEquiv.apply_symm_apply σ (cs j); rwa [hσ] at this
              exact hss
            rw [h1]
            have hφL : φ (L x) = 0 := by
              change ((U.subtype (pU (L x))) j0) = 0
              have h2 : pU (L x) = 0 := Submodule.linearProjOfIsCompl_apply_right hU.symm ⟨L x, ⟨x, rfl⟩⟩
              simp [h2]
            have hLx : L x = ∑ j : Fin k, L x j • Pi.single j (1 : K) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
            rw [hLx, map_sum] at hφL
            simpa [cs, L, map_smul, smul_eq_mul, mul_comm] using hφL
          have hlin0 : ∑ j : Fin k, σ (cs j) • w.1 j = 0 := hnd _ horth
          have hzero := (Fintype.linearIndependent_iff.1 w.2.1) (fun j => σ (cs j)) hlin0
          exact hcs_nz (funext fun j => (map_eq_zero σ).1 (hzero j))
        have hker_dim : Module.finrank K (LinearMap.ker L) = a₀ - k := by
          have hrk := LinearMap.finrank_range_add_finrank_ker L
          rw [LinearMap.range_eq_top.2 hL_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk; omega
        by_cases hemp : IsEmpty {v : T (k + 1) hk // proj v = w}
        · haveI := hemp; haveI : Fintype {v : T (k + 1) hk // proj v = w} := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]; exact Nat.zero_le _
        · rw [not_isEmpty_iff] at hemp
          obtain ⟨v0⟩ := hemp
          let toKer : {v : T (k + 1) hk // proj v = w} → LinearMap.ker L := fun v =>
            ⟨v.1.1 (Fin.last k) - v0.1.1 (Fin.last k), by
              change L (v.1.1 (Fin.last k) - v0.1.1 (Fin.last k)) = 0
              ext j; simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
              have hsub : Φ (w.1 j) (v.1.1 (Fin.last k) - v0.1.1 (Fin.last k)) =
                  Φ (w.1 j) (v.1.1 (Fin.last k)) - Φ (w.1 j) (v0.1.1 (Fin.last k)) := by
                have hneg : Φ (w.1 j) (-v0.1.1 (Fin.last k)) = -Φ (w.1 j) (v0.1.1 (Fin.last k)) := by
                  simpa using hsmul₂ (w.1 j) (-1 : K) (v0.1.1 (Fin.last k))
                rw [sub_eq_add_neg, hadd₂, hneg, ← sub_eq_add_neg]
              rw [hsub]
              have h1 : w.1 j = v.1.1 j.castSucc := (congrFun (congrArg Subtype.val v.2) j).symm
              have h2 : w.1 j = v0.1.1 j.castSucc := (congrFun (congrArg Subtype.val v0.2) j).symm
              rw [h1, v.1.2.2 j.castSucc (Fin.last k)]
              conv_lhs => arg 2; rw [← h1, h2, v0.1.2.2 j.castSucc (Fin.last k)]
              exact sub_self _⟩
          have hinj : Function.Injective toKer := fun v₁ v₂ h => by
            have hlast : v₁.1.1 (Fin.last k) = v₂.1.1 (Fin.last k) :=
              sub_left_injective (congrArg Subtype.val h)
            refine Subtype.ext (Subtype.ext (funext fun i => ?_))
            refine Fin.lastCases hlast (fun j => ?_) i
            exact (congrFun (congrArg Subtype.val (v₁.2.trans v₂.2.symm)) j)
          calc Nat.card {v : T (k + 1) hk // proj v = w}
              ≤ Nat.card (LinearMap.ker L) := Nat.card_le_card_of_injective toKer hinj
            _ = q ^ (a₀ - k) := by
                haveI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
                rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), hker_dim]
      -- Sum fiber sizes over `w : T k`
      haveI : Fintype (T (k + 1) hk) := Fintype.ofFinite _
      haveI : Fintype (T k (by omega)) := Fintype.ofFinite _
      have hcard_eq : Nat.card (T (k + 1) hk) = ∑ w : T k (by omega), Nat.card {v : T (k + 1) hk // proj v = w} := by
        rw [Nat.card_eq_fintype_card]
        have h1 := Fintype.card_sigma (α := fun w : T k (by omega) => {v : T (k + 1) hk // proj v = w})
        have heq : T (k + 1) hk ≃ Σ w : T k (by omega), {v : T (k + 1) hk // proj v = w} :=
          { toFun := fun v => ⟨proj v, ⟨v, rfl⟩⟩
            invFun := fun s => s.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨w, ⟨v, hv⟩⟩ => by subst hv; rfl }
        rw [Fintype.card_congr heq, h1]
        exact Finset.sum_congr rfl fun w _ => (Nat.card_eq_fintype_card).symm
      rw [hcard_eq]
      calc ∑ w : T k (by omega), Nat.card {v : T (k + 1) hk // proj v = w}
          ≤ ∑ _w : T k (by omega), q ^ (a₀ - k) := Finset.sum_le_sum fun w _ => hfib w
        _ = Nat.card (T k (by omega)) * q ^ (a₀ - k) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ q ^ (∑ i : Fin k, (a₀ - i.1)) * q ^ (a₀ - k) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = q ^ ((∑ i : Fin k, (a₀ - i.1)) + (a₀ - k)) := (pow_add _ _ _).symm
        _ = q ^ (∑ i : Fin (k + 1), (a₀ - i.1)) := by rw [Fin.sum_univ_castSucc]; simp
  -- Embed `H` into `T a₀ le_rfl`
  let emb : H → T a₀ le_rfl := fun g =>
    ⟨fun i => g.1 (e i), by
      obtain ⟨L, hL⟩ := hH_lin g.2
      have hLi : (fun i => g.1 (e i)) = fun i => L (Pi.basisFun K (Fin a₀) i) := funext fun i => by
        rw [← hL]; simp [e, Pi.basisFun_apply, linearToPerm]; rfl
      rw [hLi]; exact (Pi.basisFun K (Fin a₀)).linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.2 L.injective),
      fun i j => hH_pres g.1 g.2 (e i) (e j)⟩
  have hemb_inj : Function.Injective emb := fun g₁ g₂ h => by
    obtain ⟨L₁, hL₁⟩ := hH_lin g₁.2; obtain ⟨L₂, hL₂⟩ := hH_lin g₂.2
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have hbasis : ∀ i : Fin a₀, L₁ (e i) = L₂ (e i) := fun i => by
      have hi := congrFun (congrArg Subtype.val h) i
      change g₁.1 (e i) = g₂.1 (e i) at hi
      rw [← hL₁, ← hL₂] at hi; exact hi
    have hx : x = ∑ i : Fin a₀, x i • e i := by
      ext j; rw [Finset.sum_apply]; change x j = ∑ i : Fin a₀, x i * (Pi.single (M := fun _ => K) i (1 : K) j)
      simp [Pi.single_apply]
    change g₁.1 x = g₂.1 x; rw [← hL₁, ← hL₂]
    change L₁ x = L₂ x
    rw [hx, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hbasis i]
  have hsum_tri_gen : ∀ m : ℕ, ∑ i : Fin m, (m - i.1) = m * (m + 1) / 2 := fun m => by
    have h2 : 2 * ∑ i : Fin m, (m - i.1) = m * (m + 1) := by
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Fin.sum_univ_succ]
        have hsub : ∀ i : Fin n, n + 1 - i.succ.1 = n - i.1 := fun i => by simp
        simp_rw [Fin.val_zero, Nat.sub_zero, hsub]
        rw [mul_add, ih]; ring
    omega
  have hsum_tri : ∑ i : Fin a₀, (a₀ - i.1) = a₀ * (a₀ + 1) / 2 := hsum_tri_gen a₀
  calc Nat.card H ≤ Nat.card (T a₀ le_rfl) := Nat.card_le_card_of_injective emb hemb_inj
    _ ≤ q ^ (∑ i : Fin a₀, (a₀ - i.1)) := hT_card a₀ le_rfl
    _ = q ^ (a₀ * (a₀ + 1) / 2) := by rw [hsum_tri]

/-! ### Section 2: Normalizer containment `N_{GammaL}(X) ≤ Gamma{Sp,UV,OV}` (`a₀ ≥ 14`) -/

/-- Every `g ∈ GammaL(A)` normalizing `Sp(A, B)` (`a₀ ≥ 4`) lies in `GammaSp(A, B)`. -/
lemma c2_norm_Sp_le_GammaSp {K : Type*} [Field K] {a₀ : ℕ} (ha0 : 4 ≤ a₀)
    (B : LinearMap.BilinForm K (Fin a₀ → K)) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {g : Perm (Fin a₀ → K)} (hg : g ∈ GammaL K (Fin a₀ → K))
    (hnorm : ∀ x ∈ Sp K (Fin a₀ → K) B, g * x * g⁻¹ ∈ Sp K (Fin a₀ → K) B) :
    g ∈ GammaSp K (Fin a₀ → K) B := by
  classical
  let V := Fin a₀ → K
  obtain ⟨σ, hadd, hsmul⟩ := hg
  have hskew : ∀ a b : V, B a b = -B b a := fun a b =>
    eq_neg_of_add_eq_zero_right (by have := hAlt (a + b); simp [map_add, hAlt a, hAlt b] at this; exact this)
  have hg0 : g 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this
    exact (add_left_cancel (this.symm.trans (add_zero _).symm))
  have hB'_inv : ∀ x ∈ Sp K V B, ∀ u v : V, σ.symm (B (g (x u)) (g (x v))) = σ.symm (B (g u) (g v)) := by
    intro x hx u v
    obtain ⟨L, hLB, hLeq⟩ := hnorm x hx
    have hgx : g (x u) = L (g u) := by
      have h1 := congrArg (fun π : Perm V => π (g u)) hLeq
      change L (g u) = g (x (g.symm (g u))) at h1
      rw [g.symm_apply_apply] at h1; exact h1.symm
    have hgv : g (x v) = L (g v) := by
      have h1 := congrArg (fun π : Perm V => π (g v)) hLeq
      change L (g v) = g (x (g.symm (g v))) at h1
      rw [g.symm_apply_apply] at h1; exact h1.symm
    rw [hgx, hgv, hLB]
  let B' : LinearMap.BilinForm K V :=
    LinearMap.mk₂ K (fun u v => σ.symm (B (g u) (g v)))
      (fun u₁ u₂ v => by simp [hadd, map_add])
      (fun c u v => by simp [hsmul, map_smul, map_mul])
      (fun u v₁ v₂ => by simp [hadd, map_add])
      (fun c u v => by simp [hsmul, map_smul, map_mul])
  -- Transvection `T_{w, 1} ∈ Sp`: whenever `B u w = 0`, `B' u w = 0`!
  have horth_sub : ∀ u w : V, B u w = 0 → B' u w = 0 := fun u w huw => by
    by_cases hu0 : u = 0
    · rw [hu0]; simp
    by_cases hdep : ∃ c : K, w = c • u
    · obtain ⟨c, rfl⟩ := hdep
      change σ.symm (B (g u) (g (c • u))) = 0
      rw [hsmul, map_smul, smul_eq_mul, hAlt (g u), mul_zero, map_zero]
    · push Not at hdep
      -- Pick `v ∈ u^⊥` with `B v w = 1` (since `w ∉ ⟨u⟩` and `B` is nondegenerate!)
      have hv_ex : ∃ v : V, B u v = 0 ∧ B v w = 1 := by
        have hns : ¬ (LinearMap.ker (B u) ≤ LinearMap.ker (B w)) := fun hle => by
          obtain ⟨f0, hf0⟩ : ∃ f0, B u f0 ≠ 0 := by by_contra h; push Not at h; exact hu0 (hNd.1 u h)
          let c := B w f0 * (B u f0)⁻¹
          have hw_eq : w = c • u := sub_eq_zero.1 (hNd.1 (w - c • u) fun x => by
            have hk : x - (B u x * (B u f0)⁻¹) • f0 ∈ LinearMap.ker (B u) := by
              change B u (x - (B u x * (B u f0)⁻¹) • f0) = 0
              rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
            have hkw : B w (x - (B u x * (B u f0)⁻¹) • f0) = 0 := hle hk
            simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hkw ⊢
            have h1 := sub_eq_zero.1 hkw; simp only [c]; rw [h1]; ring)
          exact hdep c hw_eq
        rw [SetLike.not_le_iff_exists] at hns
        obtain ⟨v0, hv0u, hv0w⟩ := hns
        have hBwv : B v0 w ≠ 0 := fun h => hv0w (by change B w v0 = 0; rw [hskew w v0, h, neg_zero])
        exact ⟨(B v0 w)⁻¹ • v0, by rw [map_smul, smul_eq_mul, hv0u, mul_zero],
          by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hBwv]⟩
      obtain ⟨v, hBuv, hBvw⟩ := hv_ex
      let T : V ≃ₗ[K] V := LinearEquiv.ofLinear
        { toFun := fun x => x + B x w • w
          map_add' := fun x y => by simp [map_add, add_smul]; abel
          map_smul' := fun r x => by simp [smul_add, smul_smul] }
        { toFun := fun x => x + (-B x w) • w
          map_add' := fun x y => by simp [map_add, add_smul]; abel
          map_smul' := fun r x => by simp [smul_add, smul_smul] }
        (LinearMap.ext fun x => by
          change (x + (-B x w) • w) + B (x + (-B x w) • w) w • w = x
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_smul]; abel)
        (LinearMap.ext fun x => by
          change (x + B x w • w) + (-B (x + B x w • w) w) • w = x
          rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hAlt w, mul_zero, add_zero, neg_smul]; abel)
      have hT_Sp : T.toEquiv ∈ Sp K V B := ⟨T, fun x y => by
        change B (x + B x w • w) (y + B y w • w) = B x y
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hAlt w, mul_zero, add_zero, hskew w y]; ring, rfl⟩
      have hTu : T.toEquiv u = u := by change u + B u w • w = u; simp [huw]
      have hTv : T.toEquiv v = v + w := by change v + B v w • w = v + w; simp [hBvw]
      have hinv := hB'_inv T.toEquiv hT_Sp u v
      change B' (T.toEquiv u) (T.toEquiv v) = B' u v at hinv
      rw [hTu, hTv, map_add] at hinv
      exact add_left_cancel (hinv.trans (add_zero _).symm)
  -- `ker(B u) ⊆ ker(B' u)` for all `u` ⇒ `B' = c • B` for a single scalar `c ≠ 0`!
  have hrow_prop : ∀ u : V, u ≠ 0 → ∃ c : K, ∀ v : V, B' u v = c * B u v := fun u hu => by
    obtain ⟨f0, hf0⟩ : ∃ f0, B u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
    refine ⟨B' u f0 * (B u f0)⁻¹, fun v => ?_⟩
    have h0 : B' u (v - (B u v * (B u f0)⁻¹) • f0) = 0 := horth_sub u _ (by
      rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring)
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0; rw [h0]; ring
  let e0 : V := Pi.single ⟨0, by omega⟩ 1
  have he0_nz : e0 ≠ 0 := fun h => by
    have h0 : e0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [e0] at h0
  obtain ⟨c0, hc0⟩ := hrow_prop e0 he0_nz
  have hB'_eq : ∀ u v : V, B' u v = c0 * B u v := by
    intro u
    by_cases hu : u = 0
    · intro v; rw [hu]; simp
    · obtain ⟨cu, hcu⟩ := hrow_prop u hu
      have hceq : cu = c0 := by
        by_cases hdep : ∃ r : K, u = r • e0
        · obtain ⟨r, rfl⟩ := hdep
          have hr : r ≠ 0 := fun h0 => hu (by simp [h0])
          obtain ⟨f0, hf0⟩ : ∃ f0, B e0 f0 ≠ 0 := by by_contra h; push Not at h; exact he0_nz (hNd.1 e0 h)
          have h1 := hcu f0
          rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hc0 f0] at h1
          exact mul_right_cancel₀ (mul_ne_zero hr hf0) (by linear_combination -h1)
        · push Not at hdep
          obtain ⟨c_sum, hcsum⟩ := hrow_prop (u + e0) (fun h0 => hdep (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0))
          -- Pick `v1` with `B u v1 = 1, B e0 v1 = 0` and `v2` with `B u v2 = 0, B e0 v2 = 1`
          have hex1 : ∃ v1 : V, B e0 v1 = 0 ∧ B u v1 ≠ 0 := by
            by_contra hall; push Not at hall
            obtain ⟨f0, hf0⟩ : ∃ f0, B e0 f0 ≠ 0 := by by_contra h; push Not at h; exact he0_nz (hNd.1 e0 h)
            let r := B u f0 * (B e0 f0)⁻¹
            exact hdep r (sub_eq_zero.1 (hNd.1 (u - r • e0) fun x => by
              have hkx : B e0 (x - (B e0 x * (B e0 f0)⁻¹) • f0) = 0 := by
                rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
              have hku : B u (x - (B e0 x * (B e0 f0)⁻¹) • f0) = 0 := hall _ hkx
              simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hku ⊢
              have h1 := sub_eq_zero.1 hku; simp only [r]; rw [h1]; ring))
          have hex2 : ∃ v2 : V, B u v2 = 0 ∧ B e0 v2 ≠ 0 := by
            by_contra hall; push Not at hall
            obtain ⟨f0, hf0⟩ : ∃ f0, B u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hNd.1 u h)
            let r := B e0 f0 * (B u f0)⁻¹
            have hr_nz : r ≠ 0 := fun hr0 => by
              have : e0 = 0 := hNd.1 e0 fun x => by
                have hkx : B u (x - (B u x * (B u f0)⁻¹) • f0) = 0 := by
                  rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
                have hke : B e0 (x - (B u x * (B u f0)⁻¹) • f0) = 0 := hall _ hkx
                simp only [map_sub, map_smul, smul_eq_mul] at hke
                have h1 := sub_eq_zero.1 hke
                have hBf0 : B e0 f0 = 0 := by
                  have := mul_eq_zero.1 (show B e0 f0 * (B u f0)⁻¹ = 0 from hr0)
                  exact this.resolve_right (inv_ne_zero hf0)
                rw [h1, hBf0, mul_zero]
              exact he0_nz this
            have he0_eq : e0 = r • u := sub_eq_zero.1 (hNd.1 (e0 - r • u) fun x => by
              have hkx : B u (x - (B u x * (B u f0)⁻¹) • f0) = 0 := by
                rw [map_sub, map_smul, smul_eq_mul]; field_simp [hf0]; ring
              have hke : B e0 (x - (B u x * (B u f0)⁻¹) • f0) = 0 := hall _ hkx
              simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hke ⊢
              have h1 := sub_eq_zero.1 hke; simp only [r]; rw [h1]; ring)
            exact hdep r⁻¹ (by rw [he0_eq, smul_smul, inv_mul_cancel₀ hr_nz, one_smul])
          obtain ⟨v1, hv1e, hv1u⟩ := hex1; obtain ⟨v2, hv2u, hv2e⟩ := hex2
          have h1 : cu * B u v1 = c_sum * B u v1 := by
            have := hcsum v1; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcu v1, hc0 v1, hv1e, mul_zero, add_zero, add_zero] at this
            exact this
          have h2 : c0 * B e0 v2 = c_sum * B e0 v2 := by
            have := hcsum v2; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hcu v2, hc0 v2, hv2u, mul_zero, zero_add, zero_add] at this
            exact this
          exact (mul_right_cancel₀ hv1u h1).trans (mul_right_cancel₀ hv2e h2).symm
      rw [hceq] at hcu; exact hcu
  have hc0_nz : c0 ≠ 0 := fun h0 => by
    obtain ⟨f0, hf0⟩ : ∃ f0, B (g e0) f0 ≠ 0 := by
      by_contra h; push Not at h
      exact he0_nz (g.injective ((hNd.1 (g e0) h).trans hg0.symm))
    have h1 := hB'_eq e0 (g.symm f0)
    rw [h0, zero_mul] at h1
    change σ.symm (B (g e0) (g (g.symm f0))) = 0 at h1
    rw [g.apply_symm_apply, map_eq_zero] at h1
    exact hf0 h1
  refine ⟨σ, σ c0, (map_ne_zero σ).2 hc0_nz, hadd, hsmul, fun u v => ?_⟩
  have h1 := congrArg σ (hB'_eq u v)
  simpa [B', map_mul] using h1

/-- Every `g ∈ GammaL(A)` normalizing `SUV(A, H)` (`a₀ ≥ 4`) lies in `GammaUV(A, H)`. -/
lemma c2_norm_SUV_le_GammaUV (hTrans : ClassicalPolarGeneration)
    {p f_u a₀ : ℕ} [Fact p.Prime] (hf : 1 ≤ f_u) (ha0 : 4 ≤ a₀)
    (σ₀ : GaloisField p (2 * f_u) ≃+* GaloisField p (2 * f_u))
    (hσ₀_inv : σ₀.symm = σ₀) (hσ₀_ne : σ₀ ≠ RingEquiv.refl _)
    (H : (Fin a₀ → GaloisField p (2 * f_u)) → (Fin a₀ → GaloisField p (2 * f_u)) → GaloisField p (2 * f_u))
    (hH : IsHermitianForm σ₀ H)
    {g : Perm (Fin a₀ → GaloisField p (2 * f_u))}
    (hg : g ∈ GammaL (GaloisField p (2 * f_u)) (Fin a₀ → GaloisField p (2 * f_u)))
    (hnorm : ∀ x ∈ SUV (GaloisField p (2 * f_u)) (Fin a₀ → GaloisField p (2 * f_u)) H,
      g * x * g⁻¹ ∈ SUV (GaloisField p (2 * f_u)) (Fin a₀ → GaloisField p (2 * f_u)) H) :
    g ∈ GammaUV (GaloisField p (2 * f_u)) (Fin a₀ → GaloisField p (2 * f_u)) H := by
  classical
  let K := GaloisField p (2 * f_u); let V := Fin a₀ → K
  obtain ⟨σ, hadd, hsmul⟩ := hg
  haveI : Fintype K := Fintype.ofFinite K
  -- Every two automorphisms of `GaloisField p (2 * f_u)` are powers of Frobenius, hence commute!
  have hσ_comm : ∀ z : K, σ (σ₀ z) = σ₀ (σ z) := by
    have hcardK : Fintype.card K = p ^ (2 * f_u) := by
      rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * f_u) (by omega)
    have hex_frob : ∀ τ : K ≃+* K, ∃ m : ℕ, ∀ z : K, τ z = z ^ (p ^ m) := fun τ => by
      have hord : Nat.card (K ≃+* K) = 2 * f_u := card_ringAut_galoisField p (by omega)
      let frob : K ≃+* K := RingEquiv.ofBijective (frobenius K p)
        (Finite.injective_iff_bijective.1 (frobenius_inj K p))
      have hfrob_pow : ∀ (m : ℕ) (z : K), (frob ^ m) z = z ^ (p ^ m) := fun m => by
        induction m with
        | zero => intro z; simp
        | succ m ih =>
          intro z; rw [pow_succ']
          change frob ((frob ^ m) z) = _
          rw [ih z]; change (z ^ (p ^ m)) ^ p = _; rw [← pow_mul, ← pow_succ]
      have hdist : Function.Injective (fun m : Fin (2 * f_u) => frob ^ m.1) := fun m₁ m₂ heq => by
        wlog hle : m₁.1 ≤ m₂.1 generalizing m₁ m₂
        · exact (this m₂ m₁ heq.symm (Nat.le_of_not_le hle)).symm
        by_contra hne
        have hlt : m₁.1 < m₂.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
        let d := m₂.1 - m₁.1
        have hd_pos : 1 ≤ d := by omega
        have hd_lt : d < 2 * f_u := by omega
        have hfd1 : frob ^ d = 1 := by
          dsimp only at heq
          have h1 : frob ^ m₁.1 * frob ^ d = frob ^ m₁.1 * 1 := by
            rw [← pow_add, show m₁.1 + d = m₂.1 by omega, ← heq, mul_one]
          exact mul_left_cancel h1
        have hall_roots : ∀ z : K, z ^ (p ^ d) = z := fun z => by
          have := congrArg (fun φ : K ≃+* K => φ z) hfd1
          rwa [hfrob_pow d z] at this
        let P : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
        have hP_ne : P ≠ 0 := fun h0 => by
          have hc := congrArg (fun q : Polynomial K => q.coeff 1) h0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
          have hgt1 : 1 < p ^ d := Nat.one_lt_pow (by omega) (Fact.out (p := Nat.Prime p)).one_lt
          have hne1 : (1 : ℕ) ≠ p ^ d := by omega
          simp [hne1] at hc
        have hle_deg : Fintype.card K ≤ p ^ d := by
          calc Fintype.card K = (Finset.univ : Finset K).card := rfl
            _ ≤ P.roots.toFinset.card := Finset.card_le_card fun z _ => by
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
                simp [P, hall_roots z]
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ ≤ p ^ d := (Polynomial.natDegree_sub_le _ _).trans
                (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos)))
        rw [hcardK] at hle_deg
        have := Nat.pow_lt_pow_right (Fact.out (p := Nat.Prime p)).one_lt hd_lt
        omega
      haveI : Finite (K ≃+* K) := Finite.of_injective (fun f : K ≃+* K => (f : K → K)) (fun _ _ h => RingEquiv.ext (congrFun h))
      haveI : Fintype (K ≃+* K) := Fintype.ofFinite _
      have hsurj : Function.Surjective (fun m : Fin (2 * f_u) => frob ^ m.1) :=
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨hdist, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hord]⟩).2
      obtain ⟨m, hm⟩ := hsurj τ
      exact ⟨m.1, fun z => by rw [← hm, hfrob_pow]⟩
    obtain ⟨m₁, hm₁⟩ := hex_frob σ; obtain ⟨m₂, hm₂⟩ := hex_frob σ₀
    intro z
    calc σ (σ₀ z) = (z ^ (p ^ m₂)) ^ (p ^ m₁) := by rw [hm₂ z, hm₁]
      _ = z ^ (p ^ m₁ * p ^ m₂) := by rw [← pow_mul, mul_comm (p ^ m₂) (p ^ m₁)]
      _ = σ₀ (σ z) := by rw [pow_mul, ← hm₁ z, ← hm₂]
  have hσ_symm_comm : ∀ z : K, σ.symm (σ₀ z) = σ₀ (σ.symm z) := fun z =>
    σ.injective (by rw [RingEquiv.apply_symm_apply, hσ_comm, RingEquiv.apply_symm_apply])
  -- Pulled-back Hermitian form `H' u v := σ.symm (H (g u) (g v))` is `SUV`-invariant
  let H' : V → V → K := fun u v => σ.symm (H (g u) (g v))
  have hH'_inv : ∀ x ∈ SUV K V H, ∀ u v : V, H' (x u) (x v) = H' u v := by
    intro x hx u v
    obtain ⟨⟨L, hLeq, hLH⟩, _⟩ := hnorm x hx
    have hgx : g (x u) = L (g u) := by
      have := congrArg (fun π : Perm V => π (g u)) hLeq; simpa [Perm.mul_apply] using this
    have hgv : g (x v) = L (g v) := by
      have := congrArg (fun π : Perm V => π (g v)) hLeq; simpa [Perm.mul_apply] using this
    change σ.symm (H (g (x u)) (g (x v))) = σ.symm (H (g u) (g v))
    rw [hgx, hgv, hLH]
  have hH'_add₁ : ∀ u₁ u₂ v, H' (u₁ + u₂) v = H' u₁ v + H' u₂ v := fun u₁ u₂ v => by
    simp only [H', hadd, hH.add_left, map_add]
  have hH'_add₂ : ∀ u v₁ v₂, H' u (v₁ + v₂) = H' u v₁ + H' u v₂ := fun u v₁ v₂ => by
    simp only [H', hadd, hH.add_right, map_add]
  have hH'_smul₂ : ∀ u c v, H' u (c • v) = c * H' u v := fun u c v => by
    simp only [H', hsmul, hH.smul_right, map_mul, RingEquiv.symm_apply_apply]
  have hH'_smul₁ : ∀ c u v, H' (c • u) v = σ₀ c * H' u v := fun c u v => by
    simp only [H', hsmul, hH.smul_left, map_mul, hσ_symm_comm, RingEquiv.symm_apply_apply]
  -- Pick nonzero `lam0 : K` with `σ₀ lam0 + lam0 = 0` (exists since `σ₀ ≠ refl`!)
  obtain ⟨lam0, hlam0_nz, hlam0_tr⟩ : ∃ lam0 : K, lam0 ≠ 0 ∧ σ₀ lam0 + lam0 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a : K, σ₀ a ≠ a := by
      by_contra hall; push Not at hall; exact hσ₀_ne (RingEquiv.ext hall)
    refine ⟨σ₀ a - a, sub_ne_zero.2 ha, ?_⟩
    have hss : σ₀ (σ₀ a) = a := by have := RingEquiv.apply_symm_apply σ₀ a; rwa [hσ₀_inv] at this
    rw [map_sub, hss]; ring
  -- Unitary transvections `T_{s, lam0} ∈ SUV` (from `hTrans.1`) force `H' u s = 0` whenever `s ≠ 0, H s s = 0, H u s = 0`!
  have hSUV_gen := (hTrans.1 p f_u a₀ σ₀ H hf ha0 hσ₀_inv hσ₀_ne hH).2.1
  have horth_iso : ∀ (u s : V), s ≠ 0 → H s s = 0 → H u s = 0 → H' u s = 0 := by
    intro u s hs_nz hs_iso hus
    have hT_ex : ∃ T : Perm V, T ∈ SUV K V H ∧ ∀ x, T x = x + (lam0 * H s x) • s := by
      let T : Perm V :=
        { toFun := fun x => x + (lam0 * H s x) • s
          invFun := fun x => x + (-lam0 * H s x) • s
          left_inv := fun x => by
            simp only [hH.add_right, hH.smul_right, hs_iso, mul_zero, add_zero, neg_mul, neg_smul, add_neg_cancel_right]
          right_inv := fun x => by
            simp only [hH.add_right, hH.neg_right, hH.smul_right, hs_iso, mul_zero, neg_zero, add_zero, neg_mul, neg_smul]
            abel }
      have hT_mem : T ∈ SUV K V H := by
        rw [hSUV_gen]; exact Subgroup.subset_closure ⟨s, lam0, hs_nz, hs_iso, hlam0_tr, fun _ => rfl⟩
      exact ⟨T, hT_mem, fun _ => rfl⟩
    obtain ⟨T, hT_mem, hT_eq⟩ := hT_ex
    obtain ⟨v, hv⟩ : ∃ v : V, H s v ≠ 0 := by by_contra h; push Not at h; exact hs_nz (hH.nondeg s h)
    have hsu : H s u = 0 := by rw [← hH.conj_symm u s, hus, map_zero]
    have hTu : T u = u := by rw [hT_eq, hsu, mul_zero, zero_smul, add_zero]
    have hinv := hH'_inv T hT_mem u v
    rw [hTu, hT_eq, hH'_add₂, hH'_smul₂] at hinv
    have hmul0 : lam0 * H s v * H' u s = 0 := add_left_cancel (hinv.trans (add_zero _).symm)
    exact (mul_eq_zero.1 hmul0).resolve_left (mul_ne_zero hlam0_nz hv)
  -- Helper: every 2-dim subspace of `V` contains a nonzero isotropic vector (`N : K^× → Fix(σ₀)^×` is surjective!)
  have hiso_in_2d : ∀ {x y : V}, (∀ c : K, y ≠ c • x) → x ≠ 0 → ∃ z : V, z ≠ 0 ∧ H z z = 0 ∧ ∃ a b : K, z = a • x + b • y := by
    intro x y hdep hx
    by_cases hxx : H x x = 0
    · exact ⟨x, hx, hxx, 1, 0, by simp⟩
    · let y' := y - (H x y * (H x x)⁻¹) • x
      have hy'_nz : y' ≠ 0 := fun h0 => hdep _ (sub_eq_zero.1 h0)
      have hxy' : H x y' = 0 := by
        simp only [y', sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right]
        field_simp [hxx]; ring
      have hy'x : H y' x = 0 := by rw [← hH.conj_symm x y', hxy', map_zero]
      by_cases hyy : H y' y' = 0
      · exact ⟨y', hy'_nz, hyy, -(H x y * (H x x)⁻¹), 1, by simp [y', sub_eq_add_neg, add_comm]⟩
      · -- Find `t ∈ K^×` with `σ₀ t * t = -H y' y' / H x x` (both fixed by `σ₀`!)
        let K0 := {r : K // σ₀ r = r ∧ r ≠ 0}
        letI : Fintype K0 := Fintype.ofFinite K0
        have hK0_card : Fintype.card K0 ≤ p ^ f_u - 1 := by
          -- Every `r ∈ K0` is a nonzero root of `X^(p^f_u) - X`, wait: `σ₀` has order 2 so `|Fix(σ₀)| = p^f_u`!
          have hFix_le : Fintype.card {r : K // σ₀ r = r} ≤ p ^ f_u := by
            -- `Fix(σ₀)` is a proper subfield of `K = 𝔽_{p^(2 f_u)}` of degree dividing `2 f_u` with `[K : Fix(σ₀)] = 2`
            let FixS : Subfield K :=
              { carrier := {r | σ₀ r = r}
                zero_mem' := map_zero σ₀
                one_mem' := map_one σ₀
                add_mem' := fun ha hb => by change σ₀ (_ + _) = _; rw [map_add, ha, hb]
                neg_mem' := fun {a} ha => by change σ₀ (-a) = -a; rw [map_neg, ha]
                mul_mem' := fun ha hb => by change σ₀ (_ * _) = _; rw [map_mul, ha, hb]
                inv_mem' := fun {a} ha => by change σ₀ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
            -- Every `x ∈ K` satisfies `(X - x)(X - σ₀ x) ∈ FixS[X]` so `dim_{FixS} K ≤ 2`; since `σ₀ ≠ refl`, `dim = 2`, so `|FixS|^2 = |K| = (p^f_u)^2`!
            haveI : Fintype FixS := Fintype.ofFinite FixS
            have hle2 : Module.finrank FixS K = 2 := by
              -- Pick `a ∉ FixS`; `{1, a}` spans `K` over `FixS`? Wait: for any `z`, `(z - σ₀ z)/(a - σ₀ a) ∈ FixS`!
              obtain ⟨a, ha⟩ : ∃ a : K, σ₀ a ≠ a := by by_contra h; push Not at h; exact hσ₀_ne (RingEquiv.ext h)
              have hda : a - σ₀ a ≠ 0 := sub_ne_zero.2 ha.symm
              have hss : ∀ r : K, σ₀ (σ₀ r) = r := fun r => by have := RingEquiv.apply_symm_apply σ₀ r; rwa [hσ₀_inv] at this
              have hspan : Submodule.span FixS ({1, a} : Set K) = ⊤ := eq_top_iff.2 fun z _ => by
                let c₂ : K := (z - σ₀ z) * (a - σ₀ a)⁻¹
                have hc2 : σ₀ c₂ = c₂ := by
                  simp only [c₂, map_mul, map_inv₀, map_sub, hss]
                  have h1 : σ₀ z - z = -(z - σ₀ z) := by ring
                  have h2 : σ₀ a - a = -(a - σ₀ a) := by ring
                  rw [h1, h2, inv_neg, mul_neg, neg_mul, neg_neg]
                let c₁ : K := z - c₂ * a
                have hc1 : σ₀ c₁ = c₁ := by
                  simp only [c₁, map_sub, map_mul, hc2]
                  have h1 : c₂ * (a - σ₀ a) = z - σ₀ z := by simp only [c₂]; field_simp [hda]
                  linear_combination h1
                have hz_eq : z = (⟨c₁, hc1⟩ : FixS) • (1 : K) + (⟨c₂, hc2⟩ : FixS) • a := by
                  change z = c₁ * 1 + c₂ * a; simp only [c₁]; ring
                rw [hz_eq]
                exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
                  (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
              have hind : LinearIndependent FixS (![1, a] : Fin 2 → K) := by
                rw [Fintype.linearIndependent_iff]; intro g hg
                have h0 : (g 0 : K) + (g 1 : K) * a = 0 := by
                  have h' : (g 0 : K) * 1 + (g 1 : K) * a = 0 := by simpa [Fin.sum_univ_two, Subfield.smul_def] using hg
                  simpa using h'
                have h1 : (g 0 : K) + (g 1 : K) * σ₀ a = 0 := by
                  have := congrArg σ₀ h0
                  rw [map_add, map_mul, map_zero, (g 0).2, (g 1).2] at this; exact this
                have hg1 : (g 1 : K) = 0 := (mul_eq_zero.1 (by linear_combination h0 - h1 : (g 1 : K) * (a - σ₀ a) = 0)).resolve_right hda
                have hg0 : (g 0 : K) = 0 := by rw [hg1, zero_mul, add_zero] at h0; exact h0
                intro i; fin_cases i <;> exact Subtype.ext (by assumption)
              have hbas := Module.Basis.mk hind (by
                rw [show Set.range (![1, a] : Fin 2 → K) = {1, a} from by ext x; simp [Fin.exists_fin_two, eq_comm, or_comm]]
                exact hspan.ge)
              rw [Module.finrank_eq_card_basis hbas, Fintype.card_fin]
            have hcardK : Fintype.card K = p ^ (2 * f_u) := by
              rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * f_u) (by omega)
            have hsq : Fintype.card FixS ^ 2 = (p ^ f_u) ^ 2 :=
              calc Fintype.card FixS ^ 2
                  = Fintype.card FixS ^ Module.finrank FixS K := by rw [hle2]
                _ = Fintype.card K := (Module.card_eq_pow_finrank (K := FixS) (V := K)).symm
                _ = p ^ (2 * f_u) := hcardK
                _ = (p ^ f_u) ^ 2 := by rw [mul_comm 2 f_u, pow_mul]
            have heq : Fintype.card FixS = p ^ f_u := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
            convert le_of_eq heq
          have hlt : Fintype.card K0 < Fintype.card {r : K // σ₀ r = r} := by
            let emb : K0 → {r : K // σ₀ r = r} := fun r => ⟨r.1, r.2.1⟩
            have hinj : Function.Injective emb := fun a b h =>
              Subtype.ext (congrArg (Subtype.val : {r : K // σ₀ r = r} → K) h)
            have hne_surj : ¬ Function.Surjective emb := fun hs => by
              obtain ⟨r, hr⟩ := hs ⟨0, map_zero σ₀⟩; exact r.2.2 (congrArg Subtype.val hr)
            exact lt_of_le_of_ne (Fintype.card_le_of_injective emb hinj) fun h =>
              hne_surj ((Fintype.bijective_iff_injective_and_card emb).2 ⟨hinj, h⟩).2
          omega
        -- Norm hom `N : Kˣ →* K0` has `|ker N| ≤ p^f_u + 1` (since `σ₀ t * t = t^(p^f_u + 1)`? Wait: `t * σ₀ t = 1` ⇒ `N` is a group hom whose kernel has size `≤ p^f_u + 1`!)
        -- Even simpler: `|Kˣ| = p^(2f_u) - 1 = (p^f_u - 1)(p^f_u + 1)`! Wait: `σ₀` fixes `FixS` (`|FixS| = p^f_u`), so `σ₀ t = t ^ (p^f_u)` (since `t ↦ t^(p^f_u)` fixes `FixS` and is nontrivial)!
        have hσ₀_eq_pow : ∀ t : K, σ₀ t = t ^ (p ^ f_u) := by
          -- Every `r ∈ FixS` satisfies `r^(p^f_u) = r`, and `|FixS| = p^f_u`, so `FixS = {r | r^(p^f_u) = r}`!
          -- Meanwhile `frob^f_u` is a `FixS`-automorphism of `K` of order 2, and `|Gal(K/FixS)| = 2` has ONLY ONE nontrivial element (`σ₀`)!
          have hcardK : Fintype.card K = p ^ (2 * f_u) := by
            rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p (2 * f_u) (by omega)
          let frob : K ≃+* K := RingEquiv.ofBijective (frobenius K p) (Finite.injective_iff_bijective.1 (frobenius_inj K p))
          have hfrob_pow : ∀ (m : ℕ) (z : K), (frob ^ m) z = z ^ (p ^ m) := fun m => by
            induction m with
            | zero => intro z; simp
            | succ m ih => intro z; rw [pow_succ']; change frob ((frob ^ m) z) = _; rw [ih z]; change (z ^ (p ^ m)) ^ p = _; rw [← pow_mul, ← pow_succ]
          -- `σ₀ = frob ^ m` for some `m < 2 * f_u`; `σ₀^2 = 1` and `σ₀ ≠ 1` forces `m = f_u`!
          have hord : Nat.card (K ≃+* K) = 2 * f_u := card_ringAut_galoisField p (by omega)
          have hdist : Function.Injective (fun m : Fin (2 * f_u) => frob ^ m.1) := fun m₁ m₂ heq => by
            wlog hle : m₁.1 ≤ m₂.1 generalizing m₁ m₂
            · exact (this m₂ m₁ heq.symm (Nat.le_of_not_le hle)).symm
            by_contra hne
            have hlt : m₁.1 < m₂.1 := lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)
            let d := m₂.1 - m₁.1
            have hfd1 : frob ^ d = 1 := by
              dsimp only at heq
              exact mul_left_cancel (by rw [← pow_add, show m₁.1 + d = m₂.1 by omega, ← heq, mul_one])
            let P : Polynomial K := Polynomial.X ^ (p ^ d) - Polynomial.X
            have hP_ne : P ≠ 0 := fun h0 => by
              have hc := congrArg (fun q : Polynomial K => q.coeff 1) h0
              have hgt1 : 1 < p ^ d := Nat.one_lt_pow (by omega) (Fact.out (p := Nat.Prime p)).one_lt
              simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
              have hne1 : (1 : ℕ) ≠ p ^ d := by omega
              simp [hne1] at hc
            have hle_deg : Fintype.card K ≤ p ^ d :=
              (Finset.card_le_card fun z _ => by
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
                have hz := congrArg (fun φ : K ≃+* K => φ z) hfd1; rw [hfrob_pow d z] at hz; simp [P, hz]).trans
                ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans
                  ((Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
                    (Polynomial.natDegree_X_le.trans (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos))))))
            rw [hcardK] at hle_deg; have := Nat.pow_lt_pow_right (Fact.out (p := Nat.Prime p)).one_lt (show d < 2 * f_u by omega); omega
          haveI : Finite (K ≃+* K) := Finite.of_injective (fun f : K ≃+* K => (f : K → K)) (fun _ _ h => RingEquiv.ext (congrFun h))
          haveI : Fintype (K ≃+* K) := Fintype.ofFinite _
          obtain ⟨m, hm⟩ := ((Fintype.bijective_iff_injective_and_card _).2
            ⟨hdist, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hord]⟩).2 σ₀
          dsimp only at hm
          have hm_ne0 : m.1 ≠ 0 := fun h0 => hσ₀_ne (by rw [← hm, h0, pow_zero]; rfl)
          have h2m : frob ^ (2 * m.1) = 1 := by
            have h2m_add : 2 * m.1 = m.1 + m.1 := two_mul m.1
            rw [h2m_add, pow_add, hm]; ext z; change σ₀ (σ₀ z) = z
            have := RingEquiv.apply_symm_apply σ₀ z; rwa [hσ₀_inv] at this
          have hf2f : frob ^ (2 * f_u) = 1 := by
            ext z; rw [hfrob_pow]
            by_cases hz : z = 0
            · subst hz; simp [zero_pow (pow_ne_zero _ (Fact.out (p := Nat.Prime p)).ne_zero)]
            · have h1 := FiniteField.pow_card_sub_one_eq_one z hz
              rw [hcardK] at h1
              have hp2 : 1 ≤ p ^ (2 * f_u) := Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos
              calc z ^ (p ^ (2 * f_u)) = z ^ (p ^ (2 * f_u) - 1) * z := by rw [← pow_succ, show p ^ (2 * f_u) - 1 + 1 = p ^ (2 * f_u) by omega]
                _ = 1 * z := by rw [h1]
                _ = z := one_mul z
          have hm_eq : m.1 = f_u := by
            by_contra hne
            have hlt : 2 * m.1 < 2 * f_u ∨ 2 * f_u < 2 * m.1 := by omega
            rcases hlt with h1 | h2
            · have h0 := hdist (a₁ := ⟨2 * m.1, h1⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h2m)
              have : 2 * m.1 = 0 := congrArg Fin.val h0; omega
            · have hsub : frob ^ (2 * m.1 - 2 * f_u) = 1 := mul_left_cancel (a := frob ^ (2 * f_u)) (by
                rw [← pow_add, show 2 * f_u + (2 * m.1 - 2 * f_u) = 2 * m.1 by omega, h2m, hf2f, mul_one])
              have h0 := hdist (a₁ := ⟨2 * m.1 - 2 * f_u, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using hsub)
              have : 2 * m.1 - 2 * f_u = 0 := congrArg Fin.val h0; omega
          intro t; rw [← hm, hm_eq, hfrob_pow]
        -- Now `N(t) = σ₀ t * t = t^(p^f_u + 1)` has `|ker N| ≤ p^f_u + 1`, so `|range N| ≥ (p^(2f_u) - 1)/(p^f_u + 1) = p^f_u - 1 ≥ |K0|`, hence `N` is surjective onto `K0`!
        let target : K := -(H y' y') * (H x x)⁻¹
        have ht_fix : σ₀ target = target := by
          have hx_fix : σ₀ (H x x) = H x x := hH.conj_symm x x
          have hy_fix : σ₀ (H y' y') = H y' y' := hH.conj_symm y' y'
          simp only [target, map_mul, map_neg, map_inv₀, hx_fix, hy_fix]
        have ht_nz : target ≠ 0 := mul_ne_zero (neg_ne_zero.2 hyy) (inv_ne_zero hxx)
        let normHom : Kˣ →* Kˣ :=
          { toFun := fun u => u ^ (p ^ f_u + 1)
            map_one' := one_pow _
            map_mul' := fun a b => mul_pow a b _ }
        have hker_le : Nat.card normHom.ker ≤ p ^ f_u + 1 := by
          let P : Polynomial K := Polynomial.X ^ (p ^ f_u + 1) - 1
          have hP_ne : P ≠ 0 := fun h0 => by
            have hc := congrArg (fun q : Polynomial K => q.coeff 0) h0
            simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one_zero, Polynomial.coeff_zero] at hc
            have hne0 : (0 : ℕ) ≠ p ^ f_u + 1 := by omega
            simp [hne0] at hc
          haveI : Fintype normHom.ker := Fintype.ofFinite _
          have hsub : (Finset.univ.image fun u : normHom.ker => (u.1 : K)) ⊆ P.roots.toFinset := fun z hz => by
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hz
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
            have hu : (u.1 : K) ^ (p ^ f_u + 1) = 1 := congrArg Units.val u.2
            simp [P, hu]
          calc Nat.card normHom.ker = (Finset.univ.image fun u : normHom.ker => (u.1 : K)).card := by
                rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Units.ext h)), Finset.card_univ, Nat.card_eq_fintype_card]
            _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
            _ ≤ P.roots.card := Multiset.toFinset_card_le _
            _ ≤ P.natDegree := Polynomial.card_roots' P
            _ ≤ p ^ f_u + 1 := (Polynomial.natDegree_sub_le _ _).trans
                (max_le (Polynomial.natDegree_X_pow_le _) (by simp))
        have hrange_sub : ∀ u ∈ normHom.range, σ₀ (u : K) = (u : K) := by
          rintro _ ⟨v, rfl⟩
          change σ₀ ((v : K) ^ (p ^ f_u + 1)) = (v : K) ^ (p ^ f_u + 1)
          rw [pow_succ, ← hσ₀_eq_pow, map_mul]
          have hss : σ₀ (σ₀ (v : K)) = v := by have := RingEquiv.apply_symm_apply σ₀ v; rwa [hσ₀_inv] at this
          rw [hss, mul_comm (v : K) (σ₀ (v : K))]
        have hrange_ge : p ^ f_u - 1 ≤ Nat.card normHom.range := by
          have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup normHom.ker
          have hquot : Nat.card (Kˣ ⧸ normHom.ker) = Nat.card normHom.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange normHom).toEquiv
          have hKx : Nat.card Kˣ = (p ^ f_u - 1) * (p ^ f_u + 1) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, GaloisField.card p (2 * f_u) (by omega)]
            have h1 : 1 ≤ p ^ f_u := Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos
            have h2 : p ^ (2 * f_u) = p ^ f_u * p ^ f_u := by rw [two_mul, pow_add]
            rw [h2]; zify [h1, (show 1 ≤ p ^ f_u * p ^ f_u by nlinarith)]; ring
          rw [hquot, hKx] at hmul
          have hpos : 0 < p ^ f_u + 1 := by omega
          nlinarith
        have hsurj_K0 : Function.Surjective (fun u : normHom.range => (⟨(u.1 : K), hrange_sub u.1 u.2, u.1.ne_zero⟩ : K0)) := by
          have hinj : Function.Injective (fun u : normHom.range => (⟨(u.1 : K), hrange_sub u.1 u.2, u.1.ne_zero⟩ : K0)) :=
            fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))
          haveI : Fintype normHom.range := Fintype.ofFinite _
          have hcard_eq : Fintype.card normHom.range = Fintype.card K0 :=
            le_antisymm (Fintype.card_le_of_injective _ hinj)
              (by rw [← Nat.card_eq_fintype_card (α := normHom.range)]; exact hK0_card.trans hrange_ge)
          exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard_eq⟩).2
        obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht_eq⟩ := hsurj_K0 ⟨target, ht_fix, ht_nz⟩
        have hnorm_t : σ₀ (t : K) * (t : K) = target := by
          have h1 : (t : K) ^ (p ^ f_u + 1) = target := congrArg Subtype.val ht_eq
          rwa [pow_succ, ← hσ₀_eq_pow] at h1
        refine ⟨(t : K) • x + y', fun h0 => by
            have hy'_eq : y' = (-(t : K)) • x := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
            exact hdep (H x y * (H x x)⁻¹ - (t : K)) (calc
              y = y' + (H x y * (H x x)⁻¹) • x := by simp [y']
              _ = (-(t : K)) • x + (H x y * (H x x)⁻¹) • x := by rw [hy'_eq]
              _ = (H x y * (H x x)⁻¹ - (t : K)) • x := by rw [sub_smul, neg_smul]; abel),
          ?_, (t : K) - H x y * (H x x)⁻¹, 1, by simp [y', sub_smul]; abel⟩
        rw [hH.add_left, hH.add_right, hH.add_right, hH.smul_left, hH.smul_right, hH.smul_left, hH.smul_right,
          hxy', hy'x, mul_zero, mul_zero, add_zero, zero_add, ← mul_assoc, hnorm_t]
        simp only [target]; field_simp [hxx]; ring
  -- Span of isotropic vectors in `u^⊥` equals `u^⊥`!
  have horth_all : ∀ u w : V, H u w = 0 → H' u w = 0 := by
    intro u
    let fH : V →ₗ[K] K :=
      { toFun := fun v => H u v, map_add' := hH.add_right u,
        map_smul' := fun c v => by simpa [smul_eq_mul] using hH.smul_right u c v }
    let Uperp : Submodule K V := LinearMap.ker fH
    let IsoSpan : Submodule K V := Submodule.span K {s : V | s ∈ Uperp ∧ H s s = 0}
    have hIso_le : ∀ w ∈ IsoSpan, H' u w = 0 := fun w hw => by
      induction hw using Submodule.span_induction with
      | mem s hs =>
        by_cases hs0 : s = 0
        · rw [hs0]; have h0 := hH'_add₂ u 0 0; rw [add_zero] at h0
          exact add_left_cancel (a := H' u 0) (by rw [add_zero]; exact h0.symm)
        · exact horth_iso u s hs0 hs.2 hs.1
      | zero =>
        have h0 := hH'_add₂ u 0 0; rw [add_zero] at h0
        exact add_left_cancel (a := H' u 0) (by rw [add_zero]; exact h0.symm)
      | add x y _ _ ihx ihy => rw [hH'_add₂, ihx, ihy, add_zero]
      | smul c x _ ihx => rw [hH'_smul₂, ihx, mul_zero]
    -- Show `Uperp ≤ IsoSpan`
    have hUperp_le : Uperp ≤ IsoSpan := by
      -- Pick isotropic `s ∈ Uperp \ ⟨u⟩` (since `dim Uperp ≥ a₀ - 1 ≥ 3`, `Uperp` contains a 2-space disjoint from `⟨u⟩`!)
      have hU_dim : a₀ - 1 ≤ Module.finrank K Uperp := by
        have hrk := LinearMap.finrank_range_add_finrank_ker fH
        change Module.finrank K (LinearMap.range fH) + Module.finrank K Uperp = Module.finrank K V at hrk
        have hle1 : Module.finrank K (LinearMap.range fH) ≤ 1 := by
          have := Submodule.finrank_le (LinearMap.range fH)
          rwa [Module.finrank_self] at this
        rw [Module.finrank_fin_fun] at hrk; omega
      -- Find `s ∈ Uperp` with `s ≠ 0, H s s = 0, ∀ c, s ≠ c • u`
      have hs_ex : ∃ s : V, s ∈ Uperp ∧ s ≠ 0 ∧ H s s = 0 ∧ ∀ c : K, s ≠ c • u := by
        -- Pick 2 linearly independent vectors `x, y ∈ Uperp` whose span misses `⟨u⟩` (since `dim Uperp ≥ 3`)
        have hlt1 : (Submodule.span K ({u} : Set V) ⊓ Uperp) < Uperp := lt_of_le_of_ne inf_le_right fun heq => by
          have h1 : Module.finrank K ((Submodule.span K ({u} : Set V) ⊓ Uperp : Submodule K V)) ≤ 1 :=
            (Submodule.finrank_mono inf_le_left).trans (by simpa using finrank_span_le_card ({u} : Set V))
          rw [heq] at h1; omega
        obtain ⟨x, hxU, hx_n⟩ := SetLike.exists_of_lt hlt1
        have hlt2 : (Submodule.span K ({u, x} : Set V) ⊓ Uperp) < Uperp := lt_of_le_of_ne inf_le_right fun heq => by
          have h1 : Module.finrank K ((Submodule.span K ({u, x} : Set V) ⊓ Uperp : Submodule K V)) ≤ 2 := by
            have := (Submodule.finrank_mono (inf_le_left : (Submodule.span K ({u, x} : Set V) ⊓ Uperp : Submodule K V) ≤ Submodule.span K ({u, x} : Set V))).trans
              (finrank_span_le_card (R := K) ({u, x} : Set V))
            have hc : ({u, x} : Set V).toFinset.card ≤ 2 := by simp [Finset.card_le_two]
            exact this.trans (by simpa using hc)
          rw [heq] at h1; omega
        obtain ⟨y, hyU, hy_n⟩ := SetLike.exists_of_lt hlt2
        have hx_nz : x ≠ 0 := fun h0 => hx_n ⟨h0 ▸ Submodule.zero_mem _, hxU⟩
        have hdep : ∀ c : K, y ≠ c • x := fun c hc => hy_n ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span (Or.inr rfl)), hyU⟩
        obtain ⟨s, hs_nz, hs_iso, a, b, hs_eq⟩ := hiso_in_2d hdep hx_nz
        refine ⟨s, hs_eq ▸ Uperp.add_mem (Uperp.smul_mem a hxU) (Uperp.smul_mem b hyU), hs_nz, hs_iso, fun c hcu => ?_⟩
        by_cases hb0 : b = 0
        · rw [hb0, zero_smul, add_zero] at hs_eq
          have ha0' : a ≠ 0 := fun h => hs_nz (by simp [hs_eq, h])
          exact hx_n ⟨by
            have : x = (a⁻¹ * c) • u := by rw [mul_smul, ← hcu, hs_eq, smul_smul, inv_mul_cancel₀ ha0', one_smul]
            rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl), hxU⟩
        · exact hy_n ⟨by
            have : y = (b⁻¹ * c) • u + (-(b⁻¹ * a)) • x := by
              have h1 : b • y = c • u + (-a) • x := by rw [← hcu, hs_eq, neg_smul]; abel
              have h2 := congrArg (b⁻¹ • ·) h1
              simp only [smul_add, smul_smul, inv_mul_cancel₀ hb0, one_smul, mul_neg] at h2
              exact h2
            rw [this]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))), hyU⟩
      obtain ⟨s, hsU, hs_nz, hs_iso, hs_notu⟩ := hs_ex
      have hs_in : s ∈ IsoSpan := Submodule.subset_span ⟨hsU, hs_iso⟩
      -- Any `w ∈ Uperp` with `H s w ≠ 0` lies in `IsoSpan` via `t • s + w` isotropic!
      have hnot_perp : ∀ w ∈ Uperp, H s w ≠ 0 → w ∈ IsoSpan := fun w hwU hsw => by
        -- Pick `t ∈ K` with `σ₀ (t * H s w) + (t * H s w) = -H w w` (wait: `Tr(z) = z + σ₀ z` is surjective onto `Fix(σ₀)`!)
        have hTr_surj : ∀ r : K, σ₀ r = r → ∃ z : K, σ₀ z + z = r := by
          -- `Tr : K → FixS` is a nonzero `FixS`-linear map into 1-dim `FixS`, hence surjective!
          obtain ⟨z0, hz0⟩ : ∃ z0 : K, σ₀ z0 + z0 ≠ 0 := by
            by_contra hall; push Not at hall
            have h1 := hall 1; rw [map_one] at h1
            -- If `1 + 1 = 0` (char 2), then `σ₀ z = z` for all `z`, contradicting `hσ₀_ne`!
            exact hσ₀_ne (RingEquiv.ext fun z => by
              have hz := hall z
              have h2 : (-z : K) = z := by
                have := congrArg (· * z) h1; rw [add_mul, one_mul, zero_mul] at this
                exact eq_neg_of_add_eq_zero_left this |>.symm
              exact (eq_neg_of_add_eq_zero_left hz).trans h2)
          intro r hr
          have htr_fix : σ₀ (σ₀ z0 + z0) = σ₀ z0 + z0 := by
            have hss : σ₀ (σ₀ z0) = z0 := by have := RingEquiv.apply_symm_apply σ₀ z0; rwa [hσ₀_inv] at this
            rw [map_add, hss, add_comm]
          refine ⟨r * (σ₀ z0 + z0)⁻¹ * z0, ?_⟩
          rw [map_mul, map_mul, map_inv₀, hr, htr_fix, ← mul_add, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
        have hww_fix : σ₀ (-H w w) = -H w w := by rw [map_neg, hH.conj_symm w w]
        obtain ⟨z, hz⟩ := hTr_surj (-H w w) hww_fix
        let t : K := σ₀ (z * (H s w)⁻¹)
        have hss : ∀ r : K, σ₀ (σ₀ r) = r := fun r => by have := RingEquiv.apply_symm_apply σ₀ r; rwa [hσ₀_inv] at this
        have htsw_iso : H (t • s + w) (t • s + w) = 0 := by
          rw [hH.add_left, hH.add_right, hH.add_right, hH.smul_left, hH.smul_right, hH.smul_left, hH.smul_right,
            hs_iso, mul_zero, mul_zero, zero_add]
          have hws : H w s = σ₀ (H s w) := (hH.conj_symm s w).symm
          have h1 : σ₀ t * H s w = z := by simp only [t, hss]; field_simp [hsw]
          have h2 : t * H w s = σ₀ z := by
            simp only [t, hws, ← map_mul]; congr 1; field_simp [hsw]
          rw [h1, h2, ← add_assoc, add_comm z (σ₀ z), hz]; ring
        have htsw_in : t • s + w ∈ IsoSpan := Submodule.subset_span ⟨Uperp.add_mem (Uperp.smul_mem t hsU) hwU, htsw_iso⟩
        have hw_eq : w = (t • s + w) - t • s := by abel
        rw [hw_eq]; exact IsoSpan.sub_mem htsw_in (IsoSpan.smul_mem t hs_in)
      -- Pick ANY `w0 ∈ Uperp` with `H s w0 ≠ 0` (exists since `s ∉ ⟨u⟩`!)
      have hw0_ex : ∃ w0 ∈ Uperp, H s w0 ≠ 0 := by
        by_contra hall; push Not at hall
        by_cases hu0 : u = 0
        · obtain ⟨w0, hw0⟩ : ∃ w0, H s w0 ≠ 0 := by by_contra h; push Not at h; exact hs_nz (hH.nondeg s h)
          exact hw0 (hall w0 (by change H u w0 = 0; rw [hu0]; exact hH.zero_left w0))
        · obtain ⟨f0, hf0⟩ : ∃ f0, H u f0 ≠ 0 := by by_contra h; push Not at h; exact hu0 (hH.nondeg u h)
          let c := H s f0 * (H u f0)⁻¹
          exact hs_notu (σ₀ c) (sub_eq_zero.1 (hH.nondeg (s - σ₀ c • u) fun x => by
            have hk : x - (H u x * (H u f0)⁻¹) • f0 ∈ Uperp := by
              change H u (x - (H u x * (H u f0)⁻¹) • f0) = 0
              rw [sub_eq_add_neg, hH.add_right, ← neg_one_smul K, hH.smul_right, hH.smul_right]
              field_simp [hf0]; ring
            have hks : H s (x - (H u x * (H u f0)⁻¹) • f0) = 0 := hall _ hk
            rw [sub_eq_add_neg, hH.add_right, ← neg_one_smul K, hH.smul_right, hH.smul_right] at hks
            have hss : σ₀ (σ₀ c) = c := by have := RingEquiv.apply_symm_apply σ₀ c; rwa [hσ₀_inv] at this
            rw [sub_eq_add_neg, hH.add_left, ← neg_one_smul K, hH.smul_left, hH.smul_left, hss, map_neg, map_one]
            have h1 : H s x = H u x * (H u f0)⁻¹ * H s f0 := by linear_combination hks
            simp only [c]; rw [h1]; ring))
      obtain ⟨w0, hw0U, hw0s⟩ := hw0_ex
      intro w hwU
      by_cases hsw : H s w ≠ 0
      · exact hnot_perp w hwU hsw
      · push Not at hsw
        have hsum_in := hnot_perp (w + w0) (Uperp.add_mem hwU hw0U) (by rw [hH.add_right, hsw, zero_add]; exact hw0s)
        have hw0_in := hnot_perp w0 hw0U hw0s
        have : w = (w + w0) - w0 := by abel
        rw [this]; exact IsoSpan.sub_mem hsum_in hw0_in
    intro w hw; exact hIso_le w (hUperp_le hw)
  -- `ker(H u) ⊆ ker(H' u)` for all `u` ⇒ `H' u v = c0 * H u v` for a single `c0 ≠ 0`!
  have hrow_prop : ∀ u : V, u ≠ 0 → ∃ c : K, ∀ v : V, H' u v = c * H u v := fun u hu => by
    obtain ⟨f0, hf0⟩ : ∃ f0, H u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hH.nondeg u h)
    refine ⟨H' u f0 * (H u f0)⁻¹, fun v => ?_⟩
    have h0 : H' u (v - (H u v * (H u f0)⁻¹) • f0) = 0 := horth_all u _ (by
      rw [sub_eq_add_neg, hH.add_right, ← neg_one_smul K, hH.smul_right, hH.smul_right]; field_simp [hf0]; ring)
    rw [sub_eq_add_neg, hH'_add₂, ← neg_one_smul K, hH'_smul₂, hH'_smul₂] at h0
    have h1 : H' u v = H u v * (H u f0)⁻¹ * H' u f0 := by linear_combination h0
    rw [h1]; ring
  let e0 : V := Pi.single ⟨0, by omega⟩ 1
  have he0_nz : e0 ≠ 0 := fun h => by
    have h0 : e0 ⟨0, by omega⟩ = 0 := congrFun h ⟨0, by omega⟩; simp [e0] at h0
  obtain ⟨c0, hc0⟩ := hrow_prop e0 he0_nz
  have hH'_eq : ∀ u v : V, H' u v = c0 * H u v := by
    intro u
    by_cases hu : u = 0
    · intro v; rw [hu]
      have h0 : H 0 v = 0 := hH.zero_left v
      have h0' : H' 0 v = 0 := by have := hH'_add₁ 0 0 v; rw [add_zero] at this; exact add_left_cancel (a := H' 0 v) (by rw [add_zero]; exact this.symm)
      rw [h0, h0', mul_zero]
    · obtain ⟨cu, hcu⟩ := hrow_prop u hu
      have hceq : cu = c0 := by
        by_cases hdep : ∃ r : K, u = r • e0
        · obtain ⟨r, rfl⟩ := hdep
          have hr : r ≠ 0 := fun h0 => hu (by simp [h0])
          obtain ⟨f0, hf0⟩ : ∃ f0, H e0 f0 ≠ 0 := by by_contra h; push Not at h; exact he0_nz (hH.nondeg e0 h)
          have h1 := hcu f0
          rw [hH'_smul₁, hH.smul_left, hc0 f0] at h1
          exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero σ₀).2 hr) hf0) (by linear_combination -h1)
        · push Not at hdep
          obtain ⟨c_sum, hcsum⟩ := hrow_prop (u + e0) (fun h0 => hdep (-1) (by rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left h0))
          have hss : ∀ r : K, σ₀ (σ₀ r) = r := fun r => by have := RingEquiv.apply_symm_apply σ₀ r; rwa [hσ₀_inv] at this
          have hex1 : ∃ v1 : V, H e0 v1 = 0 ∧ H u v1 ≠ 0 := by
            by_contra hall; push Not at hall
            obtain ⟨f0, hf0⟩ : ∃ f0, H e0 f0 ≠ 0 := by by_contra h; push Not at h; exact he0_nz (hH.nondeg e0 h)
            let r := H u f0 * (H e0 f0)⁻¹
            exact hdep (σ₀ r) (sub_eq_zero.1 (hH.nondeg (u - σ₀ r • e0) fun x => by
              have hkx : H e0 (x - (H e0 x * (H e0 f0)⁻¹) • f0) = 0 := by
                rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right]; field_simp [hf0]; ring
              have hku : H u (x - (H e0 x * (H e0 f0)⁻¹) • f0) = 0 := hall _ hkx
              rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right] at hku
              rw [sub_eq_add_neg, hH.add_left, hH.neg_left, hH.smul_left, hss]
              have h1 : H u x = H e0 x * (H e0 f0)⁻¹ * H u f0 := by linear_combination hku
              simp only [r]; rw [h1]; ring))
          have hex2 : ∃ v2 : V, H u v2 = 0 ∧ H e0 v2 ≠ 0 := by
            by_contra hall; push Not at hall
            obtain ⟨f0, hf0⟩ : ∃ f0, H u f0 ≠ 0 := by by_contra h; push Not at h; exact hu (hH.nondeg u h)
            let r := H e0 f0 * (H u f0)⁻¹
            have hr_nz : r ≠ 0 := fun hr0 => he0_nz (hH.nondeg e0 fun x => by
              have hkx : H u (x - (H u x * (H u f0)⁻¹) • f0) = 0 := by
                rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right]; field_simp [hf0]; ring
              have hke : H e0 (x - (H u x * (H u f0)⁻¹) • f0) = 0 := hall _ hkx
              rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right] at hke
              have hBf0 : H e0 f0 = 0 := (mul_eq_zero.1 hr0).resolve_right (inv_ne_zero hf0)
              linear_combination hke + H u x * (H u f0)⁻¹ * hBf0)
            have he0_eq : e0 = σ₀ r • u := sub_eq_zero.1 (hH.nondeg (e0 - σ₀ r • u) fun x => by
              have hkx : H u (x - (H u x * (H u f0)⁻¹) • f0) = 0 := by
                rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right]; field_simp [hf0]; ring
              have hke : H e0 (x - (H u x * (H u f0)⁻¹) • f0) = 0 := hall _ hkx
              rw [sub_eq_add_neg, hH.add_right, hH.neg_right, hH.smul_right] at hke
              rw [sub_eq_add_neg, hH.add_left, hH.neg_left, hH.smul_left, hss]
              have h1 : H e0 x = H u x * (H u f0)⁻¹ * H e0 f0 := by linear_combination hke
              simp only [r]; rw [h1]; ring)
            exact hdep (σ₀ r)⁻¹ (by rw [he0_eq, smul_smul, inv_mul_cancel₀ ((map_ne_zero σ₀).2 hr_nz), one_smul])
          obtain ⟨v1, hv1e, hv1u⟩ := hex1; obtain ⟨v2, hv2u, hv2e⟩ := hex2
          have h1 : cu * H u v1 = c_sum * H u v1 := by
            have := hcsum v1; rw [hH'_add₁, hH.add_left, hcu v1, hc0 v1, hv1e, mul_zero, add_zero, add_zero] at this; exact this
          have h2 : c0 * H e0 v2 = c_sum * H e0 v2 := by
            have := hcsum v2; rw [hH'_add₁, hH.add_left, hcu v2, hc0 v2, hv2u, mul_zero, zero_add, zero_add] at this; exact this
          exact (mul_right_cancel₀ hv1u h1).trans (mul_right_cancel₀ hv2e h2).symm
      rw [hceq] at hcu; exact hcu
  have hc0_nz : c0 ≠ 0 := fun h0 => by
    obtain ⟨f0, hf0⟩ : ∃ f0, H (g e0) f0 ≠ 0 := by
      by_contra h; push Not at h
      have hg0 : g 0 = 0 := by have := hadd 0 0; rw [add_zero] at this; exact add_left_cancel (a := g 0) (by rw [add_zero]; exact this.symm)
      exact he0_nz (g.injective ((hH.nondeg (g e0) h).trans hg0.symm))
    have h1 := hH'_eq e0 (g.symm f0)
    rw [h0, zero_mul] at h1
    change σ.symm (H (g e0) (g (g.symm f0))) = 0 at h1
    rw [g.apply_symm_apply, map_eq_zero] at h1
    exact hf0 h1
  refine ⟨⟨σ, hadd, hsmul⟩, σ, σ c0, (map_ne_zero σ).2 hc0_nz, hsmul, fun u v => ?_⟩
  have h1 := congrArg σ (hH'_eq u v)
  simpa [H', map_mul] using h1


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

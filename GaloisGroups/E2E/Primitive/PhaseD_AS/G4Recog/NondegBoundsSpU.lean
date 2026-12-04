import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Eichler

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4NondegBoundsSpU

/-! ## 1. Shared Dual-Basis & Alternating-Even-Dimension Helpers -/

/-- Dual basis for a nondegenerate bilinear form `B` on a finite-dimensional space `W`. -/
theorem exists_dual_basis_bilin {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : LinearMap.BilinForm K W) (hNd : B.Nondegenerate)
    {k : ℕ} (b : Module.Basis (Fin k) K W) :
    ∃ e : Fin k → W, ∀ i j : Fin k, B (b i) (e j) = if i = j then 1 else 0 := by
  let ψ : W →ₗ[K] (Fin k → K) :=
    { toFun := fun v i => B (b i) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  have hψ_inj : Function.Injective ψ := fun x y hxy => sub_eq_zero.1 (hNd.2 (x - y) fun z => by
    have hz := b.sum_repr z
    rw [← hz, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub]
    have hi : B (b i) x = B (b i) y := congrFun hxy i
    rw [hi, sub_self, mul_zero])
  have hψ_surj : Function.Surjective ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis b, Fintype.card_fin])).1 hψ_inj
  choose e he using fun j : Fin k => hψ_surj (Pi.single j (1 : K))
  refine ⟨e, fun i j => ?_⟩
  simpa [ψ, Pi.single_apply] using congrFun (he j) i

/-- Dual basis for a nondegenerate `σ`-Hermitian form `B` on a finite-dimensional space `W`:
`B (e j) (b i) = δ_{ij}`. -/
theorem exists_dual_basis_herm {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {σ : K ≃+* K} (hσ : σ.symm = σ)
    {B : W → W → K} (hB : IsHermitianForm σ B)
    {k : ℕ} (b : Module.Basis (Fin k) K W) :
    ∃ e : Fin k → W, ∀ i j : Fin k, B (e j) (b i) = if i = j then 1 else 0 := by
  have hinv : ∀ c : K, σ (σ c) = c := fun c => by
    have h1 : σ.symm (σ c) = c := σ.symm_apply_apply c
    rwa [hσ] at h1
  let σW : W → W := fun w => b.equivFun.symm (fun i => σ (b.equivFun w i))
  have hσW_inv : ∀ w, σW (σW w) = w := fun w => by
    simp only [σW, LinearEquiv.apply_symm_apply, hinv]
    exact b.equivFun.symm_apply_apply w
  have hsumR : ∀ (s : Finset (Fin k)) (x : W) (f : Fin k → W),
      B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
    intro s x f; classical
    induction s using Finset.induction_on with
    | empty => simp [hermitian_zero_right hB]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
  let Φ : W →ₗ[K] (Fin k → K) :=
    { toFun := fun v i => B (σW v) (b i)
      map_add' := fun u v => funext fun i => by
        have h : σW (u + v) = σW u + σW v := by
          dsimp only [σW]; rw [← map_add]; congr 1; funext j; simp [map_add]
        change B (σW (u + v)) (b i) = B (σW u) (b i) + B (σW v) (b i)
        rw [h, hermitian_add_left hB]
      map_smul' := fun c v => funext fun i => by
        have h : σW (c • v) = σ c • σW v := by
          dsimp only [σW]; rw [← map_smul]; congr 1; funext j; simp [map_mul]
        change B (σW (c • v)) (b i) = c * B (σW v) (b i)
        rw [h, hermitian_smul_left hB, hinv c] }
  have hΦ_inj : Function.Injective Φ := fun u v huv => by
    have h0 : σW u - σW v = 0 := hB.2.2.2 _ fun x => by
      rw [← b.sum_repr x, hsumR]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hB.2.1, hermitian_sub_left hB]
      have hΦi : B (σW u) (b i) = B (σW v) (b i) := congrFun huv i
      rw [hΦi, sub_self, mul_zero]
    rw [← hσW_inv u, ← hσW_inv v, sub_eq_zero.1 h0]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis b, Fintype.card_fin])).1 hΦ_inj
  choose v hv using fun j : Fin k => hΦ_surj (Pi.single j (1 : K))
  refine ⟨fun j => σW (v j), fun i j => ?_⟩
  simpa [Φ, Pi.single_apply] using congrFun (hv j) i

/-- Any nondegenerate alternating bilinear form on `K^m` forces `Even m` (via symplectic pair induction). -/
theorem even_finrank_of_alt_nondegenerate {K : Type*} [Field K] :
    ∀ {m : ℕ} {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Module.finrank K W = m →
      ∀ B : LinearMap.BilinForm K W, B.IsAlt → B.Nondegenerate → Even m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W _ _ _ hm B hAlt hNd
    rcases m with _ | m'
    · exact ⟨0, rfl⟩
    · rcases m' with _ | m''
      · exfalso
        have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by rw [hm]; omega)
        obtain ⟨u, hu⟩ := exists_ne (0 : W)
        have hsp : K ∙ u = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu, hm])
        exact hu (hNd.1 u fun v => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hsp.symm ▸ Submodule.mem_top : v ∈ K ∙ u)
          rw [map_smul, smul_eq_mul, hAlt u, mul_zero])
      · have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := K) (by rw [hm]; omega)
        obtain ⟨e, he⟩ := exists_ne (0 : W)
        obtain ⟨y, hy⟩ : ∃ y : W, B e y ≠ 0 := by
          by_contra h; push Not at h; exact he (hNd.1 e h)
        let f : W := (B e y)⁻¹ • y
        have hef : B e f = 1 := by simp [f, inv_mul_cancel₀ hy]
        have hfe : B f e = -1 := by rw [← hAlt.neg_eq, hef]
        let H : Submodule K W := K ∙ e ⊔ K ∙ f
        let U : Submodule K W := LinearMap.ker (B e) ⊓ LinearMap.ker (B f)
        have hdisj : Disjoint H U := by
          rw [Submodule.disjoint_def]; intro x hxH hxU
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxH
          obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
          obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
          have h1 : B e (c₁ • e + c₂ • f) = 0 := hxU.1
          have h2 : B f (c₁ • e + c₂ • f) = 0 := hxU.2
          simp only [map_add, map_smul, smul_eq_mul, hAlt e, hAlt f, hef, hfe, mul_zero, mul_one,
            mul_neg, zero_add, add_zero, neg_eq_zero] at h1 h2
          rw [h1, h2]; simp
        have hsup : H ⊔ U = ⊤ := by
          rw [eq_top_iff]; intro v _
          let c₁ := -(B f v)
          let c₂ := B e v
          have hv : v - (c₁ • e + c₂ • f) ∈ U := by
            constructor <;> change B _ _ = 0 <;>
              simp [c₁, c₂, hAlt e, hAlt f, hef, hfe]
          rw [show v = (c₁ • e + c₂ • f) + (v - (c₁ • e + c₂ • f)) by abel]
          exact Submodule.add_mem_sup (Submodule.add_mem_sup
            (Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self e))
            (Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self f))) hv
        have hHdim : Module.finrank K H = 2 := by
          have hli : LinearIndependent K ![e, f] := LinearIndependent.pair_iff.2 fun s t hst => by
            have h1 := congrArg (B e) hst; have h2 := congrArg (B f) hst
            simp only [map_add, map_smul, map_zero, smul_eq_mul, hAlt e, hAlt f, hef, hfe,
              mul_zero, mul_one, mul_neg, zero_add, add_zero, neg_eq_zero] at h1 h2
            exact ⟨h2, h1⟩
          have hsp : Submodule.span K (Set.range ![e, f]) = H := by
            have hr : Set.range ![e, f] = {e, f} := by
              ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
                Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
            rw [hr, Submodule.span_insert]
          rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
        have hUdim : Module.finrank K U = m'' := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq H U
          rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hHdim, hm] at h1; omega
        let BU : LinearMap.BilinForm K U := B.comp U.subtype U.subtype
        have hBU_alt : BU.IsAlt := fun u => hAlt u.1
        have hBU_nd : BU.Nondegenerate := by
          have hsep : ∀ x : U, (∀ z : U, B x.1 z.1 = 0) → x = 0 := fun x hx => by
            apply Subtype.ext; apply hNd.1 x.1; intro v
            let c₁ := -(B f v); let c₂ := B e v
            let v0 : U := ⟨v - (c₁ • e + c₂ • f), ⟨by change B e _ = 0; simp [c₁, c₂, hAlt e, hef],
              by change B f _ = 0; simp [c₁, c₂, hAlt f, hfe]⟩⟩
            have hv : v = c₁ • e + c₂ • f + v0.1 := by simp [v0]
            have hxe : B x.1 e = 0 := by rw [← hAlt.neg_eq, x.2.1, neg_zero]
            have hxf : B x.1 f = 0 := by rw [← hAlt.neg_eq, x.2.2, neg_zero]
            rw [hv, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hxe, hxf,
              mul_zero, mul_zero, add_zero, zero_add]; exact hx v0
          exact ⟨hsep, fun x hx => hsep x fun z => by
            rw [← hAlt.neg_eq]; change -(BU z x) = 0; rw [hx z, neg_zero]⟩
        obtain ⟨t, ht⟩ := ih m'' (by omega) hUdim BU hBU_alt hBU_nd
        exact ⟨t + 1, by omega⟩

/-! ## 2. Symplectic `N_k` Bounds (`nondeg_bounds_of_large_sp`) -/

private lemma sp_nondeg_arith {d k : ℕ} (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (hkd : 16 * (k * (2 * d - 3 * k + 1)) ≤ d * (d + 1) + 16) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧ 2 * d ≤ k * (2 * d - 3 * k + 1) := by
  have hd24 : 24 ≤ d := by
    by_contra hlt
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have h1 : 2 * d - 3 * 2 + 1 + 6 = 2 * d + 1 := by omega
      nlinarith
    · have hk3 : 3 ≤ k := by omega
      have h2 : d + 2 ≤ 2 * (2 * d - 3 * k + 1) := by omega
      have h3 : 3 * (d + 2) ≤ 2 * (k * (2 * d - 3 * k + 1)) := by
        calc 3 * (d + 2) ≤ k * (d + 2) := Nat.mul_le_mul_right _ hk3
          _ ≤ k * (2 * (2 * d - 3 * k + 1)) := Nat.mul_le_mul_left _ h2
          _ = 2 * (k * (2 * d - 3 * k + 1)) := by ring
      nlinarith
  have h4k10 : 4 * k + 10 ≤ d := by
    by_contra hlt
    have h1 : d - 9 ≤ 4 * k := by omega
    have h2 : d + 2 ≤ 2 * (2 * d - 3 * k + 1) := by omega
    have h3 : (d - 9) * (d + 2) ≤ 8 * (k * (2 * d - 3 * k + 1)) := by
      calc (d - 9) * (d + 2) ≤ (4 * k) * (d + 2) := Nat.mul_le_mul_right _ h1
        _ ≤ (4 * k) * (2 * (2 * d - 3 * k + 1)) := Nat.mul_le_mul_left _ h2
        _ = 8 * (k * (2 * d - 3 * k + 1)) := by ring
    zify [show 9 ≤ d by omega] at h3 hkd
    nlinarith
  have h2d : 2 * d ≤ k * (2 * d - 3 * k + 1) := by
    have h1 : d + 10 ≤ 2 * d - 3 * k + 1 := by omega
    nlinarith
  exact ⟨hd24, h4k10, h2d⟩

private lemma su_nondeg_arith {d k : ℕ} (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (hexp_lt : 16 * (min k ((d - k) / 2) * (2 * d - 2 * k - min k ((d - k) / 2) - 1)) < d * (d + 1) + 2) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧ 2 * d ≤ min k ((d - k) / 2) * (2 * d - 2 * k - min k ((d - k) / 2) - 1) := by
  set r := min k ((d - k) / 2)
  have hr_eq_k : r = k := by
    rcases min_choice k ((d - k) / 2) with h1 | h1
    · exact h1
    · exfalso
      have h2r : d - 1 ≤ 4 * r := by omega
      have h3r : 3 * d - 1 ≤ 4 * (2 * d - 2 * k - r - 1) := by omega
      have hmul : (d - 1) * (3 * d - 1) ≤ 16 * (r * (2 * d - 2 * k - r - 1)) := by
        calc (d - 1) * (3 * d - 1) ≤ (4 * r) * (3 * d - 1) := Nat.mul_le_mul_right _ h2r
          _ ≤ (4 * r) * (4 * (2 * d - 2 * k - r - 1)) := Nat.mul_le_mul_left _ h3r
          _ = 16 * (r * (2 * d - 2 * k - r - 1)) := by ring
      zify [show 1 ≤ d by omega, show 1 ≤ 3 * d by omega] at hmul hexp_lt
      nlinarith
  have h3k_le : 3 * k ≤ d := by
    have hmr := min_le_right k ((d - k) / 2)
    have hml := min_le_left k ((d - k) / 2)
    omega
  have hexp_k : 16 * (k * (2 * d - 3 * k - 1)) < d * (d + 1) + 2 := by
    rw [hr_eq_k] at hexp_lt
    simpa [show 2 * d - 2 * k - k - 1 = 2 * d - 3 * k - 1 by omega] using hexp_lt
  have hd24 : 24 ≤ d := by
    by_contra hlt
    by_cases hk2_eq : k = 2
    · subst hk2_eq
      have h1 : 2 * d - 3 * 2 - 1 + 7 = 2 * d := by omega
      nlinarith
    · by_cases hk3_eq : k = 3
      · subst hk3_eq
        have h1 : 2 * d - 3 * 3 - 1 + 10 = 2 * d := by omega
        nlinarith
      · have hk4 : 4 ≤ k := by omega
        have h1 : d - 1 ≤ 2 * d - 3 * k - 1 := by omega
        have h2 : 4 * (d - 1) ≤ k * (2 * d - 3 * k - 1) := Nat.mul_le_mul hk4 h1
        zify [show 1 ≤ d by omega] at h2 hexp_k
        nlinarith
  have h4k10 : 4 * k + 10 ≤ d := by
    by_contra hlt
    have h1 : d - 9 ≤ 4 * k := by omega
    have h2 : d - 1 ≤ 2 * d - 3 * k - 1 := by omega
    have h3 : (d - 9) * (d - 1) ≤ 4 * (k * (2 * d - 3 * k - 1)) := by
      calc (d - 9) * (d - 1) ≤ (4 * k) * (d - 1) := Nat.mul_le_mul_right _ h1
        _ ≤ (4 * k) * (2 * d - 3 * k - 1) := Nat.mul_le_mul_left _ h2
        _ = 4 * (k * (2 * d - 3 * k - 1)) := by ring
    zify [show 9 ≤ d by omega, show 1 ≤ d by omega] at h3 hexp_k
    nlinarith
  have h2d : 2 * d ≤ r * (2 * d - 2 * k - r - 1) := by
    rw [hr_eq_k]
    have h1 : d + 9 ≤ 2 * d - 2 * k - k - 1 := by omega
    nlinarith
  exact ⟨hd24, h4k10, h2d⟩

/-- For `PSp ≤ H ≤ PΓSp` acting on `Ω_sub ⊆ NondegAlt B k` (`Even k`, `2 ≤ k`, `2 * k < d`),
`g4Cutoff n < |PΓSp|` forces `24 ≤ d`, `4 * k + 10 ≤ d`, and `|PG| ≤ 6 * n`. -/
theorem nondeg_bounds_of_large_sp {p e d k n : ℕ} [Fact p.Prime] (he : 1 ≤ e)
    (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hSp : PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H)
    (hH_le : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    (Ω_sub : Set (SubspaceK (GaloisField p e) (Fin d → GaloisField p e) k))
    (hΩ_sub : Ω_sub ⊆ NondegAlt B k) (hne : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))} [Nontrivial (Fin d → GaloisField p e)]
    (h2 : 2 ≤ Module.finrank (GaloisField p e) (Fin d → GaloisField p e))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaSp_le_PGammaL B)) k Ω_sub G)
    (hbig : g4Cutoff n < Nat.card (PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧
      Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ≤ 6 * n := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = p ^ e := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
  have hq2 : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos he)
  have he_lt : e < p ^ e := by have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le he; omega
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V k // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hne
  let bW : Module.Basis (Fin k) K W₀.1 := (Module.finBasis K W₀.1).reindex (finCongr W₀.2)
  have hBW_nd : (B.comp W₀.1.subtype W₀.1.subtype).Nondegenerate :=
    ⟨fun u hu => Subtype.ext (hΩ_sub hW₀ u.1 u.2 fun v hv => hu ⟨v, hv⟩),
     fun u hu => Subtype.ext (hΩ_sub hW₀ u.1 u.2 fun v hv => by
       rw [← hAlt.neg_eq]; change -(B.comp W₀.1.subtype W₀.1.subtype ⟨v, hv⟩ u) = 0; rw [hu ⟨v, hv⟩, neg_zero])⟩
  obtain ⟨eB, heB⟩ := exists_dual_basis_bilin (B.comp W₀.1.subtype W₀.1.subtype) hBW_nd bW
  let W0p : Submodule K V :=
    { carrier := {v | ∀ u ∈ W₀.1, B u v = 0}
      add_mem' := fun hx hy u hu => by change B u (_ + _) = 0; rw [map_add, hx u hu, hy u hu, add_zero]
      zero_mem' := fun _ _ => map_zero _
      smul_mem' := fun c _ hx u hu => by change B u (c • _) = 0; rw [map_smul, smul_eq_mul, hx u hu, mul_zero] }
  have hdisj : Disjoint W₀.1 W0p := by
    rw [Submodule.disjoint_def]; intro x hx1 hx2; exact hΩ_sub hW₀ x hx1 fun v hv => by
      rw [← hAlt.neg_eq, hx2 v hv, neg_zero]
  have hdimW0p : d - k ≤ Module.finrank K W0p := by
    let ev : V →ₗ[K] (Fin k → K) :=
      { toFun := fun v i => B (bW i).1 v, map_add' := fun _ _ => funext fun _ => map_add _ _ _,
        map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
    have hker : LinearMap.ker ev = W0p := by
      ext v; simp only [LinearMap.mem_ker, ev, W0p, funext_iff]; constructor
      · intro hv u hu
        have hu_eq : u = ∑ i : Fin k, (bW.repr ⟨u, hu⟩ i) • (bW i).1 := by
          have h1 := congrArg W₀.1.subtype (bW.sum_repr ⟨u, hu⟩).symm
          rw [map_sum] at h1; simpa [map_smul] using h1
        rw [hu_eq, map_sum, LinearMap.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by
          have hvi : B (bW i).1 v = 0 := hv i
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hvi, mul_zero]
      · intro hv i; exact hv (bW i).1 (bW i).2
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    have hrg : Module.finrank K (LinearMap.range ev) ≤ k := (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
    rw [hker, Module.finrank_fin_fun] at hrk; omega
  -- Pairwise-orthogonal `k`-tuples in `W0p` inject into `Ω_sub` via `∏_{j=0}^{k-1} spEichler B hAlt (x j) (eB j)`!
  let Tuples (r : ℕ) := {x : Fin r → W0p // ∀ a b : Fin r, B (x a).1 (x b).1 = 0}
  have hcard_tup : ∀ r : ℕ, r ≤ d - k →
      (∏ j : Fin r, (p ^ e) ^ (d - k - j.1)) ≤ Nat.card (Tuples r) := by
    intro r hr; induction r with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, fun a => a.elim0⟩, inferInstance⟩
    | succ r' ih =>
      rw [Fin.prod_univ_castSucc]
      let _ : Fintype (Tuples r') := Fintype.ofFinite _
      let _ : Fintype (Tuples (r' + 1)) := Fintype.ofFinite _
      have hfib : ∀ x : Tuples r', (p ^ e) ^ (d - k - r') ≤ Nat.card {v : W0p // ∀ a : Fin r', B (x.1 a).1 v.1 = 0} := fun x => by
        let S : Submodule K W0p :=
          { carrier := {v | ∀ a : Fin r', B (x.1 a).1 v.1 = 0}
            add_mem' := fun ha hb a => by change B (x.1 a).1 (_ + _) = 0; rw [map_add, ha a, hb a, add_zero]
            zero_mem' := fun a => map_zero _
            smul_mem' := fun c _ ha a => by change B (x.1 a).1 (c • _) = 0; rw [map_smul, smul_eq_mul, ha a, mul_zero] }
        let ev : W0p →ₗ[K] (Fin r' → K) :=
          { toFun := fun v a => B (x.1 a).1 v.1, map_add' := fun _ _ => funext fun _ => map_add _ _ _,
            map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
        have hker : LinearMap.ker ev = S := by ext v; simp [ev, S, LinearMap.mem_ker, funext_iff]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev
        have hrg : Module.finrank K (LinearMap.range ev) ≤ r' := (Submodule.finrank_le _).trans (by rw [Module.finrank_fin_fun])
        rw [hker] at hrk
        have hdimS : d - k - r' ≤ Module.finrank K S := by omega
        calc (p ^ e) ^ (d - k - r') ≤ (p ^ e) ^ Module.finrank K S := Nat.pow_le_pow_right (by omega) hdimS
          _ = Nat.card S := by rw [Module.natCard_eq_pow_finrank (K := K) (V := S), Nat.card_eq_fintype_card, hK]
          _ = Nat.card {v : W0p // ∀ a : Fin r', B (x.1 a).1 v.1 = 0} := rfl
      let emb : (Σ x : Tuples r', {v : W0p // ∀ a : Fin r', B (x.1 a).1 v.1 = 0}) → Tuples (r' + 1) := fun ⟨x, v⟩ =>
        ⟨Fin.snoc x.1 v.1, fun a b => by
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [hAlt v.1.1]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [← hAlt.neg_eq, v.2 b', neg_zero]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact v.2 a'
          · simp only [Fin.snoc_castSucc]; exact x.2 a' b'⟩
      have hinj : Function.Injective emb := by
        rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h; have hval := congrArg Subtype.val h
        have hx : x₁ = x₂ := Subtype.ext (funext fun i => by have := congrFun hval i.castSucc; simpa [emb] using this)
        subst hx; rw [show v₁ = v₂ from Subtype.ext (by have := congrFun hval (Fin.last r'); simpa [emb] using this)]
      have hle := Nat.card_le_card_of_injective emb hinj
      rw [Nat.card_eq_fintype_card (α := Σ _ : Tuples r', _), Fintype.card_sigma] at hle
      calc (∏ j : Fin r', (p ^ e) ^ (d - k - j.1)) * (p ^ e) ^ (d - k - r')
          ≤ Nat.card (Tuples r') * (p ^ e) ^ (d - k - r') := Nat.mul_le_mul_right _ (ih (by omega))
        _ = ∑ _x : Tuples r', (p ^ e) ^ (d - k - r') := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ ∑ x : Tuples r', Fintype.card {v : W0p // ∀ a : Fin r', B (x.1 a).1 v.1 = 0} :=
              Finset.sum_le_sum fun x _ => by rw [← Nat.card_eq_fintype_card]; exact hfib x
        _ ≤ Nat.card (Tuples (r' + 1)) := hle
  -- Map each `x : Tuples k` to `g(x)(W₀) ∈ Ω_sub` via product of `spEichler`!
  have hex_g : ∀ x : Tuples k, ∃ g ∈ Sp K V B, ∀ i : Fin k, g (bW i).1 = (bW i).1 + (x.1 i).1 := fun x => by
    have hfold : ∀ r : ℕ, (hr : r ≤ k) →
        ∃ g ∈ Sp K V B, (∀ j : Fin k, g (x.1 j).1 = (x.1 j).1) ∧
          (∀ i : Fin k, g (bW i).1 = (bW i).1 + if h : i.1 < r then (x.1 i).1 else 0) := by
      intro r hr; induction r with
      | zero => exact ⟨1, (Sp K V B).one_mem, fun _ => rfl, fun _ => by simp⟩
      | succ r' ih =>
        obtain ⟨g, hgSp, hgx, hgb⟩ := ih (by omega)
        let idx : Fin k := ⟨r', by omega⟩
        have hse : B (x.1 idx).1 (eB idx).1 = 0 := by rw [← hAlt.neg_eq, (x.1 idx).2 _ (eB idx).2, neg_zero]
        let T := spEichler B hAlt (x.1 idx).1 (eB idx).1 hse
        have hTSp : T.toEquiv ∈ Sp K V B := spEichler_mem_Sp B hAlt _ _ hse
        refine ⟨T.toEquiv * g, (Sp K V B).mul_mem hTSp hgSp, fun j => ?_, fun i => ?_⟩
        · rw [Perm.mul_apply, hgx j]
          have h1 : B (x.1 j).1 (x.1 idx).1 = 0 := x.2 j idx
          have h2 : B (x.1 j).1 (eB idx).1 = 0 := by rw [← hAlt.neg_eq, (x.1 j).2 _ (eB idx).2, neg_zero]
          change T (x.1 j).1 = (x.1 j).1
          rw [spEichler_apply_perp B hAlt _ _ hse h1, h2, zero_smul, add_zero]
        · rw [Perm.mul_apply, hgb i]
          change T ((bW i).1 + if h : i.1 < r' then (x.1 i).1 else 0) = _
          rw [map_add]
          have hT1 : T (bW i).1 = (bW i).1 + (if i = idx then (1 : K) else 0) • (x.1 idx).1 := by
            have hws : B (bW i).1 (x.1 idx).1 = 0 := (x.1 idx).2 (bW i).1 (bW i).2
            rw [spEichler_apply_perp B hAlt _ _ hse hws]
            have := heB i idx; exact congrArg ((bW i).1 + · • (x.1 idx).1) this
          have hT2 : T (if h : i.1 < r' then (x.1 i).1 else 0) = if h : i.1 < r' then (x.1 i).1 else 0 := by
            split_ifs with hi
            · have h1 : B (x.1 i).1 (x.1 idx).1 = 0 := x.2 i idx
              have h2 : B (x.1 i).1 (eB idx).1 = 0 := by rw [← hAlt.neg_eq, (x.1 i).2 _ (eB idx).2, neg_zero]
              rw [spEichler_apply_perp B hAlt _ _ hse h1, h2, zero_smul, add_zero]
            · exact map_zero T
          rw [hT1, hT2]
          by_cases hlt : i.1 < r'
          · have hne' : i ≠ idx := fun h => by have := congrArg Fin.val h; simp only [idx] at this; omega
            simp [hlt, hne', show i.1 < r' + 1 by omega]
          · by_cases heq : i.1 = r'
            · have hi_eq : i = idx := Fin.ext heq; subst hi_eq
              simp [idx]
            · have hne' : i ≠ idx := fun h => heq (congrArg Fin.val h)
              simp [hlt, hne', show ¬ i.1 < r' + 1 by omega]
    obtain ⟨g, hgSp, -, hgb⟩ := hfold k le_rfl
    exact ⟨g, hgSp, fun i => by simpa [i.2] using hgb i⟩
  let toΩ : Tuples k → {W : SubspaceK K V k // W ∈ Ω_sub} := fun x =>
    let g := Classical.choose (hex_g x)
    let hgSp := (Classical.choose_spec (hex_g x)).1
    let hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hgSp)
    let π := projHom K V ⟨g, hgGL⟩
    have hπH : π ∈ H := hSp ⟨g, hgSp, fun v hv => ⟨fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
    ⟨subspaceActHom K V h2 k ⟨π, (hH_le.trans (PGammaSp_le_PGammaL B)) hπH⟩ W₀,
      (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀⟩
  have hinj_Ω : Function.Injective toΩ := fun x₁ x₂ h => by
    have hW : (toΩ x₁).1.1 = (toΩ x₂).1.1 := congrArg (fun W => W.1.1) h
    apply Subtype.ext; funext i
    let g₁ := Classical.choose (hex_g x₁); have hg1 := Classical.choose_spec (hex_g x₁)
    let g₂ := Classical.choose (hex_g x₂); have hg2 := Classical.choose_spec (hex_g x₂)
    have hGL1 : g₁ ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hg1.1)
    have hGL2 : g₂ ∈ GammaL K V := GLV_le_GammaL K V (Sp_le_GLV K V B hg2.1)
    have hto1 : (toΩ x₁).1.1 = gammaMapSubspace ⟨g₁, hGL1⟩ W₀.1 :=
      subspaceActHom_apply h2 k ⟨g₁, hGL1⟩ W₀
    have hto2 : (toΩ x₂).1.1 = gammaMapSubspace ⟨g₂, hGL2⟩ W₀.1 :=
      subspaceActHom_apply h2 k ⟨g₂, hGL2⟩ W₀
    have hmem1 : (bW i).1 + (x₁.1 i).1 ∈ (toΩ x₁).1.1 := by
      rw [hto1, mem_gammaMapSubspace, ← hg1.2 i]
      show g₁⁻¹ (g₁ (bW i).1) ∈ W₀.1
      rw [perm_inv_apply_self]; exact (bW i).2
    rw [hW, hto2, mem_gammaMapSubspace] at hmem1
    obtain ⟨L₂, -, hL₂⟩ := hg2.1
    have hrepr := bW.sum_repr ⟨g₂⁻¹ ((bW i).1 + (x₁.1 i).1), hmem1⟩
    set c := bW.repr ⟨g₂⁻¹ ((bW i).1 + (x₁.1 i).1), hmem1⟩
    have hval : (bW i).1 + (x₁.1 i).1 = ∑ j : Fin k, c j • ((bW j).1 + (x₂.1 j).1) := by
      have hu : g₂⁻¹ ((bW i).1 + (x₁.1 i).1) = ∑ j : Fin k, c j • (bW j).1 := by
        calc g₂⁻¹ ((bW i).1 + (x₁.1 i).1) = (∑ j, c j • bW j).1 := congrArg Subtype.val hrepr.symm
          _ = _ := by simp
      calc (bW i).1 + (x₁.1 i).1 = g₂ (g₂⁻¹ ((bW i).1 + (x₁.1 i).1)) := (g₂.apply_symm_apply _).symm
        _ = L₂ (∑ j : Fin k, c j • (bW j).1) := by rw [hu]; exact congrArg (fun p : Perm V => p _) hL₂.symm
        _ = ∑ j : Fin k, c j • L₂ (bW j).1 := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul L₂ _ _
        _ = ∑ j : Fin k, c j • ((bW j).1 + (x₂.1 j).1) := Finset.sum_congr rfl fun j _ => by
              rw [show L₂ (bW j).1 = g₂ (bW j).1 from congrArg (fun f : Perm V => f (bW j).1) hL₂, hg2.2 j]
    -- Split `hval` into `W₀` and `W0p` components via `Disjoint W₀.1 W0p`!
    have hW0_diff : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 ∈ W₀.1 :=
      W₀.1.sub_mem (bW i).2 (Submodule.sum_mem _ fun j _ => W₀.1.smul_mem _ (bW j).2)
    have hW0p_diff : (∑ j : Fin k, c j • (x₂.1 j).1) - (x₁.1 i).1 ∈ W0p :=
      W0p.sub_mem (Submodule.sum_mem _ fun j _ => W0p.smul_mem _ (x₂.1 j).2) (x₁.1 i).2
    have hEq_diff : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 = (∑ j : Fin k, c j • (x₂.1 j).1) - (x₁.1 i).1 := by
      have h1 : (bW i).1 + (x₁.1 i).1 = (∑ j : Fin k, c j • (bW j).1) + ∑ j : Fin k, c j • (x₂.1 j).1 := by
        rw [hval, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
      exact sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm (∑ j, c j • (x₂.1 j).1)]; exact h1)
    have hzero : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 = 0 :=
      (Submodule.disjoint_def.1 hdisj) _ hW0_diff (hEq_diff.symm ▸ hW0p_diff)
    have hc_eq : ∀ j : Fin k, c j = if j = i then 1 else 0 := by
      have hbi : bW i = ∑ j : Fin k, c j • bW j := Subtype.ext (by
        have := sub_eq_zero.1 hzero; simpa using this)
      intro j
      have := congrArg (fun w => bW.repr w j) hbi
      simpa [bW.repr_self, Finsupp.single_apply, eq_comm] using this.symm
    have hzero2 : (∑ j : Fin k, c j • (x₂.1 j).1) - (x₁.1 i).1 = 0 := hEq_diff ▸ hzero
    have hx_eq : (x₁.1 i).1 = (x₂.1 i).1 := by
      have h1 := (sub_eq_zero.1 hzero2).symm
      simpa [hc_eq] using h1
    exact Subtype.ext hx_eq
  have hsum_exp : ∑ j : Fin k, (d - k - j.1) = k * (2 * d - 3 * k + 1) / 2 := by
    have h2' : 2 * ∑ j : Fin k, (d - k - j.1) = k * (2 * d - 3 * k + 1) := by
      have hsum_id : 2 * ∑ j : Fin k, j.1 = k * (k - 1) := by
        rw [show (∑ j : Fin k, j.1) = ∑ j ∈ Finset.range k, j from Fin.sum_univ_eq_sum_range (fun x => x) k,
          mul_comm, Finset.sum_range_id_mul_two]
      have hsub : ∑ j : Fin k, (d - k - j.1) + ∑ j : Fin k, j.1 = k * (d - k) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ j : Fin k, (d - k - j.1 + j.1) = ∑ _j : Fin k, (d - k) := Finset.sum_congr rfl fun j _ => by omega
          _ = k * (d - k) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      zify [show k ≤ d by omega, show 3 * k ≤ 2 * d by omega, show 1 ≤ k by omega] at hsum_id hsub ⊢
      linarith
    omega
  have hn_ge : (p ^ e) ^ (k * (2 * d - 3 * k + 1) / 2) ≤ n := by
    rw [hn_eq, ← hsum_exp, ← Finset.prod_pow_eq_pow_sum]
    exact (hcard_tup k (by omega)).trans (Nat.card_le_card_of_injective toΩ hinj_Ω)
  have hord := card_PGammaSp_le he (by omega) B hAlt hNd
  have hexp_lt : 16 * (k * (2 * d - 3 * k + 1) / 2) < d * (d + 1) / 2 + 1 := by
    by_contra hge; push Not at hge
    have hlo : (p ^ e) ^ (16 * (k * (2 * d - 3 * k + 1) / 2)) ≤ g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]
      exact Nat.pow_le_pow_left (hn_ge.trans (Nat.le_mul_of_pos_left n (by norm_num))) 16
    have hup : Nat.card (PGammaSp K V B) < (p ^ e) ^ (d * (d + 1) / 2 + 1) :=
      calc Nat.card (PGammaSp K V B) ≤ e * (p ^ e) ^ (d * (d + 1) / 2) := hord
        _ < p ^ e * (p ^ e) ^ (d * (d + 1) / 2) := Nat.mul_lt_mul_of_pos_right he_lt (pow_pos (by omega) _)
        _ = (p ^ e) ^ (d * (d + 1) / 2 + 1) := (pow_succ' _ _).symm
    exact absurd (lt_of_le_of_lt (hlo.trans' (Nat.pow_le_pow_right (by omega) hge)) hbig) (not_lt_of_ge hup.le)
  have hkd : 16 * (k * (2 * d - 3 * k + 1)) ≤ d * (d + 1) + 16 := by omega
  obtain ⟨hd24, h4k10, h2d⟩ := sp_nondeg_arith hd4 hk2 h2k hkd
  have hS_le : Nat.card (ℙ K V) ≤ 6 * n := by
    have hPG : Nat.card (ℙ K V) ≤ (p ^ e) ^ d := by rw [← hK]; exact card_PG_le_pow
    have hexp : d ≤ k * (2 * d - 3 * k + 1) / 2 := by omega
    exact hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans (hn_ge.trans (Nat.le_mul_of_pos_left n (by norm_num))))
  exact ⟨hd24, h4k10, hS_le⟩

/-! ## 3. Unitary `N_k` Bounds (`nondeg_bounds_of_large_su`) -/

private lemma card_herm_perp_sing_ge {p f m' : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    {σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f)} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    {W : Type} [AddCommGroup W] [Module (GaloisField p (2 * f)) W] [Finite W]
    {B : W → W → GaloisField p (2 * f)} (hB : IsHermitianForm σ B)
    (hm : 2 * m' + 2 ≤ Module.finrank (GaloisField p (2 * f)) W)
    (x : Fin m' → W) (hx : ∀ a b : Fin m', B (x a) (x b) = 0) :
    (p ^ f) ^ (2 * Module.finrank (GaloisField p (2 * f)) W - 2 * m' - 2) ≤
      Nat.card {v : W // B v v = 0 ∧ ∀ a : Fin m', B (x a) v = 0} := by
  classical
  let K := GaloisField p (2 * f)
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Module.Finite K W := Module.Finite.of_finite
  have hmK : 2 * m' + 2 ≤ Module.finrank K W := hm
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), show 2 * f = f * 2 by ring, pow_mul]
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have hinv_σ : ∀ c : K, σ (σ c) = c := fun c => by
    have h1 : σ.symm (σ c) = c := σ.symm_apply_apply c; rwa [hσ] at h1
  have hsumR : ∀ {ι : Type} (s : Finset ι) (u : W) (g : ι → W), B u (∑ i ∈ s, g i) = ∑ i ∈ s, B u (g i) := by
    intro ι s u g; induction s using Finset.induction_on with
    | empty => simp [hermitian_zero_right hB]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
  have hsumL : ∀ {ι : Type} (s : Finset ι) (g : ι → W) (y : W), B (∑ i ∈ s, g i) y = ∑ i ∈ s, B (g i) y := by
    intro ι s g y; induction s using Finset.induction_on with
    | empty => simp [hermitian_zero_left hB]
    | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitian_add_left hB, ih]
  let bW := Module.finBasis K W
  let σW : W → W := fun w => bW.equivFun.symm (fun i => σ (bW.equivFun w i))
  have hσW_inv : ∀ w, σW (σW w) = w := fun w => by
    simp only [σW, LinearEquiv.apply_symm_apply, hinv_σ]; exact bW.equivFun.symm_apply_apply w
  let Φ : W →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun v i => B (σW v) (bW i)
      map_add' := fun u v => funext fun i => by
        have h : σW (u + v) = σW u + σW v := by dsimp only [σW]; rw [← map_add]; congr 1; funext j; simp [map_add]
        change B (σW (u + v)) (bW i) = B (σW u) (bW i) + B (σW v) (bW i); rw [h]; exact hermitian_add_left hB _ _ _
      map_smul' := fun c v => funext fun i => by
        have h : σW (c • v) = σ c • σW v := by dsimp only [σW]; rw [← map_smul]; congr 1; funext j; simp [map_mul]
        change B (σW (c • v)) (bW i) = c * B (σW v) (bW i); rw [h, hermitian_smul_left hB, hinv_σ c] }
  have hΦ_inj : Function.Injective Φ := fun u v huv => by
    have h0 : σW u - σW v = 0 := hB.2.2.2 _ fun y => by
      rw [← bW.sum_repr y, hsumR]; refine Finset.sum_eq_zero fun i _ => ?_
      rw [hB.2.1, hermitian_sub_left hB]
      have hΦi : B (σW u) (bW i) = B (σW v) (bW i) := congrFun huv i
      rw [hΦi, sub_self, mul_zero]
    rw [← hσW_inv u, ← hσW_inv v, sub_eq_zero.1 h0]
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [Module.finrank_fin_fun])).1 hΦ_inj
  have hdual : ∀ ℓ : W →ₗ[K] K, ∃ w : W, ∀ y : W, B (σW w) y = ℓ y := fun ℓ => by
    obtain ⟨w, hw⟩ := hΦ_surj (fun i => ℓ (bW i))
    refine ⟨w, fun y => ?_⟩
    rw [← bW.sum_repr y, hsumR, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB.2.1, map_smul, smul_eq_mul]
    have hΦi : B (σW w) (bW i) = ℓ (bW i) := congrFun hw i
    rw [hΦi]
  let U : Submodule K W := Submodule.span K (Set.range x)
  have hUdim : Module.finrank K U ≤ m' :=
    (finrank_span_le_card (Set.range x)).trans ((Set.toFinset_card (Set.range x)).symm ▸ (Fintype.card_range_le x).trans (by simp))
  let Uperp : Submodule K W :=
    { carrier := {v | ∀ u ∈ U, B u v = 0}
      add_mem' := fun ha hb u hu => by change B u (_ + _) = 0; rw [hB.1, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun c _ ha u hu => by change B u (c • _) = 0; rw [hB.2.1, ha u hu, mul_zero] }
  have hU_le : U ≤ Uperp := fun u hu w hw => by
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu hw
    obtain ⟨cu, rfl⟩ := hu; obtain ⟨cw, rfl⟩ := hw
    rw [Finsupp.sum, Finsupp.sum, hsumL]
    exact Finset.sum_eq_zero fun a _ => by
      rw [hsumR]; exact Finset.sum_eq_zero fun b _ => by
        rw [hermitian_smul_left hB, hB.2.1, hx a b, mul_zero, mul_zero]
  let bU := Module.finBasis K U
  let U_in : Submodule K Uperp := U.comap Uperp.subtype
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U_in
  have hdimUp : Module.finrank K Uperp + Module.finrank K U = Module.finrank K W := by
    let ev : W →ₗ[K] (Fin (Module.finrank K U) → K) :=
      { toFun := fun v i => B (bU i).1 v, map_add' := fun _ _ => funext fun _ => hB.1 _ _ _,
        map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
    have hker : LinearMap.ker ev = Uperp := by
      ext v; simp only [LinearMap.mem_ker, ev, Uperp, funext_iff]; constructor
      · intro hv u hu
        have hu_eq : u = ∑ i, (bU.repr ⟨u, hu⟩ i) • (bU i).1 := by
          have h1 := congrArg U.subtype (bU.sum_repr ⟨u, hu⟩).symm
          simpa only [Submodule.coe_subtype, map_sum, map_smul] using h1
        rw [hu_eq, hsumL]; exact Finset.sum_eq_zero fun i _ => by
          have hvi : B (bU i).1 v = 0 := hv i
          rw [hermitian_smul_left hB, hvi, mul_zero]
      · intro hv i; exact hv (bU i).1 (bU i).2
    have hev_surj : Function.Surjective ev := fun y => by
      obtain ⟨Uc, hUc⟩ := Submodule.exists_isCompl U
      let ℓ : W →ₗ[K] K := ((bU.constr K fun i => σ (y i)).comp (LinearMap.fst K U Uc)).comp
        (Submodule.prodEquivOfIsCompl U Uc hUc).symm.toLinearMap
      obtain ⟨w, hw⟩ := hdual ℓ
      refine ⟨σW w, funext fun i => ?_⟩
      have h1 := hw (bU i).1
      have hpair : Submodule.prodEquivOfIsCompl U Uc hUc (bU i, 0) = (bU i).1 := by simp
      have h2 : ℓ (bU i).1 = σ (y i) := by
        change (bU.constr K _) ((Submodule.prodEquivOfIsCompl U Uc hUc).symm (bU i).1).1 = σ (y i)
        rw [← hpair, LinearEquiv.symm_apply_apply]; simp
      change B (bU i).1 (σW w) = y i
      rw [hB.2.2.1, h1.trans h2, hinv_σ (y i)]
    have hrk := LinearMap.finrank_range_add_finrank_ker ev
    rw [LinearMap.range_eq_top.2 hev_surj, finrank_top, hker, Module.finrank_fin_fun] at hrk; omega
  have hUin_dim : Module.finrank K U_in = Module.finrank K U := by
    have hmap : U_in.map Uperp.subtype = U := Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hU_le)
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Uperp.subtype Subtype.val_injective U_in), hmap]
  have hCdim : Module.finrank K C = Module.finrank K W - 2 * Module.finrank K U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U_in C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero, hUin_dim] at h1; omega
  have hBC : IsHermitianForm σ (fun a b : C => B a.1.1 b.1.1) :=
    ⟨fun a b c => hB.1 _ _ _, fun c a b => hB.2.1 _ _ _, fun a b => hB.2.2.1 _ _, fun a ha => Subtype.ext (by
      have haUp : ∀ w ∈ Uperp, B a.1.1 w = 0 := fun w hw => by
        obtain ⟨u, hu, c, hc, huc⟩ := Submodule.mem_sup.1 (show (⟨w, hw⟩ : Uperp) ∈ U_in ⊔ C by rw [hC.sup_eq_top]; trivial)
        have hw_eq : w = u.1 + c.1 := congrArg Subtype.val huc.symm
        have hau : B a.1.1 u.1 = 0 := by rw [hB.2.2.1, a.1.2 u.1 hu, map_zero]
        rw [hw_eq, hB.1, hau, zero_add]; exact ha ⟨c, hc⟩
      let UpP : Submodule K W :=
        { carrier := {v | ∀ w ∈ Uperp, B w v = 0}
          add_mem' := fun hx hy w hw => by change B w (_ + _) = 0; rw [hB.1, hx w hw, hy w hw, add_zero]
          zero_mem' := fun w _ => hermitian_zero_right hB w
          smul_mem' := fun c _ hx w hw => by change B w (c • _) = 0; rw [hB.2.1, hx w hw, mul_zero] }
      have hU_le_UpP : U ≤ UpP := fun u hu w hw => by rw [hB.2.2.1, hw u hu, map_zero]
      have hdimUpP : Module.finrank K UpP ≤ Module.finrank K U := by
        let bUp := Module.finBasis K Uperp
        let ev2 : W →ₗ[K] (Fin (Module.finrank K Uperp) → K) :=
          { toFun := fun v i => B (bUp i).1 v, map_add' := fun _ _ => funext fun _ => hB.1 _ _ _,
            map_smul' := fun _ _ => funext fun _ => hB.2.1 _ _ _ }
        have hev2_surj : Function.Surjective ev2 := fun y => by
          obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl Uperp
          let ℓ : W →ₗ[K] K := ((bUp.constr K fun i => σ (y i)).comp (LinearMap.fst K Uperp Wc)).comp
            (Submodule.prodEquivOfIsCompl Uperp Wc hWc).symm.toLinearMap
          obtain ⟨w, hw⟩ := hdual ℓ
          refine ⟨σW w, funext fun i => ?_⟩
          have h1 := hw (bUp i).1
          have hpair : Submodule.prodEquivOfIsCompl Uperp Wc hWc (bUp i, 0) = (bUp i).1 := by simp
          have h2 : ℓ (bUp i).1 = σ (y i) := by
            change (bUp.constr K _) ((Submodule.prodEquivOfIsCompl Uperp Wc hWc).symm (bUp i).1).1 = σ (y i)
            rw [← hpair, LinearEquiv.symm_apply_apply]; simp
          change B (bUp i).1 (σW w) = y i
          rw [hB.2.2.1, h1.trans h2, hinv_σ (y i)]
        have hrk := LinearMap.finrank_range_add_finrank_ker ev2
        rw [LinearMap.range_eq_top.2 hev2_surj, finrank_top, Module.finrank_fin_fun] at hrk
        have hUpP_ker : UpP ≤ LinearMap.ker ev2 := fun v hv => funext fun i => hv _ (bUp i).2
        have hle_ker := Submodule.finrank_mono hUpP_ker
        omega
      have hUpP_eq : U = UpP := Submodule.eq_of_le_of_finrank_eq hU_le_UpP (by
        have := Submodule.finrank_mono hU_le_UpP; omega)
      have haU : a.1 ∈ U_in := by
        change a.1.1 ∈ U; rw [hUpP_eq]
        exact fun w hw => by rw [hB.2.2.1, haUp w hw, map_zero]
      exact (Submodule.disjoint_def.1 hC.disjoint) a.1 haU a.2)⟩
  have hC_S := card_herm_eq_c_ge_sharp hf hσ hne hBC (by change 2 ≤ Module.finrank K C; rw [hCdim]; omega) (map_zero σ)
  rw [hCdim] at hC_S
  let ψ_lift : U × {c : C // c ≠ 0 ∧ B c.1.1 c.1.1 = 0} →
      {v : W // B v v = 0 ∧ ∀ a : Fin m', B (x a) v = 0} := fun ⟨u, c⟩ =>
    ⟨u.1 + c.1.1.1, by
      have huu : B u.1 u.1 = 0 := hU_le u.2 u.1 u.2
      have huc : B u.1 c.1.1.1 = 0 := c.1.1.2 u.1 u.2
      have hcu : B c.1.1.1 u.1 = 0 := by rw [hB.2.2.1, huc, map_zero]
      refine ⟨by rw [hermitian_add_left hB, hB.1, hB.1, huu, huc, hcu, c.2.2]; ring,
        fun a => by rw [hB.1, hU_le u.2 (x a) (Submodule.subset_span ⟨a, rfl⟩),
          c.1.1.2 (x a) (Submodule.subset_span ⟨a, rfl⟩), add_zero]⟩⟩
  have hinj_lift : Function.Injective ψ_lift := by
    rintro ⟨u₁, c₁⟩ ⟨u₂, c₂⟩ h
    have hval : u₁.1 + c₁.1.1.1 = u₂.1 + c₂.1.1.1 := congrArg Subtype.val h
    have hdiff : c₁.1.1 - c₂.1.1 ∈ U_in := by
      change c₁.1.1.1 - c₂.1.1.1 ∈ U
      rw [show c₁.1.1.1 - c₂.1.1.1 = u₂.1 - u₁.1 by
        have := congrArg (· - u₁.1 - c₂.1.1.1) hval; simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this]
      exact U.sub_mem u₂.2 u₁.2
    have hc_eq : c₁ = c₂ := Subtype.ext (Subtype.ext (sub_eq_zero.1 ((Submodule.disjoint_def.1 hC.disjoint) _ hdiff (C.sub_mem c₁.1.2 c₂.1.2))))
    subst hc_eq; rw [show u₁ = u₂ from Subtype.ext (add_right_cancel hval)]
  have hle_lift := Nat.card_le_card_of_injective ψ_lift hinj_lift
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := K) (V := U), Nat.card_eq_fintype_card, hK, ← pow_mul (p ^ f) 2] at hle_lift
  have hq_le : p ^ f ≤ (p ^ f) ^ 2 - 1 := by
    have h1 : 1 ≤ (p ^ f) ^ 2 := by nlinarith
    zify [h1]; nlinarith
  calc (p ^ f) ^ (2 * Module.finrank K W - 2 * m' - 2)
      ≤ (p ^ f) ^ (2 * Module.finrank K W - 2 * Module.finrank K U - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (p ^ f) ^ (2 * Module.finrank K U) * ((p ^ f) * (p ^ f) ^ (2 * (Module.finrank K W - 2 * Module.finrank K U) - 3)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
    _ ≤ (p ^ f) ^ (2 * Module.finrank K U) * (((p ^ f) ^ 2 - 1) * (p ^ f) ^ (2 * (Module.finrank K W - 2 * Module.finrank K U) - 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_le)
    _ ≤ (p ^ f) ^ (2 * Module.finrank K U) * Nat.card {c : C // c ≠ 0 ∧ B c.1.1 c.1.1 = 0} :=
          Nat.mul_le_mul_left _ hC_S
    _ ≤ Nat.card {v : W // B v v = 0 ∧ ∀ a : Fin m', B (x a) v = 0} := hle_lift

/-- For `PSU ≤ H ≤ PΓU` acting on `Ω_sub ⊆ NondegHerm B k` (`2 ≤ k`, `2 * k < d`),
`g4Cutoff n < |PΓU|` forces `24 ≤ d`, `4 * k + 10 ≤ d`, and `|S| ≤ 6 * n`. -/
theorem nondeg_bounds_of_large_su {p f d k n : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (hd4 : 4 ≤ d) (hk2 : 2 ≤ k) (h2k : 2 * k < d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hSU : PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H)
    (hH_le : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (Ω_sub : Set (SubspaceK (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) k))
    (hΩ_sub : Ω_sub ⊆ NondegHerm B k) (hneΩ : Ω_sub.Nonempty)
    {G : Subgroup (Perm (Fin n))} [Nontrivial (Fin d → GaloisField p (2 * f))]
    (h2 : 2 ≤ Module.finrank (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))
    (hM : MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) k Ω_sub G)
    (hbig : g4Cutoff n < Nat.card (PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)) :
    24 ≤ d ∧ 4 * k + 10 ≤ d ∧
      Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ≤ 6 * n := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  let _ : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = (p ^ f) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * f) (by omega), mul_comm 2 f, pow_mul]
  have hq0_2 : 2 ≤ p ^ f := le_trans (Fact.out : p.Prime).two_le
    (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hf)
  have h2f_lt : 2 * f < (p ^ f) ^ 2 := by
    have := le_prime_pow_sub_one (Fact.out : p.Prime).two_le hf
    have h1 : f + 1 ≤ p ^ f := by omega
    nlinarith
  obtain ⟨hinv, eΩ, _, _⟩ := hM
  have hn_eq : n = Nat.card {W : SubspaceK K V k // W ∈ Ω_sub} := by
    rw [← Nat.card_congr eΩ, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨W₀, hW₀⟩ := hneΩ
  let bW : Module.Basis (Fin k) K W₀.1 := (Module.finBasis K W₀.1).reindex (finCongr W₀.2)
  have hBW : IsHermitianForm σ (fun u v : W₀.1 => B u.1 v.1) :=
    ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
     fun u hu => Subtype.ext (hΩ_sub hW₀ u.1 u.2 fun v hv => hu ⟨v, hv⟩)⟩
  obtain ⟨eB, heB⟩ := exists_dual_basis_herm hσ hBW bW
  let W0p : Submodule K V :=
    { carrier := {v | ∀ u ∈ W₀.1, B u v = 0}
      add_mem' := fun hx hy u hu => by change B u (_ + _) = 0; rw [hB.1, hx u hu, hy u hu, add_zero]
      zero_mem' := fun u _ => hermitian_zero_right hB u
      smul_mem' := fun c _ hx u hu => by change B u (c • _) = 0; rw [hB.2.1, hx u hu, mul_zero] }
  have hdisj : Disjoint W₀.1 W0p := by
    rw [Submodule.disjoint_def]; intro x hx1 hx2; exact hΩ_sub hW₀ x hx1 fun v hv => by
      rw [hB.2.2.1, hx2 v hv, map_zero]
  have hsup : W₀.1 ⊔ W0p = ⊤ := by
    rw [eq_top_iff]; intro v _
    let w : W₀.1 := ∑ j : Fin k, B (eB j).1 v • bW j
    have hv_p : v - w.1 ∈ W0p := fun u hu => by
      have he_orth : ∀ a : Fin k, B (eB a).1 (v - w.1) = 0 := fun a => by
        rw [hermitian_sub_right hB]
        have hw_sum : B (eB a).1 w.1 = B (eB a).1 v := by
          have hw1 : w.1 = ∑ j : Fin k, B (eB j).1 v • (bW j).1 := by simp [w]
          rw [hw1]
          have hsumR : ∀ (s : Finset (Fin k)) (g : Fin k → V), B (eB a).1 (∑ j ∈ s, g j) = ∑ j ∈ s, B (eB a).1 (g j) := by
            intro s g; induction s using Finset.induction_on with
            | empty => simp [hermitian_zero_right hB]
            | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hB.1, ih]
          rw [hsumR]
          have : ∀ j : Fin k, B (eB a).1 (B (eB j).1 v • (bW j).1) = if j = a then B (eB a).1 v else 0 := fun j => by
            rw [hB.2.1, heB j a]; split_ifs <;> simp [*]
          simp [this]
        rw [hw_sum, sub_self]
      -- `eB` spans `W₀` since it's linearly independent of size `k = finrank W₀`!
      have hli_e : LinearIndependent K eB := by
        rw [Fintype.linearIndependent_iff]; intro c hc j
        have h1 : B (∑ a : Fin k, c a • eB a).1 (bW j).1 = 0 := by rw [hc]; exact hermitian_zero_left hB _
        have hsumL : ∀ (s : Finset (Fin k)) (g : Fin k → V), B (∑ a ∈ s, g a) (bW j).1 = ∑ a ∈ s, B (g a) (bW j).1 := by
          intro s g; induction s using Finset.induction_on with
          | empty => simp [hermitian_zero_left hB]
          | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hermitian_add_left hB, ih]
        rw [show (∑ a : Fin k, c a • eB a).1 = ∑ a : Fin k, c a • (eB a).1 from by simp, hsumL] at h1
        have hterm : ∀ a : Fin k, B (c a • (eB a).1) (bW j).1 = if a = j then σ (c j) else 0 := fun a => by
          rw [hermitian_smul_left hB, heB j a]
          by_cases hja : j = a <;> simp [hja, eq_comm]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
        exact σ.injective (h1.trans (map_zero σ).symm)
      have hsp_e : Submodule.span K (Set.range eB) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli_e, Fintype.card_fin, W₀.2])
      have hu_in : (⟨u, hu⟩ : W₀.1) ∈ Submodule.span K (Set.range eB) := hsp_e.symm ▸ Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu_in
      obtain ⟨coeffs, hcoeffs⟩ := hu_in
      have hu_val : u = ∑ a ∈ coeffs.support, coeffs a • (eB a).1 := by
        have := congrArg Subtype.val hcoeffs.symm; simpa [Finsupp.sum] using this
      rw [hu_val]
      have hsumL : ∀ (s : Finset (Fin k)) (g : Fin k → V), B (∑ a ∈ s, g a) (v - w.1) = ∑ a ∈ s, B (g a) (v - w.1) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp [hermitian_zero_left hB]
        | @insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, hermitian_add_left hB, ih]
      rw [hsumL]; exact Finset.sum_eq_zero fun a _ => by rw [hermitian_smul_left hB, he_orth a, mul_zero]
    rw [show v = w.1 + (v - w.1) by abel]; exact Submodule.add_mem_sup w.2 hv_p
  have hdimW0p : Module.finrank K W0p = d - k := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₀.1 W0p
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero] at h1
    have h1' : Module.finrank K W₀.1 + Module.finrank K W0p = Module.finrank K V := h1.symm
    have hW0d : Module.finrank K W₀.1 = k := W₀.2
    have hVd : Module.finrank K V = d := Module.finrank_fin_fun K
    omega
  have hBWp : IsHermitianForm σ (fun x y : W0p => B x.1 y.1) :=
    ⟨fun a b c => hB.1 a.1 b.1 c.1, fun c a b => hB.2.1 c a.1 b.1, fun a b => hB.2.2.1 a.1 b.1,
     fun x hx => Subtype.ext (hB.2.2.2 x.1 fun v => by
       obtain ⟨w, hw, p', hp', rfl⟩ := Submodule.mem_sup.1 (hsup.symm ▸ Submodule.mem_top : v ∈ W₀.1 ⊔ W0p)
       have hxw : B x.1 w = 0 := by rw [hB.2.2.1, x.2 w hw, map_zero]
       rw [hB.1, hxw, zero_add]; exact hx ⟨p', hp'⟩)⟩
  -- Pairwise-orthogonal singular `r`-tuples in `W0p` (`r := min k ((d - k) / 2)`):
  let r : ℕ := min k ((d - k) / 2)
  have hr_k : r ≤ k := min_le_left _ _
  have hr_d : 2 * r ≤ d - k := by have := min_le_right k ((d - k) / 2); omega
  let Tuples (m : ℕ) := {x : Fin m → W0p // ∀ a b : Fin m, B (x a).1 (x b).1 = 0}
  have hcard_tup : ∀ m : ℕ, m ≤ r →
      (∏ j : Fin m, (p ^ f) ^ (2 * (d - k) - 2 * j.1 - 2)) ≤ Nat.card (Tuples m) := by
    intro m hm; induction m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact Nat.card_pos_iff.2 ⟨⟨Fin.elim0, fun a => a.elim0⟩, inferInstance⟩
    | succ m' ih =>
      rw [Fin.prod_univ_castSucc]
      let _ : Fintype (Tuples m') := Fintype.ofFinite _
      let _ : Fintype (Tuples (m' + 1)) := Fintype.ofFinite _
      have hfib : ∀ x : Tuples m',
          (p ^ f) ^ (2 * (d - k) - 2 * m' - 2) ≤
            Nat.card {v : W0p // B v.1 v.1 = 0 ∧ ∀ a : Fin m', B (x.1 a).1 v.1 = 0} := fun x => by
        have h := card_herm_perp_sing_ge hf hσ hne (W := W0p) hBWp (by change 2 * m' + 2 ≤ Module.finrank K W0p; omega) x.1 x.2
        simpa [show Module.finrank (GaloisField p (2 * f)) W0p = d - k from hdimW0p] using h
      let emb : (Σ x : Tuples m', {v : W0p // B v.1 v.1 = 0 ∧ ∀ a : Fin m', B (x.1 a).1 v.1 = 0}) → Tuples (m' + 1) := fun ⟨x, v⟩ =>
        ⟨Fin.snoc x.1 v.1, fun a b => by
          refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
          · simp [v.2.1]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [hB.2.2.1, v.2.2 b', map_zero]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact v.2.2 a'
          · simp only [Fin.snoc_castSucc]; exact x.2 a' b'⟩
      have hinj : Function.Injective emb := by
        rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h; have hval := congrArg Subtype.val h
        have hx : x₁ = x₂ := Subtype.ext (funext fun i => by have := congrFun hval i.castSucc; simpa [emb] using this)
        subst hx
        have hv : v₁ = v₂ := Subtype.ext (by have := congrFun hval (Fin.last m'); simpa [emb] using this)
        rw [hv]
      have hle := Nat.card_le_card_of_injective emb hinj
      rw [Nat.card_eq_fintype_card (α := Σ _ : Tuples m', _), Fintype.card_sigma] at hle
      calc (∏ j : Fin m', (p ^ f) ^ (2 * (d - k) - 2 * j.1 - 2)) * (p ^ f) ^ (2 * (d - k) - 2 * m' - 2)
          ≤ Nat.card (Tuples m') * (p ^ f) ^ (2 * (d - k) - 2 * m' - 2) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = ∑ _x : Tuples m', (p ^ f) ^ (2 * (d - k) - 2 * m' - 2) := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
        _ ≤ ∑ x : Tuples m', Fintype.card {v : W0p // B v.1 v.1 = 0 ∧ ∀ a : Fin m', B (x.1 a).1 v.1 = 0} :=
              Finset.sum_le_sum fun x _ => by
                rw [← Nat.card_eq_fintype_card (α := {v : W0p // B v.1 v.1 = 0 ∧ ∀ a : Fin m', B (x.1 a).1 v.1 = 0})]
                exact hfib x
        _ ≤ Nat.card (Tuples (m' + 1)) := hle
  -- Map `Tuples r` injectively into `Ω_sub` via `∏ suEichler`:
  have hex_g : ∀ x : Tuples r, ∃ g ∈ SUV K V B, ∀ i : Fin k,
      g (bW i).1 = (bW i).1 + if h : i.1 < r then (x.1 ⟨i.1, h⟩).1 else 0 := fun x => by
    have hfold : ∀ m : ℕ, (hm : m ≤ r) →
        ∃ g ∈ SUV K V B, (∀ j : Fin r, g (x.1 j).1 = (x.1 j).1) ∧
          (∀ i : Fin k, g (bW i).1 = (bW i).1 + if h : i.1 < m then (x.1 ⟨i.1, by omega⟩).1 else 0) := by
      intro m hm; induction m with
      | zero => exact ⟨1, (SUV K V B).one_mem, fun _ => rfl, fun _ => by simp⟩
      | succ m' ih =>
        obtain ⟨g, hgSU, hgx, hgb⟩ := ih (by omega)
        let idxR : Fin r := ⟨m', by omega⟩
        let idxK : Fin k := ⟨m', by omega⟩
        have hss : B (x.1 idxR).1 (x.1 idxR).1 = 0 := x.2 idxR idxR
        have hse : B (x.1 idxR).1 (eB idxK).1 = 0 := by rw [hB.2.2.1, (x.1 idxR).2 _ (eB idxK).2, map_zero]
        obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B (eB idxK).1 (eB idxK).1)
          (by rw [map_neg, hermitian_self_fixed hB])
        let U := suEichler hσ hB (x.1 idxR).1 (eB idxK).1 c hss hse hc
        have hUSU : U.toEquiv ∈ SUV K V B := suEichler_mem_SUV hσ hB _ _ c hss hse hc
        refine ⟨U.toEquiv * g, (SUV K V B).mul_mem hUSU hgSU, fun j => ?_, fun i => ?_⟩
        · rw [Perm.mul_apply, hgx j]
          change U (x.1 j).1 = (x.1 j).1
          rw [suEichler_apply_perp hσ hB _ _ c hss hse hc (x.2 idxR j), (x.1 j).2 _ (eB idxK).2, zero_smul, add_zero]
        · rw [Perm.mul_apply, hgb i]
          change U ((bW i).1 + if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0) = _
          rw [map_add]
          have hU1 : U (bW i).1 = (bW i).1 + (if i = idxK then (1 : K) else 0) • (x.1 idxR).1 := by
            have hsw : B (x.1 idxR).1 (bW i).1 = 0 := by rw [hB.2.2.1, (x.1 idxR).2 _ (bW i).2, map_zero]
            rw [suEichler_apply_perp hσ hB _ _ c hss hse hc hsw]
            exact congrArg ((bW i).1 + · • (x.1 idxR).1) (heB i idxK)
          have hU2 : U (if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0) =
              if h : i.1 < m' then (x.1 ⟨i.1, by omega⟩).1 else 0 := by
            split_ifs with hi
            · rw [suEichler_apply_perp hσ hB _ _ c hss hse hc (x.2 idxR ⟨i.1, by omega⟩),
                (x.1 ⟨i.1, by omega⟩).2 _ (eB idxK).2, zero_smul, add_zero]
            · exact map_zero U
          rw [hU1, hU2]
          by_cases hlt : i.1 < m'
          · have hne' : i ≠ idxK := fun h => by have := congrArg Fin.val h; simp only [idxK] at this; omega
            simp [hlt, hne', show i.1 < m' + 1 by omega]
          · by_cases heq : i.1 = m'
            · have hi_eq : i = idxK := Fin.ext heq; subst hi_eq
              simp [idxK, idxR]
            · have hne' : i ≠ idxK := fun h => heq (congrArg Fin.val h)
              simp [hlt, hne', show ¬ i.1 < m' + 1 by omega]
    obtain ⟨g, hgSU, -, hgb⟩ := hfold r le_rfl
    exact ⟨g, hgSU, hgb⟩
  let toΩ : Tuples r → {W : SubspaceK K V k // W ∈ Ω_sub} := fun x =>
    let g := Classical.choose (hex_g x)
    let hgSU := (Classical.choose_spec (hex_g x)).1
    let hgGL : g ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hgSU.2)
    let π := projHom K V ⟨g, hgGL⟩
    have hπH : π ∈ H := hSU ⟨g, hgSU, fun v hv => ⟨fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm)), rfl⟩⟩
    ⟨subspaceActHom K V h2 k ⟨π, (hH_le.trans (PGammaU_le_PGammaL B)) hπH⟩ W₀,
      (hinv _ (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hπH)) W₀).1 hW₀⟩
  have hinj_Ω : Function.Injective toΩ := fun x₁ x₂ h => by
    have hW : (toΩ x₁).1.1 = (toΩ x₂).1.1 := congrArg (fun W => W.1.1) h
    apply Subtype.ext; funext iR
    let i : Fin k := ⟨iR.1, lt_of_lt_of_le iR.2 hr_k⟩
    let g₁ := Classical.choose (hex_g x₁); have hg1 := Classical.choose_spec (hex_g x₁)
    let g₂ := Classical.choose (hex_g x₂); have hg2 := Classical.choose_spec (hex_g x₂)
    have hGL1 : g₁ ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hg1.1.2)
    have hGL2 : g₂ ∈ GammaL K V := GLV_le_GammaL K V (SLV_le_GLV K V hg2.1.2)
    have hto1 : (toΩ x₁).1.1 = gammaMapSubspace ⟨g₁, hGL1⟩ W₀.1 :=
      subspaceActHom_apply h2 k ⟨g₁, hGL1⟩ W₀
    have hto2 : (toΩ x₂).1.1 = gammaMapSubspace ⟨g₂, hGL2⟩ W₀.1 :=
      subspaceActHom_apply h2 k ⟨g₂, hGL2⟩ W₀
    have hmem1 : (bW i).1 + (x₁.1 iR).1 ∈ (toΩ x₁).1.1 := by
      rw [hto1, mem_gammaMapSubspace, ← show g₁ (bW i).1 = (bW i).1 + (x₁.1 iR).1 from by simpa [i, iR.2] using hg1.2 i]
      show g₁⁻¹ (g₁ (bW i).1) ∈ W₀.1
      rw [perm_inv_apply_self]; exact (bW i).2
    rw [hW, hto2, mem_gammaMapSubspace] at hmem1
    obtain ⟨L₂, hL₂, -⟩ := hg2.1.1
    have hrepr := bW.sum_repr ⟨g₂⁻¹ ((bW i).1 + (x₁.1 iR).1), hmem1⟩
    set c := bW.repr ⟨g₂⁻¹ ((bW i).1 + (x₁.1 iR).1), hmem1⟩
    have hval : (bW i).1 + (x₁.1 iR).1 =
        (∑ j : Fin k, c j • (bW j).1) + ∑ j : Fin k, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0) := by
      have hu : g₂⁻¹ ((bW i).1 + (x₁.1 iR).1) = ∑ j : Fin k, c j • (bW j).1 := by
        calc g₂⁻¹ ((bW i).1 + (x₁.1 iR).1) = (∑ j, c j • bW j).1 := congrArg Subtype.val hrepr.symm
          _ = _ := by simp
      calc (bW i).1 + (x₁.1 iR).1 = g₂ (g₂⁻¹ ((bW i).1 + (x₁.1 iR).1)) := (g₂.apply_symm_apply _).symm
        _ = L₂ (∑ j : Fin k, c j • (bW j).1) := by rw [hu]; exact congrArg (fun f : Perm V => f _) hL₂
        _ = ∑ j : Fin k, c j • L₂ (bW j).1 := by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul L₂ _ _
        _ = ∑ j : Fin k, c j • ((bW j).1 + if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0) :=
              Finset.sum_congr rfl fun j _ => by
                rw [show L₂ (bW j).1 = g₂ (bW j).1 from (congrArg (fun f : Perm V => f (bW j).1) hL₂).symm, hg2.2 j]
        _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
    have hW0_diff : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 ∈ W₀.1 :=
      W₀.1.sub_mem (bW i).2 (Submodule.sum_mem _ fun j _ => W₀.1.smul_mem _ (bW j).2)
    have hW0p_diff : (∑ j : Fin k, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)) - (x₁.1 iR).1 ∈ W0p :=
      W0p.sub_mem (Submodule.sum_mem _ fun j _ => W0p.smul_mem _ (by split_ifs with hj; exact (x₂.1 ⟨j.1, hj⟩).2; exact W0p.zero_mem)) (x₁.1 iR).2
    have hEq_diff : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 =
        (∑ j : Fin k, c j • (if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)) - (x₁.1 iR).1 :=
      sub_eq_sub_iff_add_eq_add.2 (by rw [add_comm (∑ j : Fin k, c j • if hj : j.1 < r then (x₂.1 ⟨j.1, hj⟩).1 else 0)]; exact hval)
    have hzero : (bW i).1 - ∑ j : Fin k, c j • (bW j).1 = 0 :=
      (Submodule.disjoint_def.1 hdisj) _ hW0_diff (hEq_diff.symm ▸ hW0p_diff)
    have hc_eq : ∀ j : Fin k, c j = if j = i then 1 else 0 := by
      have hbi : bW i = ∑ j : Fin k, c j • bW j := Subtype.ext (by simpa using sub_eq_zero.1 hzero)
      intro j; have := congrArg (fun w => bW.repr w j) hbi; simpa [bW.repr_self, Finsupp.single_apply, eq_comm] using this.symm
    have hzero2 := hEq_diff ▸ hzero
    have hx_eq : (x₁.1 iR).1 = (x₂.1 iR).1 := by
      have h1 := (sub_eq_zero.1 hzero2).symm
      rw [Finset.sum_eq_single i] at h1
      · simpa [hc_eq, i, iR.2] using h1
      · intro j _ hj; simp [hc_eq j, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Subtype.ext hx_eq
  have hsum_exp : ∑ j : Fin r, (2 * (d - k) - 2 * j.1 - 2) = r * (2 * d - 2 * k - r - 1) := by
    have hsum_id : 2 * ∑ j : Fin r, j.1 = r * (r - 1) := by
      rw [show (∑ j : Fin r, j.1) = ∑ j ∈ Finset.range r, j from Fin.sum_univ_eq_sum_range (fun x => x) r,
        mul_comm, Finset.sum_range_id_mul_two]
    have hsub : ∑ j : Fin r, (2 * (d - k) - 2 * j.1 - 2) + 2 * ∑ j : Fin r, j.1 = r * (2 * (d - k) - 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      calc ∑ j : Fin r, (2 * (d - k) - 2 * j.1 - 2 + 2 * j.1) = ∑ _j : Fin r, (2 * (d - k) - 2) :=
            Finset.sum_congr rfl fun j _ => by omega
        _ = r * (2 * (d - k) - 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hr1 : 1 ≤ r := by simp only [r]; omega
    zify [show k ≤ d by omega, show 2 ≤ 2 * (d - k) by omega,
      show 2 * k ≤ 2 * d by omega, show r ≤ 2 * d - 2 * k by omega,
      show 1 ≤ 2 * d - 2 * k - r by omega, hr1] at hsum_id hsub ⊢
    linarith
  have hn_ge : (p ^ f) ^ (r * (2 * d - 2 * k - r - 1)) ≤ n := by
    rw [hn_eq, ← hsum_exp, ← Finset.prod_pow_eq_pow_sum]
    exact (hcard_tup r le_rfl).trans (Nat.card_le_card_of_injective toΩ hinj_Ω)
  have hord := card_PGammaU_le hf (by omega) B hB
  have hexp_lt : 16 * (r * (2 * d - 2 * k - r - 1)) < d * (d + 1) + 2 := by
    by_contra hge; push Not at hge
    have hlo : (p ^ f) ^ (16 * (r * (2 * d - 2 * k - r - 1))) ≤ g4Cutoff n := by
      unfold g4Cutoff; rw [mul_comm 16, pow_mul]
      exact Nat.pow_le_pow_left (hn_ge.trans (Nat.le_mul_of_pos_left n (by norm_num))) 16
    have hup : Nat.card (PGammaU K V B) < (p ^ f) ^ (d * (d + 1) + 2) :=
      calc Nat.card (PGammaU K V B) ≤ 2 * f * (p ^ f) ^ (d * (d + 1)) := hord
        _ < (p ^ f) ^ 2 * (p ^ f) ^ (d * (d + 1)) := Nat.mul_lt_mul_of_pos_right h2f_lt (pow_pos (by omega) _)
        _ = (p ^ f) ^ (d * (d + 1) + 2) := by rw [← pow_add, add_comm]
    exact absurd (lt_of_le_of_lt (hlo.trans' (Nat.pow_le_pow_right (by omega) hge)) hbig) (not_lt_of_ge hup.le)
  obtain ⟨hd24, h4k10, hexp⟩ := su_nondeg_arith hd4 hk2 h2k hexp_lt
  have hS_le : Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ 6 * n := by
    have hS_PG : Nat.card {P : ℙ K V // B P.rep P.rep = 0} ≤ Nat.card (ℙ K V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hPG : Nat.card (ℙ K V) ≤ (p ^ f) ^ (2 * d) := by
      have := card_PG_le_pow (K := K) (d := d); rwa [hK, ← pow_mul] at this
    exact hS_PG.trans (hPG.trans ((Nat.pow_le_pow_right (by omega) hexp).trans
      (hn_ge.trans (Nat.le_mul_of_pos_left n (by norm_num)))))
  exact ⟨hd24, h4k10, hS_le⟩

end G4NondegBoundsSpU

end GaloisGroups.E2E.Primitive

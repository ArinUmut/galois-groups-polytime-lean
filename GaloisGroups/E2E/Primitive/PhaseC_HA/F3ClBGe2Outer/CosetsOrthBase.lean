import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.CosetsU

/-!
# `F3.cl b ≥ 2` Affine Outer Orthogonal Coset Helpers (`PhaseC_HA/F3ClBGe2Outer/CosetsOrthBase.lean`)

Proves:
- `c2Orth_negI_mem_Om_iff`: `-I ∈ Ω(V, Q) ↔ M.a₀ % 2 = 0 ∧ dOrth = C.ops.one` (odd `p`);
- `c2CosetsA0?_orth`: full specification for `.orth` (`M.p ≠ 2`, odd and even `M.a₀`), including
  `dOrth`, `gSO?`, cover, uniqueness, and `cosetsA0.length ≤ f.natDegree`;
- `c2CosetsA0?_spec`: unified specification covering `.sl`, `.sp`, `.su`, and odd-`p` `.orth`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open scoped Pointwise commutatorElement Matrix

noncomputable section

section CosetsOrthHelpers

lemma c2Orth_normal_GammaOV_OmegaV {K : Type*} [Field K] {d : ℕ} (hd : 2 ≤ d)
    (Q : QuadraticForm K (Fin d → K)) :
    ((OmegaV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
  have hSOV_norm : ((SOV K (Fin d → K) Q).subgroupOf (GammaOV K (Fin d → K) Q)).Normal := by
    refine ⟨fun ⟨x, hx⟩ hxSO ⟨g, hg⟩ => ?_⟩
    change g * x * g⁻¹ ∈ SOV K (Fin d → K) Q
    refine ⟨?_, ?_⟩
    · obtain ⟨L, rfl, hQL⟩ := hxSO.1
      obtain ⟨hg1, σ, c, hc, hs, hq⟩ := hg
      obtain ⟨_, ha, _⟩ := hg1
      have hg_inv_add : ∀ u v, g⁻¹ (u + v) = g⁻¹ u + g⁻¹ v := fun u v => g.injective (by simp [ha])
      have hg_inv_smul : ∀ (a : K) u, g⁻¹ (a • u) = σ.symm a • g⁻¹ u := fun a u => g.injective (by simp [hs])
      have hg_inv_Q : ∀ u, Q (g⁻¹ u) = σ.symm c⁻¹ * σ.symm (Q u) := fun u => by
        have h := hq (g⁻¹ u); simp only [perm_apply_inv_self] at h
        rw [h, map_mul, RingEquiv.symm_apply_apply, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      let L' : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
        { toEquiv := g * L.toEquiv * g⁻¹
          map_add' := fun u v => by
            change g (L (g⁻¹ (u + v))) = g (L (g⁻¹ u)) + g (L (g⁻¹ v))
            rw [hg_inv_add, map_add, ha]
          map_smul' := fun a u => by
            change g (L (g⁻¹ (a • u))) = a • g (L (g⁻¹ u))
            rw [hg_inv_smul, map_smul, hs, RingEquiv.apply_symm_apply] }
      refine ⟨L', rfl, fun u => ?_⟩
      change Q (g (L (g⁻¹ u))) = Q u
      rw [hq, hQL, hg_inv_Q, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · have hnorm := SLV_normal_GammaL (K := K) (d := d) hd
      have hmem := hnorm.conj_mem ⟨x, GLV_le_GammaL K _ (SLV_le_GLV K _ hxSO.2)⟩ hxSO.2 ⟨g, hg.1⟩
      simpa [Subgroup.mem_subgroupOf] using hmem
  refine ⟨fun ⟨x, hx⟩ hxOm ⟨g, hg⟩ => ?_⟩
  change g * x * g⁻¹ ∈ OmegaV K (Fin d → K) Q
  have hconj : ∀ y, y ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ →
      g * y * g⁻¹ ∈ ⁅SOV K (Fin d → K) Q, SOV K (Fin d → K) Q⁆ := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      have hca : g * a * g⁻¹ ∈ SOV K (Fin d → K) Q :=
        hSOV_norm.conj_mem ⟨a, GOV_le_GammaOV Q ha.1⟩ ha ⟨g, hg⟩
      have hcb : g * b * g⁻¹ ∈ SOV K (Fin d → K) Q :=
        hSOV_norm.conj_mem ⟨b, GOV_le_GammaOV Q hb.1⟩ hb ⟨g, hg⟩
      have hceq : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [hceq]; exact Subgroup.subset_closure ⟨_, hca, _, hcb, rfl⟩
    | one => simp [Subgroup.one_mem]
    | mul a b _ _ iha ihb =>
      have hmeq : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [hmeq]; exact Subgroup.mul_mem _ iha ihb
    | inv a _ iha =>
      have hieq : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [hieq]; exact Subgroup.inv_mem _ iha
  exact hconj x hxOm

def c2OrthFrobFn {p dQ a₀ : ℕ} [Fact p.Prime] (es : List (Fin a₀ → GaloisField p dQ))
    (B : (Fin a₀ → GaloisField p dQ) → (Fin a₀ → GaloisField p dQ) → GaloisField p dQ)
    (denoms : List (GaloisField p dQ)) (d : GaloisField p dQ) (r : ℕ)
    (v : Fin a₀ → GaloisField p dQ) : Fin a₀ → GaloisField p dQ :=
  ∑ i : Fin es.length,
    ((if i.1 + 1 = es.length then d ^ ((p ^ r - 1) / 2) else 1) *
      (B es[i.1] v / denoms[i.1]!) ^ (p ^ r)) • es[i.1]

lemma c2OrthFrobFn_add {p dQ a₀ : ℕ} [Fact p.Prime]
    (es : List (Fin a₀ → GaloisField p dQ))
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (denoms : List (GaloisField p dQ)) (d : GaloisField p dQ) (r : ℕ)
    (u v : Fin a₀ → GaloisField p dQ) :
    c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r (u + v) =
      c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r u +
      c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r v := by
  dsimp only [c2OrthFrobFn]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_div, add_pow_char_pow, mul_add, add_smul]

lemma c2OrthFrobFn_smul {p dQ a₀ : ℕ} [Fact p.Prime]
    (es : List (Fin a₀ → GaloisField p dQ))
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (denoms : List (GaloisField p dQ)) (d : GaloisField p dQ) (r : ℕ)
    (c : GaloisField p dQ) (v : Fin a₀ → GaloisField p dQ) :
    c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r (c • v) =
      (sigmaP ^ r) c • c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r v := by
  dsimp only [c2OrthFrobFn]; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_div_assoc, mul_pow, sigmaP_pow_apply, smul_smul]; congr 1; ring

lemma c2OrthFrobFn_Q {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (es : List (Fin a₀ → GaloisField p dQ)) (he_len : es.length = a₀)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (denoms : List (GaloisField p dQ)) (hd_len : denoms.length = a₀)
    (d : GaloisField p dQ) (hd_val : ∀ i : Fin es.length, denoms[i.1]! = 2 * Q es[i.1])
    (horth : ∀ i j : Fin es.length,
      QuadraticMap.polarBilin Q es[i.1] es[j.1] = if i = j then denoms[i.1]! else 0)
    (hQ_all : ∀ i : Fin es.length, Q es[i.1] = if i.1 + 1 = es.length then d else 1)
    (hdne : ∀ i : Fin es.length, denoms[i.1]! ≠ 0)
    (hrecon : ∀ v : Fin a₀ → GaloisField p dQ,
      v = ∑ i : Fin es.length, (QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) • es[i.1])
    (r : ℕ) (v : Fin a₀ → GaloisField p dQ) :
    Q (c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r v) = (Q v) ^ (p ^ r) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have hpr_odd : (p ^ r) % 2 = 1 := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih, hp_odd]
  have hgam_sq : (d ^ ((p ^ r - 1) / 2)) ^ 2 * d = d ^ (p ^ r) := by
    have hpow : 2 * ((p ^ r - 1) / 2) + 1 = p ^ r := by omega
    calc (d ^ ((p ^ r - 1) / 2)) ^ 2 * d = d ^ (2 * ((p ^ r - 1) / 2)) * d := by rw [← pow_mul, mul_comm 2 _]
      _ = d ^ (2 * ((p ^ r - 1) / 2) + 1) := (pow_succ d _).symm
      _ = d ^ (p ^ r) := by rw [hpow]
  have hQ_rhs : Q v = ∑ i : Fin es.length,
      (QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) ^ 2 * Q es[i.1] := by
    conv_lhs => rw [hrecon v]
    exact orth_Q_sum Q (fun i : Fin es.length => es[i.1])
      (fun i j hij => by simpa [hij] using horth i j) _
  dsimp only [c2OrthFrobFn]
  rw [orth_Q_sum Q (fun i : Fin es.length => es[i.1])
    (fun i j hij => by simpa [hij] using horth i j) _, hQ_rhs, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.1 + 1 = es.length
  · simp only [hi, ↓reduceIte, hQ_all i]
    have hxpow :
        ((QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) ^ (p ^ r)) ^ 2 =
        ((QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) ^ 2) ^ (p ^ r) := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [mul_pow, hxpow, mul_assoc,
      mul_comm (((QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) ^ 2) ^ (p ^ r)) d,
      ← mul_assoc, hgam_sq, ← mul_pow, mul_comm d]
  · simp only [hi, ↓reduceIte, hQ_all i, one_mul, mul_one]
    rw [← pow_mul, mul_comm, pow_mul]

lemma c2OrthFrobFn_inj {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (es : List (Fin a₀ → GaloisField p dQ))
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (denoms : List (GaloisField p dQ)) (d : GaloisField p dQ) (hd0 : d ≠ 0)
    (horth : ∀ i j : Fin es.length,
      QuadraticMap.polarBilin Q es[i.1] es[j.1] = if i = j then denoms[i.1]! else 0)
    (hdne : ∀ i : Fin es.length, denoms[i.1]! ≠ 0)
    (hrecon : ∀ v : Fin a₀ → GaloisField p dQ,
      v = ∑ i : Fin es.length, (QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) • es[i.1])
    (r : ℕ) :
    Function.Injective (c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r) := by
  have hlin0 : ∀ v, c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r v = 0 → v = 0 := fun v hv => by
    conv_lhs => rw [hrecon v]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hBi := congrArg (QuadraticMap.polarBilin Q es[i.1]) hv
    rw [map_zero] at hBi
    dsimp only [c2OrthFrobFn] at hBi
    rw [map_sum, Finset.sum_eq_single i (fun k _ hk => by
      rw [map_smul, smul_eq_mul, show QuadraticMap.polarBilin Q es[i.1] es[k.1] = 0 from by
        have := horth i k; rwa [if_neg hk.symm] at this, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at hBi
    rw [map_smul, smul_eq_mul, horth i i, if_pos rfl] at hBi
    have h1 := (mul_eq_zero.1 hBi).resolve_right (hdne i)
    have hgam0 : (if i.1 + 1 = es.length then d ^ ((p ^ r - 1) / 2) else 1) ≠ 0 := by
      split_ifs; exact pow_ne_zero _ hd0; exact one_ne_zero
    have h2 : QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]! = 0 :=
      by_contra fun hnz => pow_ne_zero (p ^ r) hnz ((mul_eq_zero.1 h1).resolve_left hgam0)
    rw [h2, zero_smul]
  intro u v huv
  have hsub : c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r (u - v) = 0 := by
    rw [sub_eq_add_neg, c2OrthFrobFn_add]
    have hneg : c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r (-v) =
        -(c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r v) := by
      rw [← neg_one_smul (GaloisField p dQ) v, c2OrthFrobFn_smul, map_neg, map_one, neg_one_smul]
    rw [hneg, huv, add_neg_cancel]
  exact sub_eq_zero.1 (hlin0 (u - v) hsub)

noncomputable def c2OrthFrobPerm {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (es : List (Fin a₀ → GaloisField p dQ))
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (denoms : List (GaloisField p dQ)) (d : GaloisField p dQ) (hd0 : d ≠ 0)
    (horth : ∀ i j : Fin es.length,
      QuadraticMap.polarBilin Q es[i.1] es[j.1] = if i = j then denoms[i.1]! else 0)
    (hdne : ∀ i : Fin es.length, denoms[i.1]! ≠ 0)
    (hrecon : ∀ v : Fin a₀ → GaloisField p dQ,
      v = ∑ i : Fin es.length, (QuadraticMap.polarBilin Q es[i.1] v / denoms[i.1]!) • es[i.1])
    (r : ℕ) : Perm (Fin a₀ → GaloisField p dQ) :=
  Equiv.ofBijective (c2OrthFrobFn es (fun x y => QuadraticMap.polarBilin Q x y) denoms d r)
    (Finite.injective_iff_bijective.1 (c2OrthFrobFn_inj hp2 es Q denoms d hd0 horth hdne hrecon r))

lemma c2Orth_sum_pairs {α : Type*} [AddCommMonoid α] (k : ℕ) (g : ℕ → α) :
    (∑ j : Fin (2 * k), g j.1) = ∑ i : Fin k, (g (2 * i.1) + g (2 * i.1 + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [fin_sum_cast h2 g, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, add_assoc]

lemma c2Orth_flat2_len {α : Type*} (k : ℕ) (g : ℕ → α × α) :
    ((List.range k).flatMap fun r => [(g r).1, (g r).2]).length = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, ih]; simp; omega

lemma c2Orth_flat2_get {α : Type*} (k : ℕ) (g : ℕ → α × α) (r : ℕ) (hr : r < k) :
    ((List.range k).flatMap fun r => [(g r).1, (g r).2])[2 * r]'(by rw [c2Orth_flat2_len]; omega) = (g r).1 ∧
    ((List.range k).flatMap fun r => [(g r).1, (g r).2])[2 * r + 1]'(by rw [c2Orth_flat2_len]; omega) = (g r).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have happ : (List.range (k + 1)).flatMap (fun r => [(g r).1, (g r).2]) =
        ((List.range k).flatMap fun r => [(g r).1, (g r).2]) ++ [(g k).1, (g k).2] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [happ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hr) with hr' | rfl
    · rw [List.getElem_append_left (by rw [c2Orth_flat2_len]; omega),
        List.getElem_append_left (by rw [c2Orth_flat2_len]; omega)]; exact ih hr'
    · rw [List.getElem_append_right (by rw [c2Orth_flat2_len]),
        List.getElem_append_right (by rw [c2Orth_flat2_len]; omega)]
      simp [show 2 * r - r * 2 = 0 by omega, show 2 * r + 1 - r * 2 = 1 by omega]

lemma c2Orth_scaleEven_spec_aux {p dQ a₀ q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ops : FFOps q) (ρ : Fin q ≃ GaloisField p dQ)
    (h0 : ρ ops.zero = 0) (h1 : ρ ops.one = 1)
    (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y) (hmul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y)
    (hsub : ∀ x y, ρ (ops.sub x y) = ρ x - ρ y) (hneg : ∀ x, ρ (ops.neg x) = -ρ x)
    (hinv : ∀ x, ρ x ≠ 0 → ρ (ops.inv x) = (ρ x)⁻¹)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (qMat : Fin a₀ → Fin a₀ → Fin q)
    (hB_ff : ∀ u v, ρ (ffPolarBilin ops qMat u v) =
      QuadraticMap.polarBilin Q (vecOf ρ u) (vecOf ρ v))
    (es : List (Fin a₀ → Fin q)) (he_len : es.length = a₀)
    (d lam a1 b1 a2 b2 : Fin q) (denoms : List (Fin q))
    (hd_len : denoms.length = a₀)
    (horth_d : ∀ i j : Fin a₀, QuadraticMap.polarBilin Q
      (vecOf ρ (es[i.1]'(by omega))) (vecOf ρ (es[j.1]'(by omega))) =
      if i = j then ρ (denoms[i.1]'(by omega)) else 0)
    (hQ_all : ∀ i : Fin a₀, Q (vecOf ρ (es[i.1]'(by omega))) =
      if i.1 + 1 = a₀ then ρ d else 1)
    (hdne : ∀ i : Fin a₀, ρ (denoms[i.1]'(by omega)) ≠ 0)
    (hrecon : ∀ v : Fin a₀ → GaloisField p dQ,
      v = ∑ i : Fin a₀, (QuadraticMap.polarBilin Q (vecOf ρ (es[i.1]'(by omega))) v /
        ρ (denoms[i.1]'(by omega))) • vecOf ρ (es[i.1]'(by omega)))
    (ha_even : a₀ % 2 = 0) (hlam0 : ρ lam ≠ 0)
    (h1_eq : ρ a1 ^ 2 + ρ b1 ^ 2 = ρ lam)
    (h2_eq : ρ a2 ^ 2 + ρ d * ρ b2 ^ 2 = ρ lam) :
    let K := GaloisField p dQ; let V := Fin a₀ → K
    let scaleFn : (Fin a₀ → Fin q) → Fin a₀ → Fin q := fun v =>
      let cs := orthoCoords ops (ffPolarBilin ops qMat) denoms es v
      orthoRecon ops es <| (List.range (a₀ / 2)).flatMap fun i =>
        let isL := i + 1 == a₀ / 2; let d' := if isL then d else ops.one
        let (α, β) := if isL then (a2, b2) else (a1, b1)
        let x := cs.getD (2 * i) ops.zero; let y := cs.getD (2 * i + 1) ops.zero
        [ffSub ops (ops.mul α x) (ops.mul (ops.mul d' β) y), ops.add (ops.mul β x) (ops.mul α y)]
    ∃ mL : V ≃ₗ[K] V,
      (∀ v, vecOf ρ (scaleFn v) = mL (vecOf ρ v)) ∧
      (∀ v, Q (mL v) = ρ lam * Q v) := by
  intro K V scaleFn
  let B := QuadraticMap.polarBilin Q
  let m := a₀ / 2
  have hm2 : a₀ = 2 * m := by omega
  let esV : List V := es.map (vecOf ρ)
  let denomsK : List K := denoms.map ρ
  have hesV_len : esV.length = a₀ := by simp [esV, he_len]
  have hdenK_len : denomsK.length = a₀ := by simp [denomsK, hd_len]
  have hesV_get : ∀ j (hj : j < a₀), esV[j]'(by omega) = vecOf ρ (es[j]'(by omega)) :=
    fun j hj => by simp [esV]
  have hdenK_get : ∀ j (hj : j < a₀), denomsK[j]! = ρ (denoms[j]'(by omega)) :=
    fun j hj => by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp [denomsK]
  have hesV_get_bang : ∀ j (hj : j < a₀), esV[j]! = vecOf ρ (es[j]'(by omega)) :=
    fun j hj => by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp [esV]
  let cFn (v : V) (j : ℕ) (hj : j < a₀) : K := B (vecOf ρ (es[j]'(by omega))) v / ρ (denoms[j]'(by omega))
  have hcFn_add : ∀ u v j hj, cFn (u + v) j hj = cFn u j hj + cFn v j hj := fun u v j hj => by
    dsimp only [cFn]; rw [map_add, add_div]
  have hcFn_smul : ∀ (a : K) v j hj, cFn (a • v) j hj = a * cFn v j hj := fun a v j hj => by
    dsimp only [cFn]; rw [map_smul, smul_eq_mul, mul_div_assoc]
  have hv_pairs : ∀ v : V, v = ∑ i : Fin m,
      (cFn v (2 * i.1) (by omega) • vecOf ρ (es[2 * i.1]'(by omega)) +
       cFn v (2 * i.1 + 1) (by omega) • vecOf ρ (es[2 * i.1 + 1]'(by omega))) := fun v => by
    conv_lhs => rw [hrecon v]
    let g : ℕ → V := fun j => if h : j < a₀ then cFn v j h • vecOf ρ (es[j]'(by omega)) else 0
    have hcast : (∑ i : Fin a₀, cFn v i.1 i.2 • vecOf ρ (es[i.1]'(by omega))) = ∑ i : Fin (2 * m), g i.1 := by
      have h0 : (∑ i : Fin a₀, cFn v i.1 i.2 • vecOf ρ (es[i.1]'(by omega))) = ∑ i : Fin a₀, g i.1 :=
        Finset.sum_congr rfl fun i _ => by dsimp only [g]; rw [dif_pos i.2]
      rw [h0, fin_sum_cast hm2 g]
    rw [hcast, c2Orth_sum_pairs m g]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]; rw [dif_pos (by omega), dif_pos (by omega)]
  let α1 := ρ a1; let β1 := ρ b1; let α2 := ρ a2; let β2 := ρ b2; let il := (ρ lam)⁻¹
  let mapPairsK (p1 q1 p2 q2 : K) (v : V) : V :=
    ∑ i : Fin m,
      (((if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1) (by omega) -
          (if i.1 + 1 = m then ρ d else 1) * (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1 + 1) (by omega)) •
          vecOf ρ (es[2 * i.1]'(by omega)) +
        ((if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1) (by omega) +
          (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1 + 1) (by omega)) •
          vecOf ρ (es[2 * i.1 + 1]'(by omega)))
  have hmapK_c : ∀ p1 q1 p2 q2 v (i : Fin m),
      cFn (mapPairsK p1 q1 p2 q2 v) (2 * i.1) (by omega) =
        (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1) (by omega) -
          (if i.1 + 1 = m then ρ d else 1) * (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1 + 1) (by omega) ∧
      cFn (mapPairsK p1 q1 p2 q2 v) (2 * i.1 + 1) (by omega) =
        (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1) (by omega) +
          (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1 + 1) (by omega) := fun p1 q1 p2 q2 v i => by
    dsimp only [cFn, mapPairsK]; rw [map_sum, map_sum]
    have hterm : ∀ k (hk : k = 2 * i.1 ∨ k = 2 * i.1 + 1) (j : Fin m),
        B (vecOf ρ (es[k]'(by omega)))
          (((if j.1 + 1 = m then p2 else p1) * cFn v (2 * j.1) (by omega) -
              (if j.1 + 1 = m then ρ d else 1) * (if j.1 + 1 = m then q2 else q1) * cFn v (2 * j.1 + 1) (by omega)) •
            vecOf ρ (es[2 * j.1]'(by omega)) +
            ((if j.1 + 1 = m then q2 else q1) * cFn v (2 * j.1) (by omega) +
              (if j.1 + 1 = m then p2 else p1) * cFn v (2 * j.1 + 1) (by omega)) •
            vecOf ρ (es[2 * j.1 + 1]'(by omega))) =
          if j = i then (if k = 2 * i.1 then
              ((if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1) (by omega) -
                (if i.1 + 1 = m then ρ d else 1) * (if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1 + 1) (by omega)) *
              ρ (denoms[2 * i.1]'(by omega))
            else ((if i.1 + 1 = m then q2 else q1) * cFn v (2 * i.1) (by omega) +
                (if i.1 + 1 = m then p2 else p1) * cFn v (2 * i.1 + 1) (by omega)) *
              ρ (denoms[2 * i.1 + 1]'(by omega))) else 0 := fun k hk j => by
      simp only [map_add, map_smul, smul_eq_mul]
      have hk0 := horth_d ⟨k, by omega⟩ ⟨2 * j.1, by omega⟩
      have hk1 := horth_d ⟨k, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
      simp only [Fin.ext_iff] at hk0 hk1
      rcases hk with rfl | rfl
      · rw [ite_eq_right (by omega)] at hk1; rw [hk1, mul_zero, add_zero]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl] at hk0; rw [ite_eq_left rfl, ite_eq_left rfl, hk0]
        · rw [ite_eq_right (fun h : 2 * i.1 = 2 * j.1 => hji (Fin.ext (by omega)))] at hk0
          rw [ite_eq_right hji, hk0, mul_zero]
      · rw [ite_eq_right (by omega)] at hk0; rw [hk0, mul_zero, zero_add]
        by_cases hji : j = i
        · subst hji; rw [ite_eq_left rfl] at hk1
          rw [ite_eq_left rfl, ite_eq_right (show 2 * j.1 + 1 ≠ 2 * j.1 by omega), hk1]
        · rw [ite_eq_right (fun h : 2 * i.1 + 1 = 2 * j.1 + 1 => hji (Fin.ext (by omega)))] at hk1
          rw [ite_eq_right hji, hk1, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hterm (2 * i.1) (Or.inl rfl) j,
      Finset.sum_congr rfl fun j _ => hterm (2 * i.1 + 1) (Or.inr rfl) j]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_eq_right (show 2 * i.1 + 1 ≠ 2 * i.1 by omega)]
    exact ⟨mul_div_cancel_right₀ _ (hdne ⟨2 * i.1, by omega⟩),
      mul_div_cancel_right₀ _ (hdne ⟨2 * i.1 + 1, by omega⟩)⟩
  have hil : il * ρ lam = 1 := inv_mul_cancel₀ hlam0
  have hinv_pair : ∀ v (i : Fin m),
      let d' := if i.1 + 1 = m then ρ d else 1
      let α := if i.1 + 1 = m then α2 else α1; let β := if i.1 + 1 = m then β2 else β1
      let x := cFn v (2 * i.1) (by omega); let y := cFn v (2 * i.1 + 1) (by omega)
      (α * il) * (α * x - d' * β * y) - d' * (-(β * il)) * (β * x + α * y) = x ∧
      (-(β * il)) * (α * x - d' * β * y) + (α * il) * (β * x + α * y) = y ∧
      α * ((α * il) * x - d' * (-(β * il)) * y) - d' * β * ((-(β * il)) * x + (α * il) * y) = x ∧
      β * ((α * il) * x - d' * (-(β * il)) * y) + α * ((-(β * il)) * x + (α * il) * y) = y := fun v i => by
    by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      first
      | linear_combination (congrArg (fun z => cFn v (2 * i.1) (by omega) * il * z) h2_eq) + (congrArg (fun z => cFn v (2 * i.1) (by omega) * z) hil)
      | linear_combination (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * il * z) h2_eq) + (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * z) hil)
      | linear_combination (congrArg (fun z => cFn v (2 * i.1) (by omega) * il * z) h1_eq) + (congrArg (fun z => cFn v (2 * i.1) (by omega) * z) hil)
      | linear_combination (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * il * z) h1_eq) + (congrArg (fun z => cFn v (2 * i.1 + 1) (by omega) * z) hil)
  let mL : V ≃ₗ[K] V :=
    { toFun := mapPairsK α1 β1 α2 β2, invFun := mapPairsK (α1 * il) (-(β1 * il)) (α2 * il) (-(β2 * il))
      map_add' := fun u v => by
        dsimp only [mapPairsK]; simp_rw [hcFn_add]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by module
      map_smul' := fun a v => by
        dsimp only [mapPairsK]; simp_rw [hcFn_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_add, smul_smul, smul_smul]; simp only [RingHom.id_apply]; congr 1 <;> exact congrArg (· • _) (by ring)
      left_inv := fun v => by
        conv_rhs => rw [hv_pairs v]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨hc0, hc1⟩ := hmapK_c α1 β1 α2 β2 v i; have hp := hinv_pair v i
        by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] at hc0 hc1 hp ⊢ <;> rw [hc0, hc1, hp.1, hp.2.1]
      right_inv := fun v => by
        conv_rhs => rw [hv_pairs v]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨hc0, hc1⟩ := hmapK_c (α1 * il) (-(β1 * il)) (α2 * il) (-(β2 * il)) v i; have hp := hinv_pair v i
        by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte] at hc0 hc1 hp ⊢ <;> rw [hc0, hc1, hp.2.2.1, hp.2.2.2] }
  refine ⟨mL, fun v => ?_, fun v => ?_⟩
  · dsimp only [scaleFn]
    let cs := orthoCoords ops (ffPolarBilin ops qMat) denoms es v
    have hcs_len : cs.length = a₀ := by simp [cs, orthoCoords, List.length_zip, he_len, hd_len]
    have hcs_val : ∀ j (hj : j < a₀), ρ (cs.getD j ops.zero) = cFn (vecOf ρ v) j hj := fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcs_len ▸ hj), Option.getD_some]
      simp only [cs, orthoCoords, List.getElem_map, List.getElem_zip]
      rw [ffDiv_eq ρ h1 hmul (hdne ⟨j, hj⟩), hB_ff]
    let fn : ℕ → Fin q × Fin q := fun i =>
      let isL := i + 1 == m; let d' := if isL then d else ops.one; let (α, β) := if isL then (a2, b2) else (a1, b1)
      (ffSub ops (ops.mul α (cs.getD (2 * i) ops.zero)) (ops.mul (ops.mul d' β) (cs.getD (2 * i + 1) ops.zero)),
        ops.add (ops.mul β (cs.getD (2 * i) ops.zero)) (ops.mul α (cs.getD (2 * i + 1) ops.zero)))
    let flat := (List.range m).flatMap fun i => [(fn i).1, (fn i).2]
    have hflat_len : flat.length = es.length := by rw [c2Orth_flat2_len, he_len, hm2]
    have hflat_get : ∀ i : Fin m, flat[2 * i.1]'(by rw [hflat_len, he_len]; omega) = (fn i.1).1 ∧
        flat[2 * i.1 + 1]'(by rw [hflat_len, he_len]; omega) = (fn i.1).2 :=
      fun i => c2Orth_flat2_get m fn i.1 i.2
    let gRecon : ℕ → V := fun j => if h : j < a₀ then
      ρ (flat[j]'(by rw [hflat_len, he_len]; exact h)) • vecOf ρ (es[j]'(by rw [he_len]; exact h)) else 0
    have hrecon_cast : (∑ j : Fin es.length, ρ flat[j.1] • vecOf ρ es[j.1]) = ∑ j : Fin es.length, gRecon j.1 :=
      Finset.sum_congr rfl fun j _ => by dsimp only [gRecon]; simp [Nat.lt_of_lt_of_eq j.2 he_len]
    change vecOf ρ (orthoRecon ops es flat) = mL (vecOf ρ v)
    rw [orthoRecon_eq ρ h0 hadd hmul es flat hflat_len, hrecon_cast,
      fin_sum_cast (he_len.trans hm2) gRecon, c2Orth_sum_pairs m]
    change (∑ i : Fin m, _) = mapPairsK α1 β1 α2 β2 (vecOf ρ v)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [gRecon]; rw [dif_pos (by omega), dif_pos (by omega), (hflat_get i).1, (hflat_get i).2]
    have hfn1 : ρ (fn i.1).1 = (if i.1 + 1 = m then α2 else α1) * cFn (vecOf ρ v) (2 * i.1) (by omega) -
        (if i.1 + 1 = m then ρ d else 1) * (if i.1 + 1 = m then β2 else β1) * cFn (vecOf ρ v) (2 * i.1 + 1) (by omega) := by
      dsimp only [fn]; rw [ffSub_eq ρ h0 hadd, hmul, hmul, hmul, hcs_val (2 * i.1) (by omega), hcs_val (2 * i.1 + 1) (by omega)]
      by_cases hi : i.1 + 1 = m <;> simp [hi, h1, α1, β1, α2, β2, mul_assoc]
    have hfn2 : ρ (fn i.1).2 = (if i.1 + 1 = m then β2 else β1) * cFn (vecOf ρ v) (2 * i.1) (by omega) +
        (if i.1 + 1 = m then α2 else α1) * cFn (vecOf ρ v) (2 * i.1 + 1) (by omega) := by
      dsimp only [fn]; rw [hadd, hmul, hmul, hcs_val (2 * i.1) (by omega), hcs_val (2 * i.1 + 1) (by omega)]
      by_cases hi : i.1 + 1 = m <;> simp [hi, α1, β1, α2, β2]
    rw [hfn1, hfn2]
  · have hQ_sum : ∀ w : V, Q w = ∑ i : Fin m,
        ((cFn w (2 * i.1) (by omega)) ^ 2 + (if i.1 + 1 = m then ρ d else 1) * (cFn w (2 * i.1 + 1) (by omega)) ^ 2) := fun w => by
      conv_lhs => rw [hv_pairs w]
      let f0 : ℕ → V := fun j => if h : j < a₀ then cFn w j h • vecOf ρ (es[j]'(by omega)) else 0
      have hw' : (∑ i : Fin m, (cFn w (2 * i.1) (by omega) • vecOf ρ (es[2 * i.1]'(by omega)) +
          cFn w (2 * i.1 + 1) (by omega) • vecOf ρ (es[2 * i.1 + 1]'(by omega)))) =
          ∑ j : Fin a₀, cFn w j.1 j.2 • vecOf ρ (es[j.1]'(by omega)) := by
        have h0 : (∑ j : Fin a₀, cFn w j.1 j.2 • vecOf ρ (es[j.1]'(by omega))) = ∑ j : Fin a₀, f0 j.1 :=
          Finset.sum_congr rfl fun i _ => by dsimp only [f0]; rw [dif_pos i.2]
        rw [h0, fin_sum_cast hm2 f0, c2Orth_sum_pairs m f0]
        exact Finset.sum_congr rfl fun i _ => by
          dsimp only [f0]; simp only [dif_pos (by omega : 2 * i.1 < a₀), dif_pos (by omega : 2 * i.1 + 1 < a₀)]
      rw [hw', orth_Q_sum Q (fun j : Fin a₀ => vecOf ρ (es[j.1]'(by omega)))
        (fun i j hij => by simpa [hij] using horth_d i j)]
      let qf : ℕ → K := fun j => if h : j < a₀ then (cFn w j h) ^ 2 * Q (vecOf ρ (es[j]'(by omega))) else 0
      have h0q : (∑ j : Fin a₀, (cFn w j.1 j.2) ^ 2 * Q (vecOf ρ (es[j.1]'(by omega)))) = ∑ j : Fin a₀, qf j.1 :=
        Finset.sum_congr rfl fun i _ => by dsimp only [qf]; rw [dif_pos i.2]
      rw [h0q, fin_sum_cast hm2 qf, c2Orth_sum_pairs m qf]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [qf]
      simp only [dif_pos (by omega : 2 * i.1 < a₀), dif_pos (by omega : 2 * i.1 + 1 < a₀),
        hQ_all ⟨2 * i.1, by omega⟩, hQ_all ⟨2 * i.1 + 1, by omega⟩]
      have hne0 : 2 * i.1 + 1 ≠ a₀ := by omega
      have heq1 : (2 * i.1 + 1 + 1 = a₀) ↔ (i.1 + 1 = m) := by omega
      rw [if_neg hne0, mul_one]; simp only [heq1]; split_ifs <;> ring
    rw [hQ_sum (mL v), hQ_sum v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hc0, hc1⟩ := hmapK_c α1 β1 α2 β2 v i
    change (cFn (mapPairsK α1 β1 α2 β2 v) (2 * i.1) (by omega)) ^ 2 +
        (if i.1 + 1 = m then ρ d else 1) * (cFn (mapPairsK α1 β1 α2 β2 v) (2 * i.1 + 1) (by omega)) ^ 2 = _
    rw [hc0, hc1]
    by_cases hi : i.1 + 1 = m <;> simp only [hi, ↓reduceIte]
    · linear_combination (congrArg (fun z => (cFn v (2 * i.1) (by omega) ^ 2 + ρ d * cFn v (2 * i.1 + 1) (by omega) ^ 2) * z) h2_eq)
    · linear_combination (congrArg (fun z => (cFn v (2 * i.1) (by omega) ^ 2 + cFn v (2 * i.1 + 1) (by omega) ^ 2) * z) h1_eq)

lemma c2Orth_stepSq_inv {p dQ : ℕ} [Fact p.Prime] {q : ℕ} (ops : FFOps q)
    (ρ : Fin q ≃ GaloisField p dQ) (h0 : ρ ops.zero = 0) (hadd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y)
    (stepSq : List (Fin q) → Fin q → List (Fin q))
    (hstep_def : ∀ acc x, stepSq acc x = if x == ops.one || ffNeg ops x ∈ acc then acc else acc ++ [x])
    (l acc : List (Fin q)) (h1 : acc.Nodup) (h1m : ops.one ∈ acc) (h2 : ∀ x ∈ acc, x ≠ ops.zero)
    (h3 : ∀ x ∈ acc, ∀ y ∈ acc, ρ x ^ 2 = ρ y ^ 2 → x = y)
    (hl_nd : l.Nodup) (hl : ∀ z ∈ l, z ≠ ops.zero ∧ (z ≠ ops.one → z ∉ acc)) :
    let r := l.foldl stepSq acc
    r.Nodup ∧ ops.one ∈ r ∧ (∀ x ∈ r, x ≠ ops.zero) ∧
    (∀ x ∈ r, ∀ y ∈ r, ρ x ^ 2 = ρ y ^ 2 → x = y) ∧
    (∀ x ∈ acc, x ∈ r) ∧ (∀ x ∈ l, ∃ y ∈ r, y = x ∨ y = ffNeg ops x) := by
  induction l generalizing acc with
  | nil => exact ⟨h1, h1m, h2, h3, fun _ h => h, fun _ h => by cases h⟩
  | cons a xs ih =>
    obtain ⟨ha_not_xs, hxs_nd⟩ := List.nodup_cons.1 hl_nd
    have ha0 := (hl a List.mem_cons_self).1; have ha_not_acc := (hl a List.mem_cons_self).2
    have hstep : (stepSq acc a).Nodup ∧ ops.one ∈ stepSq acc a ∧ (∀ x ∈ stepSq acc a, x ≠ ops.zero) ∧
        (∀ x ∈ stepSq acc a, ∀ y ∈ stepSq acc a, ρ x ^ 2 = ρ y ^ 2 → x = y) ∧
        (∀ z ∈ xs, z ≠ ops.zero ∧ (z ≠ ops.one → z ∉ stepSq acc a)) ∧
        (∀ x ∈ acc, x ∈ stepSq acc a) := by
      rw [hstep_def]; split_ifs with hif
      · exact ⟨h1, h1m, h2, h3, fun z hz => hl z (List.mem_cons_of_mem _ hz), fun _ h => h⟩
      · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hif
        have ha_mem : a ∉ acc := ha_not_acc hif.1; have hneg_mem : ffNeg ops a ∉ acc := hif.2
        have hnodup' : (acc ++ [a]).Nodup := List.nodup_append.2 ⟨h1, List.nodup_singleton _, fun x hx y hy he => by
          simp at hy; subst hy; subst he; exact ha_mem hx⟩
        have hinj' : ∀ x ∈ acc ++ [a], ∀ y ∈ acc ++ [a], ρ x ^ 2 = ρ y ^ 2 → x = y := fun x hx y hy hsq => by
          have hsq_eq : ∀ u ∈ acc, ρ u ^ 2 = ρ a ^ 2 → False := fun u hu hu_eq => by
            rcases mul_eq_zero.1 (by linear_combination hu_eq : (ρ u - ρ a) * (ρ u + ρ a) = 0) with h | h
            · exact ha_mem (ρ.injective (sub_eq_zero.1 h) ▸ hu)
            · exact hneg_mem ((show ffNeg ops a = u from ρ.injective (by rw [ffNeg_eq ρ h0 hadd]; linear_combination -h)) ▸ hu)
          rcases List.mem_append.1 hx with hx1 | hx2 <;> rcases List.mem_append.1 hy with hy1 | hy2
          · exact h3 x hx1 y hy1 hsq
          · simp at hy2; subst hy2; exact absurd hsq (hsq_eq x hx1)
          · simp at hx2; subst hx2; exact absurd hsq.symm (hsq_eq y hy1)
          · simp at hx2 hy2; rw [hx2, hy2]
        refine ⟨hnodup', List.mem_append_left _ h1m, fun x hx => ?_, hinj', fun z hz => ?_, fun _ h => List.mem_append_left _ h⟩
        · rcases List.mem_append.1 hx with hx | hx; exact h2 x hx; simp at hx; subst hx; exact ha0
        · exact ⟨(hl z (List.mem_cons_of_mem _ hz)).1, fun hz1 hm => by
            rcases List.mem_append.1 hm with hm | hm
            · exact (hl z (List.mem_cons_of_mem _ hz)).2 hz1 hm
            · simp at hm; exact ha_not_xs (hm ▸ hz)⟩
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (stepSq acc a) hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1 hxs_nd hstep.2.2.2.2.1
    refine ⟨r1, r2, r3, r4, fun x hx => r5 x (hstep.2.2.2.2.2 x hx), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hxm
    · rw [List.foldl_cons]; by_cases hif : (x == ops.one || decide (ffNeg ops x ∈ acc)) = true
      · rw [hstep_def, if_pos hif] at r2 r5 ⊢
        rcases Bool.or_eq_true_iff.1 hif with h1 | hn
        · exact ⟨ops.one, r2, Or.inl (beq_iff_eq.1 h1).symm⟩
        · exact ⟨ffNeg ops x, r5 _ (decide_eq_true_iff.1 hn), Or.inr rfl⟩
      · rw [hstep_def, if_neg hif] at r5 ⊢
        exact ⟨x, r5 _ (List.mem_append_right _ (List.mem_singleton_self _)), Or.inl rfl⟩
    · exact r6 x hxm

lemma c2Orth_odd_sim_isSquare {K : Type*} [Field K] {a₀ : ℕ}
    (Q : QuadraticForm K (Fin a₀ → K)) (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (ha_odd : a₀ % 2 = 1) (L : (Fin a₀ → K) ≃ₗ[K] (Fin a₀ → K))
    (esK : List (Fin a₀ → K)) (hes_len : esK.length = a₀)
    (denomsK : List K) (hden_len : denomsK.length = a₀)
    (horth_d : ∀ i j : Fin esK.length,
      QuadraticMap.polarBilin Q esK[i.1] esK[j.1] = if i = j then denomsK.getD i.1 0 else 0)
    (hdne : ∀ i : Fin esK.length, denomsK.getD i.1 0 ≠ 0)
    (hli : LinearIndependent K (fun i : Fin esK.length => esK[i.1]))
    (htop : ⊤ ≤ Submodule.span K (Set.range fun i : Fin esK.length => esK[i.1]))
    (c' : K) (hc'0 : c' ≠ 0) (hQL : ∀ v, Q (L v) = c' * Q v) :
    IsSquare c' := by
  let B := QuadraticMap.polarBilin Q
  let b_orth : Module.Basis (Fin esK.length) K (Fin a₀ → K) := Module.Basis.mk hli htop
  let A := LinearMap.toMatrix b_orth b_orth L.toLinearMap
  let G : Matrix (Fin esK.length) (Fin esK.length) K := Matrix.diagonal fun i => denomsK.getD i.1 0
  have hb_app : ∀ i : Fin esK.length, b_orth i = esK[i.1] := fun i => Module.Basis.mk_apply hli htop i
  have horth_b : ∀ k l : Fin esK.length, B (b_orth k) (b_orth l) = G k l := fun k l => by
    rw [hb_app k, hb_app l]; simp only [G, Matrix.diagonal_apply]; exact horth_d k l
  have hbi : ∀ x : Fin esK.length, L (b_orth x) = ∑ k : Fin esK.length, A k x • b_orth k := fun x =>
    (b_orth.sum_repr (L (b_orth x))).symm.trans (Finset.sum_congr rfl fun k _ => by
      change b_orth.repr (L.toLinearMap (b_orth x)) k • b_orth k = A k x • b_orth k
      rw [← LinearMap.toMatrix_apply])
  have hAGA : Aᵀ * G * A = c' • G := by
    ext i j
    have hBg : B (L (b_orth i)) (L (b_orth j)) = c' * B (b_orth i) (b_orth j) := by
      rw [polarBilin_eq_sub Q, polarBilin_eq_sub Q (b_orth i) (b_orth j), ← map_add, hQL, hQL, hQL]; ring
    rw [hbi i, hbi j, horth_b i j] at hBg
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hBg
    simp_rw [horth_b] at hBg
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact Eq.trans (Finset.sum_congr rfl fun l _ => mul_comm _ _) hBg
  have hdet_eq := congrArg Matrix.det hAGA
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin] at hdet_eq
  rw [show c' ^ esK.length = c' ^ a₀ from congrArg (c' ^ ·) hes_len] at hdet_eq
  have hG0 : Matrix.det G ≠ 0 := by
    rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => hdne i
  have hdet_sq : (Matrix.det A) ^ 2 = c' ^ a₀ := by
    have := mul_right_cancel₀ hG0 (by linear_combination hdet_eq : Matrix.det A * Matrix.det A * Matrix.det G = c' ^ a₀ * Matrix.det G)
    simpa [sq] using this
  have h2m : a₀ / 2 * 2 + 1 = a₀ := by omega
  have hc_pow : c' ^ a₀ = (c' ^ (a₀ / 2)) ^ 2 * c' := by
    calc c' ^ a₀ = c' ^ (a₀ / 2 * 2 + 1) := by rw [h2m]
      _ = (c' ^ (a₀ / 2)) ^ 2 * c' := by rw [pow_add, pow_one, pow_mul]
  rw [hc_pow] at hdet_sq
  have hpow0 : c' ^ (a₀ / 2) ≠ 0 := pow_ne_zero _ hc'0
  refine ⟨Matrix.det A / (c' ^ (a₀ / 2)), ?_⟩
  rw [div_mul_div_comm, ← sq, ← sq, eq_div_iff (pow_ne_zero 2 hpow0), hdet_sq, mul_comm]

private lemma fin_foldl_eq_of_eq {α : Type*} {n m : ℕ} (h : n = m)
    (f : α → Fin n → α) (g : α → Fin m → α) (init : α)
    (hfg : ∀ acc (i : Fin n), f acc i = g acc ⟨i.1, h ▸ i.2⟩) :
    Fin.foldl n f init = Fin.foldl m g init := by
  subst h; congr 1; funext acc i; exact hfg acc i

private lemma c2Orth_foldl_pairs {α : Type*} [Monoid α] {l m : ℕ}
    (rOf : Fin l → α) (hm : 2 * m ≤ l) :
    Fin.foldl (2 * m) (fun acc (j : Fin (2 * m)) => acc * rOf ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩) 1 =
    Fin.foldl m (fun acc (i : Fin m) =>
      acc * (rOf ⟨2 * i.1, by omega⟩ * rOf ⟨2 * i.1 + 1, by omega⟩)) 1 := by
  induction m with
  | zero => simp [Fin.foldl_zero]
  | succ m ih =>
    have h1 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [fin_foldl_eq_of_eq h1 _ (fun acc (j : Fin (2 * m + 1 + 1)) =>
        acc * rOf ⟨j.1, by omega⟩) 1 (fun _ _ => rfl)]
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last]
    simp only [Fin.val_last, Fin.val_castSucc, mul_assoc]
    rw [ih (by omega)]

private lemma c2Orth_refl_pair_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v w : V) (hv : Q v ≠ 0) (hw : Q w ≠ 0)
    (r_vw : Perm V)
    (hr_fn : ∀ x, r_vw x = x - (QuadraticMap.polarBilin Q x w / Q w) • w -
      (QuadraticMap.polarBilin Q (x - (QuadraticMap.polarBilin Q x w / Q w) • w) v / Q v) • v) :
    r_vw = (reflV Q v hv).toEquiv * (reflV Q w hw).toEquiv := Equiv.ext fun x => by
  have hsym : ∀ u y : V, QuadraticMap.polarBilin Q u y = QuadraticMap.polarBilin Q y u := fun u y => by
    simp only [QuadraticMap.polarBilin_apply_apply]; exact QuadraticMap.polar_comm Q u y
  rw [hr_fn x]
  change _ = (reflV Q v hv) ((reflV Q w hw) x)
  dsimp only [reflV, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  conv_lhs => rw [hsym x w]; rw [hsym _ v]

private lemma c2Orth_negI_eq_foldl {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (esK : List (Fin a₀ → GaloisField p dQ))
    (dK : GaloisField p dQ) (hdk_ne : dK ≠ 0)
    (horth : ∀ i j : Fin esK.length,
      QuadraticMap.polarBilin Q esK[i.1] esK[j.1] = if i = j then 2 * Q esK[i.1] else 0)
    (hQ_all : ∀ i : Fin esK.length, Q esK[i.1] = if i.1 + 1 = a₀ then dK else 1)
    (htop : ⊤ ≤ Submodule.span (GaloisField p dQ) (Set.range fun i : Fin esK.length => esK[i.1]))
    (hQ_ne : ∀ i : Fin esK.length, Q esK[i.1] ≠ 0) :
    let K := GaloisField p dQ; let V := Fin a₀ → K
    ((scalarHom K V (-1) : GammaL K V) : Perm V) =
      Fin.foldl esK.length (fun acc (j : Fin esK.length) =>
        acc * (reflV Q esK[j.1] (hQ_ne j)).toEquiv) 1 := by
  classical
  intro K V
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
    (Fact.out : p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  let negI : Perm V := ((scalarHom K V (-1) : GammaL K V) : Perm V)
  have hnegI_apply : ∀ v : V, negI v = -v := fun v => by
    change ((-1 : Kˣ) : K) • v = -v; simp
  let rOf (i : Fin esK.length) : V ≃ₗ[K] V := reflV Q esK[i.1] (hQ_ne i)
  have hrOf_apply : ∀ (i j : Fin esK.length), rOf i esK[j.1] = if i = j then -esK[j.1] else esK[j.1] := fun i j => by
    dsimp only [rOf, reflV]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [horth i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [mul_div_cancel_right₀ _ (hQ_ne i)]; module
    · simp only [hij, ↓reduceIte, zero_div, zero_smul, sub_zero]
  have hprod_fin : ∀ (k : ℕ) (hk : k ≤ esK.length) (j : Fin esK.length),
      (Fin.foldl k (fun acc (j : Fin k) => acc * (rOf ⟨j.1, by omega⟩).toEquiv) 1) esK[j.1] =
        if j.1 < k then -esK[j.1] else esK[j.1] := fun k hk => by
    induction k with
    | zero => intro j; simp [Fin.foldl_zero, Perm.one_apply]
    | succ k ih =>
      intro j; rw [Fin.foldl_succ_last]
      have hk' : k ≤ esK.length := by omega
      change (Fin.foldl k (fun acc (j0 : Fin k) => acc * (rOf ⟨j0.1, by omega⟩).toEquiv) 1)
          ((rOf ⟨k, hk⟩).toEquiv esK[j.1]) = _
      change _ = if j.1 < k + 1 then -esK[j.1] else esK[j.1]
      rw [show (rOf ⟨k, hk⟩).toEquiv esK[j.1] = rOf ⟨k, hk⟩ esK[j.1] from rfl, hrOf_apply]
      by_cases hjk : (⟨k, hk⟩ : Fin esK.length) = j
      · have hjv : j.1 = k := (congrArg Fin.val hjk).symm
        rw [if_pos hjk, if_pos (by omega : j.1 < k + 1)]
        have ihj := ih hk' j
        rw [if_neg (by omega : ¬ j.1 < k)] at ihj
        have hneg_fold : ∀ (m : ℕ) (hm : m ≤ esK.length) (x : V),
            (Fin.foldl m (fun acc (j0 : Fin m) => acc * (rOf ⟨j0.1, by omega⟩).toEquiv) 1) (-x) =
            -(Fin.foldl m (fun acc (j0 : Fin m) => acc * (rOf ⟨j0.1, by omega⟩).toEquiv) 1) x := by
          intro m hm; induction m with
          | zero => intro x; simp [Fin.foldl_zero]
          | succ m ihm =>
            intro x; rw [Fin.foldl_succ_last]
            simp only [Perm.mul_apply, Fin.val_last, Fin.val_castSucc]
            rw [show (rOf ⟨m, hm⟩).toEquiv (-x) = -(rOf ⟨m, hm⟩).toEquiv x from map_neg (rOf ⟨m, hm⟩) x]
            exact ihm (by omega) ((rOf ⟨m, hm⟩).toEquiv x)
        rw [hneg_fold k hk', ihj]
      · rw [if_neg hjk]
        have hne : j.1 ≠ k := fun h => hjk (Fin.ext h.symm)
        rw [ih hk' j]; by_cases hlt : j.1 < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
  let P : Perm V := Fin.foldl esK.length (fun acc (j : Fin esK.length) => acc * (rOf j).toEquiv) 1
  have hP_lin : ∀ (m : ℕ) (hm : m ≤ esK.length),
      ∃ L : V ≃ₗ[K] V, Fin.foldl m (fun acc (j : Fin m) => acc * (rOf ⟨j.1, by omega⟩).toEquiv) 1 = L.toEquiv := by
    intro m hm; induction m with
    | zero => exact ⟨LinearEquiv.refl K V, by simp [Fin.foldl_zero]; rfl⟩
    | succ m ihm =>
      obtain ⟨L, hL⟩ := ihm (by omega)
      refine ⟨(rOf ⟨m, hm⟩).trans L, ?_⟩
      rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]; rw [hL]; rfl
  obtain ⟨PL, hPL⟩ := hP_lin esK.length le_rfl
  apply Equiv.ext; intro v
  have hv : v ∈ Submodule.span K (Set.range fun i : Fin esK.length => esK[i.1]) := htop Submodule.mem_top
  change negI v = P v
  rw [hnegI_apply, show P v = PL v from congrArg (fun p : Perm V => p v) hPL]
  induction hv using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨j, rfl⟩ := hmem
    have hj := hprod_fin esK.length le_rfl j
    rw [if_pos j.2] at hj
    change -esK[j.1] = PL.toEquiv esK[j.1]
    rw [← congrArg (fun p : Perm V => p esK[j.1]) hPL]; exact hj.symm
  | zero => simp
  | add x y _ _ hx hy => rw [neg_add, map_add, hx, hy]
  | smul a x _ hx => rw [← smul_neg, map_smul, hx]

private lemma c2Orth_negI_mem_Om_mp {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hdQ1 : 1 ≤ dQ) (ha5 : 5 ≤ a₀) (hLit : PrimitiveLiterature)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (esK : List (Fin a₀ → GaloisField p dQ)) (hes_len : esK.length = a₀)
    (dK : GaloisField p dQ) (d_is_one : Prop) (hd_sq : IsSquare dK ↔ d_is_one)
    (hdk_ne : dK ≠ 0)
    (horth : ∀ i j : Fin esK.length,
      QuadraticMap.polarBilin Q esK[i.1] esK[j.1] = if i = j then 2 * Q esK[i.1] else 0)
    (hQ_all : ∀ i : Fin esK.length, Q esK[i.1] = if i.1 + 1 = a₀ then dK else 1)
    (htop : ⊤ ≤ Submodule.span (GaloisField p dQ) (Set.range fun i : Fin esK.length => esK[i.1])) :
    let K := GaloisField p dQ; let V := Fin a₀ → K
    ((scalarHom K V (-1) : GammaL K V) : Perm V) ∈ OmegaV K V Q →
      (a₀ % 2 = 0 ∧ d_is_one) := by
  classical
  intro K V hOm
  have htwoNe : (2 : K) ≠ 0 := fun h => hp2 ((Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 2)
    (Fact.out : p.Prime).ne_one).1 ((CharP.cast_eq_zero_iff K p 2).1 h)).symm
  let negI : Perm V := ((scalarHom K V (-1) : GammaL K V) : Perm V)
  have hnegI_apply : ∀ v : V, negI v = -v := fun v => by
    change ((-1 : Kˣ) : K) • v = -v; simp
  let negL : V ≃ₗ[K] V :=
    { toFun := fun v => -v, invFun := fun v => -v,
      map_add' := neg_add, map_smul' := fun c v => by simp [smul_neg],
      left_inv := neg_neg, right_inv := neg_neg }
  have hneg_det : LinearMap.det negL.toLinearMap = (-1 : K) ^ a₀ := by
    rw [show negL.toLinearMap = (-1 : K) • LinearMap.id from LinearMap.ext fun v => by simp [negL],
      LinearMap.det_smul, Module.finrank_fin_fun, LinearMap.det_id, mul_one]
  have hQ_ne : ∀ i : Fin esK.length, Q esK[i.1] ≠ 0 := fun i => by
    rw [hQ_all i]; split_ifs; exact hdk_ne; exact one_ne_zero
  let rOf (i : Fin esK.length) : V ≃ₗ[K] V := reflV Q esK[i.1] (hQ_ne i)
  have hnegI_prod : negI = Fin.foldl esK.length (fun acc (j : Fin esK.length) => acc * (rOf j).toEquiv) 1 :=
    c2Orth_negI_eq_foldl hp2 Q esK dK hdk_ne horth hQ_all htop hQ_ne
  have hSO := OmegaV_le_SOV Q hOm
  have hneg_equiv : negL.toEquiv = negI := Equiv.ext fun v => (hnegI_apply v).symm
  have hdet1 : LinearMap.det negL.toLinearMap = 1 := (mem_SLV_iff_det negL).1 (hneg_equiv ▸ hSO.2)
  have ha_even : a₀ % 2 = 0 := by
    by_contra hodd
    have h1 : a₀ % 2 = 1 := by omega
    rw [hneg_det, Odd.neg_one_pow (Nat.odd_iff.2 h1)] at hdet1
    have h2z : (2 : K) = 0 := by
      calc (2 : K) = 1 - (-1) := by ring
        _ = 1 - 1 := by rw [hdet1]
        _ = 0 := sub_self 1
    exact htwoNe h2z
  refine ⟨ha_even, hd_sq.1 ?_⟩
  obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 p dQ a₀ Q hdQ1 ha5 hNd
  obtain ⟨_, _, hr_ex⟩ := hodd hp2
  let m := a₀ / 2
  have hm_pos : 0 < m := by omega
  have hm2 : 2 * m = esK.length := by omega
  have hm_a0 : 2 * m = a₀ := hm2.trans hes_len
  have hm_pred : m - 1 + 1 = m := by omega
  have hpair_Om : ∀ i : Fin m, i.1 < m - 1 →
      (rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv ∈ OmegaV K V Q := fun i hi => by
    let i0 : Fin esK.length := ⟨2 * i.1, by omega⟩
    let i1 : Fin esK.length := ⟨2 * i.1 + 1, by omega⟩
    obtain ⟨r_vw, _, hr_fn, hr_iff⟩ := hr_ex esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1)
    have hreq : r_vw = (rOf i0).toEquiv * (rOf i1).toEquiv :=
      c2Orth_refl_pair_eq Q esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1) r_vw hr_fn
    have hne1 : i0.1 + 1 ≠ a₀ := by dsimp [i0]; have := hm_a0; omega
    have hne2 : i1.1 + 1 ≠ a₀ := by dsimp [i1]; have := hm_a0; omega
    rw [← hreq, hr_iff, hQ_all i0, hQ_all i1, if_neg hne1, if_neg hne2, div_one]
    exact ⟨1, one_mul 1 |>.symm⟩
  have hneg_split : negI =
      Fin.foldl (m - 1) (fun acc (i : Fin (m - 1)) =>
        acc * ((rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv)) 1 *
      ((rOf ⟨2 * (m - 1), by omega⟩).toEquiv * (rOf ⟨2 * (m - 1) + 1, by omega⟩).toEquiv) := by
    rw [hnegI_prod]
    rw [fin_foldl_eq_of_eq hm2.symm _ (fun acc (j : Fin (2 * m)) =>
        acc * (rOf ⟨j.1, Nat.lt_of_lt_of_le j.2 hm2.le⟩).toEquiv) 1 (fun _ _ => rfl)]
    rw [c2Orth_foldl_pairs (fun j => (rOf j).toEquiv) hm2.le]
    rw [fin_foldl_eq_of_eq hm_pred.symm _ (fun acc (i : Fin (m - 1 + 1)) =>
        acc * ((rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv)) 1
        (fun _ _ => rfl)]
    rw [Fin.foldl_succ_last]; rfl
  have hhead_Om : Fin.foldl (m - 1) (fun acc (i : Fin (m - 1)) =>
      acc * ((rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv)) 1 ∈ OmegaV K V Q := by
    have hgen : ∀ k (hk : k ≤ m - 1),
        Fin.foldl k (fun acc (i : Fin k) =>
          acc * ((rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv)) 1 ∈ OmegaV K V Q := by
      intro k hk; induction k with
      | zero => simp [Fin.foldl_zero, (OmegaV K V Q).one_mem]
      | succ k ih =>
        rw [Fin.foldl_succ_last]
        have hk_lt : (⟨k, by omega⟩ : Fin m).1 < m - 1 := by simp only [Fin.val_mk]; omega
        exact (OmegaV K V Q).mul_mem (ih (by omega)) (hpair_Om ⟨k, by omega⟩ hk_lt)
    exact hgen (m - 1) le_rfl
  have hlast_Om : (rOf ⟨2 * (m - 1), by omega⟩).toEquiv * (rOf ⟨2 * (m - 1) + 1, by omega⟩).toEquiv ∈ OmegaV K V Q := by
    have heq := eq_inv_mul_of_mul_eq hneg_split.symm
    rw [heq]; exact (OmegaV K V Q).mul_mem ((OmegaV K V Q).inv_mem hhead_Om) hOm
  let i0 : Fin esK.length := ⟨2 * (m - 1), by omega⟩
  let i1 : Fin esK.length := ⟨2 * (m - 1) + 1, by omega⟩
  obtain ⟨r_vw, _, hr_fn, hr_iff⟩ := hr_ex esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1)
  have hreq : r_vw = (rOf i0).toEquiv * (rOf i1).toEquiv :=
    c2Orth_refl_pair_eq Q esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1) r_vw hr_fn
  have hne_l : i0.1 + 1 ≠ a₀ := by dsimp [i0]; have := hm_a0; omega
  have heq_l : i1.1 + 1 = a₀ := by dsimp [i1]; have := hm_a0; omega
  rw [← hreq, hr_iff, hQ_all i0, hQ_all i1, if_neg hne_l, if_pos heq_l, one_div] at hlast_Om
  rcases hlast_Om with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  have h1 := congrArg Inv.inv hu; simpa [mul_inv] using h1

private lemma c2Orth_negI_mem_Om_mpr {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hdQ1 : 1 ≤ dQ) (ha5 : 5 ≤ a₀) (hLit : PrimitiveLiterature)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (esK : List (Fin a₀ → GaloisField p dQ)) (hes_len : esK.length = a₀)
    (dK : GaloisField p dQ) (d_is_one : Prop) (hd_sq : IsSquare dK ↔ d_is_one)
    (hdk_ne : dK ≠ 0)
    (horth : ∀ i j : Fin esK.length,
      QuadraticMap.polarBilin Q esK[i.1] esK[j.1] = if i = j then 2 * Q esK[i.1] else 0)
    (hQ_all : ∀ i : Fin esK.length, Q esK[i.1] = if i.1 + 1 = a₀ then dK else 1)
    (htop : ⊤ ≤ Submodule.span (GaloisField p dQ) (Set.range fun i : Fin esK.length => esK[i.1])) :
    let K := GaloisField p dQ; let V := Fin a₀ → K
    (a₀ % 2 = 0 ∧ d_is_one) →
      ((scalarHom K V (-1) : GammaL K V) : Perm V) ∈ OmegaV K V Q := by
  classical
  rintro K V ⟨ha_even, hd1⟩
  have hQ_ne : ∀ i : Fin esK.length, Q esK[i.1] ≠ 0 := fun i => by
    rw [hQ_all i]; split_ifs; exact hdk_ne; exact one_ne_zero
  let rOf (i : Fin esK.length) : V ≃ₗ[K] V := reflV Q esK[i.1] (hQ_ne i)
  have hnegI_prod := c2Orth_negI_eq_foldl hp2 Q esK dK hdk_ne horth hQ_all htop hQ_ne
  have hdsq : IsSquare dK := hd_sq.2 hd1
  obtain ⟨_, _, _, _, _, hodd⟩ := hLit.classicalPolarTrans.2 p dQ a₀ Q hdQ1 ha5 hNd
  obtain ⟨_, _, hr_ex⟩ := hodd hp2
  let m := a₀ / 2
  have hm2 : 2 * m = esK.length := by omega
  have hm_a0 : 2 * m = a₀ := hm2.trans hes_len
  rw [hnegI_prod,
    fin_foldl_eq_of_eq hm2.symm _ (fun acc (j : Fin (2 * m)) =>
      acc * (rOf ⟨j.1, Nat.lt_of_lt_of_le j.2 hm2.le⟩).toEquiv) 1 (fun _ _ => rfl),
    c2Orth_foldl_pairs (fun j => (rOf j).toEquiv) hm2.le]
  have hgen : ∀ k (hk : k ≤ m),
      Fin.foldl k (fun acc (i : Fin k) =>
        acc * ((rOf ⟨2 * i.1, by omega⟩).toEquiv * (rOf ⟨2 * i.1 + 1, by omega⟩).toEquiv)) 1 ∈ OmegaV K V Q := by
    intro k hk; induction k with
    | zero => simp [Fin.foldl_zero, (OmegaV K V Q).one_mem]
    | succ k ih =>
      rw [Fin.foldl_succ_last]
      simp only [Fin.val_last]
      refine (OmegaV K V Q).mul_mem (ih (by omega)) ?_
      let i0 : Fin esK.length := ⟨2 * k, by omega⟩
      let i1 : Fin esK.length := ⟨2 * k + 1, by omega⟩
      obtain ⟨r_vw, _, hr_fn, hr_iff⟩ := hr_ex esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1)
      have hreq : r_vw = (rOf i0).toEquiv * (rOf i1).toEquiv :=
        c2Orth_refl_pair_eq Q esK[i0.1] esK[i1.1] (hQ_ne i0) (hQ_ne i1) r_vw hr_fn
      have hne_k : i0.1 + 1 ≠ a₀ := by dsimp [i0]; have := hm_a0; omega
      rw [← hreq, hr_iff, hQ_all i0, hQ_all i1, if_neg hne_k]
      by_cases hlast : i1.1 + 1 = a₀
      · rw [if_pos hlast, one_div]; rcases hdsq with ⟨u, rfl⟩; exact ⟨u⁻¹, by simp [sq, mul_inv]⟩
      · rw [if_neg hlast, div_one]; exact ⟨1, one_mul 1 |>.symm⟩
  exact hgen m le_rfl

lemma c2Orth_negI_mem_Om_of_basis {p dQ a₀ : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hdQ1 : 1 ≤ dQ) (ha5 : 5 ≤ a₀) (hLit : PrimitiveLiterature)
    (Q : QuadraticForm (GaloisField p dQ) (Fin a₀ → GaloisField p dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (esK : List (Fin a₀ → GaloisField p dQ)) (hes_len : esK.length = a₀)
    (dK : GaloisField p dQ) (d_is_one : Prop) (hd_sq : IsSquare dK ↔ d_is_one)
    (hdk_ne : dK ≠ 0)
    (horth : ∀ i j : Fin esK.length,
      QuadraticMap.polarBilin Q esK[i.1] esK[j.1] = if i = j then 2 * Q esK[i.1] else 0)
    (hQ_all : ∀ i : Fin esK.length, Q esK[i.1] = if i.1 + 1 = a₀ then dK else 1)
    (htop : ⊤ ≤ Submodule.span (GaloisField p dQ) (Set.range fun i : Fin esK.length => esK[i.1])) :
    let K := GaloisField p dQ; let V := Fin a₀ → K
    ((scalarHom K V (-1) : GammaL K V) : Perm V) ∈ OmegaV K V Q ↔
      (a₀ % 2 = 0 ∧ d_is_one) :=
  ⟨c2Orth_negI_mem_Om_mp hp2 hdQ1 ha5 hLit Q hNd esK hes_len dK d_is_one hd_sq hdk_ne horth hQ_all htop,
   c2Orth_negI_mem_Om_mpr hp2 hdQ1 ha5 hLit Q hNd esK hes_len dK d_is_one hd_sq hdk_ne horth hQ_all htop⟩

lemma c2Orth_tensorPerm_mem_A0 {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    {Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p}
    (hQ_some : M.polar.omegaQ = some Qmat)
    (Q : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hNd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hQeq : ∀ u, Q u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0)
    (hxt : M.polar.xType = .orth)
    {TA : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → Fin M.a₀ → Fin (M.p ^ M.dQ)}
    (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfA_add : ∀ u v, fA (u + v) = fA u + fA v)
    (hfA_smul : ∀ (c : GaloisField M.p M.dQ) u, fA (c • u) = c • fA u)
    (hfA_eq : ∀ u i, C.ρ (TA u i) = fA (vecOf C.ρ u) i)
    (hfA_G : fA ∈ GammaOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q) :
    ∃ gSO : Perm (Fin f.natDegree),
      c2TensorPerm? C.eT M C.ops TA (idMatQ C.ops M.b) = some gSO ∧
      gSO ∈ C.A₀ ∧
      letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (gSO x)) = C.eA.symm (fA u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w := by
  classical
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_Q := GaloisField M.p M.dQ; let K_q := GaloisField M.p M.f₀
  let Bmat : Fin M.b → Fin M.b → K_q := fun m' m => if m' = m then 1 else 0
  have hLB : ∀ m' m, C.ρ (idMatQ C.ops M.b m' m) = algebraMap K_q K_Q (Bmat m' m) := fun m' m => by
    dsimp only [idMatQ, Bmat]; by_cases h : m' = m
    · subst h; simp [C.hT.2.1]
    · simp [h, C.hT.1]
  obtain ⟨π, hπ_some, hπ_src, hπ_add, hπ_tmul⟩ := c2TensorPerm?_spec_full C.hV C.eT_spec.1 C.eF C.he0 C.he1
    C.heAdd C.heMul C.alg C.eA C.eB C.φ C.ι C.hφ C.hι_mat (RingEquiv.refl K_Q) (RingEquiv.refl K_q)
    (fun _ => rfl) fA hfA_add (fun c u => hfA_smul c u) hfA_eq Bmat hLB 1 (fun w m' => by simp [Bmat, Perm.one_apply]; rfl)
  refine ⟨π, hπ_some, ?_, hπ_tmul⟩
  let gA : Perm C.A := C.eA.toEquiv.symm.permCongr fA
  have hgA_add : ∀ u₁ u₂ : C.A, gA (u₁ + u₂) = gA u₁ + gA u₂ := fun u₁ u₂ => by
    apply C.eA.injective; simp [gA, hfA_add]
  have hgA_smul : ∀ (c : K_Q) (u : C.A), gA (c • u) = (RingEquiv.refl K_Q) c • gA u := fun c u => by
    apply C.eA.injective; simp [gA, hfA_smul]
  have htmul_ab : ∀ u w, (C.ι.toEquiv.permCongr (C.φ.permCongr π)) (u ⊗ₜ[K_q] w) = gA u ⊗ₜ[K_q] (1 : Perm C.B) w := fun u w => by
    let x := M.idxVec (C.ι.symm (u ⊗ₜ[K_q] w))
    have h2 : C.ι (M.vecIdx x) = u ⊗ₜ[K_q] w := by
      dsimp [x]; rw [← C.hφs, ← C.hφ, C.φ.apply_symm_apply, C.ι.apply_symm_apply]
    have hx : C.ι (M.vecIdx x) = C.eA.symm (C.eA u) ⊗ₜ[K_q] C.eB.symm (C.eB w) := by
      rw [h2, C.eA.symm_apply_apply, C.eB.symm_apply_apply]
    have h1 := hπ_tmul x (C.eA u) (C.eB w) hx
    have h3 : (C.ι.toEquiv.permCongr (C.φ.permCongr π)) (C.ι (M.vecIdx x)) = C.ι (M.vecIdx (π x)) := by
      rw [Equiv.permCongr_apply, show C.ι.toEquiv.symm (C.ι (M.vecIdx x)) = M.vecIdx x from C.ι.symm_apply_apply _,
        Equiv.permCongr_apply, ← C.hφ, C.φ.symm_apply_apply, C.hφ]
      rfl
    rw [h2] at h3; rw [h3, h1]; simp [gA, Equiv.permCongr_apply]; rfl
  have hin : C.inGammaX fA := by
    simp only [C2Ctx.inGammaX, hxt]; exact ⟨Qmat, hQ_some, Q, hNd, hQeq, hfA_G⟩
  refine ⟨hπ_src, hπ_add, RingEquiv.refl K_Q, RingEquiv.refl K_q, gA, 1, fun _ => rfl,
    hgA_add, hgA_smul, fun _ _ => rfl, fun _ _ => rfl, htmul_ab, ?_⟩
  have hcgA : C.eA.toEquiv.permCongr gA = fA := by simp [gA, permCongr_cancel]
  rw [hcgA]; exact hin

lemma c2Orth_not_mem_S0_of_tmul {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {M : F3ClBGe2Model f.natDegree} [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (g : Perm (Fin f.natDegree)) (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ))
    (hfA_nX : letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      fA ∉ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom)
    (htmul : letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
      letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
      ∀ x u w, C.ι (M.vecIdx x) = C.eA.symm u ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w →
        C.ι (M.vecIdx (g x)) = C.eA.symm (fA u) ⊗ₜ[GaloisField M.p M.f₀] C.eB.symm w) :
    g ∉ C.S₀ := by
  classical
  letI := C.hpF; letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let K_q := GaloisField M.p M.f₀; let K_Q := GaloisField M.p M.dQ
  intro hgS
  rcases hgS with ⟨xt, hxt_mem, rfl⟩
  obtain ⟨⟨xs, hxs⟩, hxs_eq⟩ := C.hψ_bij.2 ⟨xt, hxt_mem⟩
  have hxt_val : xt = (C.ψ ⟨xs, hxs⟩ : Perm _) := (congrArg Subtype.val hxs_eq).symm
  subst hxt_val
  have hb0 : 0 < M.b := by have := M.hb; omega
  let w0 : Fin M.b → K_q := Pi.single ⟨0, hb0⟩ 1
  let φ0 : (Fin M.b → K_q) →ₗ[K_q] K_q := LinearMap.proj ⟨0, hb0⟩
  let ψ0 : TensorProduct K_q C.A C.B →ₗ[K_q] C.A :=
    (TensorProduct.rid K_q C.A).toLinearMap.comp (LinearMap.lTensor C.A (φ0.comp C.eB.toLinearMap))
  have hψ0 : ∀ x y, ψ0 (x ⊗ₜ[K_q] y) = φ0 (C.eB y) • x := fun _ _ => rfl
  have hfA_eq : fA = C.eA.toEquiv.permCongr (xs : Perm C.A) := Equiv.ext fun u => by
    let v_idx : Fin f.natDegree := M.idxVec (C.ι.symm (C.eA.symm u ⊗ₜ[K_q] C.eB.symm w0))
    have hv_eq : C.ι (M.vecIdx v_idx) = C.eA.symm u ⊗ₜ[K_q] C.eB.symm w0 := by
      dsimp [v_idx]; rw [← C.hφs, ← C.hφ, C.φ.apply_symm_apply, C.ι.apply_symm_apply]
    have h1 := htmul v_idx u w0 hv_eq
    have h2 : C.ι (M.vecIdx ((C.φ.trans C.ι.toEquiv).symm.permCongr (C.ψ ⟨xs, hxs⟩ : Perm _) v_idx)) =
        C.eA.symm ((C.eA.toEquiv.permCongr (xs : Perm C.A)) u) ⊗ₜ[K_q] C.eB.symm w0 := by
      have hpeq : C.ι (M.vecIdx ((C.φ.trans C.ι.toEquiv).symm.permCongr (C.ψ ⟨xs, hxs⟩ : Perm _) v_idx)) =
          (C.ψ ⟨xs, hxs⟩ : Perm _) (C.ι (M.vecIdx v_idx)) := by
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.trans_apply,
          Equiv.symm_trans_apply, ← C.hφ, C.φ.apply_symm_apply]
        change C.ι.toEquiv (C.ι.toEquiv.symm ((C.ψ ⟨xs, hxs⟩ : Perm _) (C.ι.toEquiv (C.φ v_idx)))) =
          (C.ψ ⟨xs, hxs⟩ : Perm _) (C.ι.toEquiv (C.φ v_idx))
        exact C.ι.toEquiv.apply_symm_apply _
      rw [hpeq, hv_eq, C.hψ_tmul ⟨xs, hxs⟩ (C.eA.symm u) (C.eB.symm w0)]
      simp [Equiv.permCongr_apply]; rfl
    have h3 := congrArg ψ0 (h1.symm.trans h2)
    rw [hψ0, hψ0, C.eB.apply_symm_apply, show φ0 w0 = 1 from by simp [φ0, w0], one_smul, one_smul] at h3
    exact C.eA.symm.injective h3
  apply hfA_nX
  rw [hfA_eq]; exact ⟨xs, hxs, rfl⟩


end CosetsOrthHelpers
end
end GaloisGroups.E2E.Primitive.PhaseC_HA

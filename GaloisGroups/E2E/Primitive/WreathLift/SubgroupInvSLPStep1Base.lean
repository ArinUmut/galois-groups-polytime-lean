import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPBase

/-!
# Algebraic Foundations for `ConstructInv` Step 1 (`SubgroupInvSLPStep1Base`)

Provides the core algebraic lemmas used at the entry point and at each recursive descent of
Theorem 2.2 (`ConstructInv`, `Full_B_Algorithm.md` §2.2):
1. `symmetrizeSLPP_normStab_spec`: symmetrizes an invariant `z` over `ts_KM` (`K / M₁`) when
   `M₁ ≤ Stab_A(z) ≤ K` (without requiring `Stab_K(z) = M₁`).
2. `fixKer_star_eq_iInf_stab`, `normal_le_ker_of_giant_quot`, `normalizer_in_giantQuot_eq_sub`,
   `quot_alt_force_deg_le`, `step1_perf_core_props`, `step1_stab_of_perf_eq_le`:
   giant-quotient core, normalizer, and degree bounds (`Core_H(K₁) = ker φ`, `Stab ≤ K₁`,
   `m ≤ |pts|`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators SimpleQuotients Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open scoped commutatorElement

/-! ## 1. Symmetrization with Normal-Core Sandwich `M₁ ≤ Stab_A(z) ≤ K` -/

section SymmetrizeNormStab

private lemma isLeftTransversal_inv_mem_head {n : ℕ} {A K : Subgroup (Perm (Fin n))}
    (_hKA : K ≤ A) {ts : List (Perm (Fin n))} (htr : IsLeftTransversal A K ts)
    (hhead : ts.head? = some 1) :
    1 ∈ ts ∧ ∀ g ∈ ts.tail, g ∈ A ∧ g ∉ K := by
  have h1_mem : (1 : Perm (Fin n)) ∈ ts := by
    cases ts with
    | nil => simp at hhead
    | cons x tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead; exact List.mem_cons_self
  refine ⟨h1_mem, fun g hg => ?_⟩
  cases ts with
  | nil => simp at hhead
  | cons x tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.tail_cons] at hg
    have hg_ts : g ∈ (1 : Perm (Fin n)) :: tl := List.mem_cons_of_mem _ hg
    have hgA : g ∈ A := htr.1 g hg_ts
    refine ⟨hgA, fun hgK => ?_⟩
    have hdiff : (1 : Perm (Fin n))⁻¹ * g ∈ K := by simpa using hgK
    have heq := htr.2.2.1 1 h1_mem g hg_ts hdiff
    have hnd : ¬ (1 : Perm (Fin n)) ∈ tl := (List.nodup_cons.1 htr.2.1).1
    rw [← heq] at hg
    exact hnd hg

private lemma natDegree_prod_X_sub_C_le : ∀ (l : List ℂ),
    ((l.map fun u => X - C u).prod).natDegree ≤ l.length
  | [] => by simp
  | u :: tl => by
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hx : (X - C u : ℂ[X]).natDegree ≤ 1 := by simp
    have ih := natDegree_prod_X_sub_C_le tl
    exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma eval_list_prod_X_sub_C (l : List ℂ) (x : ℂ) :
    ((l.map fun u => X - C u).prod).eval x = (l.map fun u => x - u).prod := by
  induction l with
  | nil => simp
  | cons u tl ih =>
    simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih]

private lemma list_prod_map_bijective {α β : Type*} [CommMonoid β]
    (l : List α) (f g : α → β) (φ : Fin l.length → Fin l.length)
    (hbij : Function.Bijective φ) (hfg : ∀ i : Fin l.length, f l[i] = g l[φ i]) :
    (l.map f).prod = (l.map g).prod := by
  have hl : l = List.ofFn (fun i : Fin l.length => l[i]) := (List.ofFn_getElem).symm
  conv_lhs => rw [hl, List.map_ofFn, List.prod_ofFn]
  conv_rhs => rw [hl, List.map_ofFn, List.prod_ofFn]
  exact Fintype.prod_bijective φ hbij _ _ fun i => hfg i

private lemma bitLen_natCast_mono {a b : ℕ} (h : a ≤ b) :
    bitLen (a : ℤ) ≤ bitLen (b : ℤ) := by
  unfold bitLen
  rw [Int.natAbs_natCast, Int.natAbs_natCast]
  have hb : Nat.size a ≤ Nat.size b :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.size_le.1 (le_refl (Nat.size b))))
  omega

private lemma prodShift_rel_gal_orbit_bound {f : ℤ[X]} (ℓ : Labelling f)
    {K : Subgroup (Perm (Fin f.natDegree))} {M : ℕ} (_hKGal : K ≤ GalLab f ℓ)
    (hIdx : K.relIndex (GalLab f ℓ) ≤ M + 1)
    (z : SLP f.natDegree) (hK_fix : ∀ k ∈ K, slpVal ℓ (z.relabel (⇑k)) = slpVal ℓ z)
    (pairs : List (Perm (Fin f.natDegree) × Perm (Fin f.natDegree)))
    (hpairs : ∀ p ∈ pairs, p.1 ∈ GalLab f ℓ ∧ p.2 ∈ GalLab f ℓ) :
    ∃ Eset : Finset ℂ,
      Eset.card ≤ M + 1 ∧
      (∀ e ∈ Eset, ∃ π : Perm (Fin f.natDegree), e = slpVal ℓ (z.relabel (⇑π))) ∧
      (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin f.natDegree),
        e = slpVal ℓ (z.relabel (⇑σ)) → slpVal ℓ (z.relabel (⇑(π * σ))) ∈ Eset) ∧
      (∀ p ∈ pairs, slpVal ℓ (z.relabel (⇑p.1)) ∈ Eset ∧ slpVal ℓ (z.relabel (⇑p.2)) ∈ Eset) := by
  classical
  let galFin : Finset (Perm (Fin f.natDegree)) :=
    Finset.univ.filter fun π : Perm (Fin f.natDegree) => π ∈ GalLab f ℓ
  let Eset : Finset ℂ := galFin.image fun π : Perm (Fin f.natDegree) => slpVal ℓ (z.relabel (⇑π))
  have hcoset : ∀ π ∈ GalLab f ℓ, ∀ k ∈ K,
      slpVal ℓ (z.relabel (⇑(π * k))) = slpVal ℓ (z.relabel (⇑π)) := by
    intro π hπ k hk
    rw [← slp_relabel_comp]
    exact slpVal_relabel_eq_of_mem_galLab hπ (hK_fix k hk)
  let Q := GalLab f ℓ ⧸ K.subgroupOf (GalLab f ℓ)
  let valQ : Q → ℂ := Quotient.lift (fun g : GalLab f ℓ => slpVal ℓ (z.relabel (⇑g.1))) fun a b hab => by
    change (QuotientGroup.leftRel (K.subgroupOf (GalLab f ℓ))) a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    have hk : a.1⁻¹ * b.1 ∈ K := hab
    have hEq : b.1 = a.1 * (a.1⁻¹ * b.1) := by group
    change slpVal ℓ (z.relabel (⇑a.1)) = slpVal ℓ (z.relabel (⇑b.1))
    rw [hEq]
    exact (hcoset a.1 a.2 (a.1⁻¹ * b.1) hk).symm
  have hsub_img : Eset ⊆ Finset.univ.image valQ := by
    intro e he
    rcases Finset.mem_image.1 he with ⟨(π : Perm (Fin f.natDegree)), hπ, rfl⟩
    have hπG : π ∈ GalLab f ℓ := (Finset.mem_filter.1 hπ).2
    refine Finset.mem_image.2 ⟨QuotientGroup.mk ⟨π, hπG⟩, Finset.mem_univ _, rfl⟩
  have hcard : Eset.card ≤ M + 1 := by
    calc Eset.card ≤ (Finset.univ.image valQ).card := Finset.card_le_card hsub_img
      _ ≤ (Finset.univ : Finset Q).card := Finset.card_image_le
      _ = Nat.card Q := (Nat.card_eq_fintype_card).symm
      _ = K.relIndex (GalLab f ℓ) := rfl
      _ ≤ M + 1 := hIdx
  refine ⟨Eset, hcard, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.1 he with ⟨(π : Perm (Fin f.natDegree)), _, rfl⟩
    exact ⟨π, rfl⟩
  · intro π hπ e he σ hσ
    rcases Finset.mem_image.1 he with ⟨(σ₀ : Perm (Fin f.natDegree)), hσ₀, he_eq⟩
    have hσ₀G : σ₀ ∈ GalLab f ℓ := (Finset.mem_filter.1 hσ₀).2
    have hstep : slpVal ℓ (z.relabel (⇑(π * σ))) = slpVal ℓ (z.relabel (⇑(π * σ₀))) := by
      rw [← slp_relabel_comp, ← slp_relabel_comp]
      exact slpVal_relabel_eq_of_mem_galLab hπ (hσ.symm.trans he_eq.symm)
    rw [hstep]
    exact Finset.mem_image.2 ⟨π * σ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (GalLab f ℓ).mul_mem hπ hσ₀G⟩, rfl⟩
  · intro p hp
    have h1 := hpairs p hp
    refine ⟨Finset.mem_image.2 ⟨p.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1⟩, rfl⟩,
      Finset.mem_image.2 ⟨p.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.2⟩, rfl⟩⟩

theorem symmetrizeSLPP_normStab_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {A K M₁ : Subgroup (Perm (Fin f.natDegree))}
    (hAGal : A ≤ GalLab f ℓ) (hKA : K ≤ A) (_hM₁K : M₁ ≤ K)
    {M : ℕ} (hIdx : K.relIndex (GalLab f ℓ) ≤ M + 1)
    {ts_KM ts_AK : List (Perm (Fin f.natDegree))}
    (htr_KM : IsLeftTransversal K M₁ ts_KM)
    (htr_AK : IsLeftTransversal A K ts_AK)
    (hhead_AK : ts_AK.head? = some 1)
    {z : SLP f.natDegree} (hzW : z.WellFormed)
    (hM₁_fix : ∀ w ∈ M₁, slpVal ℓ (z.relabel (⇑w)) = slpVal ℓ z)
    (hStab_le : ∀ g ∈ A, slpVal ℓ (z.relabel (⇑g)) = slpVal ℓ z → g ∈ K) :
    let w := (symmetrizeSLPP f a M z ts_KM ts_AK).run O
    w.WellFormed ∧
    w.gates.length = 2 + ts_KM.length * (z.gates.length + 2) ∧
    w.deg ≤ 1 + ts_KM.length * (max z.deg 1 + 1) ∧
    (∀ {B : ℕ}, 2 ≤ B → bitLen ((ts_KM.length * ts_AK.tail.length : ℕ) : ℤ) ≤ B →
      z.ConstBitsLe B → w.ConstBitsLe B) ∧
    (∀ g ∈ A, slpVal ℓ (w.relabel (⇑g)) = slpVal ℓ w ↔ g ∈ K) := by
  classical
  have ⟨h1_AK, htail_AK⟩ := isLeftTransversal_inv_mem_head hKA htr_AK hhead_AK
  set zs := ts_KM.map fun (c : Perm (Fin f.natDegree)) => z.relabel (⇑c)
  have hzsW : ∀ u ∈ zs, u.WellFormed := fun u hu => by
    rcases List.mem_map.1 hu with ⟨c, _, rfl⟩
    exact slp_wellFormed_relabel hzW c
  have hrel_eval : ∀ (t : ℤ) (g : Perm (Fin f.natDegree)),
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel (⇑g)) =
        (ts_KM.map fun c : Perm (Fin f.natDegree) =>
          (t : ℂ) - slpVal ℓ (z.relabel (⇑(g * c)))).prod := by
    intro t g
    have hsp := (prodShiftSLP_spec f.natDegree t zs hzsW).2.1 (fun i => (ℓ (g i) : ℂ))
    change ((prodShiftSLP f.natDegree t zs).relabel (⇑g)).eval (fun i => (ℓ i : ℂ)) = _
    rw [SLP.eval_relabel]
    change (prodShiftSLP f.natDegree t zs).eval (fun i => (ℓ (g i) : ℂ)) = _
    rw [hsp]
    dsimp only [zs]
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun c _ => by
      dsimp only [Function.comp_apply]
      have hc : (z.relabel (⇑c)).eval (fun i => (ℓ (g i) : ℂ)) =
          slpVal ℓ (z.relabel (⇑(g * c))) := by
        have hr : slpVal ℓ ((z.relabel (⇑c)).relabel (⇑g)) =
            (z.relabel (⇑c)).eval (fun i => (ℓ (g i) : ℂ)) := by
          change ((z.relabel (⇑c)).relabel (⇑g)).eval (fun i => (ℓ i : ℂ)) = _
          rw [SLP.eval_relabel]; rfl
        rw [← hr, slp_relabel_comp]
      rw [hc]
  have hK_fix_prod : ∀ (t : ℤ) {k : Perm (Fin f.natDegree)}, k ∈ K →
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel (⇑k)) =
        slpVal ℓ (prodShiftSLP f.natDegree t zs) := by
    intro t k hk
    rw [hrel_eval t k]
    have h1 : slpVal ℓ (prodShiftSLP f.natDegree t zs) =
        (ts_KM.map fun c : Perm (Fin f.natDegree) =>
          (t : ℂ) - slpVal ℓ (z.relabel (⇑c))).prod := by
      have hsp := (prodShiftSLP_spec f.natDegree t zs hzsW).2.1 (fun i => (ℓ i : ℂ))
      change (prodShiftSLP f.natDegree t zs).eval (fun i => (ℓ i : ℂ)) = _
      rw [hsp]
      dsimp only [zs]
      rw [List.map_map]
      congr 1
    rw [h1]
    have hmap_ex : ∀ i : Fin ts_KM.length,
        ∃ j : Fin ts_KM.length, (ts_KM[j] : Perm (Fin f.natDegree))⁻¹ * (k * ts_KM[i]) ∈ M₁ := by
      intro i
      obtain ⟨c', hc', hc'_mem⟩ := htr_KM.2.2.2 (k * ts_KM[i])
        (K.mul_mem hk (htr_KM.1 _ (List.getElem_mem _)))
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc'
      exact ⟨⟨j, hj⟩, hc'_mem⟩
    let φ : Fin ts_KM.length → Fin ts_KM.length := fun i => Classical.choose (hmap_ex i)
    have hφ_mem : ∀ i : Fin ts_KM.length, ts_KM[φ i]⁻¹ * (k * ts_KM[i]) ∈ M₁ :=
      fun i => Classical.choose_spec (hmap_ex i)
    have hφ_inj : Function.Injective φ := by
      intro i₁ i₂ hEq
      have h1' : ts_KM[φ i₂]⁻¹ * (k * ts_KM[i₁]) ∈ M₁ := by
        have := hφ_mem i₁
        simpa [hEq] using this
      have h2' := hφ_mem i₂
      have hdiff : ts_KM[i₁]⁻¹ * ts_KM[i₂] ∈ M₁ := by
        have hcalc : ts_KM[i₁]⁻¹ * ts_KM[i₂] =
            (ts_KM[φ i₂]⁻¹ * (k * ts_KM[i₁]))⁻¹ * (ts_KM[φ i₂]⁻¹ * (k * ts_KM[i₂])) := by
          group
        rw [hcalc]
        exact M₁.mul_mem (M₁.inv_mem h1') h2'
      have hval_eq := htr_KM.2.2.1 ts_KM[i₁] (List.getElem_mem _) ts_KM[i₂] (List.getElem_mem _) hdiff
      exact Fin.ext (htr_KM.2.1.getElem_inj_iff.1 hval_eq)
    have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, rfl⟩
    refine list_prod_map_bijective ts_KM _ _ φ hφ_bij fun i => ?_
    let w_rem := ts_KM[φ i]⁻¹ * (k * ts_KM[i])
    have hsplit : k * ts_KM[i] = ts_KM[φ i] * w_rem := by dsimp only [w_rem]; group
    have hkc : slpVal ℓ (z.relabel (⇑(k * ts_KM[i]))) = slpVal ℓ (z.relabel (⇑ts_KM[φ i])) := by
      conv_lhs => rw [hsplit, ← slp_relabel_comp]
      exact slpVal_relabel_eq_of_mem_galLab (hAGal (hKA (htr_KM.1 _ (List.getElem_mem _))))
        (hM₁_fix w_rem (hφ_mem i))
    rw [hkc]
  have hex : ∃ t : ℕ, t ≤ ts_KM.length * ts_AK.tail.length ∧
      (sepFromOneP f a M (prodShiftSLP f.natDegree (t : ℤ) zs) ts_AK.tail).run O = true := by
    let vals1 : List ℂ := ts_KM.map fun c : Perm (Fin f.natDegree) => slpVal ℓ (z.relabel (⇑c))
    let p1 : ℂ[X] := (vals1.map fun u => X - C u).prod
    let valsg : Perm (Fin f.natDegree) → List ℂ := fun g =>
      ts_KM.map fun c : Perm (Fin f.natDegree) => slpVal ℓ (z.relabel (⇑(g * c)))
    let pg : Perm (Fin f.natDegree) → ℂ[X] := fun g => ((valsg g).map fun u => X - C u).prod
    have hdeg_p1 : p1.natDegree ≤ ts_KM.length := by
      have hlen : vals1.length = ts_KM.length := by simp [vals1]
      rw [← hlen]
      exact natDegree_prod_X_sub_C_le vals1
    have hdeg_pg : ∀ g, (pg g).natDegree ≤ ts_KM.length := fun g => by
      have hlen : (valsg g).length = ts_KM.length := by simp [valsg]
      rw [← hlen]
      exact natDegree_prod_X_sub_C_le (valsg g)
    have hne_diff : ∀ g ∈ ts_AK.tail, p1 - pg g ≠ 0 := by
      intro g hg hzero
      have hEq : p1 = pg g := sub_eq_zero.1 hzero
      obtain ⟨c₀, hc₀_mem, hc₀_M₁⟩ := htr_KM.2.2.2 1 K.one_mem
      have hc₀_in_M₁ : c₀ ∈ M₁ := by
        have hc₀_inv : c₀⁻¹ ∈ M₁ := by simpa using hc₀_M₁
        simpa using M₁.inv_mem hc₀_inv
      have hv₀ : slpVal ℓ (z.relabel (⇑c₀)) = slpVal ℓ z := hM₁_fix c₀ hc₀_in_M₁
      have hp1_zero : p1.eval (slpVal ℓ z) = 0 := by
        have hu_mem : slpVal ℓ z ∈ vals1 := List.mem_map.2 ⟨c₀, hc₀_mem, hv₀⟩
        have hdvd : (X - C (slpVal ℓ z) : ℂ[X]) ∣ p1 :=
          List.dvd_prod (List.mem_map.2 ⟨slpVal ℓ z, hu_mem, rfl⟩)
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_mul]
      have hpg_zero : (pg g).eval (slpVal ℓ z) = 0 := by rw [← hEq, hp1_zero]
      rw [eval_list_prod_X_sub_C, List.prod_eq_zero_iff] at hpg_zero
      obtain ⟨u, hu_mem, hu_eq⟩ := List.mem_map.1 hpg_zero
      obtain ⟨c, hc_mem, rfl⟩ := List.mem_map.1 hu_mem
      have hval_eq : slpVal ℓ (z.relabel (⇑(g * c))) = slpVal ℓ z := (sub_eq_zero.1 hu_eq).symm
      have hgA : g ∈ A := (htail_AK g hg).1
      have hgK : g * c ∈ K := hStab_le (g * c) (A.mul_mem hgA (hKA (htr_KM.1 c hc_mem))) hval_eq
      have hg_in_K : g ∈ K := by
        have : g = (g * c) * c⁻¹ := by group
        rw [this]
        exact K.mul_mem hgK (K.inv_mem (htr_KM.1 c hc_mem))
      exact (htail_AK g hg).2 hg_in_K
    let diffs : List ℂ[X] := ts_AK.tail.map fun g => p1 - pg g
    obtain ⟨t, ht_le, ht_ne⟩ := exists_nat_eval_ne_zero diffs fun q hq => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
      exact hne_diff g hg
    have hsum_le : (diffs.map Polynomial.natDegree).sum ≤ ts_KM.length * ts_AK.tail.length := by
      have hle_each : ∀ q ∈ diffs, q.natDegree ≤ ts_KM.length := fun q hq => by
        obtain ⟨g, _, rfl⟩ := List.mem_map.1 hq
        exact (Polynomial.natDegree_sub_le p1 (pg g)).trans (max_le hdeg_p1 (hdeg_pg g))
      have hsum_aux : ∀ (ds : List ℂ[X]), (∀ q ∈ ds, q.natDegree ≤ ts_KM.length) →
          (ds.map Polynomial.natDegree).sum ≤ ds.length * ts_KM.length := by
        intro ds
        induction ds with
        | nil => intro _; simp
        | cons q tl ih =>
          intro hds
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := hds q List.mem_cons_self
          have h2 := ih fun w hw => hds w (List.mem_cons_of_mem _ hw)
          omega
      refine (hsum_aux diffs hle_each).trans ?_
      simp only [diffs, List.length_map, mul_comm ts_AK.tail.length ts_KM.length, le_refl]
    refine ⟨t, ht_le.trans hsum_le, ?_⟩
    set E := prodShiftSLP f.natDegree (t : ℤ) zs
    have hsep_ok : (sepPairsRelabelP f a M E (ts_AK.tail.map fun g => (1, g))).run O = true := by
      have horb := prodShift_rel_gal_orbit_bound ℓ (hKA.trans hAGal) hIdx E
        (fun k hk => hK_fix_prod (t : ℤ) hk) (ts_AK.tail.map fun g => (1, g)) fun p hp => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
          exact ⟨(GalLab f ℓ).one_mem, hAGal (htail_AK g hg).1⟩
      rw [sepPairsRelabelP_spec hO hg horb]
      intro p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      rw [slp_relabel_one, hrel_eval (t : ℤ) g]
      have h1_eval : slpVal ℓ E = p1.eval (t : ℂ) := by
        have hsp := (prodShiftSLP_spec f.natDegree (t : ℤ) zs hzsW).2.1 (fun i => (ℓ i : ℂ))
        change E.eval (fun i => (ℓ i : ℂ)) = _
        rw [hsp]
        dsimp only [p1, vals1, zs]
        rw [eval_list_prod_X_sub_C, List.map_map, List.map_map]
        rfl
      have hg_eval : (ts_KM.map fun c : Perm (Fin f.natDegree) =>
          ((t : ℤ) : ℂ) - slpVal ℓ (z.relabel (⇑(g * c)))).prod =
          (pg g).eval (t : ℂ) := by
        dsimp only [pg, valsg]
        rw [eval_list_prod_X_sub_C, List.map_map]
        rfl
      rw [h1_eval, hg_eval]
      have hne := ht_ne (p1 - pg g) (List.mem_map.2 ⟨g, hg, rfl⟩)
      rw [Polynomial.eval_sub] at hne
      exact fun h => hne (sub_eq_zero.2 h)
    simpa [sepFromOneP] using hsep_ok
  have hfind := findSepIntP_spec O 0 (ts_KM.length * ts_AK.tail.length)
    (fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail)
    (by simpa using hex)
  set t0 := (findSepIntP 0 (ts_KM.length * ts_AK.tail.length)
    fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_AK.tail).run O
  have ht0_lo : (0 : ℤ) ≤ t0 := by simpa using hfind.1
  have ht0_hi : t0 ≤ ((ts_KM.length * ts_AK.tail.length : ℕ) : ℤ) := by simpa using hfind.2.1
  have ht0_test : (sepFromOneP f a M (prodShiftSLP f.natDegree t0 zs) ts_AK.tail).run O = true :=
    hfind.2.2
  have hw_eq : (symmetrizeSLPP f a M z ts_KM ts_AK).run O = prodShiftSLP f.natDegree t0 zs := by
    simp [symmetrizeSLPP, t0, zs]
  set w := prodShiftSLP f.natDegree t0 zs
  have hsp := prodShiftSLP_spec.{0} f.natDegree t0 zs hzsW
  have hwf : w.WellFormed := hsp.1
  have hlen : w.gates.length = 2 + ts_KM.length * (z.gates.length + 2) := by
    rw [hsp.2.2.1]
    have hmap : zs.map (fun u => u.gates.length + 2) = List.replicate ts_KM.length (z.gates.length + 2) := by
      apply List.ext_getElem (by simp [zs])
      intro i _ _; simp [zs, SLP.relabel]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hdeg : w.deg ≤ 1 + ts_KM.length * (max z.deg 1 + 1) := by
    refine hsp.2.2.2.1.trans ?_
    have hmap : zs.map (fun u => max u.deg 1 + 1) = List.replicate ts_KM.length (max z.deg 1 + 1) := by
      apply List.ext_getElem (by simp [zs])
      intro i _ _; simp [zs, slp_deg_relabel]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hbits : ∀ {B : ℕ}, 2 ≤ B → bitLen ((ts_KM.length * ts_AK.tail.length : ℕ) : ℤ) ≤ B →
      z.ConstBitsLe B → w.ConstBitsLe B := by
    intro B hB2 hB_prod hzB
    have ht0_nat : ∃ n0 : ℕ, (n0 : ℤ) = t0 ∧ n0 ≤ ts_KM.length * ts_AK.tail.length := by
      refine ⟨t0.toNat, Int.toNat_of_nonneg ht0_lo, ?_⟩
      omega
    obtain ⟨n0, hn0_eq, hn0_le⟩ := ht0_nat
    have ht0_bit : bitLen t0 ≤ B := by
      rw [← hn0_eq]
      exact (bitLen_natCast_mono hn0_le).trans hB_prod
    refine prodShiftSLP_constBitsLe ht0_bit hB2 zs fun u hu => ?_
    rcases List.mem_map.1 hu with ⟨c, _, rfl⟩
    exact (SLP.constBitsLe_relabel c B).2 hzB
  have htail_sep : ∀ g ∈ ts_AK.tail, slpVal ℓ (w.relabel (⇑g)) ≠ slpVal ℓ w := by
    have horb := prodShift_rel_gal_orbit_bound ℓ (hKA.trans hAGal) hIdx w
      (fun k hk => hK_fix_prod t0 hk) (ts_AK.tail.map fun g => (1, g)) fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hAGal (htail_AK g hg).1⟩
    simp only [sepFromOneP] at ht0_test
    rw [sepPairsRelabelP_spec hO hg horb] at ht0_test
    intro g hg
    have hne := ht0_test (1, g) (List.mem_map.2 ⟨g, hg, rfl⟩)
    rw [slp_relabel_one] at hne
    exact hne.symm
  have hstab : ∀ g ∈ A, slpVal ℓ (w.relabel (⇑g)) = slpVal ℓ w ↔ g ∈ K := by
    intro g hgA
    constructor
    · intro hfix
      obtain ⟨q, hq_mem, hq_K⟩ := htr_AK.2.2.2 g hgA
      have hsplit : g = q * (q⁻¹ * g) := by group
      have hq_fix : slpVal ℓ (w.relabel (⇑q)) = slpVal ℓ w := by
        have hk_fix := hK_fix_prod t0 hq_K
        have hrel := slpVal_relabel_eq_of_mem_galLab (hAGal (htr_AK.1 q hq_mem)) hk_fix
        rw [slp_relabel_comp, ← hsplit] at hrel
        exact hrel.symm.trans hfix
      have hq_eq1 : q = 1 := by
        cases ts_AK with
        | nil => cases h1_AK
        | cons x tl =>
          simp only [List.head?_cons, Option.some.injEq] at hhead_AK
          subst hhead_AK
          rcases List.mem_cons.1 hq_mem with rfl | hq_tl
          · rfl
          · exact absurd hq_fix (htail_sep q hq_tl)
      subst hq_eq1
      simpa using hq_K
    · intro hgK
      exact hK_fix_prod t0 hgK
  rw [hw_eq]
  exact ⟨hwf, hlen, hdeg, hbits, hstab⟩

end SymmetrizeNormStab

/-! ## 2. Giant-Quotient Core, Normalizer, Degree & Step-1 Algebra -/

section GiantQuotAlgebra

theorem fixKer_star_eq_iInf_stab {n : ℕ} (S : List (Fin n)) :
    (⨅ b ∈ S, MulAction.stabilizer (Perm (Fin n)) b) = fixKer (.star S) := by
  ext g
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  exact ⟨fun hg x hx => by rw [RootTree.leaves_star] at hx; exact hg x hx,
    fun hg x hx => hg x (by rw [RootTree.leaves_star]; exact hx)⟩

private lemma trivial_centralizer_of_alt {m : ℕ} (hm : 5 ≤ m) (x : Perm (Fin m))
    (hcomm : ∀ σ ∈ alternatingGroup (Fin m), σ * x = x * σ) : x = 1 := by
  classical
  ext i
  rw [Perm.one_apply]
  by_contra hne
  have hne' : i ≠ x i := fun h => hne (congrArg Fin.val h.symm)
  let bad : Finset (Fin m) := {i, x i}
  have hcard_bad : bad.card ≤ 2 := Finset.card_le_two
  have hcard_compl : 3 ≤ (badᶜ : Finset (Fin m)).card := by
    have hu := Finset.card_compl bad
    rw [Fintype.card_fin] at hu
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.1 (by omega : 0 < (badᶜ : Finset (Fin m)).card)
  have hcard_compl2 : 2 ≤ ((badᶜ.erase u) : Finset (Fin m)).card := by
    have := Finset.card_erase_of_mem hu
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < (badᶜ.erase u).card)
  have hu_not : u ∉ bad := Finset.mem_compl.1 hu
  have hv_er := Finset.mem_erase.1 hv
  have hv_ne_u : v ≠ u := hv_er.1
  have hv_not : v ∉ bad := Finset.mem_compl.1 hv_er.2
  have hui : u ≠ i := fun h => hu_not (Finset.mem_insert.2 (Or.inl h))
  have hux : u ≠ x i := fun h => hu_not (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
  have hvi : v ≠ i := fun h => hv_not (Finset.mem_insert.2 (Or.inl h))
  have hvx : v ≠ x i := fun h => hv_not (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
  let σ : Perm (Fin m) := Equiv.swap u v * Equiv.swap (x i) u
  have hσ_alt : σ ∈ alternatingGroup (Fin m) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hv_ne_u.symm,
      Perm.sign_swap hux.symm]
    decide
  have hσi : σ i = i := by
    dsimp only [σ]; rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne' hui.symm,
      Equiv.swap_apply_of_ne_of_ne hui.symm hvi.symm]
  have hσxi : σ (x i) = v := by
    dsimp only [σ]; rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_left]
  have hEq := congrArg (fun p : Perm (Fin m) => p i) (hcomm σ hσ_alt)
  simp only [Perm.mul_apply, hσi, hσxi] at hEq
  exact hvx hEq

private lemma restrictPerm_mem_iInf_iff {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    (g : Perm (Fin n)) (hg_inv : ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts) :
    restrictPerm pts g = 1 ↔ ∀ x ∈ pts, g x = x := by
  constructor
  · intro h1 x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have hget := restrictPerm_apply hnd hg_inv ⟨i, hi⟩
    have hpts_eq : pts[(restrictPerm pts g ⟨i, hi⟩).1] = pts[i] := by
      congr 1; simp [h1]
    exact hget.symm.trans hpts_eq
  · intro hfix
    ext i
    rw [Perm.one_apply]
    have hget := restrictPerm_apply hnd hg_inv i
    have hfix_i : g pts[i.1] = pts[i.1] := hfix pts[i.1] (List.getElem_mem _)
    have hget' : pts[(restrictPerm pts g i).1] = pts[i.1] := hget.trans hfix_i
    have hinj := List.nodup_iff_injective_getElem.1 hnd
    have heq : (⟨(restrictPerm pts g i).1, (restrictPerm pts g i).2⟩ : Fin pts.length) = i :=
      hinj hget'
    exact congrArg Fin.val heq

private lemma restrictPermHom_ker {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    (H : Subgroup (Perm (Fin n))) (hH : ∀ g ∈ H, ∀ x ∈ pts, g x ∈ pts) :
    (restrictPermHom pts hnd H hH).ker = (H ⊓ fixKer (.star pts)).subgroupOf H := by
  ext ⟨g, hg⟩
  have hg_inv : ∀ x ∈ pts, g x ∈ pts ∧ g⁻¹ x ∈ pts :=
    fun x hx => ⟨hH g hg x hx, hH g⁻¹ (H.inv_mem hg) x hx⟩
  change restrictPerm pts g = 1 ↔ g ∈ H ∧ g ∈ fixKer (.star pts)
  rw [restrictPerm_mem_iInf_iff hnd g hg_inv]
  constructor
  · intro h
    refine ⟨hg, fun x hx => ?_⟩
    rw [RootTree.leaves_star] at hx
    exact h x hx
  · intro ⟨_, h⟩ x hx
    exact h x (by rw [RootTree.leaves_star]; exact hx)

private lemma alt_subgroupOf_index_le_two {m : ℕ} (Q : Subgroup (Perm (Fin m))) :
    ((alternatingGroup (Fin m)).subgroupOf Q).index ≤ 2 := by
  let sgn : Q →* ℤˣ := Equiv.Perm.sign.comp Q.subtype
  have hker : sgn.ker = (alternatingGroup (Fin m)).subgroupOf Q := by
    ext ⟨q, hq⟩
    simp only [sgn, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_subgroupOf, Equiv.Perm.mem_alternatingGroup]
  rw [← hker]
  have hcard : sgn.ker.index = Nat.card sgn.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange sgn).toEquiv
  rw [hcard]
  calc Nat.card sgn.range ≤ Nat.card (ℤˣ) := Subgroup.card_le_card_group sgn.range
    _ = 2 := by rw [Nat.card_eq_fintype_card]; decide

private lemma giant_quot_not_alt_le_sub {m : ℕ} (hm : 5 ≤ m) (Q : Subgroup (Perm (Fin m)))
    (Q₁ : Subgroup Q) (hQ₁_idx : Q₁.index = m) :
    ¬ alternatingGroup (Fin m) ≤ Q₁.map Q.subtype := by
  intro hle
  have hsub : (alternatingGroup (Fin m)).subgroupOf Q ≤ Q₁ := by
    intro q hq
    obtain ⟨x, hx, hxq⟩ := hle hq
    have : x = q := Subtype.ext hxq
    rwa [← this]
  have hdvd : Q₁.index ∣ ((alternatingGroup (Fin m)).subgroupOf Q).index :=
    Subgroup.index_dvd_of_le hsub
  have hle2 := alt_subgroupOf_index_le_two Q
  have hpos : 0 < ((alternatingGroup (Fin m)).subgroupOf Q).index := Subgroup.index_pos
  have hle_div := Nat.le_of_dvd hpos hdvd
  omega

private lemma card_alt_gt_self {m : ℕ} (hm : 5 ≤ m) :
    m < Nat.card (alternatingGroup (Fin m)) := by
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have h2 := two_mul_nat_card_alternatingGroup (α := Fin m)
  have hP : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rw [hP] at h2
  have hm1 : 4 ≤ m - 1 := by omega
  have hfac4 : 24 ≤ (m - 1).factorial := by
    calc 24 = Nat.factorial 4 := by decide
      _ ≤ (m - 1).factorial := Nat.factorial_le hm1
  have hmul : m * 24 ≤ m.factorial := by
    have hmeq : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hmeq, Nat.factorial_succ, ← hmeq]
    exact Nat.mul_le_mul_left m hfac4
  omega

private lemma quotient_index_eq_of_surj_ker_le {H Q : Type*} [Group H] [Group Q] [Finite H]
    (ψ : H →* Q) (hψ : Function.Surjective ψ) (Q₁ : Subgroup Q) :
    (Q₁.comap ψ).index = Q₁.index := by
  let f : H ⧸ Q₁.comap ψ → Q ⧸ Q₁ :=
    Quotient.lift (fun h : H => QuotientGroup.mk (ψ h)) fun a b hab => by
      apply Quotient.sound'
      change (QuotientGroup.leftRel (Q₁.comap ψ)) a b at hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.leftRel_apply]
      change ψ (a⁻¹ * b) ∈ Q₁ at hab
      rwa [map_mul, map_inv] at hab
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ a =>
      induction q₂ using Quotient.inductionOn' with | _ b =>
      dsimp only [f] at h
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change ψ (a⁻¹ * b) ∈ Q₁
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.1 h
    · induction q using Quotient.inductionOn' with | _ y =>
      obtain ⟨h, rfl⟩ := hψ y
      exact ⟨QuotientGroup.mk h, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hbij)

private lemma map_derivedSeries_of_surj {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Surjective f) (j : ℕ) :
    (Subgroup.derivedSeries G₁ j).map f = Subgroup.derivedSeries G₂ j := by
  induction j with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact hf y
  | succ j ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

private lemma alt_le_derivedSeries_of_le {m : ℕ} (hm : 5 ≤ m)
    {Q : Subgroup (Perm (Fin m))} (hAlt : alternatingGroup (Fin m) ≤ Q) (j : ℕ) :
    (alternatingGroup (Fin m)).subgroupOf Q ≤ Subgroup.derivedSeries Q j := by
  induction j with
  | zero => rw [Subgroup.derivedSeries_zero]; exact le_top
  | succ j ih =>
    rw [Subgroup.derivedSeries_succ]
    have hcomm_top : ⁅(⊤ : Subgroup (alternatingGroup (Fin m))),
        (⊤ : Subgroup (alternatingGroup (Fin m)))⁆ = ⊤ :=
      commutator_alternatingGroup_eq_top (by simpa [Fintype.card_fin] using hm)
    have hcomm : ⁅alternatingGroup (Fin m), alternatingGroup (Fin m)⁆ = alternatingGroup (Fin m) := by
      have hmap := Subgroup.map_commutator (⊤ : Subgroup (alternatingGroup (Fin m))) ⊤
        (alternatingGroup (Fin m)).subtype
      have htop_map : (⊤ : Subgroup (alternatingGroup (Fin m))).map (alternatingGroup (Fin m)).subtype =
          alternatingGroup (Fin m) := by
        ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.coe_subtype]
        exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      rw [hcomm_top, htop_map] at hmap
      exact hmap.symm
    have hcomm_sub : ⁅(alternatingGroup (Fin m)).subgroupOf Q,
        (alternatingGroup (Fin m)).subgroupOf Q⁆ = (alternatingGroup (Fin m)).subgroupOf Q := by
      apply le_antisymm
      · rw [Subgroup.commutator_le]; intro a ha b hb
        exact ((alternatingGroup (Fin m)).subgroupOf Q).mul_mem
          (((alternatingGroup (Fin m)).subgroupOf Q).mul_mem
            (((alternatingGroup (Fin m)).subgroupOf Q).mul_mem ha hb)
            (((alternatingGroup (Fin m)).subgroupOf Q).inv_mem ha))
          (((alternatingGroup (Fin m)).subgroupOf Q).inv_mem hb)
      · intro a ha
        have hmap := Subgroup.map_commutator
          ((alternatingGroup (Fin m)).subgroupOf Q) ((alternatingGroup (Fin m)).subgroupOf Q) Q.subtype
        have him : ((alternatingGroup (Fin m)).subgroupOf Q).map Q.subtype = alternatingGroup (Fin m) := by
          ext y; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          exact ⟨fun ⟨z, hz, hze⟩ => hze ▸ hz, fun hy => ⟨⟨y, hAlt hy⟩, hy, rfl⟩⟩
        rw [him, hcomm] at hmap
        have ha' : a.1 ∈ (Subgroup.map Q.subtype
            ⁅(alternatingGroup (Fin m)).subgroupOf Q,
              (alternatingGroup (Fin m)).subgroupOf Q⁆) := hmap.symm ▸ ha
        obtain ⟨z, hz, hza⟩ := ha'
        exact (Subtype.ext hza) ▸ hz
    intro x hx
    have hx' : x ∈ ⁅(alternatingGroup (Fin m)).subgroupOf Q,
        (alternatingGroup (Fin m)).subgroupOf Q⁆ := by rw [hcomm_sub]; exact hx
    exact Subgroup.commutator_mono ih ih hx'

theorem normal_le_ker_of_giant_quot {H : Type*} [Group H] [Finite H] {m : ℕ} (hm : 5 ≤ m)
    (φ : H →* Perm (Fin m)) (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (K₁ : Subgroup H) (hKerK₁ : φ.ker ≤ K₁) (hIdx : K₁.index = m) :
    (∀ N : Subgroup H, N.Normal → N ≤ K₁ → N ≤ φ.ker) ∧
    (¬ alternatingGroup (Fin m) ≤ K₁.map φ) := by
  let Q := φ.range
  let ψ : H →* Q := φ.rangeRestrict
  have hψ_surj : Function.Surjective ψ := φ.rangeRestrict_surjective
  have hψ_ker : ψ.ker = φ.ker := by
    ext x
    change (⟨φ x, x, rfl⟩ : Q) = 1 ↔ φ x = 1
    exact Subtype.ext_iff
  let Q₁ : Subgroup Q := K₁.map ψ
  have hK₁_eq : K₁ = Q₁.comap ψ := by
    apply le_antisymm
    · intro x hx; exact ⟨x, hx, rfl⟩
    · intro x ⟨k, hk, hkx⟩
      have hdiff : k⁻¹ * x ∈ ψ.ker := by
        change ψ (k⁻¹ * x) = 1
        rw [map_mul, map_inv, hkx, inv_mul_cancel]
      rw [hψ_ker] at hdiff
      have : x = k * (k⁻¹ * x) := by group
      rw [this]
      exact K₁.mul_mem hk (hKerK₁ hdiff)
  have hQ₁_idx : Q₁.index = m := by
    rw [← quotient_index_eq_of_surj_ker_le ψ hψ_surj Q₁, ← hK₁_eq]
    exact hIdx
  have hnot : ¬ alternatingGroup (Fin m) ≤ K₁.map φ := by
    have hmap : K₁.map φ = Q₁.map Q.subtype := by
      ext y
      change (∃ x ∈ K₁, φ x = y) ↔ ∃ q ∈ Q₁, q.1 = y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨ψ x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [hmap]
    exact giant_quot_not_alt_le_sub hm Q Q₁ hQ₁_idx
  refine ⟨fun N hN_norm hNK₁ => ?_, hnot⟩
  let N_Q : Subgroup Q := N.map ψ
  have hNQ_norm : N_Q.Normal := ⟨fun y hy q => by
    rcases hy with ⟨n, hn, rfl⟩
    obtain ⟨g, rfl⟩ := hψ_surj q
    exact ⟨g * n * g⁻¹, hN_norm.conj_mem n hn g, by simp [map_mul, map_inv]⟩⟩
  have hNQ_le : N_Q ≤ Q₁ := Subgroup.map_mono hNK₁
  let inclA : alternatingGroup (Fin m) →* Q :=
    { toFun := fun a => ⟨a.1, hAlt a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  let N_A : Subgroup (alternatingGroup (Fin m)) := N_Q.comap inclA
  have hNA_norm : N_A.Normal := ⟨fun a ha b => by
    change inclA (b * a * b⁻¹) ∈ N_Q
    rw [map_mul, map_mul, map_inv]
    exact hNQ_norm.conj_mem _ ha _⟩
  have hsimp := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
  rcases hsimp.eq_bot_or_eq_top_of_normal N_A with hbot | htop
  · have hcent : ∀ x ∈ N_Q, ∀ σ ∈ alternatingGroup (Fin m), σ * x.1 = x.1 * σ := by
      intro x hx σ hσ
      let b : alternatingGroup (Fin m) := ⟨σ, hσ⟩
      have hcomm_mem : inclA b * x * (inclA b)⁻¹ * x⁻¹ ∈ N_Q := by
        have hconj := hNQ_norm.conj_mem x hx (inclA b)
        exact N_Q.mul_mem hconj (N_Q.inv_mem hx)
      have hcomm_alt : σ * x.1 * σ⁻¹ * x.1⁻¹ ∈ alternatingGroup (Fin m) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_mul, map_inv, map_inv]
        have hσ0 : Equiv.Perm.sign σ = 1 := Equiv.Perm.mem_alternatingGroup.1 hσ
        rw [hσ0]; simp [mul_comm]
      have hcomm_in : (⟨σ * x.1 * σ⁻¹ * x.1⁻¹, hcomm_alt⟩ : alternatingGroup (Fin m)) ∈ N_A := by
        change ⟨σ * x.1 * σ⁻¹ * x.1⁻¹, hAlt hcomm_alt⟩ ∈ N_Q
        have hsub : (⟨σ * x.1 * σ⁻¹ * x.1⁻¹, hAlt hcomm_alt⟩ : Q) =
            inclA b * x * (inclA b)⁻¹ * x⁻¹ := by ext; rfl
        rw [hsub]; exact hcomm_mem
      rw [hbot, Subgroup.mem_bot] at hcomm_in
      have h1 : σ * x.1 * σ⁻¹ * x.1⁻¹ = 1 := congrArg Subtype.val hcomm_in
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
    intro n hn
    have hnx : ψ n ∈ N_Q := ⟨n, hn, rfl⟩
    have hx1 : (ψ n).1 = 1 := trivial_centralizer_of_alt hm _ (hcent (ψ n) hnx)
    exact hx1
  · exfalso
    have hAle : alternatingGroup (Fin m) ≤ K₁.map φ := by
      intro σ hσ
      have hmem : (⟨σ, hσ⟩ : alternatingGroup (Fin m)) ∈ N_A := by
        rw [htop]; exact Subgroup.mem_top _
      have hNQ_mem : (⟨σ, hAlt hσ⟩ : Q) ∈ N_Q := hmem
      obtain ⟨k, hk, hkq⟩ := hNQ_le hNQ_mem
      exact ⟨k, hk, congrArg Subtype.val hkq⟩
    exact hnot hAle

theorem normalizer_in_giantQuot_eq_sub {m : ℕ} (hm : 5 ≤ m)
    {Q : Subgroup (Perm (Fin m))} (hAlt : alternatingGroup (Fin m) ≤ Q)
    {Q_G Q₁ S : Subgroup Q} [hQG_norm : Q_G.Normal]
    (hAlt_QG : alternatingGroup (Fin m) ≤ Q_G.map Q.subtype)
    (hQ₁_idx : Q₁.index = m)
    (hSub : Q_G ⊓ Q₁ ≤ S) (hNormS : ((Q_G ⊓ Q₁).subgroupOf S).Normal) :
    S ≤ Q₁ := by
  let I : Subgroup Q := Q_G ⊓ Q₁
  let N_I : Subgroup Q :=
    { carrier := {q : Q | (∀ x ∈ I, q * x * q⁻¹ ∈ I) ∧ (∀ x ∈ I, q⁻¹ * x * q ∈ I)}
      one_mem' := ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
      mul_mem' := fun {a b} ha hb => ⟨fun x hx => by
        have h1 : a * (b * x * b⁻¹) * a⁻¹ ∈ I := ha.1 _ (hb.1 x hx)
        simpa [mul_assoc] using h1, fun x hx => by
        have h1 : b⁻¹ * (a⁻¹ * x * a) * b ∈ I := hb.2 _ (ha.2 x hx)
        simpa [mul_assoc] using h1⟩
      inv_mem' := fun {a} ha => ⟨fun x hx => by simpa using ha.2 x hx,
        fun x hx => by simpa using ha.1 x hx⟩ }
  have hQ₁_le : Q₁ ≤ N_I := fun q hq =>
    ⟨fun x hx => ⟨hQG_norm.conj_mem x hx.1 q, Q₁.mul_mem (Q₁.mul_mem hq hx.2) (Q₁.inv_mem hq)⟩,
     fun x hx => ⟨by simpa using hQG_norm.conj_mem x hx.1 q⁻¹,
      Q₁.mul_mem (Q₁.mul_mem (Q₁.inv_mem hq) hx.2) hq⟩⟩
  have hS_le : S ≤ N_I := fun s hs =>
    ⟨fun x hx => hNormS.conj_mem ⟨x, hSub hx⟩ hx ⟨s, hs⟩,
     fun x hx => by
       let sS : S := ⟨s, hs⟩
       let xS : S := ⟨x, hSub hx⟩
       have h1 : (sS⁻¹ * xS * (sS⁻¹)⁻¹).1 ∈ I := hNormS.conj_mem xS hx sS⁻¹
       change s⁻¹ * x * (s⁻¹)⁻¹ ∈ I at h1
       rwa [inv_inv] at h1⟩
  have hQ₁_max : ∀ K' : Subgroup Q, Q₁ ≤ K' → K' = Q₁ ∨ K' = ⊤ :=
    constructInv_sub_maximal_in_giantQuot hm Q.subtype (fun σ hσ => ⟨⟨σ, hAlt hσ⟩, rfl⟩)
      Q₁ (fun x hx => by
        have hx1 : x = 1 := Subtype.ext hx
        rw [hx1]; exact Q₁.one_mem) hQ₁_idx
  rcases hQ₁_max N_I hQ₁_le with hNI | hNI
  · exact hS_le.trans (le_of_eq hNI)
  · exfalso
    have hI_norm : I.Normal := ⟨fun x hx q => by
      have hqN : q ∈ N_I := by rw [hNI]; exact Subgroup.mem_top q
      exact hqN.1 x hx⟩
    let inclA : alternatingGroup (Fin m) →* Q :=
      { toFun := fun a => ⟨a.1, hAlt a.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    let I_A : Subgroup (alternatingGroup (Fin m)) := I.comap inclA
    have hIA_norm : I_A.Normal := ⟨fun a ha b => by
      change inclA (b * a * b⁻¹) ∈ I
      rw [map_mul, map_mul, map_inv]
      exact hI_norm.conj_mem _ ha _⟩
    have hsimp := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
    rcases hsimp.eq_bot_or_eq_top_of_normal I_A with hbot | htop
    · have hQ₁_inf : Q₁ ⊓ (alternatingGroup (Fin m)).subgroupOf Q = ⊥ := by
        rw [eq_bot_iff]
        intro x ⟨hxQ₁, hxA⟩
        have hxQG : x ∈ Q_G := by
          obtain ⟨y, hy, hyx⟩ := hAlt_QG hxA
          have : x = y := Subtype.ext hyx.symm
          rwa [this]
        have hxIA : (⟨x.1, hxA⟩ : alternatingGroup (Fin m)) ∈ I_A := ⟨hxQG, hxQ₁⟩
        rw [hbot, Subgroup.mem_bot] at hxIA
        exact Subtype.ext (congrArg (fun a : alternatingGroup (Fin m) => a.1) hxIA)
      have hcard_le : Nat.card (alternatingGroup (Fin m)) ≤ Q₁.index := by
        let f : alternatingGroup (Fin m) → Q ⧸ Q₁ := fun a => QuotientGroup.mk (inclA a)
        have hinj : Function.Injective f := by
          intro a₁ a₂ hEq
          have hd : (inclA a₁)⁻¹ * inclA a₂ ∈ Q₁ := QuotientGroup.eq.1 hEq
          have hdA : (inclA (a₁⁻¹ * a₂)) ∈ (alternatingGroup (Fin m)).subgroupOf Q := (a₁⁻¹ * a₂).2
          have hd1 : inclA (a₁⁻¹ * a₂) ∈ Q₁ ⊓ (alternatingGroup (Fin m)).subgroupOf Q := by
            refine ⟨?_, hdA⟩
            simpa [inclA, map_mul, map_inv] using hd
          rw [hQ₁_inf, Subgroup.mem_bot] at hd1
          have hval1 : (inclA (a₁⁻¹ * a₂)).1 = 1 := congrArg (fun p : Q => p.1) hd1
          have : a₁⁻¹ * a₂ = 1 := Subtype.ext hval1
          exact inv_mul_eq_one.1 this
        exact Nat.card_le_card_of_injective f hinj
      have hgt := card_alt_gt_self hm
      omega
    · have hAle : alternatingGroup (Fin m) ≤ Q₁.map Q.subtype := fun σ hσ => by
        have hmem : (⟨σ, hσ⟩ : alternatingGroup (Fin m)) ∈ I_A := by
          rw [htop]; exact Subgroup.mem_top _
        exact ⟨⟨σ, hAlt hσ⟩, hmem.2, rfl⟩
      exact giant_quot_not_alt_le_sub hm Q Q₁ hQ₁_idx hAle

theorem quot_alt_force_deg_le {n m : ℕ} (hm : 5 ≤ m)
    {H K₁ : Subgroup (Perm (Fin n))} (hK₁_idx : K₁.relIndex H = m)
    {pts : List (Fin n)} (hnd : pts.Nodup)
    (hH_pts : ∀ h ∈ H, ∀ x ∈ pts, h x ∈ pts)
    (hKer : H ⊓ fixKer (.star pts) ≤ K₁)
    (φ : H →* Perm (Fin m)) (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map H.subtype ≤ K₁) :
    m ≤ pts.length := by
  have hKer_sub : φ.ker ≤ K₁.subgroupOf H := fun h hh => hφ_ker ⟨h, hh, rfl⟩
  have hIdx_sub : (K₁.subgroupOf H).index = m := hK₁_idx
  let π := restrictPermHom pts hnd H hH_pts
  have hπ_ker_norm : π.ker.Normal := MonoidHom.normal_ker π
  have hπ_ker_sub : π.ker ≤ K₁.subgroupOf H := by
    rw [restrictPermHom_ker hnd H hH_pts]
    intro x hx
    exact hKer hx
  have hπ_le_φ : π.ker ≤ φ.ker :=
    (normal_le_ker_of_giant_quot hm φ hAlt (K₁.subgroupOf H) hKer_sub hIdx_sub).1
      π.ker hπ_ker_norm hπ_ker_sub
  have hdvd : φ.ker.index ∣ π.ker.index := Subgroup.index_dvd_of_le hπ_le_φ
  have hπ_card : π.ker.index = Nat.card π.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv
  have hφ_card : φ.ker.index = Nat.card φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hπ_le_fac : π.ker.index ≤ pts.length.factorial := by
    rw [hπ_card]
    calc Nat.card π.range ≤ Nat.card (Perm (Fin pts.length)) := Subgroup.card_le_card_group π.range
      _ = pts.length.factorial := by rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hAlt_le_φ : Nat.card (alternatingGroup (Fin m)) ≤ φ.ker.index := by
    rw [hφ_card]
    exact Subgroup.card_le_of_le hAlt
  have hle_fac : m.factorial ≤ 2 * pts.length.factorial := by
    have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin m)
    have hP : Nat.card (Perm (Fin m)) = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hP] at h2
    have hle1 : φ.ker.index ≤ π.ker.index := Nat.le_of_dvd Subgroup.index_pos hdvd
    omega
  by_contra hlt
  have hr_le : pts.length ≤ m - 1 := by omega
  have hfac_le : pts.length.factorial ≤ (m - 1).factorial := Nat.factorial_le hr_le
  have hmeq : m = (m - 1) + 1 := by omega
  have hm_fac : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [hmeq, Nat.factorial_succ, ← hmeq]
  have hpos : 0 < (m - 1).factorial := Nat.factorial_pos (m - 1)
  have hstrict : 2 * pts.length.factorial < m * (m - 1).factorial := by
    have h1 : 2 * pts.length.factorial ≤ 2 * (m - 1).factorial := Nat.mul_le_mul_left 2 hfac_le
    have h2 : 2 * (m - 1).factorial < m * (m - 1).factorial :=
      Nat.mul_lt_mul_of_pos_right (by omega : 2 < m) hpos
    omega
  omega

private lemma giant_sub_alt_index_eq {m : ℕ} (hm : 5 ≤ m) (Q : Subgroup (Perm (Fin m)))
    (hAlt : alternatingGroup (Fin m) ≤ Q) (Q₁ : Subgroup Q) (hQ₁_idx : Q₁.index = m) :
    let inclA : alternatingGroup (Fin m) →* Q :=
      { toFun := fun a => ⟨a.1, hAlt a.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    (Q₁.comap inclA).index = m := by
  intro inclA
  have hnot : ¬ inclA.range ≤ Q₁ := by
    intro hle
    apply giant_quot_not_alt_le_sub hm Q Q₁ hQ₁_idx
    intro σ hσ
    exact ⟨inclA ⟨σ, hσ⟩, hle ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩
  have hQ₁_max : ∀ W : Subgroup Q, Q₁ ≤ W → W = Q₁ ∨ W = ⊤ :=
    constructInv_sub_maximal_in_giantQuot hm Q.subtype (fun σ hσ => ⟨⟨σ, hAlt hσ⟩, rfl⟩)
      Q₁ (fun x hx => by
        have hx1 : x = 1 := Subtype.ext hx
        rw [hx1]; exact Q₁.one_mem) hQ₁_idx
  have hy_norm : ∀ y₁ ∈ inclA.range, ∀ q : Q, q * y₁ * q⁻¹ ∈ inclA.range := by
    rintro _ ⟨a, rfl⟩ q
    have hconj : q.1 * a.1 * q.1⁻¹ ∈ alternatingGroup (Fin m) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
        Equiv.Perm.mem_alternatingGroup.1 a.2]
      simp
    exact ⟨⟨q.1 * a.1 * q.1⁻¹, hconj⟩, Subtype.ext rfl⟩
  let T : Subgroup Q :=
    { carrier := {q : Q | ∃ a : alternatingGroup (Fin m), ∃ q₁ ∈ Q₁, q = inclA a * q₁}
      one_mem' := ⟨1, 1, Q₁.one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, q₁, hq₁, rfl⟩ ⟨a₂, q₂, hq₂, rfl⟩
        obtain ⟨a₂', ha₂'⟩ := hy_norm (inclA a₂) ⟨a₂, rfl⟩ q₁
        refine ⟨a₁ * a₂', q₁ * q₂, Q₁.mul_mem hq₁ hq₂, ?_⟩
        rw [map_mul, ha₂']
        simp only [mul_assoc, inv_mul_cancel_left]
      inv_mem' := by
        rintro _ ⟨a₁, q₁, hq₁, rfl⟩
        obtain ⟨a', ha'⟩ := hy_norm (inclA a₁⁻¹) ⟨a₁⁻¹, rfl⟩ q₁⁻¹
        refine ⟨a', q₁⁻¹, Q₁.inv_mem hq₁, ?_⟩
        rw [mul_inv_rev, ha', ← map_inv]
        simp only [mul_assoc, inv_inv, mul_inv_cancel, mul_one] }
  have hQ₁_le_T : Q₁ ≤ T := fun q₁ hq₁ => ⟨1, q₁, hq₁, by simp⟩
  have hA_le_T : inclA.range ≤ T := by
    rintro _ ⟨a, rfl⟩; exact ⟨a, 1, Q₁.one_mem, by simp⟩
  have hT_top : T = ⊤ := by
    rcases hQ₁_max T hQ₁_le_T with h1 | h2
    · exact absurd (hA_le_T.trans (le_of_eq h1)) hnot
    · exact h2
  let f : alternatingGroup (Fin m) ⧸ Q₁.comap inclA → Q ⧸ Q₁ :=
    Quotient.lift (fun a => QuotientGroup.mk (inclA a)) fun a₁ a₂ hab => by
      apply Quotient.sound'
      change (QuotientGroup.leftRel (Q₁.comap inclA)) a₁ a₂ at hab
      rw [QuotientGroup.leftRel_apply] at hab
      rw [QuotientGroup.leftRel_apply]
      change inclA a₁⁻¹ * inclA a₂ ∈ Q₁
      rw [← map_mul]; exact hab
  have hbij : Function.Bijective f := by
    refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
    · induction q₁ using Quotient.inductionOn' with | _ a₁ =>
      induction q₂ using Quotient.inductionOn' with | _ a₂ =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change inclA (a₁⁻¹ * a₂) ∈ Q₁
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.1 h
    · induction q using Quotient.inductionOn' with | _ y =>
      have hy : y ∈ T := by rw [hT_top]; exact Subgroup.mem_top y
      obtain ⟨a, q₁, hq₁, rfl⟩ := hy
      refine ⟨QuotientGroup.mk a, ?_⟩
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change (inclA a)⁻¹ * (inclA a * q₁) ∈ Q₁
      simpa using hq₁
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).trans hQ₁_idx

theorem step1_perf_core_props (hPS : PraegerSaxl1980) {n m : ℕ} (hm : 5 ≤ m)
    {H K₁ : Subgroup (Perm (Fin n))} (hK₁H : K₁ ≤ H) (hK₁_idx : K₁.relIndex H = m)
    {pts : List (Fin n)} (hnd : pts.Nodup)
    (hH_pts : ∀ h ∈ H, ∀ x ∈ pts, h x ∈ pts)
    (hKer : H ⊓ fixKer (.star pts) ≤ K₁)
    (φ : H →* Perm (Fin m)) (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map H.subtype ≤ K₁)
    {G_pts : Subgroup (Perm (Fin pts.length))}
    (hGpts_le : G_pts ≤ (restrictPermHom pts hnd H hH_pts).range)
    (hGpts_norm : ∀ a ∈ (restrictPermHom pts hnd H hH_pts).range,
      ∀ g ∈ G_pts, a * g * a⁻¹ ∈ G_pts)
    (hGpts_perf : ⁅G_pts, G_pts⁆ = G_pts)
    (hGpts_ds : ∃ k : ℕ, Subgroup.derivedSeries (restrictPermHom pts hnd H hH_pts).range k ≤
      G_pts.subgroupOf (restrictPermHom pts hnd H hH_pts).range) :
    let π := restrictPermHom pts hnd H hH_pts
    let G : Subgroup (Perm (Fin n)) := (G_pts.comap π).map H.subtype
    let M₁ : Subgroup (Perm (Fin n)) := G ⊓ K₁
    let M : Subgroup (Perm (Fin n)) := G ⊓ φ.ker.map H.subtype
    m ≤ pts.length ∧
    G ≤ H ∧
    (∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G) ∧
    G.relIndex H ≤ 6 ^ (pts.length - 1) ∧
    H ⊓ fixKer (.star pts) ≤ G ∧
    G ⊓ fixKer (.star pts) ≤ M ∧
    M₁.relIndex K₁ ≤ 6 ^ (pts.length - 1) ∧
    M ≤ M₁ ∧
    (∀ a ∈ G, ∀ x ∈ M, a * x * a⁻¹ ∈ M) ∧
    M₁.relIndex G = m ∧
    (∃ φ_G : G →* alternatingGroup (Fin m),
      Function.Surjective φ_G ∧ φ_G.ker = M.subgroupOf G) := by
  intro π G M₁ M
  have hm_pts : m ≤ pts.length := quot_alt_force_deg_le hm hK₁_idx hnd hH_pts hKer φ hAlt hφ_ker
  have hpts1 : 1 ≤ pts.length := by omega
  have hGH : G ≤ H := Subgroup.map_subtype_le _
  have hG_norm : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G := by
    intro h hh g ⟨g', hg', hgg'⟩
    have hg_eq : g = g'.1 := hgg'.symm
    subst hg_eq
    refine ⟨⟨h, hh⟩ * g' * ⟨h, hh⟩⁻¹, ?_, rfl⟩
    change π (⟨h, hh⟩ * g' * ⟨h, hh⟩⁻¹) ∈ G_pts
    rw [map_mul, map_mul, map_inv]
    exact hGpts_norm (π ⟨h, hh⟩) ⟨⟨h, hh⟩, rfl⟩ (π g') hg'
  have hGpts_rel : G_pts.relIndex π.range ≤ 6 ^ (pts.length - 1) :=
    solvable_residual_relIndex_le hPS hpts1 hGpts_le hGpts_ds
  have hG_rel_H : G.relIndex H = G_pts.relIndex π.range := by
    have heq1 : G.subgroupOf H = G_pts.comap π := by
      ext h
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_comap, G]
      exact ⟨fun ⟨g', hg', hgg'⟩ => (Subtype.ext hgg') ▸ hg', fun hh => ⟨h, hh, rfl⟩⟩
    have heq2 : G_pts.comap π = (G_pts.subgroupOf π.range).comap π.rangeRestrict := by
      ext h; rfl
    change (G.subgroupOf H).index = G_pts.relIndex π.range
    rw [heq1, heq2]
    exact quotient_index_eq_of_surj_ker_le π.rangeRestrict π.rangeRestrict_surjective
      (G_pts.subgroupOf π.range)
  have hKer_G : H ⊓ fixKer (.star pts) ≤ G := fun x hx => by
    have hxπ : (⟨x, hx.1⟩ : H) ∈ π.ker := by
      rw [restrictPermHom_ker hnd H hH_pts]
      exact hx
    refine ⟨⟨x, hx.1⟩, ?_, rfl⟩
    change π ⟨x, hx.1⟩ ∈ G_pts
    rw [MonoidHom.mem_ker.1 hxπ]
    exact G_pts.one_mem
  have hπ_le_φ : π.ker ≤ φ.ker :=
    (normal_le_ker_of_giant_quot hm φ hAlt (K₁.subgroupOf H)
      (fun h hh => hφ_ker ⟨h, hh, rfl⟩) hK₁_idx).1
      π.ker (MonoidHom.normal_ker π) (by
        rw [restrictPermHom_ker hnd H hH_pts]
        exact fun h hh => hKer hh)
  have hKer_M : G ⊓ fixKer (.star pts) ≤ M := fun x ⟨hxG, hxFix⟩ => by
    refine ⟨hxG, ?_⟩
    have hxH : x ∈ H := hGH hxG
    have hxπ : (⟨x, hxH⟩ : H) ∈ π.ker := by
      rw [restrictPermHom_ker hnd H hH_pts]
      exact ⟨hxH, hxFix⟩
    exact ⟨⟨x, hxH⟩, hπ_le_φ hxπ, rfl⟩
  have hM₁_rel_K₁ : M₁.relIndex K₁ ≤ 6 ^ (pts.length - 1) := by
    let f : K₁ ⧸ M₁.subgroupOf K₁ → H ⧸ G.subgroupOf H :=
      Quotient.lift (fun k : K₁ => QuotientGroup.mk (⟨k.1, hK₁H k.2⟩ : H)) fun a b hab => by
        apply Quotient.sound'
        change (QuotientGroup.leftRel (M₁.subgroupOf K₁)) a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        rw [QuotientGroup.leftRel_apply]
        exact hab.1
    have hinj : Function.Injective f := by
      intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn' with | _ a =>
      induction q₂ using Quotient.inductionOn' with | _ b =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change QuotientGroup.mk (⟨a.1, hK₁H a.2⟩ : H) = QuotientGroup.mk ⟨b.1, hK₁H b.2⟩ at h
      have hab : (⟨a.1, hK₁H a.2⟩ : H)⁻¹ * ⟨b.1, hK₁H b.2⟩ ∈ G.subgroupOf H := QuotientGroup.eq.1 h
      exact ⟨hab, (a⁻¹ * b).2⟩
    exact (Nat.card_le_card_of_injective f hinj).trans (hG_rel_H.le.trans hGpts_rel)
  have hMM₁ : M ≤ M₁ := fun x ⟨hxG, hxφ⟩ => ⟨hxG, hφ_ker hxφ⟩
  have hM_norm : ∀ a ∈ G, ∀ x ∈ M, a * x * a⁻¹ ∈ M := fun a ha x ⟨hxG, h, hh_ker, hhx⟩ => by
    have hx_eq : x = h.1 := hhx.symm
    subst hx_eq
    refine ⟨G.mul_mem (G.mul_mem ha hxG) (G.inv_mem ha),
      ⟨⟨a, hGH ha⟩ * h * ⟨a, hGH ha⟩⁻¹, (MonoidHom.normal_ker φ).conj_mem h hh_ker ⟨a, hGH ha⟩,
      rfl⟩⟩
  have hG_map_φ : (G.subgroupOf H).map φ = alternatingGroup (Fin m) := by
    apply le_antisymm
    · intro y ⟨g, hgG, hgy⟩
      have hg_pts : π g ∈ G_pts := by
        obtain ⟨g', hg', hgg'⟩ := hgG
        exact (Subtype.ext hgg') ▸ hg'
      let commSub : Subgroup H := ⁅G.subgroupOf H, G.subgroupOf H⁆
      have hcomm_map : commSub.map π.rangeRestrict = G_pts.subgroupOf π.range := by
        rw [Subgroup.map_commutator]
        have hG_sub : (G.subgroupOf H).map π.rangeRestrict = G_pts.subgroupOf π.range := by
          ext ⟨p, hp⟩
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subtype.ext_iff]
          constructor
          · rintro ⟨g', hg', hgp⟩
            obtain ⟨g₀, hg₀, hgg₀⟩ := hg'
            rw [← hgp]
            change π g' ∈ G_pts
            exact (Subtype.ext hgg₀) ▸ hg₀
          · intro hpG
            obtain ⟨h, hh⟩ := hp
            exact ⟨h, ⟨h, by change π h ∈ G_pts; rw [hh]; exact hpG, rfl⟩, hh⟩
        rw [hG_sub]
        have hsub_eq : (G_pts.subgroupOf π.range).map π.range.subtype = G_pts := by
          ext q
          exact ⟨fun ⟨a, ha, haq⟩ => haq ▸ ha, fun hq => ⟨⟨q, hGpts_le hq⟩, hq, rfl⟩⟩
        ext ⟨p, hp⟩
        simp only [Subgroup.mem_subgroupOf]
        constructor
        · intro hc
          have h1 : p ∈ ((⁅G_pts.subgroupOf π.range, G_pts.subgroupOf π.range⁆).map
              π.range.subtype) := ⟨⟨p, hp⟩, hc, rfl⟩
          rw [Subgroup.map_commutator, hsub_eq, hGpts_perf] at h1
          exact h1
        · intro hpG
          rw [← hGpts_perf, ← hsub_eq, ← Subgroup.map_commutator] at hpG
          obtain ⟨a, ha, hap⟩ := hpG
          have : (⟨p, hp⟩ : π.range) = a := Subtype.ext hap.symm
          rwa [this]
      have hmem_map : π.rangeRestrict g ∈ commSub.map π.rangeRestrict := by
        rw [hcomm_map]; exact hg_pts
      rcases hmem_map with ⟨c, hc, hcg⟩
      have hk_ker : c⁻¹ * g ∈ π.ker := by
        change π (c⁻¹ * g) = 1
        rw [map_mul, map_inv]
        have h1 : π c = π g := congrArg Subtype.val hcg
        rw [h1, inv_mul_cancel]
      have hφk : φ (c⁻¹ * g) = 1 := hπ_le_φ hk_ker
      have hφ_eq : φ g = φ c := by
        have : g = c * (c⁻¹ * g) := by group
        rw [this, map_mul, hφk, mul_one]
      rw [← hgy, hφ_eq]
      have hcle : commSub.map φ ≤ alternatingGroup (Fin m) := by
        rw [Subgroup.map_commutator, Subgroup.commutator_le]
        intro u _ v _
        rw [Equiv.Perm.mem_alternatingGroup, commutatorElement_def, map_mul, map_mul, map_inv, map_inv]
        simp [mul_comm, mul_left_comm]
      exact hcle ⟨c, hc, rfl⟩
    · obtain ⟨k, hds⟩ := hGpts_ds
      have hds_H : Subgroup.derivedSeries H k ≤ G.subgroupOf H := by
        intro h hh
        have hpi : π.rangeRestrict h ∈ Subgroup.derivedSeries π.range k := by
          have hmap : π.rangeRestrict h ∈ (Subgroup.derivedSeries H k).map π.rangeRestrict := ⟨h, hh, rfl⟩
          rwa [map_derivedSeries_of_surj π.rangeRestrict π.rangeRestrict_surjective k] at hmap
        have hmem := hds hpi
        exact ⟨h, hmem, rfl⟩
      have hds_Q : Subgroup.derivedSeries φ.range k ≤ (G.subgroupOf H).map φ.rangeRestrict := by
        rw [← map_derivedSeries_of_surj φ.rangeRestrict φ.rangeRestrict_surjective k]
        exact Subgroup.map_mono hds_H
      have halt_ds := alt_le_derivedSeries_of_le hm hAlt k
      intro σ hσ
      have hmem_map : (⟨σ, hAlt hσ⟩ : φ.range) ∈ (G.subgroupOf H).map φ.rangeRestrict :=
        hds_Q (halt_ds hσ)
      obtain ⟨g, hg, hgy⟩ := hmem_map
      exact ⟨g, hg, congrArg Subtype.val hgy⟩
  let φ_G : G →* alternatingGroup (Fin m) :=
    { toFun := fun g => ⟨φ ⟨g.1, hGH g.2⟩, by
        rw [← hG_map_φ]
        exact ⟨⟨g.1, hGH g.2⟩, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ ⟨a.1, hGH a.2⟩ ⟨b.1, hGH b.2⟩) }
  have hφG_surj : Function.Surjective φ_G := fun y => by
    have hy : y.1 ∈ (G.subgroupOf H).map φ := by
      have hy' := y.2; rwa [hG_map_φ]
    obtain ⟨g, hg, hgy⟩ := hy
    exact ⟨⟨g.1, hg⟩, Subtype.ext hgy⟩
  have hφG_ker : φ_G.ker = M.subgroupOf G := by
    ext ⟨g, hgG⟩
    simp only [φ_G, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.mem_subgroupOf]
    change φ ⟨g, hGH hgG⟩ = 1 ↔ g ∈ G ∧ g ∈ φ.ker.map H.subtype
    constructor
    · intro h1; exact ⟨hgG, ⟨g, hGH hgG⟩, h1, rfl⟩
    · rintro ⟨_, h, hh, hhg⟩
      have : (⟨g, hGH hgG⟩ : H) = h := Subtype.ext hhg.symm
      rw [this]; exact hh
  have hM₁_rel_G : M₁.relIndex G = m := by
    let ψ : G →* alternatingGroup (Fin m) := φ_G
    let Q := φ.range
    let Q₁ : Subgroup Q := (K₁.subgroupOf H).map φ.rangeRestrict
    have hK₁_comap : K₁.subgroupOf H = Q₁.comap φ.rangeRestrict := by
      apply le_antisymm
      · intro x hx; exact ⟨x, hx, rfl⟩
      · intro x ⟨k, hk, hkx⟩
        have hd : k⁻¹ * x ∈ φ.ker := by
          change φ (k⁻¹ * x) = 1
          have hkx' : φ k = φ x := congrArg Subtype.val hkx
          rw [map_mul, map_inv, hkx', inv_mul_cancel]
        have : x = k * (k⁻¹ * x) := by group
        rw [this]; exact (K₁.subgroupOf H).mul_mem hk (hφ_ker ⟨_, hd, rfl⟩)
    have hQ₁_idx : Q₁.index = m := by
      rw [← quotient_index_eq_of_surj_ker_le φ.rangeRestrict φ.rangeRestrict_surjective Q₁,
        ← hK₁_comap]
      exact hK₁_idx
    let inclA : alternatingGroup (Fin m) →* Q :=
      { toFun := fun a => ⟨a.1, hAlt a.2⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
    let Q₁_A : Subgroup (alternatingGroup (Fin m)) := Q₁.comap inclA
    have hQ₁A_idx : Q₁_A.index = m := giant_sub_alt_index_eq hm Q hAlt Q₁ hQ₁_idx
    have hM₁_comap : M₁.subgroupOf G = Q₁_A.comap φ_G := by
      ext ⟨g, hgG⟩
      change g ∈ G ∧ g ∈ K₁ ↔ inclA (φ_G ⟨g, hgG⟩) ∈ Q₁
      have heq1 : inclA (φ_G ⟨g, hgG⟩) = φ.rangeRestrict ⟨g, hGH hgG⟩ := by ext; rfl
      rw [heq1]
      have heq2 : φ.rangeRestrict ⟨g, hGH hgG⟩ ∈ Q₁ ↔ (⟨g, hGH hgG⟩ : H) ∈ Q₁.comap φ.rangeRestrict := Iff.rfl
      rw [heq2, ← hK₁_comap]
      exact ⟨fun h => h.2, fun h => ⟨hgG, h⟩⟩
    change (M₁.subgroupOf G).index = m
    rw [hM₁_comap, quotient_index_eq_of_surj_ker_le φ_G hφG_surj Q₁_A, hQ₁A_idx]
  refine ⟨hm_pts, hGH, hG_norm, hG_rel_H.le.trans hGpts_rel, hKer_G, hKer_M, hM₁_rel_K₁,
    hMM₁, hM_norm, hM₁_rel_G, ⟨φ_G, hφG_surj, hφG_ker⟩⟩

theorem step1_stab_of_perf_eq_le {f : ℤ[X]} {ℓ : Labelling f} {m : ℕ} (hm : 5 ≤ m)
    {H K₁ G : Subgroup (Perm (Fin f.natDegree))} (hHGal : H ≤ GalLab f ℓ)
    (_hK₁H : K₁ ≤ H) (hK₁_idx : K₁.relIndex H = m)
    (_hGH : G ≤ H) (hG_norm : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G)
    (φ : H →* Perm (Fin m)) (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map H.subtype ≤ K₁)
    (hAlt_G : alternatingGroup (Fin m) ≤ (G.subgroupOf H).map φ)
    {z : SLP f.natDegree}
    (hz_stab : ∀ g ∈ G, slpVal ℓ (z.relabel (⇑g)) = slpVal ℓ z ↔ g ∈ G ⊓ K₁) :
    ∀ h ∈ H, slpVal ℓ (z.relabel (⇑h)) = slpVal ℓ z → h ∈ K₁ := by
  let Q := φ.range
  let ψ : H →* Q := φ.rangeRestrict
  have hψ_surj : Function.Surjective ψ := φ.rangeRestrict_surjective
  let Q₁ : Subgroup Q := (K₁.subgroupOf H).map ψ
  have hK₁_eq : K₁.subgroupOf H = Q₁.comap ψ := by
    apply le_antisymm
    · intro x hx; exact ⟨x, hx, rfl⟩
    · intro x ⟨k, hk, hkx⟩
      have hd : k⁻¹ * x ∈ φ.ker := by
        change φ (k⁻¹ * x) = 1
        have hkx' : φ k = φ x := congrArg Subtype.val hkx
        rw [map_mul, map_inv, hkx', inv_mul_cancel]
      have : x = k * (k⁻¹ * x) := by group
      rw [this]; exact (K₁.subgroupOf H).mul_mem hk (hφ_ker ⟨_, hd, rfl⟩)
  have hQ₁_idx : Q₁.index = m := by
    rw [← quotient_index_eq_of_surj_ker_le ψ hψ_surj Q₁, ← hK₁_eq]
    exact hK₁_idx
  let Q_G : Subgroup Q := (G.subgroupOf H).map ψ
  have hQG_norm : Q_G.Normal := ⟨fun y hy q => by
    rcases hy with ⟨g, hg, rfl⟩
    obtain ⟨h, rfl⟩ := hψ_surj q
    exact ⟨h * g * h⁻¹, hG_norm h.1 h.2 g.1 hg, by simp [map_mul, map_inv]⟩⟩
  have hAlt_QG : alternatingGroup (Fin m) ≤ Q_G.map Q.subtype := by
    intro σ hσ
    obtain ⟨g, hg, hgy⟩ := hAlt_G hσ
    exact ⟨ψ g, ⟨g, hg, rfl⟩, hgy⟩
  let S_H : Subgroup H :=
    { carrier := {h : H | slpVal ℓ (z.relabel (⇑h.1)) = slpVal ℓ z}
      one_mem' := by
        change slpVal ℓ (z.relabel (⇑(1 : Perm (Fin f.natDegree)))) = slpVal ℓ z
        rw [slp_relabel_one]
      mul_mem' := fun {a b} ha hb => by
        change slpVal ℓ (z.relabel (⇑(a.1 * b.1))) = slpVal ℓ z
        rw [← slp_relabel_comp]
        exact (slpVal_relabel_eq_of_mem_galLab (hHGal a.2) hb).trans ha
      inv_mem' := fun {a} ha => by
        change slpVal ℓ (z.relabel (⇑a.1⁻¹)) = slpVal ℓ z
        have h1 : slpVal ℓ ((z.relabel (⇑a.1)).relabel (⇑a.1⁻¹)) =
            slpVal ℓ (z.relabel (⇑a.1⁻¹)) :=
          slpVal_relabel_eq_of_mem_galLab (hHGal (H.inv_mem a.2)) ha
        rw [slp_relabel_comp, inv_mul_cancel, slp_relabel_one] at h1
        exact h1.symm }
  let S : Subgroup Q := S_H.map ψ
  have hSub : Q_G ⊓ Q₁ ≤ S := by
    rintro x ⟨⟨g, hgG, hgx⟩, ⟨k, hkK₁, hkx⟩⟩
    have hgK₁ : g ∈ K₁.subgroupOf H := by
      have hk_eq : k⁻¹ * g ∈ φ.ker := by
        change φ (k⁻¹ * g) = 1
        have hEq : φ g = φ k := congrArg Subtype.val (hgx.trans hkx.symm)
        rw [map_mul, map_inv, hEq, inv_mul_cancel]
      have : g = k * (k⁻¹ * g) := by group
      rw [this]; exact (K₁.subgroupOf H).mul_mem hkK₁ (hφ_ker ⟨_, hk_eq, rfl⟩)
    have hgS : g ∈ S_H := (hz_stab g.1 hgG).2 ⟨hgG, hgK₁⟩
    exact ⟨g, hgS, hgx⟩
  have hNormS : ((Q_G ⊓ Q₁).subgroupOf S).Normal := by
    refine ⟨fun x hx s => ?_⟩
    rcases s.2 with ⟨h, hhS, hs_eq⟩
    rcases hx.1 with ⟨g, hgG, hgx⟩
    have hg_mem : g.1 ∈ G ⊓ K₁ := by
      have hgK₁ : g ∈ K₁.subgroupOf H := by
        have hxq : ψ g ∈ Q₁ := hgx ▸ hx.2
        have hg_comap : g ∈ Q₁.comap ψ := hxq
        rwa [← hK₁_eq] at hg_comap
      exact ⟨hgG, hgK₁⟩
    have hconjS : h * g * h⁻¹ ∈ S_H := S_H.mul_mem (S_H.mul_mem hhS ((hz_stab g.1 hgG).2 hg_mem))
      (S_H.inv_mem hhS)
    have hconjG : (h * g * h⁻¹).1 ∈ G := hG_norm h.1 h.2 g.1 hgG
    have hconjK₁ : (h * g * h⁻¹).1 ∈ K₁ := ((hz_stab _ hconjG).1 hconjS).2
    have hpsi : ψ (h * g * h⁻¹) = s.1 * x.1 * s.1⁻¹ := by
      rw [map_mul, map_mul, map_inv, hgx, hs_eq]
      rfl
    change (s.1 * x.1 * s.1⁻¹) ∈ Q_G ⊓ Q₁
    rw [← hpsi]
    exact ⟨⟨h * g * h⁻¹, hconjG, rfl⟩, ⟨h * g * h⁻¹, hconjK₁, rfl⟩⟩
  have hSQ₁ : S ≤ Q₁ := @normalizer_in_giantQuot_eq_sub m hm Q hAlt Q_G Q₁ S hQG_norm hAlt_QG
    hQ₁_idx hSub hNormS
  intro h hh hfix
  have hmemS : ψ ⟨h, hh⟩ ∈ S := ⟨⟨h, hh⟩, hfix, rfl⟩
  have hmemQ₁ : ψ ⟨h, hh⟩ ∈ Q₁ := hSQ₁ hmemS
  have hmemComap : (⟨h, hh⟩ : H) ∈ Q₁.comap ψ := hmemQ₁
  rw [← hK₁_eq] at hmemComap
  exact hmemComap

end GiantQuotAlgebra

end GaloisGroups.E2E.Primitive
